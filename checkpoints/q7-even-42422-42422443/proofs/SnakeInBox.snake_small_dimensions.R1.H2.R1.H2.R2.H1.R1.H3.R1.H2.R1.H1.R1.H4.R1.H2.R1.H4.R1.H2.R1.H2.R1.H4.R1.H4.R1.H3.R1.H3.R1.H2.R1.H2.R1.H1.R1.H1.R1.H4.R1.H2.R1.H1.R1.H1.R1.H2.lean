import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s28647 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 9298194940028278063156) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 855785090914435128) (lf 5436416071) (lf 5436416071)) (node (lf 17114718415) (lf 127555160375328) (lf 17114718415) (lf 17114718415))) (node (node (lf 7379454317793767374980) (lf 1144014369366392839) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879678120) (lf 927843785336537146) (lf 11879678120) (lf 11879678120)) (node (lf 1071971074416656582) (lf 7674638245168773726220) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141304224719037) (lf 1153024869840420902) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46732801155093) (lf 119855828041818) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 113257214541902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1153035863346249742) (lf 5973401625) (lf 5973401625)) (node (lf 3211553) (lf 972878680890736696) (lf 3211553) (lf 3211553))) (node (node (lf 12819062935) (lf 8412679162496524402732) (lf 12819062935) (lf 12819062935)) (node (lf 1040447) (lf 1022413881831981068) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394310) (lf 127553415413782) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490133))) (node (node (node (lf 1597575) (lf 963864887183458348) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 8412634131997808754742) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302231115) (lf 1022431477373730878) (lf 5302231115) (lf 5302231115)) (node (lf 2007219) (lf 936853181466918944) (lf 2007219) (lf 2007219))) (node (node (lf 9887652990688889487364) (lf 102263641997370) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550856883) (lf 8486484160886587736122) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 666610812324053006) (lf 14027432081) (lf 14027432081)) (node (lf 141304358953151) (lf 7674692308155511570480) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12282159251) (lf 138547525812336) (lf 12282159251) (lf 12282159251)) (node (lf 833265998702641304) (lf 981902372551442516) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 137453651968154) (lf 846758097832902676) (lf 137453651968154) (lf 137453651968154)) (node (lf 3408175) (lf 140750105591868) (lf 3408175) (lf 3408175))) (node (node (lf 8338730055520019054755) (lf 7527091336166825705524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094107697) (lf 1022420479572934678) (lf 4094107697) (lf 4094107697)) (node (lf 909411) (lf 7674674279463350894614) (lf 909411) (lf 909411)) (lf 3342687))) (node (node (node (lf 122887) (lf 98961684070407) (lf 122887) (lf 122887)) (node (lf 103915728511117) (lf 8412679167994082541622) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 17181769955) (lf 44535388921869) (lf 44535388921869)) (node (lf 974903) (lf 17180622880) (lf 974903) (lf 974903))) (node (node (lf 2214731791) (lf 1144026464464650316) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447589) (lf 8412643151291691417676) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995624981) (lf 882783596853854222) (lf 51132995624981) (lf 51132995624981)) (node (lf 3547567) (lf 1153030368069730352) (lf 3547567) (lf 3547567))) (node (node (lf 14563877015) (lf 9371756731943835041836) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 138546787516500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1769680) (lf 792714904452071444) (lf 1769680) (lf 1769680)) (node (lf 3440955) (lf 936856480941473860) (lf 3440955) (lf 3440955))) (node (node (lf 8412526040113757855876) (lf 8486340042399976734772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161600707) (lf 124807186710560) (lf 14161600707) (lf 14161600707)) (node (lf 1663147) (lf 936833390257373210) (lf 1663147) (lf 1663147)) (lf 3457387))) (node (node (node (lf 598057) (lf 927841587722567734) (lf 598057) (lf 598057)) (node (lf 4228259855) (lf 1135007169977909302) (lf 4228259855) (lf 4228259855)) (node (lf 1062963875027648652) (lf 6789077436038792790028) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 25233653816) (lf 1153024869706203172) (lf 25233653816) (lf 25233653816))) (node (node (lf 1543675923) (lf 8926396500) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9371909871923351961676) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 828740403070435342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 846777891324133432) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 918828887621337132) (lf 12550627467) (lf 12550627467)) (node (lf 12685107381) (lf 1035947768579670106) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132901) (lf 1044939577087213588) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162439) (lf 127557308219472) (lf 3162439) (lf 3162439))) (node (node (lf 1035927981061849222) (lf 1026919677798547508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 828759095103651888) (lf 1630279) (lf 1630279)) (node (lf 16980484301) (lf 936838887815544864) (lf 16980484301) (lf 16980484301)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 3020251171) (lf 7527109351664846848054) (lf 3020251171) (lf 3020251171)) (node (lf 5973352521) (lf 124806918537272) (lf 5973352521) (lf 5973352521)) (node (lf 1657386792527724592) (lf 882806686598234144) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2885902347) (lf 927843786880041018) (lf 2885902347) (lf 2885902347)) (node (lf 97318323159184) (lf 981886979388637242) (lf 97318323159184) (lf 97318323159184)) (node (lf 1071970524325265550) (lf 1153018271025725452) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153060609606975676) (lf 6936804530807277813808) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10182981059645284720644) (lf 1135032459349426276) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825655861) (lf 963883577471844430) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 140747018567694) (lf 14564384969) (lf 14564384969)) (node (lf 3178789) (lf 855787289467928636) (lf 3178789) (lf 3178789))) (node (node (lf 12751945878) (lf 8412697176895033917484) (lf 12751945878) (lf 12751945878)) (node (lf 8523341879) (lf 1022413881966198798) (lf 8523341879) (lf 8523341879)) (node (lf 128108608659625) (lf 738672808435154966) (lf 128108608659625) (lf 128108608659625)) (lf 3277145))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 9371864823832450269238) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 1022435875957178438) (lf 13893214411) (lf 13893214411)) (node (lf 1859795) (lf 936856480001851424) (lf 1859795) (lf 1859795))) (node (node (lf 13758472331) (lf 1144016568389681159) (lf 13758472331) (lf 13758472331)) (node (lf 12550824083) (lf 8486529196882861523002) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1044916486940033038) (lf 6107603027) (lf 6107603027)) (node (lf 1153061709118619838) (lf 1044938479454617648) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1253401) (lf 1144052852743716988) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 1026940568519524436) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605909) (lf 81370034733076) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375413) (lf 1044942878440718398) (lf 3375413) (lf 3375413))) (node (node (lf 88253503491431971867082756) (lf 8043600170231632674868) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441185969646010416) (lf 124804636835862) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 614443) (lf 1044936278686498838) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 1171591) (lf 98964972896308) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 8412697182392592056374) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 7674485122781442850828) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986798679) (lf 1153012775078117412) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 963883579015348302) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025301) (lf 9371873843126332932172) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 140747018076174) (lf 51132995510293) (lf 51132995510293)) (node (lf 3227913) (lf 1044949474571059248) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 9297978762848117375020) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 9298140915524447191126) (lf 1548349) (lf 1548349)) (node (lf 1859683) (lf 6936804515414115024916) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 140753059217476) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 918833285667848244) (lf 56628540153895) (lf 56628540153895)) (node (lf 55530505150531) (lf 15234465824) (lf 55530505150531) (lf 55530505150531)) (node (lf 8389533805) (lf 7010555466210603302938) (lf 8389533805) (lf 8389533805)) (lf 3375473))) (node (node (node (lf 1384583) (lf 981884783251111990) (lf 1384583) (lf 1384583)) (node (lf 11142328850567661961254) (lf 918836584202731578) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535523106831) (lf 792710503452639244) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007675) (lf 882795693092667428) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 139646433132549) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 9298140910026889052236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 7674701296663068655630) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326229) (lf 855785090444673080) (lf 3326229) (lf 3326229))) (node (node (lf 14698111115) (lf 918828889500385324) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 9372081016405773746266) (lf 16980091067) (lf 16980091067)) (node (lf 134705543946405) (lf 1044949472692011028) (lf 134705543946405) (lf 134705543946405)) (node (lf 3375437) (lf 17181769822) (lf 3375437) (lf 3375437))) (node (node (lf 3825541159) (lf 1144013269855010868) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 855780692867924016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 882796790993436704) (lf 7584211047) (lf 7584211047)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699107340332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775243) (lf 8486340043499488362550) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 140749837393976) (lf 15638012103) (lf 15638012103)) (node (lf 974899) (lf 101161378447392) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 963872583899070522) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 1135009369000935482) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 1153024868095590412) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826975096895) (lf 7674674293757002055728) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1237015) (lf 1144039658738401380) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 9298140911126400680014) (lf 466997) (lf 466997)) (node (lf 52233044189211) (lf 675621310113693716) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309861) (lf 882808887232200764) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1026915280557473836) (lf 1335331) (lf 1335331)) (node (lf 17114325175) (lf 140752723230734) (lf 17114325175) (lf 17114325175)) (node (lf 1049465172316979368) (lf 6789194535126662774806) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440987))) (node (node (node (lf 106501) (lf 1144008872278605868) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 9371873831031705026614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 127558584238160) (lf 13893198019) (lf 13893198019)) (node (lf 16980549861) (lf 936857579513495584) (lf 16980549861) (lf 16980549861))) (node (node (lf 1171471) (lf 963882479503720524) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 1035930176393625658) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 6124994650483552600078) (lf 14430134419) (lf 14430134419)) (node (lf 17249059068) (lf 855780692532379696) (lf 17249059068) (lf 17249059068))) (node (node (lf 5972893719) (lf 6862999537914772619308) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665770) (lf 1144034160575987796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364451415) (lf 7231862348601457147924) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522869) (lf 1153040264614051902) (lf 3522869) (lf 3522869))) (node (node (lf 125905692565667) (lf 9297978767246163886132) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1022420479841370138) (lf 1597507) (lf 1597507)) (node (lf 2056429) (lf 1044943975268007958) (lf 2056429) (lf 2056429)) (lf 3359079))) (node (node (node (lf 139271) (lf 1135006070465789959) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 9371927874227233570870) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 6493920523659648335884) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783959) (lf 7674638258362913259556) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436219409) (lf 1135020364855738446) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 1035940071327039564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7305658328797149446158) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 1153040263674527792) (lf 3244301) (lf 3244301))) (node (node (lf 1270064576834265106) (lf 837764094328520748) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 33539064504365) (lf 9371972927815693402198) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 7969822183543728963604) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 972886377472131142) (lf 3473729) (lf 3473729))) (node (node (lf 100616656707747) (lf 918833287546896436) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681115941660810297348) (lf 936838889090973732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693645) (lf 1153024869035114522) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 1384581) (lf 1035927978913873974) (lf 1384581) (lf 1384581)) (node (lf 401453) (lf 8486421110491804434490) (lf 401453) (lf 401453)) (node (lf 52232104501263) (lf 76971988221964) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056379) (lf 6789194543922755797030) (lf 2056379) (lf 2056379))) (node (node (lf 10403111059) (lf 981902375571374166) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 9371972922318135263308) (lf 101717107859607) (lf 101717107859607)) (node (lf 972895731106496662) (lf 882783598598979598) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277079) (lf 7969876246530466807864) (lf 3277079) (lf 3277079))) (node (node (lf 12684845197) (lf 927836088755142700) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 1144039658134306916) (lf 16980091053) (lf 16980091053)) (node (lf 9003074083391570215076) (lf 6493947550754970746902) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833)) (node (node (lf 11342766245) (lf 9371909858729212428340) (lf 11342766245) (lf 11342766245)) (node (lf 127008023044291) (lf 1022431476434206768) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735143) (lf 846773490995822624) (lf 8523735143) (lf 8523735143)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 918828891043889196) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 7600977392753112088630) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 124807186972732) (lf 14564335817) (lf 14564335817)) (node (lf 13651140118577370775602) (lf 936852081955274784) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 11476885643) (lf 1026922978682372154) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 963872582355566650) (lf 12282405043) (lf 12282405043)) (node (lf 14027448525) (lf 1044942875085275148) (lf 14027448525) (lf 14027448525)) (node (lf 14093884496544902398014) (lf 1044936280431329328) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777044238889312262) (lf 1135033558995271782) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 9298194954321929224270) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584816600607743361050) (lf 6493947549655459119124) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3440941) (lf 972880879779774524) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 1135001672419770412) (lf 11476967587) (lf 11476967587)) (node (lf 4228358177) (lf 1022431474555158548) (lf 4228358177) (lf 4228358177)) (node (lf 893027) (lf 7969786155846221561878) (lf 893027) (lf 893027)) (lf 3162463))) (node (node (node (lf 1155205) (lf 837768495797583924) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 100063075008566) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 15571116124) (lf 14698504331) (lf 14698504331)) (node (lf 2023543) (lf 114355518177312) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 1035940073541779532) (lf 13892706443) (lf 13892706443)) (node (lf 11363464596172608782356) (lf 1144016568390123578) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133264076883) (lf 1153003977508569102) (lf 51133264076883) (lf 51133264076883)) (node (lf 3260675) (lf 882802290162434096) (lf 3260675) (lf 3260675))) (node (node (lf 3825475609) (lf 8043591158634331406380) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124557991190806554) (lf 1144039658134208596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576329145188302926) (lf 6936768486617095995412) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3473719) (lf 140750239809598) (lf 3473719) (lf 3473719))) (node (node (lf 6641602578041397330052) (lf 837768492375031860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 124805575901216) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 140747555438614) (lf 1958091) (lf 1958091)) (lf 3539303))) (node (node (node (lf 204817) (lf 837769595174993974) (lf 204817) (lf 204817)) (node (lf 3288686631) (lf 9371972910223507357750) (lf 3288686631) (lf 3288686631)) (node (lf 936861435992506508) (lf 1044916486805815308) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577650871) (lf 6936804524210208047140) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 119855827861588) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 8412679180088710447180) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 1044931880103051278) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 140753059053616) (lf 3162383) (lf 3162383))) (node (node (lf 1532059) (lf 837764096207568940) (lf 1532059) (lf 1532059)) (node (lf 8389107765) (lf 9372081014206750490710) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 7969840197942238478356) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 127556637147206) (lf 3195205) (lf 3195205))) (node (node (lf 819747502366670982) (lf 927840486801653812) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412634141899923931268) (lf 1022425978204897318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315497005) (lf 828752495148040224) (lf 7315497005) (lf 7315497005)) (lf 3424627))) (node (node (node (lf 1646737) (lf 1135007169977434117) (lf 1646737) (lf 1646737)) (node (lf 3288703017) (lf 927843783457488954) (lf 3288703017) (lf 3288703017)) (node (lf 114912858267791) (lf 1153011673955860492) (lf 114912858267791) (lf 114912858267791)) (node (lf 1711436586065559612) (lf 1153018272770555942) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 14161240211) (lf 1135024762902249558) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 1144026463994773580) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 1153030365788028942) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195163) (lf 7969885253729721565240) (lf 3195163) (lf 3195163))) (node (node (lf 12617728140) (lf 1026915279752036396) (lf 12617728140) (lf 12617728140)) (node (lf 516155) (lf 1144052852273938544) (lf 516155) (lf 516155)) (node (lf 108203214782563297027211302) (lf 891795194289324054) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342673)) (node (node (lf 11879653541) (lf 9298140896832749518900) (lf 11879653541) (lf 11879653541)) (node (lf 8486466154191170060422) (lf 124806381682736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1040495) (lf 936845484885409824) (lf 1040495) (lf 1040495)) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (node (lf 15637881001) (lf 1135006070466281524) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 1022425979412856888) (lf 5973286983) (lf 5973286983)) (node (lf 1657386792662171728) (lf 140749299908640) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1006739467) (lf 918836587491065914) (lf 1006739467) (lf 1006739467)) (node (lf 97318323159184) (lf 9298086856935755857978) (lf 97318323159184) (lf 97318323159184)) (node (lf 936862535504150670) (lf 7969786150348663422988) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141304224653501) (lf 891803991993270310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10182836929063844724740) (lf 1135026961925505114) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 1135020364117213262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 972855591146553358) (lf 5973385289) (lf 5973385289)) (node (lf 3244321) (lf 140749837140024) (lf 3244321) (lf 3244321))) (node (node (lf 12819062927) (lf 963864885774172204) (lf 12819062927) (lf 12819062927)) (node (lf 4228341815) (lf 1022431474018287628) (lf 4228341815) (lf 4228341815)) (node (lf 9076870068535266394278) (lf 7231862349700968775702) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424599))) (node (node (node (lf 1204363) (lf 963864887317676076) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 8486421108292781178934) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107537483) (lf 127556100317246) (lf 6107537483) (lf 6107537483)) (node (lf 2023651) (lf 127556100014112) (lf 2023651) (lf 2023651))) (node (node (lf 9887797105876965343236) (lf 1135009369605242938) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 981886980865081402) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 6493920524759159963662) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141304358887615) (lf 7969840213335401267248) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14429642899) (lf 139646903238768) (lf 14429642899) (lf 14429642899)) (node (lf 101717040758936) (lf 117655261069396) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020317460381850) (lf 891794094777696276) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440943) (lf 140753059151932) (lf 3440943) (lf 3440943))) (node (node (lf 1351717) (lf 7600878312461798129716) (lf 1351717) (lf 1351717)) (node (lf 4094107681) (lf 1022425977131155478) (lf 4094107681) (lf 4094107681)) (node (lf 909387) (lf 7969822184643240591382) (lf 909387) (lf 909387)) (lf 3514795))) (node (node (node (lf 188423) (lf 963869285364187188) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 963870383332311094) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 639588115048153100) (lf 51132727140421) (lf 51132727140421)) (node (lf 8523800679) (lf 15570026528) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 1144026464598868044) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447573) (lf 8486430127586663841868) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076869) (lf 936826793187606542) (lf 51133264076869) (lf 51133264076869)) (node (lf 3383707) (lf 7969930285327948841008) (lf 3383707) (lf 3383707))) (node (node (lf 12416393365) (lf 8043600165833586163756) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150619963546) (lf 139646433362004) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2097368) (lf 792714904586289172) (lf 2097368) (lf 2097368)) (node (lf 3473723) (lf 1044949475913236548) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 837768494254080052) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 104460248924192) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023323630321834) (lf 127553683849242) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506539))) (node (node (node (lf 79791760605869320014184452) (lf 100064484294710) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4228210703) (lf 1144014369366868022) (lf 4228210703) (lf 4228210703)) (node (lf 1695823) (lf 1044917586317459468) (lf 1695823) (lf 1695823)) (node (lf 1024123) (lf 7674701308757696561188) (lf 1024123) (lf 1024123))) (node (node (lf 1812111379) (lf 9060614228) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 8412697194487219961932) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038389123694614) (lf 1044936278149627918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195157) (lf 1044938479991488568) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 7896125292435443646508) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 9298194960918998990938) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644037) (lf 1153025968144105492) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211591) (lf 127557308235856) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 1035926877187506228) (lf 1384489) (lf 1384489)) (node (lf 47834058006599) (lf 1022418282294476848) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484269) (lf 90166127788064) (lf 16980484269) (lf 16980484269)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 837769591886659638) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 124806918553656) (lf 13490512069) (lf 13490512069)) (node (lf 1007735) (lf 891813885987192864) (lf 1007735) (lf 1007735))) (node (node (lf 5033385995) (lf 102263507550266) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 1026922976333430842) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 7010591487311040937996) (lf 1712209) (lf 1712209)) (node (lf 1153060609606910140) (lf 7010591507102250238000) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12147925139) (lf 1135032458745249799) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 9298122896727891165262) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 127552879050766) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 1044939579771568188) (lf 3195173) (lf 3195173))) (node (node (lf 12751945870) (lf 981879284283686956) (lf 12751945870) (lf 12751945870)) (node (lf 12819325111) (lf 936826794463068174) (lf 12819325111) (lf 12819325111)) (node (lf 128108541542600) (lf 1044925283570057238) (lf 128108541542600) (lf 128108541542600)) (lf 3342681))) (node (node (node (lf 1597587) (lf 94566926385196) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 8043708257722201391158) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 124807858061382) (lf 13758980291) (lf 13758980291)) (node (lf 1859763) (lf 107758314094624) (lf 1859763) (lf 1859763))) (node (node (lf 11611021453) (lf 1144016568994218042) (lf 11611021453) (lf 11611021453)) (node (lf 6863008549520194945170) (lf 1026922977138868282) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 1153002877996924942) (lf 6107619411) (lf 6107619411)) (node (lf 1153061709118554302) (lf 1153024870511509552) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1677910037) (lf 1144052852273938439) (lf 1677910037) (lf 1677910037)) (node (lf 33539064422427) (lf 1035947767908483156) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605901) (lf 127553281196052) (lf 68725718605901) (lf 68725718605901)) (node (lf 3391797) (lf 936853182272372798) (lf 3391797) (lf 3391797))) (node (node (lf 88255274378863047984037892) (lf 8412535051706494795828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010400) (lf 124804636852246) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 109412288176133264657432618) (lf 1153024868766679062) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381))) (node (node (node (lf 1237127) (lf 98965107114036) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 8486484158687564480566) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 639588119208902668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798647) (lf 6789194542823244169252) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 981897977524863054) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 963882476215369804) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200349672429731908) (lf 7674584203072756809742) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3260681) (lf 1153035865627951152) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707979) (lf 9371765739143089799212) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124085) (lf 9371927891819419615318) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 7010591491709087449108) (lf 827491) (lf 827491)) (node (lf 3375425) (lf 936857580318883910) (lf 3375425) (lf 3375425))) (node (node (lf 6912532515) (lf 7896125296833490157620) (lf 6912532515) (lf 6912532515)) (node (lf 55531042086981) (lf 15571116064) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584194637) (lf 7674638252865355120666) (lf 7584194637) (lf 7584194637)) (lf 3408241))) (node (node (node (lf 1646727) (lf 981884783385329718) (lf 1646727) (lf 1646727)) (node (lf 11142328850567661961230) (lf 7896125300132025040954) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 61029271347279) (lf 828739301008474124) (lf 61029271347279) (lf 61029271347279)) (node (lf 2072827) (lf 891802892347424804) (lf 2072827) (lf 2072827))) (node (node (lf 10403094675) (lf 139646903238740) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 9371927886321861476428) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1153025967741452302) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 855785090578890808) (lf 3162391) (lf 3162391))) (node (node (lf 14698373275) (lf 9298077842039919706156) (lf 14698373275) (lf 14698373275)) (node (lf 12685058221) (lf 9298194966416557129828) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229124) (lf 127553281687572) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457357)) (node (node (lf 3288670245) (lf 8412679166894570913844) (lf 3288670245) (lf 3288670245)) (node (lf 127007486189767) (lf 1022421580829409328) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523751535) (lf 936839987327189024) (lf 8523751535) (lf 8523751535)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 819749699241558060) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 837769593765707830) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 1022425979681292348) (lf 14027399365) (lf 14027399365)) (node (lf 811091) (lf 127555697311776) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 981886982274367546) (lf 13624254603) (lf 13624254603)) (node (lf 3959840803) (lf 1144016568389894202) (lf 3959840803) (lf 3959840803)) (node (lf 62127843418129) (lf 7674701295563557027852) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826438225983) (lf 7969822198936891752496) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632912558071889926) (lf 126452763590758) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 466985) (lf 1026933972255146062) (lf 466985) (lf 466985)) (node (lf 52232909840411) (lf 6493929535256949604372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 1153029269363392572) (lf 3162407) (lf 3162407))) (node (node (lf 2617548835) (lf 9298185928430976794668) (lf 2617548835) (lf 2617548835)) (node (lf 139650796044470) (lf 140754333843470) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108541313192) (lf 7010555464011580047382) (lf 128108541313192) (lf 128108541313192)) (lf 3473755))) (node (node (node (lf 172037) (lf 1144008872412823596) (lf 172037) (lf 172037)) (node (lf 90673421238059478307602444) (lf 981884780365381686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 124809066037336) (lf 14698537163) (lf 14698537163)) (node (lf 16980549813) (lf 108857959956512) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301739535) (lf 981896877879017548) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 9298194943326812946490) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 6789077437138304417806) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 1044939578966261808) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 7527082324569524437036) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665754) (lf 1035953265466703956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451407) (lf 7305649324896429572116) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 104459913625662) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436579) (lf 9371765743541136310324) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 1022425977399590938) (lf 4765294659) (lf 4765294659)) (node (lf 1941707) (lf 936831192174034966) (lf 1941707) (lf 1941707)) (lf 3408231))) (node (node (node (lf 204807) (lf 1135006071204577332) (lf 204807) (lf 204807)) (node (lf 8707709976289488486540) (lf 8486529194683838267446) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 7231790286609372577804) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783927) (lf 792723700545093668) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731956877) (lf 1144027564110495822) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 112157702914124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 1153012773601722382) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260685) (lf 127555160735792) (lf 3260685) (lf 3260685))) (node (node (lf 1270064576834265098) (lf 7896044227642150830124) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723570860085) (lf 1035945569556414550) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892579) (lf 828743701471100948) (lf 1892579) (lf 1892579)) (node (lf 3522881) (lf 108857960136774) (lf 3522881) (lf 3522881))) (node (node (lf 127004935774371) (lf 9298077846437966217268) (lf 127004935774371) (lf 127004935774371)) (node (lf 125907571876035) (lf 1022431475628900388) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693613) (lf 7674737332057157451802) (lf 7315693613) (lf 7315693613)) (lf 3539313))) (node (node (node (lf 1646725) (lf 100064484524086) (lf 1646725) (lf 1646725)) (node (lf 7583703085) (lf 918836586081779770) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 127552744325132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072701) (lf 6936768496512700645414) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 1026938371845161046) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 9298194953222417596492) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068054) (lf 1153029266276384782) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293463) (lf 882806688208945208) (lf 3293463) (lf 3293463))) (node (node (lf 12684796045) (lf 9298086849239174463532) (lf 12684796045) (lf 12684796045)) (node (lf 1135011022429913260) (lf 9372081021903331885156) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892455) (lf 792716001010778134) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 11879653543) (lf 8412697181293080428596) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 936845487771353136) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927759) (lf 855780690384781344) (lf 7449927759) (lf 7449927759)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 927836090164428844) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 918834385179476022) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 124807186989116) (lf 15638077641) (lf 15638077641)) (node (lf 2023669) (lf 103360401735712) (lf 2023669) (lf 2023669))) (node (node (lf 13624369291) (lf 102262098051077) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 9298122885732774887482) (lf 12550840499) (lf 12550840499)) (node (lf 14027448521) (lf 1153035863212032012) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544365527102) (lf 1153022671488221232) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12282175639) (lf 138546787516421) (lf 12282175639) (lf 12282175639)) (node (lf 833265998702641304) (lf 1135020364117442638) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825607806998102042) (lf 738671705165398036) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3457325) (lf 1153040264479834172) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 1144008871808729132) (lf 12013838499) (lf 12013838499)) (node (lf 4228325425) (lf 1022435872601735188) (lf 4228325425) (lf 4228325425)) (node (lf 1007725) (lf 792716003963699222) (lf 1007725) (lf 1007725)) (lf 3211615))) (node (node (node (lf 1220741) (lf 918833288956182580) (lf 1220741) (lf 1220741)) (node (lf 103915460059277) (lf 1135007169977679926) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043708269824413548682) (lf 17180680284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1040503) (lf 127557308121120) (lf 1040503) (lf 1040503))) (node (node (lf 927820697673220230) (lf 112159112429644) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363446580124630417428) (lf 9372080998813587701818) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972369477) (lf 1153006176531857422) (lf 48933972369477) (lf 48933972369477)) (node (lf 3416479) (lf 1044942877501194288) (lf 3416479) (lf 3416479))) (node (node (lf 5972959257) (lf 8412526040109193527340) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559987) (lf 126451354222676) (lf 105016045559987) (lf 105016045559987)) (node (lf 1576329145188270158) (lf 7010555462912068419604) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3522871) (lf 7674737355146901635140) (lf 3522871) (lf 3522871))) (node (node (lf 8412490009117514285188) (lf 7896044232040197341236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 124806381305888) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 792718200034033690) (lf 1958059) (lf 1958059)) (lf 3359083))) (node (node (node (lf 335889) (lf 837769595309211702) (lf 335889) (lf 335889)) (node (lf 4228259883) (lf 1035927977370370102) (lf 4228259883) (lf 4228259883)) (node (lf 8707800064226900869260) (lf 1153002877862707212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 25233899608) (lf 7231952429390097743908) (lf 25233899608) (lf 25233899608))) (node (node (lf 14026940557) (lf 125353251864660) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930803) (lf 8486466156383682871372) (lf 34638441930803) (lf 34638441930803)) (node (lf 52232641470535) (lf 1153018271159943182) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 7010609525898806263864) (lf 3211535) (lf 3211535))) (node (node (lf 1794203) (lf 9297996777246626889772) (lf 1794203) (lf 1794203)) (node (lf 8389107757) (lf 1026940569324912730) (lf 8389107757) (lf 8389107757)) (node (lf 1603340847750594628) (lf 846758099980615700) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227973) (lf 140753059233862) (lf 3227973) (lf 3227973))) (node (node (lf 1035920284480454790) (lf 9298086853637220974644) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 1022431475763118118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 846766893925957664) (lf 16980484325) (lf 16980484325)) (lf 3473779))) (node (node (node (lf 1384601) (lf 1135007170581987382) (lf 1384601) (lf 1384601)) (node (lf 7583703085) (lf 8043708259921224646714) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 7674593209172499939340) (lf 131405666967695) (lf 131405666967695)) (node (lf 14020088513050138345532) (lf 6936804525309719674918) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7748434236364146507923) (lf 1035947770123173978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9372081008709192351820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 936826793993306126) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 891813887597920312) (lf 3244315) (lf 3244315))) (node (node (lf 103364428988556) (lf 94565516869676) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341883) (lf 15571116155) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 936831191234117654) (lf 128108608413863) (lf 128108608413863)) (lf 3375445)) (node (node (lf 12416524453) (lf 9371927873127721943092) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093574) (lf 127558583975984) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909391) (lf 972874282441244704) (lf 909391) (lf 909391)) (lf 3506557))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 1144013269855240244) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1022431476971077688) (lf 5436416069) (lf 5436416069)) (node (lf 1657386792662171696) (lf 846777889042399264) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1812045835) (lf 918836587625283642) (lf 1812045835) (lf 1812045835)) (node (lf 11879678096) (lf 9371873833230728282170) (lf 11879678096) (lf 11879678096)) (node (lf 1071971074416656526) (lf 792710506405560332) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1153060609606975724) (lf 1044943976341749798) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981044251920580612) (lf 1144034161180262490) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 1144027563506171982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1153040261392826382) (lf 5973385241) (lf 5973385241)) (node (lf 3277089) (lf 140749837156408) (lf 3277089) (lf 3277089))) (node (node (lf 12819030159) (lf 9298122878036193493036) (lf 12819030159) (lf 12819030159)) (node (lf 69823216705591) (lf 127558583681036) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 7305649325995941199894) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841))) (node (node (node (lf 1335435) (lf 981879285827190828) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 918834387058524214) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 127558584090686) (lf 6107553867) (lf 6107553867)) (node (lf 2023635) (lf 140750239547424) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270329483268) (lf 1135009369739460666) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12282388627) (lf 9298140900131284402234) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7231790287708884205582) (lf 1728595) (lf 1728595)) (node (lf 1153061709118619886) (lf 846773493143404592) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14429905047) (lf 139646433361927) (lf 14429905047) (lf 14429905047)) (node (lf 101716906541208) (lf 1135024762163740756) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126020317460381850) (lf 936830091722489876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457327) (lf 882809986743828542) (lf 3457327) (lf 3457327))) (node (node (lf 29140078370853) (lf 819754093865517108) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094042145) (lf 1022431474689376278) (lf 4094042145) (lf 4094042145)) (node (lf 909355) (lf 828744800982728726) (lf 909355) (lf 909355)) (lf 3375461))) (node (node (node (lf 319495) (lf 981883683873701940) (lf 319495) (lf 319495)) (node (lf 103915460010125) (lf 9298122883533751631926) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 6493893502061884063756) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800663) (lf 17180639264) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 113258623828046) (lf 5435957263) (lf 5435957263)) (node (lf 134702859493557) (lf 927853680941187148) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076821) (lf 78071634067470) (lf 51133264076821) (lf 51133264076821)) (node (lf 3178761) (lf 936845485690978352) (lf 3178761) (lf 3178761))) (node (node (lf 14563877013) (lf 8412535047308448284716) (lf 14563877013) (lf 14563877013)) (node (lf 9224218816401005428890) (lf 1144052852273938516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2097360) (lf 1044931880505704468) (lf 2097360) (lf 2097360)) (node (lf 3506491) (lf 1044953873959813188) (lf 3506491) (lf 3506491))) (node (node (lf 3691323431) (lf 9297996781644673400884) (lf 3691323431) (lf 3691323431)) (node (lf 8338874188302428700867) (lf 124808529051680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 6789194537325686030362) (lf 1941613) (lf 1941613)) (lf 3539307))) (node (node (node (lf 1187975) (lf 100064618512438) (lf 1187975) (lf 1187975)) (node (lf 4228177935) (lf 9372080996614564446262) (lf 4228177935) (lf 4228177935)) (node (lf 44535523139655) (lf 738667307118886924) (lf 44535523139655) (lf 44535523139655)) (node (lf 1040507) (lf 7305793448880598712356) (lf 1040507) (lf 1040507))) (node (node (lf 1812127763) (lf 138547391594580) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 8486484170782192386124) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1153022669206519822) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 1153024871048380472) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 8043699245025388494892) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 1135026961187209306) (lf 12685107373) (lf 12685107373)) (node (lf 134705812644005) (lf 7674728321559367811092) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227975) (lf 17180639324) (lf 3227975) (lf 3227975))) (node (node (lf 2751782949) (lf 98963563380788) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 846773493613166640) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 140748494503968) (lf 15906480301) (lf 15906480301)) (lf 3424633)))) (node (node (node (node (lf 548875) (lf 810742499852582956) (lf 548875) (lf 548875)) (node (lf 483371) (lf 8043618185729653817398) (lf 483371) (lf 483371)) (node (lf 14027399367) (lf 127558584041528) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 936849882931986464) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 102263641767994) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 1035930175722389562) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 7674674273965792755724) (lf 62127843434573) (lf 62127843434573)) (node (lf 1139548161054703804) (lf 7231952435987167510576) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12147957909) (lf 1135032459483644004) (lf 12147957909) (lf 12147957909)) (node (lf 3825655861) (lf 8486484171881704013902) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 140747018584078) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227941) (lf 1153025970828460092) (lf 3227941) (lf 3227941))) (node (node (lf 12751913102) (lf 9371927868729675431980) (lf 12751913102) (lf 12751913102)) (node (lf 140200551866551) (lf 1022431474152505358) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108541542568) (lf 6789149499130388987926) (lf 128108541542568) (lf 128108541542568)) (lf 3359067))) (node (node (node (lf 1597603) (lf 94567060602924) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 927841586313281590) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698520779) (lf 124807858077766) (lf 14698520779) (lf 14698520779)) (node (lf 1728691) (lf 107758448312352) (lf 1728691) (lf 1728691))) (node (node (lf 13758734477) (lf 112159112200268) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 9298185936127558189114) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 675618011578810382) (lf 14698602707) (lf 14698602707)) (node (lf 1148555360443678910) (lf 7674701315354766327856) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214797335) (lf 1144052852877934716) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115739) (lf 119854284357716) (lf 34638576115739) (lf 34638576115739)) (node (lf 68725718556749) (lf 140747420729364) (lf 68725718556749) (lf 68725718556749)) (node (lf 3424565) (lf 1044949475510583358) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414891845003001860) (lf 8486322028001467220020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441185969645944864) (lf 127558583762966) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1958125) (lf 1153025968278323222) (lf 1958125) (lf 1958125)) (lf 3506533))) (node (node (node (lf 1368199) (lf 1135006070465789957) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 981884781841825846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1152999579327774732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986667575) (lf 6936768495413189017636) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 113258624057422) (lf 3288604689) (lf 3288604689)) (node (lf 6936804533563976614036) (lf 981896874993287244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200349672429731860) (lf 1044925283033186318) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3178765) (lf 972874282710007856) (lf 3178765) (lf 3178765))) (node (node (lf 1270046982567772170) (lf 7527109346167288709164) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094124077) (lf 1026938370301657174) (lf 4094124077) (lf 4094124077)) (node (lf 843875) (lf 7231952420594004721684) (lf 843875) (lf 843875)) (node (lf 3408193) (lf 1044949476047454278) (lf 3408193) (lf 3408193))) (node (node (lf 6912663591) (lf 8043699249423435006004) (lf 6912663591) (lf 6912663591)) (node (lf 97926090784102505085681668) (lf 17181728800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584194605) (lf 7969786158045244817434) (lf 7584194605) (lf 7584194605)) (lf 3441009))) (node (node (node (lf 1187973) (lf 1026920779524898870) (lf 1187973) (lf 1187973)) (node (lf 11142328850567259275278) (lf 8043699252721969889338) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 52232238784527) (lf 882782497342226444) (lf 52232238784527) (lf 52232238784527)) (node (lf 2089211) (lf 936838888621211684) (lf 2089211) (lf 2089211))) (node (node (lf 12013707411) (lf 139646433132551) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1026932872743518284) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 7305793436785970806798) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 1044939579503132728) (lf 3211543) (lf 3211543))) (node (node (lf 10403094669) (lf 9371864818334892130348) (lf 10403094669) (lf 10403094669)) (node (lf 139100905971885) (lf 9371981942711529554020) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 140747421220884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490125)) (node (node (lf 3825541157) (lf 963869283820683316) (lf 3825541157) (lf 3825541157)) (node (lf 118211393151171) (lf 1022425978875985968) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584211023) (lf 140748628738080) (lf 7584211023) (lf 7584211023)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 837764097616855084) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 9297996782744185028662) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1022431477239513148) (lf 14564270277) (lf 14564270277)) (node (lf 811059) (lf 140749836845088) (lf 811059) (lf 811059))) (node (node (lf 10403045515) (lf 981886982408585274) (lf 10403045515) (lf 10403045515)) (node (lf 3959840787) (lf 8412679170193105797178) (lf 3959840787) (lf 3959840787)) (node (lf 12396576851988690042896) (lf 855760901188861964) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 14093884496544902529118) (lf 828759094633889840) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777027746147745798) (lf 126452897808486) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 466969) (lf 9298185947122674466894) (lf 466969) (lf 466969)) (node (lf 104576584825608357357961290) (lf 6789077440436839301140) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3375405) (lf 1153030368875036732) (lf 3375405) (lf 3375405))) (node (node (lf 3422855203) (lf 9371972904725949218860) (lf 3422855203) (lf 3422855203)) (node (lf 4228358201) (lf 124804502126612) (lf 4228358201) (lf 4228358201)) (node (lf 128108407095464) (lf 7231916392896497319958) (lf 128108407095464) (lf 128108407095464)) (lf 3490139))) (node (node (node (lf 303109) (lf 819754097153851444) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 1026920777310175286) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 127558584303704) (lf 13893197963) (lf 13893197963)) (node (lf 16443547829) (lf 127556636950560) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593089371192508422) (lf 981896878013235276) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 9371981919621785370682) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 7305586271203111387150) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 1153025970023153712) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 810742496564248620) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550600218) (lf 125351842578516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825364418639) (lf 1044925283435839508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 140750239793214) (lf 3408183) (lf 3408183))) (node (node (lf 99517413531813) (lf 7527109350565335220276) (lf 99517413531813) (lf 99517413531813)) (node (lf 5033746499) (lf 124804905287706) (lf 5033746499) (lf 5033746499)) (node (lf 1941675) (lf 1044949472826228758) (lf 1941675) (lf 1941675)) (lf 3424615))) (node (node (node (lf 335879) (lf 1144013270325116980) (lf 335879) (lf 335879)) (node (lf 8707709974640019669132) (lf 1026920778115612726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 7674512144379207122956) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 1044931881579446308) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456911) (lf 117656804573268) (lf 11879456911) (lf 11879456911)) (node (lf 9002857884217955877012) (lf 1135019264605585484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232775721031) (lf 7674638246268285353998) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293453) (lf 140749300269104) (lf 3293453) (lf 3293453))) (node (node (lf 1269907) (lf 8043618180232095678508) (lf 1269907) (lf 1269907)) (node (lf 68723570860077) (lf 1135024762163953750) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 1044936278552281108) (lf 1859779) (lf 1859779)) (node (lf 3547567) (lf 127556637130822) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 9371864822732938641460) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311491) (lf 936838890701586468) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389501005) (lf 1044949473094664218) (lf 8389501005) (lf 8389501005)) (lf 3359091))) (node (node (node (lf 1253521) (lf 100063074762759) (lf 1253521) (lf 1253521)) (node (lf 401425) (lf 9298077849736501100602) (lf 401425) (lf 401425)) (node (lf 100949364644900102929465358) (lf 7674584201973245181964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1711436586065690716) (lf 7674638259462424887334) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14161207443) (lf 117656670568534) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9371981929517390020684) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 891790797719519246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326231) (lf 882806688343162936) (lf 3326231) (lf 3326231))) (node (node (lf 10335977612) (lf 9371873825534146887724) (lf 10335977612) (lf 10335977612)) (node (lf 1564735) (lf 1135033558256975974) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 828744798566613014) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244369)) (node (node (lf 12416524455) (lf 8486484157588052852788) (lf 12416524455) (lf 12416524455)) (node (lf 7896134315035445444742) (lf 124806381666352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909415) (lf 882802288551657504) (lf 909415) (lf 909415)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 927836090298646572) (lf 1204359) (lf 1204359)) (node (lf 837764100167843978) (lf 7896125297933001785398) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638143177) (lf 127558584074300) (lf 15638143177) (lf 15638143177)) (node (lf 2007267) (lf 127555965780000) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 102263507779642) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 9371909862027747311674) (lf 12148170915) (lf 12148170915)) (node (lf 14027448465) (lf 140746884349964) (lf 14027448465) (lf 14027448465)) (node (lf 115457101795695841518534718) (lf 7010609521500759752752) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429659287) (lf 138547391594608) (lf 14429659287) (lf 14429659287)) (node (lf 101717040857256) (lf 1144027563506401358) (lf 101717040857256) (lf 101717040857256)) (node (lf 137453652033738) (lf 792714901499150356) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522861) (lf 127555966042172) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 9372080991117006307372) (lf 12013854883) (lf 12013854883)) (node (lf 4228325409) (lf 127558583746580) (lf 4228325409) (lf 4228325409)) (node (lf 893003) (lf 1153018271696814102) (lf 893003) (lf 893003)) (lf 3277151))) (node (node (node (lf 1351813) (lf 927840488210939956) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 1144014369366638646) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 15571116126) (lf 1679437) (lf 1679437)) (node (lf 974951) (lf 118753430536224) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 112159246647372) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 927853679062138956) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369429) (lf 792711602964267022) (lf 48933972369429) (lf 48933972369429)) (node (lf 3482023) (lf 1153029268558086192) (lf 3482023) (lf 3482023))) (node (node (lf 10268893333) (lf 810742498443296812) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 1135033558256894036) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248755921) (lf 7231916391796985692180) (lf 17248755921) (lf 17248755921)) (node (lf 3359035) (lf 891820484667686980) (lf 3359035) (lf 3359035))) (node (node (lf 8412526037914533249156) (lf 8043618184630142189620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 101161713991712) (lf 14161584323) (lf 14161584323)) (node (lf 1859787) (lf 882790193923620890) (lf 1859787) (lf 1859787)) (lf 3391851))) (node (node (node (lf 598033) (lf 918834388467810358) (lf 598033) (lf 598033)) (node (lf 3288653839) (lf 9298194941127789690934) (lf 3288653839) (lf 3288653839)) (node (lf 1062963875027697804) (lf 675616912067182604) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 25233899576) (lf 1044936279626022948) (lf 25233899576) (lf 25233899576))) (node (node (lf 14027202705) (lf 125353386082388) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796967) (lf 963882477960216652) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641372183) (lf 7010591488410552565774) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7674692312553558081592) (lf 3244303) (lf 3244303))) (node (node (lf 12550627475) (lf 9371783753541599313964) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 9298185953719744233562) (lf 68723570810925) (lf 68723570810925)) (node (lf 1603340847750594596) (lf 1153024868632461332) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260741) (lf 972891875030270032) (lf 3260741) (lf 3260741))) (node (node (lf 8486322021408760414342) (lf 9371873829932193398836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 124805710594086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 882795691481792544) (lf 15906676941) (lf 15906676941)) (lf 3539315))) (node (node (node (lf 1646745) (lf 1135007169977434119) (lf 1646745) (lf 1646745)) (node (lf 7583703057) (lf 8412643141396086767674) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 6789194529629104635916) (lf 113813078204559) (lf 113813078204559)) (node (lf 14020088513050138345532) (lf 1044936279760240678) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 119855693824090) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 981897974504915022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 936826794127523854) (lf 5973401685) (lf 5973401685)) (node (lf 3277083) (lf 1044949475107930168) (lf 3277083) (lf 3277083))) (node (node (lf 12617678988) (lf 1135001672419541036) (lf 12617678988) (lf 12617678988)) (node (lf 516151) (lf 17181925475) (lf 516151) (lf 516151)) (node (lf 131407143297191) (lf 82469546360854) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 15637749925) (lf 1026919678603984948) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 140754334122032) (lf 1646665) (lf 1646665)) (node (lf 17114718439) (lf 96763197653024) (lf 17114718439) (lf 17114718439)) (lf 3539325))))) (node (node (node (node (node (lf 548871) (lf 3473791) (lf 548871) (lf 548871)) (node (lf 368683) (lf 9372080995515052818484) (lf 368683) (lf 368683)) (node (lf 5973286981) (lf 101161714286648) (lf 5973286981) (lf 5973286981)) (node (lf 13577312605488510795824) (lf 855785088431357984) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812062219) (lf 927843786745823290) (lf 1812062219) (lf 1812062219)) (node (lf 11879645328) (lf 963872580610719802) (lf 11879645328) (lf 11879645328)) (node (lf 1071971074416623758) (lf 1044931879968833548) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445872513900345131196) (lf 140753058971686) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 83418980840614172431630340) (lf 1135032458745249797) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 8486466157483194499150) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 78071634558990) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326241) (lf 140753059119160) (lf 3326241) (lf 3326241))) (node (node (lf 10335993998) (lf 9371909854331165917228) (lf 10335993998) (lf 10335993998)) (node (lf 8523341883) (lf 124804099473422) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 7674584207470803320854) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227993))) (node (node (node (lf 1597579) (lf 1026915281966759980) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 9298077847537477845046) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107521091) (lf 127558584139844) (lf 6107521091) (lf 6107521091)) (node (lf 2023603) (lf 891820483057057824) (lf 2023603) (lf 2023603))) (node (node (lf 11610988683) (lf 1144016568389681157) (lf 11610988683) (lf 11610988683)) (node (lf 12550824099) (lf 9371927876426256826426) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 7674512145478718750734) (lf 5839167571) (lf 5839167571)) (node (lf 9445881521099734106302) (lf 846773493277622320) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7896026202252887867526) (lf 139647037456496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 1144031961552699476) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 972858889278324756) (lf 51133398294605) (lf 51133398294605)) (node (lf 3162419) (lf 882809986878046270) (lf 3162419) (lf 3162419))) (node (node (lf 55528894341157) (lf 7896026217641687826484) (lf 55528894341157) (lf 55528894341157)) (node (lf 3825606689) (lf 1022435872735952918) (lf 3825606689) (lf 3825606689)) (node (lf 811051) (lf 828744801116946454) (lf 811051) (lf 811051)) (lf 3391845))) (node (node (node (lf 581639) (lf 1026919680013271092) (lf 581639) (lf 581639)) (node (lf 130304812884133) (lf 9371909859828724056118) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140365) (lf 7305550241306580729868) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523800631) (lf 7674593222366639472676) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 113258758045774) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 9298086866831360507980) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 127552878542862) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 936845485825196080) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 819749697698054188) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 981902374027870294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17181638864) (lf 1153018271562596372) (lf 17181638864) (lf 17181638864)) (node (lf 3522875) (lf 140750642446404) (lf 3522875) (lf 3522875))) (node (node (lf 6912548903) (lf 9371783757939645825076) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 124809065988128) (lf 1613893) (lf 1613893)) (node (lf 7584194661) (lf 6936768489915630878746) (lf 7584194661) (lf 7584194661)) (lf 3285391))) (node (node (node (lf 1253511) (lf 963870384741597238) (lf 1253511) (lf 1253511)) (node (lf 11142112670088564097038) (lf 7600977394952135344186) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 52232238784583) (lf 747674506507845644) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007707) (lf 7674728330355460833316) (lf 1007707) (lf 1007707))) (node (node (lf 3422773267) (lf 138547525812308) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 981896876469731404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1153024868229808142) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293461) (lf 7674701319752812838968) (lf 3293461) (lf 3293461))) (node (node (lf 14698111123) (lf 8412634126500250615852) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 1144034160576168026) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 882786897133862932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 17181769820) (lf 3260743) (lf 3260743))) (node (node (lf 3288670247) (lf 1135006070466052148) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1022420481317765168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 828753594659684384) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 286739) (lf 810742499986800684) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 8412553067204515938358) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 140749837197368) (lf 14564270279) (lf 14564270279)) (node (lf 974931) (lf 101161244229664) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 963872583764852794) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 102262098264122) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434569) (lf 1044936278015410188) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089087) (lf 7305739412282139934768) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 1144039658604183652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 466999) (lf 981897975981359182) (lf 466999) (lf 466999)) (node (lf 1794139) (lf 140753058775054) (lf 1794139) (lf 1794139)) (node (lf 3260709) (lf 7969876248729490063420) (lf 3260709) (lf 3260709))) (node (node (lf 158331889188880) (lf 8486529189186280128556) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325179) (lf 127558583697422) (lf 17114325179) (lf 17114325179)) (node (lf 1049465172316979368) (lf 7305658333195195957270) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 1135001673023848492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 9298086854736732602422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 127558584156230) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056518695862450) (lf 127556502716448) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 112159246417996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286629) (lf 9371972912422530613306) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 6051207674188580175886) (lf 14430134467) (lf 14430134467)) (node (lf 17249067261) (lf 855780692398161968) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410071) (lf 6715425585324827770924) (lf 3825410071) (lf 3825410071)) (node (lf 32439015923739) (lf 1135026961187029076) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 6493992585651732906004) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473717) (lf 972881979425620030) (lf 3473717) (lf 3473717))) (node (node (lf 99517413499043) (lf 819754095744565300) (lf 99517413499043) (lf 99517413499043)) (node (lf 1441185969377509408) (lf 1022413882771505178) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1941731) (lf 891795195900248086) (lf 1941731) (lf 1941731)) (lf 3539301))) (node (node (node (lf 1630343) (lf 1135006071070359604) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 9298140897932261146678) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 666609712812425228) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114783975) (lf 7231916400593078714404) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436088337) (lf 113258758275150) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759972) (lf 1026932871938080844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 1153011674090078222) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3195149) (lf 1044953872617635888) (lf 3195149) (lf 3195149))) (node (node (lf 1270064574753816586) (lf 7600896322462261133356) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8389107771) (lf 9298185951520720978006) (lf 8389107771) (lf 8389107771)) (node (lf 811075) (lf 7674674278363839266836) (lf 811075) (lf 811075)) (node (lf 3440961) (lf 1153035867104346182) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120682653817520134) (lf 8412634130898297126964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 1022425978070679588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501029) (lf 1153018271965249562) (lf 8389501029) (lf 8389501029)) (lf 3457393))) (node (node (node (lf 1253509) (lf 1035927978779656246) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 8412634134196832010298) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 936825693675978764) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056411) (lf 936838888755429412) (lf 2056411) (lf 2056411))) (node (node (lf 14161191059) (lf 139647037456468) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 9298185946023162839116) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068102) (lf 7674728318260832927758) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227927) (lf 1153025970560024632) (lf 3227927) (lf 3227927))) (node (node (lf 12684845205) (lf 8412643133699505373228) (lf 12684845205) (lf 12684845205)) (node (lf 16980091061) (lf 1135032458745348196) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 127553281703956) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457359)) (node (node (lf 3825606697) (lf 9298122882434240004148) (lf 3825606697) (lf 3825606697)) (node (lf 127007486173379) (lf 936845486160740400) (lf 127007486173379) (lf 127007486173379)) (node (lf 925807) (lf 828759092217905184) (lf 925807) (lf 925807)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 918828890909671468) (lf 1335429) (lf 1335429)) (node (lf 11611234443) (lf 9371783759039157452854) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1022435875286089788) (lf 15638012101) (lf 15638012101)) (node (lf 679987) (lf 855787287454646304) (lf 679987) (lf 679987))) (node (node (lf 13624270987) (lf 1026922978548154426) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 8486466146488078221370) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12396716465226540187664) (lf 1153025967607234572) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 14093884496544902529086) (lf 828759094768107568) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 84023517546404981246148614) (lf 1135033558861054054) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 9371972923417646891086) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357961242) (lf 1044917586854330388) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3391789) (lf 1153035866433257532) (lf 3391789) (lf 3391789))) (node (node (lf 11208532131) (lf 9298194935630231552044) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 1022413882368851988) (lf 4228358193) (lf 4228358193)) (node (lf 909421) (lf 7674638250666331865110) (lf 909421) (lf 909421)) (lf 3539291))) (node (node (node (lf 565253) (lf 837768495663366196) (lf 565253) (lf 565253)) (node (lf 103915460059301) (lf 1035927976699134006) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 15234482268) (lf 14698504387) (lf 14698504387)) (node (lf 138554908639412) (lf 114355383959584) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892722831) (lf 1035940073407561804) (lf 13892722831) (lf 13892722831)) (node (lf 11363464596172608782372) (lf 1135009369001164858) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 981902380672499858) (lf 675618015739559950) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3227907) (lf 7674728336952530599984) (lf 3227907) (lf 3227907))) (node (node (lf 5972893717) (lf 7896017206044386557996) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 1135032458745249876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1576312102422495310) (lf 6789194534027151147028) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3424567) (lf 127556100276286) (lf 3424567) (lf 3424567))) (node (node (lf 125906229502117) (lf 7600896326860307644468) (lf 125906229502117) (lf 125906229502117)) (node (lf 97322144410151951708749891) (lf 127558583795738) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1958115) (lf 127553415905302) (lf 1958115) (lf 1958115)) (lf 3457383))) (node (node (node (lf 598023) (lf 1144013270459334708) (lf 598023) (lf 598023)) (node (lf 8707709976289488437388) (lf 9298185933928534933558) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697860) (lf 7969660049559096819724) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 1153018272636338212) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940559) (lf 119855693643860) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424645268) (lf 1144026463994544204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775720983) (lf 792711606051405838) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326221) (lf 140749300285488) (lf 3326221) (lf 3326221))) (node (node (lf 1269899) (lf 8412553061706957799468) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 1144031961552912470) (lf 4094074925) (lf 4094074925)) (node (lf 1859747) (lf 7231970434992514236436) (lf 1859747) (lf 1859747)) (node (lf 3490115) (lf 140750776664134) (lf 3490115) (lf 3490115))) (node (node (lf 127005875298467) (lf 8043708256622689763380) (lf 127005875298467) (lf 127005875298467)) (node (lf 918844288368394372) (lf 127558583877668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389500973) (lf 140747823874074) (lf 8389500973) (lf 8389500973)) (lf 3391859))) (node (node (node (lf 1384593) (lf 100064618741814) (lf 1384593) (lf 1384593)) (node (lf 925745) (lf 9371864826031473524794) (lf 925745) (lf 925745)) (node (lf 114912858300559) (lf 1044925282898968588) (lf 114912858300559) (lf 114912858300559)) (node (lf 1711436586065690684) (lf 1044931881713664038) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013756563) (lf 117656804786262) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1135019264605814860) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270018969750) (lf 1044943974731137038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162395) (lf 1044942878038065208) (lf 3162395) (lf 3162395))) (node (node (lf 12617728148) (lf 981879282807242796) (lf 12617728148) (lf 12617728148)) (node (lf 4228341815) (lf 9372081023002843512934) (lf 4228341815) (lf 4228341815)) (node (lf 13208400242012121219110) (lf 882787994900365334) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260753)) (node (node (lf 15637749927) (lf 981883682330198068) (lf 15637749927) (lf 15637749927)) (node (lf 8486430125394151096454) (lf 96763667791920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735119) (lf 891809487940616224) (lf 8523735119) (lf 8523735119)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 94567060373548) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8043699250522946633782) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 140754334220348) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 140750105313312) (lf 2007251) (lf 2007251))) (node (node (lf 42334217707533) (lf 102262098051079) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 8412697184591615311930) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 140753058758668) (lf 14027432137) (lf 14027432137)) (node (lf 141304358953199) (lf 7231970450385677025328) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782161559) (lf 138546787516423) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717040857240) (lf 9372081009808703979598) (lf 101717040857240) (lf 101717040857240)) (node (lf 137453652033690) (lf 828743699054985236) (lf 137453652033690) (lf 137453652033690)) (node (lf 3359023) (lf 140750105575484) (lf 3359023) (lf 3359023))) (node (node (lf 12013887651) (lf 6863008549512073887796) (lf 12013887651) (lf 12013887651)) (node (lf 4228259873) (lf 1022413882503069718) (lf 4228259873) (lf 4228259873)) (node (lf 892971) (lf 7231952421693516349462) (lf 892971) (lf 892971)) (lf 3318163))) (node (node (node (lf 1613957) (lf 98964972666932) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 8043744286519220420662) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140427) (lf 17180680286) (lf 51132727140427) (lf 51132727140427)) (node (lf 974935) (lf 15570010144) (lf 974935) (lf 974935))) (node (node (lf 1140973581) (lf 1135019265344110668) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995733) (lf 8043708269816829296716) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995625029) (lf 846754799298019342) (lf 51132995625029) (lf 51132995625029)) (node (lf 3514795) (lf 891809489551409200) (lf 3514795) (lf 3514795))) (node (node (lf 12416393367) (lf 9297969755648862617644) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 1144040757645852756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181638864) (lf 7674638249566820237332) (lf 17181638864) (lf 17181638864)) (node (lf 3391803) (lf 1044943978355015748) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113556504708) (lf 8412553066105004310580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 124806918242336) (lf 13624729795) (lf 13624729795)) (node (lf 1859755) (lf 891797393312579610) (lf 1859755) (lf 1859755)) (lf 3441003))) (node (node (node (lf 598041) (lf 918834388602028086) (lf 598041) (lf 598041)) (node (lf 7449485351) (lf 9371981917422762115126) (lf 7449485351) (lf 7449485351)) (node (lf 1062962225558880396) (lf 6051207673089068548108) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716105588792) (lf 1153022670682914852) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 1204243) (lf 126452897726548) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 9298122895628379537484) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 7674674275065304383502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260687) (lf 846777891189915704) (lf 3260687) (lf 3260687))) (node (node (lf 14698111123) (lf 7600977387255553949740) (lf 14698111123) (lf 14698111123)) (node (lf 103916399665325) (lf 9371972930014716657754) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134568224772871192612) (lf 855765299369590804) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342661) (lf 114355518275664) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981128999046) (lf 981883680853753908) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026932878649892996) (lf 127558583894054) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906676909) (lf 891802890870751264) (lf 15906676909) (lf 15906676909)) (lf 3252619))) (node (node (node (lf 1646761) (lf 1135007170716205110) (lf 1646761) (lf 1646761)) (node (lf 97318323159184) (lf 8486430117691059191866) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405532684431) (lf 7231916387398939181068) (lf 131405532684431) (lf 131405532684431)) (node (lf 1711436585126035516) (lf 1153022670817132582) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 46732801122323) (lf 119854284357639) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 1026933971449708622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1044949472289357838) (lf 5973401673) (lf 5973401673)) (node (lf 3178785) (lf 972878680756518968) (lf 3178785) (lf 3178785))) (node (node (lf 10403111055) (lf 1144008871808499756) (lf 10403111055) (lf 10403111055)) (node (lf 8523341879) (lf 124803965255692) (lf 8523341879) (lf 8523341879)) (node (lf 135805189808295) (lf 82469680578582) (lf 135805189808295) (lf 135805189808295)) (lf 3473749)) (node (node (lf 12416589993) (lf 9371972909123995729972) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 1022420481854636088) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 96763331870752) (lf 16040911055) (lf 16040911055)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p28647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d2364c7df0d92018a383c779031e1d243835091892e4244031509380c6424c0d450ad8f521f9c3fb50ab827e0202854c4e703191e163c286eb8fda1baa3ebc7f50fae1862365c6cb00c5429e0c79089a1121bba371c7ef0dc5429684c86c68d9f038408a415382a61b3a851c37714c94286147829113611cde3f387368fb31f9c3ec86188e571fd4395509f8dfe1b663f686d88f0f1e1c844c7df0e052c46588908916912c462988535162142761bd837f1429426e2938afaa1331fbc367509786aa0d4c40650958d9e1fbc37650938e161b1a365c6cb020a1f1c3724fdd80c63f743c450918d921f7c3ba470d8fbe1c32847c0d7010142367ba83a8a117051c04050898a662c2a821d0431ef141fe19a907f0a35421e337860108661ab4312851ca0e719bc290851f0b7241ca838d0710a46170c25a84b3042e4216109802ea10705647c2c3651f09420615482a7085d41fe3a387550f2d1e0e3f387828f7716ac3dd88010f92408283ec0dd010141ee3aa8746a0f31ce43dbc7d10f6d41de138826a8fff1ffc39e86978cca1a5c3088330a0eb3e9c3f850738c4a1ab22d8c5b10b5a0e447b54ff58cd20ddc7fa45798a9a15e2838c5bd0c52148a837c3e50ae916362c681ff064941b61ad906b84e20eb2834c42908ad419e20b8080a05719c47b683451ede0a9c154902aa0cb1bfc37bc7ed0ded418e7ee80629edb19c42e0821904363db2830c4ab09c115ee2bd85908d871b0c38a505f8bd61a523e0c7c10b554176344861f0a39416e32886a4a053198c32286988a4b19c431682a7055240a429247f38ce20594290851f0b8218b41a346bb8d761fca82cc48d0c0d415e15090089fe7199c2ea8ff2a0ab1b0c3f88676a0a719cc358505182b24102826c5e52099413e10a8365209b02b4129478d90021e3234dc6650d35412e2fb869a9f3b19c47ce50498cc6175c1ad82710cf60eb4823c7f30fea1d32822c6470d31410e2ce86749ff319c41508ff8a08319c4150838b06810a16338838f0d590a0614280770501401e338900689ef1964092830489e313dc31284f0a07f17e481ec6650c8e0e2434b4435886a10c4017503b8cca19d481cd005206f199432185f10d2d40d62a985ff07e619542c3467f8baa19fa819c1f703e215b23cac6c30f7616aa35fc6bf0f2940c62ea852b205f14cc33286750fe21b0c3c687ff0ea540b63fa878ea05710e4814c437005d10be217842b005d409e34a8fa39f461e3a812c09b078603e4017502386ce178c127502184f6181280fc5550aae00ba80ec66507021a6a80dc6450a6a1a523b5c7d10ed540662f0868aa02f181480ac7f30fea1f2a809cf730f913ff62e68ffd0c0a1c7c40087c8a02312a429385149fe71ffc36187f10a5619d21f5c5b30aa63fcc2b683eb0c361602807c5eb201b199434b4ff38b6610a42188ff2a01715442ef8fc6a013196409282fea00f05ac7c050059fca1ffa801c62d09f11af633286bca0031c8c3dac7e70f693ffe10682689ffb081c1398268863f0c7c2d5457987ca15e27fdc0d9050d1af610383810d793f8634e8fe104d11c962d587930fa21f0235ec69d100e1af4392827104d13fe61c5833e9fef02b412a4ff585220cc27f9c3d70add3fc6106829106713fbe25384de9fdb12b432c812509f11a5633286949fd7122c3014fe9828e0c927f3c78d1fcb20043f84fe38fa21c927f0c7250fa2201a7efc0e9021d076602681d89fbb1f1c36542d7807a07c40cb81bc859b0b3431082d69fb701340f981d89fb31b8c0a9c7ef0e010546256851e81df054c004815081db03bc076862e9faf0a6c19f4fd585320bfa7e9c6270c5a13ba69ecd3f08a634f27e8ce0103de384a7e7c03b028602027e6c57b08223f022bec5530afa170a7e5c04d0426076a718ce2f080a38ea713ce2708020ffc7144e279c6210147134fc98bba163a7e3c671042a170a7e2c4290b850006006800109920f327e0c04d1f813f0e02681f501013f060ee802d07f13efe027841101013ef612082889f77154c336864f0c5d3ee6191807d0b251c2e3f7870a9f6b07c47da4fb7801600040d485d303593ed6026819703b93ece02681f303bd1d863f687609f63127c0404faf8cd6176c31886869f5b106c040467d9f5219f47d5c7f10d861cf43ea83310b4e18627d4c5990b3e18641988f958fb21f9c3a041698cde3e520b3c16702d200ba7c1c4ad0cde3e0c292843707ed3e9e400873c9f4b1994148864706723e4434b4fa38d76200a1f6c3ed005d3e8633283870bf2083434d8f9106693e362a585d31f193e7e09284f28ef71e3425483cb0d861dec265456b8aa215aa7cec341068618842da868c9f3719bc21685228ea719942fb84250d2a183c28a46c18d821d4a7ccc3d5005d3e5e33784ad1f2b10cc28e4f938bae0d7433b4f9190061cfe3fa873e9f1f0a3c1984f8d834e157a7c5c3350b3e19da7c4c4170b253e1e332878d0f1e1b0c35d87f1100619d42cb86949f0b08541a14f8388663e0625685249eff19942fc82070d2e1ef62d58803063f1fd43de431d863e01ec18e4f7d8baa19da7bdc3110cbd3de633384a90a5214527bbc2710bf20e041d486971eeb1d2c7b9c8010ffd3dc62eb835b0cf53dbe291862d06893db629184b3096a00ba7b5c6530d59163603a807b0511162e2c5807f0b19) (ReplayFast.packedGroup 6 0x401434a51358a523dbc7c385151006168c34a513389f6196a898d0050ced44be1dc83f4a25b0f2c265844b0ed61dfa895c4ab09fa4112894c5fd0c9e103c893c41d0b0144960fb81d8a24740b428a51218bb618c4342511f8fda447632d911b8eee1f8288cc307059d41161e59044a22f1aec3f1458f8406163a88ac2150689444e1018592a2230d841a244df89be1e0c3c84ffd8ba23ff2822c527208a1ec2887c4990a8944360db82cea217200c81687b0a2133f9c33d4f6fa05a1aec7b75107822e441637586b8a20716cc3425101893210a424050ff8ab6132c3c087aca1fb175433a50af8baa14ac8578fe70ce943ee300905aa173178434250af895614ac2118514a0ff0f842ba50718b721a92837c4a920bb109428a504589961df43c850438bae40ea808c4ad0a393ff61e5855a9fef173c33d4ff1841a0ce27f0c2010b253ef630086a49f73081c3df44838b72120a7d4c3b907f13e9635986b89f1f13f432d47b188461ec27c5c03121713e0e33790709eef19a483f4f718cca3f8233ec6630cf93dbe3319042900309cc7fe459b8b363ea23fac6631f151fbe3328f768fdb192483747e78cde417235ec5f90d790fae2ff83ea8fcb07fc7dc47df809e3e0a3eec6711edd1d4e29987528fb70e147d247d58cb23e7a3e8c6691f1d1b3e02186ce8f9f153485745178cca145a3e3c6631ee11f162f28ff68f870e0c7f847c18cca41123d8c66720211e9e06c8fbc866b19a419a455b8a96156a081c033020515d62a68574835700d40d541ad806a06b20d4c03503510f3e01b83ce879b00dc1e643d1806e0f42050c0310141028e01880a2814b00c405241178086045a08ac0430229046602181188227010c08941078066041a05ac0410169073e02281ce821300cc0844105806604121f4c04707d10f9e02383e68d33199434c47178fea1c5a3d1c7f50f4d1c9e40087268eef20043d8473390021cca008c7c700211d763e3875c8e1f1f1c38746d38f8e1b4a36fc7c70dbd1d9e3e387768ecb1f1c3b346b78fbe1ada3adc7df0eb51bbe3ef86ee8eab1f7c3b2473b8eaa1cea398c7550e611c763aa871c876f1e8c1db47818f461e023b6c7a30ed91efe3e887c08f531f443e747a18fce1f92396c7e70e591df63f3877c8f3f1f9c3d447498e921e823afc7490ebd1e2e3a4878a8ef31d243bc47118f3e1c4235ac7ef0d691d663f787588df31fbc37c42978fda0a5a359c7ed0d651e663f687988e271fb438946198fba18623abc7db0c311c9e3ea86188b571f142d546c78f8616aa362c7bf0b550ede3ab83b6852f1c9c14b40638d8e018a35cc6c500c5004635c80108d6f1adc00846b58d6a004287cc3cb0ba2113c04e82550346157a2bbc54d0aed1e3e40187f50f1e146a825c66520950cc63348330867319a419c43338cd20cca19bc669066d19d633186748cf7198c33d4f7d8cc63df234ec6650d39146e333851a8a2b199c28a45198cce14622aec54b0ab9157e2a5855ea1c71554871504f8bca413a7c2c6711f09420e3389082a0b719b482d50ed83e20762819c55120653f7e01d8fdea047085481150198cd6406280dc5f720353e063378f8082a319bc0a84fd78ce23f5a7e6c1f71f99076e02681da83bb01340ee41e1809a07821fcc04f07f10fde02783f687eb013c1fa43fb809e0fea354c66d0d511a9e33686a68d5719b435546a58cda1a92356c66d0d593dae3368f6a83bf01340ef41bb807a06ea290c66f0a41147e337851e868f19c41a3451d8cde1472291c66f0a451a2633586888343155c0d043c58aaa0f1205dc0490175161e2a98586824f012c09340af807202ba087c03b021d15b62a8856c8b0b154c2c245838aa6160a2c0c5530b0106e601e81b8838300f40e041bd807a06f20dfc03d037d0f6601f83d887af00fc1eb43dd807e0f721edc03f07b50f7e01f83de867f19c419f43418ce20d021a1c67106850d1633883449f27198c7c9456f8aa215ba2b8c5510ae11a36335868c8d1719ac34546878cd61a1a342c66b0d09438633190ec98f300f487042298452089463c46b38d66004204bc0970b8543de03181030dc61b1a87ac27704e22662879c3f90aaa0f0431744af895e12c401750f19c3e3b941d38eaaa1df00ac011843aa1db199c3348aa4a1d7174c0d3822ea1d30a841c584f6a1cf013c27850e58a9615345b550e3881e10541e250e180d2007c0de50bf8096013418247478e8e1d5485f50558cc6415286fcf730f49436e2a685f50c96436a86ec20d21b30e1c86c50db839a15da86cc5f91fcb198c7f2473d910614b444546c38d861cf286bc5cf0cef198c33b471b8fa21c6a86ac4251ef1434e1068ff48cf3198c33c4f8f841a3e3a868c271034e395a28bc4ab0a62145a7f2c6770fff3f943ff476f8fa21dba867c5310d29415682a873ca19b1ff436083a8a073198c81c8676a18f069c86350c1834e430285fc80b206d41e683c90bea19700ec01e90c985360d8416a50c78ba6152c1ab828d06121574862c2b70f571eac3e8872ea187082c1a68ff4a183152c2e98271040e0d5c2ae822f0f521f9c38c4e5b9c9e0e9c72d50bf851a0c2417350bd9fc61d0a7cacf950c311c7e400871ea17707945ef50a5a14a018a85cc063214a029285bc06d00e209fa85ac5bb04a142ce7d3874aa1631f443d550af8be2)) (q (ReplayFast.packedGroup 6 0xbc4675839d19c903d60238cf9172206745c9804519a615fc07984eb01ea049c67283a7237e336a275c4eb09da18ba0cec04519a64afc17a819d1fb6478c6724fdb874e3f6c66d52bf83e607d495eccdb074e339295dc7010dc6040a07ac13f0642049c14f80f50c5d0be60228cd3008e33e45c982f90a8f3f3468742f980960be417a90f3081a151a7efc13d1fbd4ae60cb81b8a24b161c8928580a56f15c40fe856aa56b17741ea8570a567179412a52af82d6149495752b1885a1482957c16b1eda0d1a292c62d0a494ab60a492ab8956146a8bac37f0f820c3c8ba8804a5530e347b55275879649d289ac4a90a6644d2953c64720191b7e36f86fca54b146c35f880920354a8e8988694a2db069c8b647ed8a9a1fb2950c6751fce417294fc60105094a767c3901520414a6e33a91170cb54a6675883991d4d38866fc8e210736383288fc5ed0a9a447a94bc7770fe14a563fc87a90c05149629184390a494a4e1f9865509dd433e32290cea05f14a48175291900a4a3e3d0865aa51b17a4810528b824a13c2944d25b0cb54a1e32d911b0ae94a1614f80ed05a94a0e80685a506614a0639687a10fb20ae425e865ea4ff197493ec7a10f9949ee150833ea043173481052798f7e1d5a90ad1d9201945b690a828d22d949de8588792a4eb156c22592738eda1eb20e0c1fd038149c620b83dea4df0a34393526d8bd60dec90c526b8ede11ca934c30f06ee430c859d0b30751499e336865324cb0a64317526384f60ea2930c20b0661492e2f5863b24964032834c49920d14466403880521621e842ae865d03464462928d251100d497e0db85df049d1e8e3d187caa4bb157432e925b8f461f8a92cd0b12369495e7b9900ca4ab1c743e95253853e042c16852518f521812927c1111fa949361a98676a303177c8c0524ba026180a924c391024d48be91783d6a48f0acc0d44461824e03ce07a80f30c5d116623085b308b11c1e067870709290866153821906891d7e1ff83b3020a1d7c1e64321827e07d417883209f8b0f6c1eb85dd1f8949163758112a48716d42e0845c890f18d42b844838906121a920c5fd0d5948fe1c0837906fa285a8dfc07b237d48f62d685b908b91d7e3af86e8a42f172490b523b80fe0a1a91cc5c906b219da801c659024a400c27b52378f521d4291ac5b30b82093a919c5e3060718cc34642fb8606189c17d5231840646c2904c0d3241148be24c83f481ef03dc317522d81ae11e405d522b81c20412914c19b0379017e2b385948017017c02e800b001e48a236ac7110da948a605091c30209489e2b383daa44b038c08252238dbe1e72910c6ed0dc6041290fc0090145487607081050dc21bac36746e78e221b9a36dc0830db5472e2ef85c3047215b237dc1032396045236dc0b5243a1b6a377c0e5029e045437786faa43b426405146979ee63e9c34b521b8e9a1d2c39f8f730d2d486633491df0f7e1d0c4038696a3bf183430a84afa01a3e4419843ed8866148a091c4af23be13bc09183eca42f405c33a51c9886a472290ac28d06120ada909c12d23de039436e86ef0229419e01f9066a42310240679090a41f2714906c34d127d482e1ab834b12b5482604680aea40f10a489b52058f421972901c5310a29480625584a7165d47fe1ad8952a3fb165c8064f959f2a1f428fdc7270fc147e6148867ca3ef42b42ad51f58c220cc28f9c0c3018237e28f8c14305860c928f7c087016947b606780c5197934c60198037006a34c28f5c5f9041a3f928f4c14305a909fe056827ea3cf12ac2538b30a3cb0bbc8f1c13f064547862eb86768deb1d2437a51df895e13ca8eec20d04d53ea62058fa8a3b719748ecc7a11009475e0c981a8a3ab08fc0dd51d386b60d3c1ac8930a3a310847dc51cf8bfe075c2c351cd8206472e37186eca39317fc2e151c78b6a0d128e2c2b318d546562e89194a3871b4c37251c1851e0d2c19951bf80ea0a1a8dec423089d1fee40487fb0d36165c33a51bb8b760d1a8dcc34f0fe946de31d918a9ee317e47b851b5834615728d9c5ff0caa0fcc2c051b1883a16528d7c1a70ab946b614687d8a3570d4c3e851a98bf21a6a8d3c6bf0ff619e2343c6330d0d469618382fea34718f43ec51a18546076a8cfc59f0cf5467631a862ea337031c0525199834e0ada8bec5d522f9465e2e785d7132146561e5855ea32706dc16a519186c23f5a8bcc36122f1463e187865ea31b2c6c1f98b74a21b18d4886518b8cea401434c5189893210a489ec5ff2279461e31a856aa2f7175c8bd5185811a00ba8b8c29122e1460e27e84caa30306dc2b6517f839a09a28bec5d712d145ee1ae867aa2f30a6c1a04fb98bf63ee28bbc42508462b128bac7a10cbd45ce39387f0a2e30a344e1516f85220cca8b6c7310c3145ae0fa81de8d4f186c31086a70b760cfa8b4c271075144561b29114a2cf091c2e15165836e458e2ef8570a2c3167433a515f86c61a328aec1652055456e0b28f9aa2b3178c8abc3710d1945561a6820b0669454e3d08740a2a3129c265514f842a0cfa8a6c6bf10121a6228ac63b0a29452e40191498d7619d28a3c5cf0ce9451610a8fd6a28706bc1275141895244d289fc42d0a3944f61f98480a2770ef41eb51398c9e17f435251378bca02b422e4f878bae0d6c33b45159f0e14542ce85a30cea) (ReplayFast.packedGroup 6 0x475e0f291d6a73b171c2ad539b8bb615fa3f6c5f30fd9473e32b91cea3ab07e48ea51f3818a47ca8f6c0d123d945f62e4917ca32f17248cb46cf82561b3a3e7c6430f9d1f0e33487c28f4f07fc3d34005808200123c4c40b0f11034e06992c48a8f0e442a35399882a3f6a920c64f2481459631a9164a25f102c89750ed832e43b29cbd2670ca60ef4942802ea72b193c89247bd8a9a1ef481b5393869609dc9c8536586b209dc8669238a2970e3493d5085a2964a9a14fc29f26c94206217908102ba0d127c1d131254d058e187865c82bf02b42a8842d1f06117c2e1815f02c60f54842539186f242cc97e538f83860bf29c6c3710d154e2e83d87fd0cf14e267d383308d0f18d40db87c5256a085c109802f053e042c16a436d86da1a1a9c3cfa30d394e162cb859f095d4e0e32b8586a11707fc845538183f208fc144537f89d2049a9bec7d70e6a0b9a9bdc40901a21ae29bcc4190a194dde2f0868c8a0f105c28351878372461c0dd53758ace06f29b9c2b302114dc626492e4a6df16b42dd824ea6db00fc06d8453010200841ec419f833e08729b5c0d7017503e606d80f89f5b08047d64099813602642e1536988a64cca9b3d03303b54d063859340a6cb0a74017536381ba0a0a276c4ed079949a61a692689f8f0a7414f843482c344547e3816102ba407a8a8c52d22a14d8613d8f8726bf4054303535d84ee18129adc40d07ed3d767ae83d6a6b31b6437580b50012044a305c5ef04d516ae306860b0b554c1e1c591788af7176c2bd4fd79fae18cc88fc5b50d193f16405869a9ebb490c7e24f518c9213f488f47db841a1f6a681cd031eba11a47a852d781c24b5a915c12b24551d5698384670ea94d5e1eb93330776120207cc453015d03de07c80f6a6ab111c9a9c083017e028a9a8c2390b854d3e01b840520c5005600e8015028a1064040534d881e02029a5c5111d4d478e8f180a2a693103423c83f4a68f104c22983d6a68b418c9a1c705031d095e21e83d6849b09342da8256a6831c040c7533f89924caa283c5670b2113b62768506a5774aec0c7533d882e0f6a99dc41107f14ce60dc805303794cde20a850ca66b051c20e850ca33b0a648ce53338772102c1eb5223818a11b428880b5244614e2998c0cb088a028a997c1f705f94cb604280a2a65704cc98d530f8ca24bfa3aac7750ee61d5484c930f265310041f35327825a429c08a53258406020296bc12b24424b5a991c46d0db54c8604180bf01694c7e0a38322a63b103c1fa531b81c24b9298cc44307994c5e1d984dd07cd4c560fe8fbea627194c35453118c021aaa987c00d01454c3600a801d01014c2e0cd82aaa613004c00d8080a60f10042338494a60b112405142bd821e0af4164862ea44b0ee47d483f50bfe160a049c1332449024604880930b854ae623680b4a44f105c91341f183e24ae2981c46901691b2e01986caa60311dc23d85c28ec70ffc1d983e7079a1d643b152ff8c021ab297ec34b06f21f4297dc39103b14be61bd820b0d2d4bde323837f06124234806523386da48ca1eec3bd07b9426e84d8b6888ff11f423f85c2a5eb038c264875e8467038c1598102845b08b42cf823280bf105c02f52f3898a1e1e0c787870a0d4bc603d807f07b600ac08752ef80f201dc1ed802d03794bb609680e5214e044a975c1e5032606b2974c20303f615b290ec12b24394b9e03a80790a194b960c78fd902093eb606e8faca5c700dc2039062a5c313645d64bff873e0e645f34be397c62f9c1d38bfe97c70e8c1d28be2a42703049094b8d81822e3296fcf730d312e565ca8137178d455e2f1861d22ad4b7622280cb01494b6e158813502054b6609592d781c2044a96acc27080a30c285dd0bb17ad4b4e15a91d6a5a304ec0998b9aa59f00f401c8254a59b021405051e9863a47a419150938326424a965d1d9206d4b2696480629707031c0678b82a5931b8c08452c78d921b7405a52c5811a02ea961d27d0c092fee5fd81e717bd4b0603b807506494afe03e807f0649492e2e3924a8f0b04c426b81150f0a141a8f1c153031d46067d38728a1ff04b408a50798aa2155c0fe81bc9fbb17441e590fe9fb715442aa83da99d70c1c1d44c338c960df486d81cd20f11ba601d86e897572f5c5ce82b318192e4e4018b918e7e0cca420cc2d186613645d5478b83e6076a374c0eb011e407a2bfc3710af718c434645478c023daa275c5eb0c764032083c635230100160218005197103d67ee850680af0b5c95c80538bbe15aa003c14109ce049a002c04719f203d400285470c6a011466980470af633e2002c04719f2001417c8d04800b3f7c655804519a600141788ce501ea011c67c8053098e33cc205800680a7011466988410566333c16b85651a1d001e07a8047000e33e2002c0f5008e33e42bf800519e6001e3c485631a1d00165c88cab008e33e427584e71a0a13440228cd3098e001442080070ab20b5c66782b306423392002c4c709a200140298057055a041c374878b0a0d2e462bf804719f203d40228cd31fbe18d42bdcd0f03ee15ea3c4c3b907b515fe0238cf90a8f10446874007800e014c02b850707a213b63ae878889d7011466980470a8e33e207ac04719f203d417cc14109ce0676207850c81eb33240228cd3008e33e45c98b91033a13ac17c80f505ee))) (q (q (ReplayFast.packedGroup 6 0x50326e4c38f1b914ff618793fc9d5f0c3c4a44dc9850245e4357940f0fe60c7474594251b923abaa14c4990909509e28f85210c5a17041a24f998c6a3e62a12c31113f1508e2e685ef0f751156312852288a3114422a85c29b930e3c75885111b9106fe0df941b0d6150862549420a4bb171c92e542188461462749ce951d26131469b541f9db63a2c1d28e06a83b19048fd8162a5df1f140fcc1f927020a1c97780dd08b1501e2e394072739506e10a83670bc61a343108159068920c62938830a80f1e8c30241bf837e1ac2a01c3bb0b85157e2dc8456837f157c14081bea08307fc19148318b8e12a41e584231062156a0dfc159037d40ae187816307521b043f54831a4ee14620dfc36928360da40df883106ae281442a885704f640ac4fd9041063a505c9a5cdc51d2a144474b4dc789863a4a0dfc369043206fc4188dc7140a2dc40d3893f1c99371e13d8dc71d4a500c42a885720564d2c4fd540384f60c447449041063920c64ca8833106225042a5902b131a41044a594030c820a34a03541b853618cc88fd11f0689500e0b1894aa7f317bc302472b8622058c14687e30e560ae22afc55f0af61ac27ccc5dd0ad63e642b653af87760f5a7cec63f09fa197a49fc27104ee266a2afc3690d610b8e1ba93f90abe3e74357893f042a45149d782e2a7eb178c34653eb86ea420a7cec55f1f3a4faa9f9c145021d0fc602783f1005d4f1603f850ca24f14340ce91269f3b05641ba8f9c8abf4fe41b4855f06ca4f12171c375248243949f993f50c7a17a49ff87e90fc61edc3d48577283605aca01940105c6295c2e3935ca8370d1c14586270c5a50043569403283316e429153c586ea4f14a07c159281e4fa29e2c361063a0dd487a82812482162c700839d1d314a367a88b4e8abf0d941b48b7927f20d844ce8b73140e0df42af8a648e33171c94687a3235d157e0d3827b0b8e17bc87587190e3a1e7c3e981590abe181c9f483c70796122c2da85c108ae2bea77fc48b08b13be63bb87c89de74f1428e4da39e02368c26e8ef89aa73bfc6a984c71de54fe6a0293f8a82f0c4418789b2a82b12a428c5413809601240c64411a66615ac20892b68b1316240fc856c87870f0c25b54118a5e2d5aa02c3690af54ade95b85930ad54fe61ba908327f224fa9f5d05127d50d0e0ac8342927f0dd4358924124f64fd49f9863d2822501449f8c33129150461ba829b068305641a0527ba4f6503e2dd8f6aa81b18f42f4857722361972a05c5cd0461502622c845d007e10ba9edd3db2041501ea0087e2a80b17a49f893fea7f30d949fc540393f230cc52754018cce12a43eb53ff82c619749fec31113614cbe95f91129f1315b42b884171f12444c99753f98d620dd492093ef06c205640c5818921ea4fcc9fa8fdf27f24fee0698174a7f30dd4987929f0c720df42f48949148a173427e860527ef49f432d53f586fa29829f9c37d14b94fc693e9020a7df4aa42dd93ed82b24fa29f5c37d14c93e660d98f98a7d30a841c58346a54f0dfc9535123a19e12ac298912310054f9e0b1915322dd4f962e390b10e361ea49ce8231088a182292cc5c724a213ac137880724b2093a9f1c4110b291ce617382691fc61ce28a1c21322854f86183865ca7bf09dc92840b7816e120a9eec4b327b749f40b153d9815a05e29ebc6471ee63e9c80685a51fe94f562e7855c84cf08342ae855b0cba196c1898315080e06a4384870b0e26018c13a83ad0182477413385f5039d4e860888186896717bc9d04167886e059c28f8521096a10e40174437896610dc28e53d3885a02b42f2845e82c719040b153cd842a0a6c3e281af27994f4601e8071007601bc19182cca79b085482787c50bca07e4143803d00ca42040b053c99f764f449e693c927954f46038803d279f47a416753cd835e068416781d323d14f2e017804f27294f2601683c127294f1e0d781a0a78b18a42e153c387264f060ac93bf853644529dec5e5015a094c126817d248606d40868fb189423ec29ddd3bb0c5a14729ddc5210a3a187c25982cf035e059a9dcd2510c760e849dbd1db09d549462f585c724a213aa9dac5eb06ae09ec97b50eb86ae09c410390eaa7670d3c10690d720ea3fd29d8c34f0cee1fc47d3837b0c8e3fd42d29130a7131fc42d29388a75f085493d53ad88220fd2903c499240d4eae256913ea75317442e989608fcf1a2c2d987e6a4ff49fc30253a7a3b213aa9d2c71d0ff944c6898900ca357493483a91aaa4c30a3c1a89260a7470c34320865ca393154c8e447bd8cca1ef2842c5c921093e0e2e48f82a6e304cc9b844ed880e13b2979c13b25e51d560658754857b050c15e51758c7645d2972c13325c948be206922ea39715448e5521182764842879c04f21e54e461a593908d0f0dac3435323818e4c8a9b0c5c926c14e862e4935ca5f30d3497c532781ca4c9a911c08724454a8e31d92a2a73f04b40c751df8b42477a400c5ef10014e562fe9394a54f17ac9535373826a4dca9b6c41326d908ce09a8232a607031498152b9818a4ae28cec551233948962059224a5a7079496941058266041236dc0bf0db5491e0f692469edf14a47b7454f8c7a19721dbc54f076d15fe2ee857ea70303649c0537f82824dfa283c1fd0a0d4dd60fe937486070dbc1814fd786c63f5a02fc1fd00bd) (ReplayFast.packedGroup 6 0x3dac92085e70f871f0c500831112351f0e31e8379041a09dc3e18307062250cc09282fb038609a480085768f8718f4a06865d2726070c3f487c32865247e35781bf04be4ff40af83792142083413b93930bde26c432093ff0e671fa43f187e11fc61cfc399826b06720ba405881492741246e9c98a0082bf2adc4e2831102be17bc1c8854724822a0c5598f510c7a503454d865d03861fa43e1d0030f6e41fa0afca150c820a3455b88a5114619b4a2285ef18662acc2fe874b155a177c9d187e90fc61ea430285990b96500453a815f15491d2e2e392c32745097e12f90408d8b45944c2868704264ccc892427585f2120a12fc6af04be09d41c88f6b24820de436247258e863e9c7f1874b04d20ea40e1830705f91b163298299217e19b41b583d3233a162c785427587223dac2f385bb0ca60a6485f92410b62151c334866d06924b3c13a8b1b16ea08342a68ef107a62dbc57b85d1079610842ad879f0d8909d61c892410cda194c2d88f6b0b760d249678299217e151c778858b07a6179c3348379041a09dc3928275029250fc0c4812516d51c962d883911ed616ec1a492cf0bce194c14c90bf248219b477890e50b160f4ca2482750e4a51043b4c15b20e509d613a83a31c450f4e0568d53256509d657994490a9e49f49ae425f8d5e1f0c0a4825f04ea372453085ef10f621fc1b593d9144e172ca1f8a5722ca041ca26933307a600b49ca91130c0a059c52e910d0f96293c2a6863d0516500213ac37905220c3c3208727123e246c10683310e823e9c39b87a10e960b9c174865f07520eac0f380e5025a13f42818275220a43fa393c30f0522112e1bc832b841a09dc859833084bf1f0c0a486af06920ca412f8dc914c221fc43d85ef27b2289c2e5943f14ae4594a269333005a4e54302816714ba1f2c527854d0c7a500212fc3490f86052435793e71242247412f93c916c9097e3e1814906921abc9f393d90c820c3c195832906f219a4254825f0896070c9be85a10e71097e357834927b22bdc21183a528be097c0e18b6f26fa177c31a944d20662f0c391c02d25f5112e9e384a91236247c1bc866915ee149c211844b16de1c8c8b285f526664e545ba444b8c820c3c2a585d107961f5c393937d24f21d343f18769038a17ec1d7865f2422112aa2fd3c70d5e0d241d293d915ee108c12f8b6f22ca041ca26933307a64e548898b75039a379a12fc54b0ba24df412f9278a7934f240b353e78f860ca413b85ef02921c8e1bc93e701624774a258722a7cf1904187818702220ba439d87eb02c51f0e357837928be4f9c53087c328630c3ca3453e786f24f9c6e4820d0bde0cd43a18fa71fc61d2c13483a903864f1c43d887f28e6059ca1853c7853a4f1aa2fc3490d5e51ac183830f0742298443f887b28e650c40b3815b053a517aa35c6af28da51ac53054698c8251a2a36c6af28da0d24357946b10fe21eca39946f149d51ce2f7820d10f621fc3349467144e481c3438a2f14ae10942a585c7063e51c63e58604a8cf12a42f7820d0cd2172c94687250c1a1854a33546f82ce056c9e4c02500520a7410981af0a3e4e5c0d0861f27923ecaa36cdc928d719043e19469a40a1d0292fc5fd0c9e160a820c6af156e500c50a81630fd61b04187944524be0df40a483a906924102a01c3910a8e0a649208a8315663d4454d84f72012070c183940ca4bf1abca228a1506fa0c3c0b187eb0d820ea4357834928062a94357815b2083497ca2b9040a8072adc50a81630fc640b43f485ef114a228c3368667251a29d490380ad1aa61a1c54192b3155a1094a01854b0b8e08143df54678cd21e443cb87d920f651962d38338a8c73f7c0ba5421882a0f5a946c527284126163438984814f029c0bc4ef18d0e46726a9c36b021a50d25b5cb6b251a2c526a6cef11a9a354aa30c4250a31517e28f81af0c3e0b3a392c52708461c92a2ec5ef287d4ace2f285bb247a4acc96781b51f61516e14c81ff05da0a1c036806502ce4f1e10993c684ab16cc2e08254a8af0dac9ec540386d62adc45288a3142a500c18786410d0e1f1455681a324b950a62149428a08346fc820945722ca041c886944d26660f4c7f0829d27290ef61de944ca807515c4c2c5510bbe4594a01944c92e726144b98f51132d516613d9268a8af2adc50a8a7528a62ab2a2ac03d00720932a29c3cb02c6511e92d939ca83b152c334829128394ef6242841f0f7d11062208606a72f0dac2908167035e48d292fc36b0d5e228c4528ab7288a17bc9de88a5114619b453a94470b96154431a9165036e497c10b82130c0a4e5c3e68a1528971e840b1519da2ca041c8ce83bd2895511ea238a74a8a30dac056842d27a6093489b81b7289f127c1ed544da2ca041ca25c41707ad51262e585c715dd511ea1f8aaca88b09dc55b5443893210a422e51938c6a464aa20cb5d16ca2ba42f78277287f0f2ca03543da80e1814a1dc4c30f9a1e8433051ad8c8246b2a1cc0d9015d1c9639294209aa317643df42e3835e09520dfc2e31aa206faa1bc16d058e0932778cd53098a13247784dc984ee29826a8c38f1b9135366a684c31aa150d6056817ca867280c4f789db1ea228026e4d0831b9145161af91449b931abc87a81591b9150c61878a4ea85f109428d50598bda4162a16c425063d50ae1879425839a)) (q (ReplayFast.packedGroup 6 0x9342e0821308be50d497881bc889f17b42c443378b520cda21fc72f0e6242c43f5939d0986198212fc3cb273906960af86b108a606920e0c3db08b106ce1bc832b07521844902874e834b057c0d9805f0382097c358836f053218cc27b82cf03461a342e2857b0cd20a0422781a5069a082c5f2822f0e2a1c743e987af15e217bc303843f0f2913de319857b0502113c0d2834d1d5249c49188e9f09863a8a227c44f069a3a920e0c15f0d620704229c5e10605070613d815f04be0704358836f089f25b42bd899507960ed49ce89750f5a1e04229844f1319114e0b48f97094a460c4c341f187420e9c70e41c184f61ac4319923306de06969bb857b12da265429383cb076a26349ce897521623e5c3f48987020318fc7c7405f83660b640af86b1037e22a445388ab0382257413d84f706921a043418725138e0c443958aaf00be07c42b592bf258216349748fcf1a820c9408080ff027e051c6fe8d9b1d9a13f428184c7022e3ae4378845320c6069476985671ca5114e06780c71d8a114c64241f183e215ae1408e9483e322ac95f92c10b1a4ba47e78d41064a04fc0a38ecd09fa131c54e8eb90cb24ccc89d84f480bf057c0df81c112ba1c944e384f706920c443958aaf0d621a0c340827b036619ac43c81f1050225744e383490e562abc2e6856b0f4620c402f8e9890631164746853d1b8d1e8e2b68571082e20c22b5c17125624d2c55341f1836607040af81bf12ba09ec27b8725138e0c441a4872b155e21e435886830d02173445582d90cd64afc960858d25d23f3c192813f028e21f404e883103e206e4151856b00be35142628ece8ad715ac95b87a30cae1f4c18286c106ea0ea2418c551256a15c441887cd0e5a1e84330865d098a184415c487d8692173448f887d0ae215ac0d187a324aa08b248fcc83098a314243ec3c702e2114c43e84fd098a34f468e8d131a32033c993487d9b3237ec6e68ec3019e4bb243cc1bf02be1ac4341868112ba0b6453b8527154e21e4140887d02de3f7c0b98def1b8a364463e809f25d921f669b8e9309923a3421b942090f329dc2938aa711564afc96092e91f9e21e40dc8025015e056c0ba48798ae20f5c89d83bb0a3920c630486050916179c2f68f5d15091e8e2b3860520d21e8a3e1c07b0b291ebe2e6855d0f5e1e7c38e87cd045e1eee2d286048f4717b4542474b8e3608c2392c15f0d620dbc27bc15f037e07044ae86b10e4a271c188835709ee1cae2e681a724ba157430890c48e4b057c0df81c112ba09ec358863326ee29dc2bd945d155d07060af86b106e207022c4c48d0c0507060af86b10bc606fc0e08aa70af61a34557861f02d22a141da913f14ed0ed62f685c7079612349ce87a30c0507060df815f076a271c18886b10382178c9cd8aaf0b8e113c53b9207015a09dc54285ed280e18141e387cd08be1e7c8da8254889f171c2548423079620c49ce81490f5a1db43c0844f099e130604e80fd02f50706293857b14ee2abc90385c7150a17b413b943c8367057c0df81b30982285c0e085888d73056c9584589a82e16220e0c6b106de252c13d834d0d724ddc2bd863314b2505c18e89b3034e3b8c0e08e588d73082c51485cd0af629641e5939d0f5e1e7c38e87cd281618242238f1d24e23c42260c1b302be0c3c39284c106921ae4a2c939312811ae60af81bf12ba09ec1be902a89831c9418e830f0366057c35881bf0d7218c43a59459128226541a5941d0e56130476f474b92ba271c8638aae8e4b06cc0af86b1037e18cc1b786b9a6ee1ae4a2c857b12da514c4ca46b9a6ee29dca2984f78af62aba0d9c15f03660ed4a0b84f70b134e4c4d944f782be1ac41b881b3076a057c35881bf06ee0c74a0b83931db60d2c13b85ef27363ba44ff941d097e501a1dac15f04bf48cc35841b382be1ac42f192330365072e2c193e30b0d06ce0df815f142e0c3c18e89c70d620e4c91f82770bde30cc745874b156a2abc3188589050e02f406c80dd01aa322c7738cdd0106381c775818d25723f7c36c8d4b0dfe04040c7415f837e1abc0af81b303962adc501831121ea4e420e5c37303960e442a38f6b24820a0487a85e70f86256c4e2835706223a249978ea883970dcc18e93fd03960a0487a8e89272648320e5c37312b627141ab827b05023a220d9c1b3156e26641a6820b0396298432983910a8e0a647b58b1b050243d42f383791d621c948aa8149031241cc0928b650a5e2d520e5c99921ea49a20d9c1cb0ca60e442a385b1280649041bc90f505020a64759858b0c6a3e240d9936705fa13dc1608973069a3a720e5c25f21ea0de410685ef03960ed44a4887d10f20d343dd87430ea21fa419883a9075a18441498313062a2004810865b039e1f2428187130e3e1ae4060826a8f7717bc399c7a920410ed62f7820d05220c3c320873302c5072e31e85e90a9a19a4106891f061e0c4c18a8eaf10fa21e41a685cd0f76200481081cb0f9a1f2c3e487d30f6a1e8439f87170e3e1b042ba865b22aa0cc4118826b075a0ed4281808701ce031c7d2491f8c7a17a4a12865d27e2252212fc25f12b5246e2f493da84bf28542f793da82bf06fc357825f02be19a448d8a0306220a3c1a5891f072249045ba92fd0a9a18f49408740923f280c530943125f9246e0df86af04be057c48f83910a8e) (ReplayFast.packedGroup 6 0x3e7432f82e904221414377433f869e172424f8676857319048fc4279867e017c5de82b912b209e4509889b15460e443b4489b8ca625647c387f10f1a14a41c892ff1502337483781490a5e13dc54c4279861e0df43208f870ffa1b043fb87a106b6197c28285031136227c1d583a9019a09e49a242b985722274450866d037e29cc29685d50cea1fe43fb90b10f4237143298dcd13860c447ce8a9920220e442dc8f6a9b9b22744508ef11ffa2aaa6e2ca13061e3e746cccc8b15310ae655185290cda0ae49208ab11b8a284c32985471ed62a046cc89c306b20c4433c87f70fe21e843c68f9d19ba2a640a484f69b3322744508ef106d6366455583d30ff229cc8588ffc9b8b1534331830f1b8a270c1ac8a4b0fee19e215cc5290722284c6e689c3063a0d6433c82b90fed37362948dc58ad6366644e88a10cea451c2ea8aab0d0e29ca5dec33f00be344c1c787f3177930065168b0917c30c3c7ce4bbd871e198c6cc8dc90fee1ff43608dc7281e056418e82811b9a30046e28bbd13ee29345f08a4a9b9b0c4418789ae9b8b0a04600934b177b37141cf8bbd1b9930061d48c011b8a37365258271128d37267c386790a52262a6cccd991b8f05648bc4dc584e224f26cdc271131536661ac835b1279344e1c7908299bb12a4a304a4b8c82292a586c3651031292e1469280902705140ce471786ca4572260c34910310cfe02f85c909821c5c1888813067e07e43fc86771f0e0d241d086b9112a25546cc85e5015a17bc25994070f9a0f1c3cf845f27aa068c12a456d8f42040219fc813061e172419f81f90ff215b240bc5e90c7a15da19fc5c903f21fe433b8349067e3372409c30f06220c1c2e48813161a172440b81f90ff219dc33a83490a5a1cf44428a09136a059c9dd93c7035e074412a9235111f02ac14348178b9219b453689bd141a14b43298675233a1fe454f90b104bd204e2e48813093e205a438c36122b9204e2e4830f1a251c5e260805f10e2204c44786b912aa3e1c38b87f706ea1e842a792411541223e4098d9b111e292c93e8f9c949710b4525488fa756224444781be9b37127c2f78277112a172433a92391b3212cca1d94069b33224c4de8687153d292e2e482770bde181c245913690274f742e48d9910260dd42b687f70f42153c3f9837524824fbc525456d8cee3e1c2b648138b921c5c2b686770ffa1b044094d99a7ba2c1c24f8cdd842a172433b92390692452c43589a919070f4c9e647179f0e411c38b4b0782ca4ac219fc2150bca19b4216913f1de618b4351833e90e3130402f8c8310e217245838b0d893e3372583cae51f3a153c583837524822a845088a971ed616e48084b0795ca3e7433682770bde4d944a18a6b141226d4328919d14de501c33084c3242d250e2f78277116f14b490b48718b92366440b87f90fee1ff43d487a10d823e742a7881306ea490445b85c910e1204e38b856d04ee0ea22b6c3490ada250c408881322b9205e33a852d102d21c61ba924104ee17bc303848d10e2194c95492ff0b722c348038b0690e3292c438886f255d36662e48d13842a127c6894d458bbe15ba69ec48b0a81344e33b8675069214b48a58a1f10ba217c8ae4cdd8cea3e1c296894c9917056c0a84ae583f21fa245cc16502a122de57288b9116e4aba40cc165284d205e33b8f870692205c40c915d12c9320e9ee805e98fb02d4619d09f031d301e096870697cb021406391e2978747340894b6b9552041c4e04a8581c604cc95d49ff9fb2063a4bac033006e133a1e7c7750eb60f3a3b8c53b0f321dc24b9c2a1071a46ec95444c18982017a4adc5ef0f291c5e1ad92628adb0e3493d456ba8961fda15cc641061e198c1ac828d057113062e485290cea127e3fc81f98f5212ca0dfc42d0bca02b49e991370942127c89f8167086e0f6c30f8213036209442b68201050d0696219852082bf133c260871680bf06940fc85e1037e057c02f8ab90606281418893910bc20c0c137856a923f03f426648a986f2083419a487d8ba642c438d887d04620f1c04e8458914f131c71e487d8ba6156a43cc36b015a490c826483186ee45ba3e9d2730e2d06960df815f00be2ae40d281f90fa6281418893908fa748cc4cd834d15f248cc1b7857b16e20f2c1408e9f24e23aa20d2c1bf02be017c55c81a5140a07e457c893f27362dc42e883cb25fa1d0c858855a85731cb43d092810572197c2628c068f47056c28f47318a9a17cc3df472f89f61f520d2c15f034a07e2392c4ad0c5d1c762f987948e2f149c8de41f982be1ac20d9c36b0c6a459408381b7232644349748417049a02ac7e741a5a46624fa02fc1a500be057c13b81f9036513de0928188854b0a9401741f98d6207e42d4843d128217bc27b89fb275627c431f84fd0d034fdc81044f7928217341a685ef041a0de433490210f961f2439f87170e3e0cc4118860b0c2a50b436d41f98bc20dc49cd80ad09ee07e48df92ef04aa490ca1a845f0826128408792f1261906ce13b81a500be057c35881b30b530c449c941b393aa17bca1f89ff0af60d244ea85cb0bde08341bc939b128206cc3028313062a1f2c3e9873f0e2e1b041988231045e0eb4149809f268206b22c6d02d0e7e162628c85a9066915ae27b893e887f10fc15c84c50992511c33044f78bc20dc49cd80ad209a)))) (q (q (q (ReplayFast.packedGroup 6 0x7343a0873705cd4b8e3b09328a5bf14b4967d0fd200a406a8cfc73f0d76467c1985149a2921f8a961c15b034904fe09f8126a58317ac84252bb841a49c219cc51106714ad683a8330a5134a249ce52b386d220621a1c369068535462108d50a553073440b51fd8cc61f5c3ec88030fee47f282fc63b20bd3e8e7d190cea50717ac8674ef3894e3bca93ecf9109d549ee2a9858b188149e6147863b095f0e1c2fc820d095d49ce2a5863b0cca201c40290b10f4212ee25d87d8a4e317ec21087948d8b1094362526f8b76094a8fed1fd0ce944ce8999292a1b30d5410585d721b1458681686bb22c223fa752c7a10c7a3a9425c865aa4d30d548f047d186a61f42931c5c70f7d49768cb8674a4af059488a4f9f8cb212b47cf42a58a5a43f2151c2a305494956060818ea0234044927c5b920b51bd637a8536a47f4be438a523b8bee427a888c3110c764442908c5d9242145fe103827122fd48c631d91fa85ab00f401d82d4a42317dc2109218a003411c800446f8d1e11ba906c2e9022213ca902c3f30caa17fc89251fb8702463a8fcc5f10f79478e8858698a04f409c3d8512b8a6244aa14ac29505261acc38481a8a3bf056488a506f8a6641ba30cc6650c3146f69c293b0a0d3129c834421190ea084433c51b586d241428d1d2df0fc141a6834902b8cd21cfc81551938a6245028a6c531229a145a8c7c5f92019460e3f88f7309d545de2f585c92261452e9ce84c30cb5444e92b87f09deb1e2477a511186ae1fba882c37b0c761994188828f0696431494090f98e8243e230cd0c50c321f6483d90f9900a4a0a862c5a723bd42ce0c681892143025405d47d1a7161f4284fc5d706b644c2840c159260d41fe0aa80faa0e7034c0c3471d8a9a109438e50698fc63e72829c277242d413632886a8a08b01e491d504186d21a2a819c1651ed91386253863f09c140ae5f487d6a00f194414244e18f421e0c27e8f9d060e493c2705003861e3a52800c35b1d2905861b5829b042a05843e281af21013f6620983de9f9f0e447b54bc381c204ac5e14fab872240224b8c54712e13e967ae8eda9f1f0d3449c4f89842a452a7aec7e11e67190493743198cd20a4432091fb1db5043614c810d06320b4278ec5fd0b013bce31f91fb02013bc613b93f89dd710541ef46818bd218f43404ee984ee17bc3034571807e00f42b84ee7871e371a76dc641231d3b3e25490449d9b0e44092818c9d870d6c3a54eb18cf21fc47d388a88e97175c7c38271040e1d2c3fc4eaf8cb6130c2ad4ea58a9a468a751c48b089a02740bc42b9869e0ddc15c4e9f8716056427b4e9586fa45a2281c5030a0a4d12749c52d0a522baa72cc45d289e117a71ec34f0cc60ddc148864d0b363eac33b4e079f4e2fa26fec5bd0c5d2d861488b609bf70e2c9574dcd893215026e4c18b03123f7c9fd4dc581fa05d2600c36b22192fa62d3861506612d862538dcc96a704440e18304923f0df452848ff8a525052418c29b222111be9e19144887302b4140415f8796057a0dfc54102ee13ec48f405f80be06fc829427989164d820dfc05f04f237141bc81be84cf41d47c3423188421efa0dfc34f041a06fc33c87f11f4e0cc414586150c2e22a40a492fd0ff2099c418843904620e448394231931623fc2eb823088731dac85886530cda198c2379073256210e421b85210baa16cc20f85c108661efc2fd89d906d6513487c8b1288df30047fe8dfa837f099c418834f0cc60e442a38f6b0ed206fc2f3898b1b92366c58782810bae1fe47588be91f723f8c23791dc837f3dac2dc92410a5a194c1a7866d037e1fc47d392fd115205248398dfa837f14b41a786630cee435c2cc81bf06220a3c97e87410f424a047ce863d16c240445a944399bf610dc28f92b10a42187c25a88bd1176274421c802f06d64e5c0d7945b059d37ee573945713ed06fe60084371bf610b489b93d3094200fc0df806910960a1ca284dfb917a22ec4e88ef115d9300647e890113ee3bc45ad4875869e21d410888f58b3e19da418c20d069e198c41886790ff21fdc3f887a11f4e22a47fa83310292293430a92b1144a17542908151083e10cc3628c00906314b44188875869e0c3c32082911fea08443a086770f42166c25c865e9063293435c8a2484cf099c329834f0a5219e43f88fa70fee1e843fc8fe30cda198c10692fd11520cc40a4861505160e4435685e710621efc2eb85cf217e13dc0c580b104da070c17e83071f3a260c47a89ed1de22d32418c5131e65099e1a7852909520ae443a86790fe23e9c3fc866d0cc6083497e88a9066226bc0a48615106208c44a3836b27b2289421187bf0bce17d4133864f14b520c643988770bae173c2ea894714aa1a1c5124267869e14a433c87f11f4e12a415c820d06620a4c30886151152052497e89af10ea1ff436087f70f421df43fc86630462251c1b5826727b228b48bb86c58bf61efa118c6790ffa1b043fb877d0ff21c6c8368271075208c4189831517ca027c4184267935e0834439887510ee12a44ba8fe32162087c9038a2508461efc2fa8a5b0d8a099c52a4dcd8c9a19f225dc65b09764e726e2c279067e017a5dec04d009e161a542c5c104a1227e2f4860491370c545f24831831e2a1438284cd25c6133a108c7f11f4e1fdc3d08737061e190414888311fea) (ReplayFast.packedGroup 6 0x2acc31886af217127c655885cb133b09dc320830f24fd261e1849364918317bc55847eb8b9214a48a481008fa704048ec90ce8e9f07948494729857627a238bc39f1ddd1bee7fe83cb0fa50aee37d82bb06920c3c19581630fd61b041b483711d2a257237dc05f05760d2416c831d061e0cac37d8663181e1c5c39489c7153a292c3fb8f7d0cf229dc29493ab154d1ca61878c0f0cc60d241b2872914961fdc7c38679130e14a445c898c8e530c3c4f888b911811c5e331830f09fa129c7ce8fa50fc6271c35d83651f0e250237dc05f05760d2416c831d06562aec5038365133a0a3418786411822303c940874f1d290aee37d805f05b20c74187832b0c8230447728c0f22ba0a341ac8357157624a4496899d042a1c5c5b484a9280246b47d28f330e6a1e4427d84fd0e522d649068afb0f8a3c0c0d184c5057548369468149222a3e14313862d06ea48328aec6fb140e215c42a832b138e0b6418e830f00be4574460c9fb0a523c0a37dc2d9063a0c3c19588c10df6271c42a8857206627ec293805f1e051bee46082d9063a017c7d7830f06564c1c34585b50df62ae492d8aaea60f017c9838b19131a0d5c77253078a4e3c0a460c32b0c824df402f93071f5e29dc46088c315e2457458c854b15d625b433384a922db0d5c8b6537d93aa4c1e02f9018a06740cc37d505d895614bc82e51af8f462da2195c32b0ce60b64193839327e20ddc187834f11ea1d348d783a8a4f7038436551af927e1ac47778f0d06d60c72195c30f06ee4fc41488211235e0cac5a151afa7e208445a2834d069625fc91989e891eb0d3c47a426784ce430a8cfc4230f7d3fd676d87e311eb1cfc35d88f51fe945be2a8927a8e3b199c38e5103871e4aba834c38127bd4166322937ca0231724a2447dd8ba646ba37dc36902ca0d1431086fb0fb93e3e7df80810092120a78ec0770b293bce85980d503190b9e14882e721a530fe2d685b318771a94312851c972314a42968ae696b7056c8814b198bc64e32579c64f1e39265e245845c8b4f01f42d349338bfa193c8768582922f0dbc1a848758d5e44823f3c5db0ae11bee2d9868c8b4f01d425144b9a0ea434a19cd147252e436a18cc15b030d0c3607086fa84234fc402f831904220ddc320829127f21cfc815916f094a4eea15cc20d0661084618c84b9061e0ddc9f8805f05720c3410887e716c90c663348291061a0ae49f8805f06960d3c1a6833910ea0c64187864102c61f8c2d387d7094a1e8a2d3d1390a9a43944cb8a011232245c34385a690eb44e45ba90110a9a3bcc5aa45a7a2722c6457985ed0b9609dc93f4339869e4fc402f82b9061a0c3c19c85a70fcf44e4a128b6286730d3c9f8805f061a0ce45b243b58b96416215cc7e70a1e0c34358831906ee0c3c9f8864105220ae45bc8b1f28b226741da906927f24c1c5ac43b586920d2c503892d125210dc0b38213035e1f1457d944d076a2dca3f3c30d0d624fc43f382b916d11f9e18686b106710c364998377061e4fc414882d900be1f9c186910317224fe23f3c3490fce3e3a25cd3f100be12a41bb864105224fea18ccb5b0b4e12e421993f100be0ddc187829105723e5c0d2851d029212943128fbd16b23e7427e87e306321cfca3244b98b4e2d6c1bb84b9069e084225cd3f100be2da487d913916922d8c90084fd0a9a0c6215cc377061e0a4416c834f10ea0ae48cf8f031e3e1f8c25c831c8b4f4fc402f833986ee190414881630fc61cfca0085a718760ce461f4b5b86ee4fc4320829100be0c340b487e7094a0d24815843f8fc6058a186c93327e2017c16c830f1f1e0d24890837705220dc41b7831d1e060c34a2c8989087e24e2186cb5b13160c344fb4f8f8d161a242f18633063a3b941a58f8e926712a49f8805f06ee0c3c320829105b224cc1a493fba0564fe63f193f7a79a3b6a499d0190d161a242f18633063a3c0c772852706960d3449941bf829206fa9d8c65527614fc63208737a7ce1cda15bc34b056d0e161a78384a7df084c0ec43d987720f629f3d44b10094f8e2fb8d508463175411853db8a9617443a0c6690bf21cb610687be86a318cc344430d85220c340d3926106a21cb43a053cd89f6150a7bfc4231efd43e63d090f8a217442c34e53c98a4e239a9bdcc8b26f54e862e8855c86db178c1b642e9861e0ba23e7c3e10f9d35b683d880b0e8a1afc25585310d3a168c28d44bd891a2c0a1c2c641070912e676d84b9097a4e841618d6ca60f1cfc9838150972305245c853bb8292147a9d8c3f309f14e861878edb09723c0a9cbc5f713b14e2e2fb85330d39440e28f85210c3e440a9bec5f70a6a1a728dec14502e90e16148838523794dee0ad935d0a8605140bb5367a6ba051c2a1535d8a864de42a25341858e05f2997c6050c064dec32d532981d64fca751cfdf030d1f6e2fc87da837f3a8c0df51618cb6180c27d8d3c8bbb17742179161005d496e12f925b27454c3609e8126a2c30f5422b43298d764584194867889771e842a584baa60f05248b752f1a70a44c22d0c4a90b414bb68029146a3fb00749764455886611547de5113866241d433d45a18a5216668fe85990b42444c33a528987964a227c1c5eb1f051cb639682b687e30fc42c352ef8b9219d2976c067021d45ce2a59173228d4ba601f803908bd1cde1c4918e85cf)) (q (ReplayFast.packedGroup 6 0x1fac33c46d581660d3c1068635058a0dd4331861f0daa175429682a522261fc430a9271162e0fb45af84230f2a17bc5b846d5816618d416283750c3e2bc436a8f9b16bd1b56578834f041a0ab425485290cf21fe43f887fd0e361e347d386c10b120cc40a5829328ae26542eb874b209209c411780c7075207b40d686d50145205e94685039fce0a92162c2dd016618d428185ff16e22c5c40b8f37155e0b140928b51120e0d3c13b83791d6a3c341b58280920f129c059863516e2172430f87a31e662d7c29792a0902f140c2dd91908a07371c31a8f37155e0b140928816858b02cc30d8fd5058a0de402f8502902f18d45a884fd155e3cdc16e861b0236017c89383791e610b7605982dd0c7647ec40186bb054a17e41c0909f0c6a187c48387a3102e0dac1948a9f14de44d49038a7c865347ec40186bb054a1cfc1c0834f237212bc0a4832927b22b8a40bc9571312205c4c7490781660b7431d91fb10061aec2fc8381213e18d405982a504b218848ef8989084f14a492e42dd85ba18d40598b6d084e1fae296852915e21ae45af4427875e2dc20b0c3d302c10966310861f120d086e1d08604838f17d431e854d0a5212a433185c90436138433a92170fd601140e385050ff21fdc12c87b70f521b143df877d0f4215d4301842712ea4b8c9974907a4ae456c4b34817870e18f42d090370652200a16ec68f00be0b721d7c5f520a50b7630d863501662aa440b85f50cc6048c2c583af04ee172476c92171f6614b429482dd1d0d205e5298211024627c228bc6a7058a3bba281c34f1e190ca6294832889c318f42e4929a875f2aac1088a548437172440b92970ce908662fb85330d29071629893870a2d048e1c786a8816718d43198b3701662dcc02f8ee7155a2aa48bc40b38c6a18cc4868909166e188430d863b09c202cc8fd8b15100a1e840e2838b06c205641a2821914ae086c1878edb1f3a13ec0918b4e838b1a3c270863b22ba47ea059c6330c6a45245ae8b370a6618ec27083750bee442c57784a9084a4e2c401902d0a360524a2b899310161b0440287a1100e1dbc7f189071216188483b80b3232e09c435e838b14ae0c3c76d81c50a060eba8cbc6330c6a1a3c270837522922d7431d938b22bb20143d083930c6a18cc59b861f0cb6040427d915ca0ef11d42459076a2f3084452b5077a0ee2ab41b09178a0ef08348ee907704de21e44c95179a22a0d144c9820520ed3c16183830089c31a3c78284e0a2bb1f545a744e189c218d4319915d14ae4204556837b1e6945761bf8f3489c318d43198b3722922d742938aef0952138431d910f162a17dc29984250d2a200c816851b029245e4556837b1e71452630f87a289c318d43198b370bf218cc31a863b0c3e186c8a48b4f09fa45748ba869514ae1384402515d8a621e8c5ae51498c6618d45b58dc7155a0cac52b863b0c3e0dec80688050f4245248a5c3070e5e197a8a4c62120112a86403880521621e845504c238b8e308a857ca6f042228827d5c63b23b6417a79bca5904222aba799cb6b1e0b18cc3584c238c0a501c3e684c3251d2dae347805f0c364bfc31a863316d62c0c5808aff25fe3b9c7858a7896d72dac319861b1dce490435685e718463a967828b40984718cc87086351d4a308c5968b291e170d3c259901521ad308e2c5834f041a0de46118f371e1614441b588a9232e1b143a14ea58c42186c4f88a8f04ee12cc9ee863d0b921f345058ea524fd3c163198635166e171c30d92ff160617b43109241167a18f413b8ef124fe1f34183830f0f6a28ec3f68fab16493a963da8307271e205a5b5c61f0c3614742dc86ac94831a3c02f42dd8c7a17a4302927f0f9a1e7c3d08ea52296040416e8a2114824eac5244ab3954a2a445568ecf14e92a8631d914a952f18042404a8d881e0fe253fc277076929c68e1922a949740547744a1188364c924f8c41115192706188865c8823284453884110d722a82208c411152e27c45088a7109fa18fc22989c11ef60c443f08f73149629fc558d10f16d6017a525d01b0a5e017c9b38f049423104454b81010fd21ea455885cb1de127c655989f11496284255ac4dd1ead28464f88ab5155228449ee8ab0981f17244ce4aa987224c4a4f8c411152e191454689f123262a824f8ca8d0d7229c415287f11ee6104454b88c18c8a47ea28ac531215d10464f88ab50c7623046458aa10a662a3420884a9181e1452460ca7f11823e5c55047d7851a1f5a460c8c113e22ad45b58a7e918323044f88ab491832a345388aa914222304323837f201a200c35d82a508232acc2088ab0955329fc2a38ab515522dae24c8f329553151c55a8a711562172c5b54411a3f645244038805100642c43d0928f205a13ec27e906f152e29fc6e68a7104be2aa42ed863108224a2c0b18a10a293149c53884531382424e18891db23f53cce2a084fb0c764a448fd4e958d1e1ac25b5d06913e22ad45b58ab1155215ec1a485db0c7609dc1c091fb10161b041d4831106062702608cf7323f52dae5598c1116d60dd455889f1156a2acc8c1867498232a34607c52d0a5229c49d58aa096d72ac44f88ab51566230413b83810d6218ec8348eb52262411414083591fc22daa4f8c68f0ca227c43548a4b80be2a324f8c8c1072228444f88a71156226742e385c91552) (ReplayFast.packedGroup 6 0x3ff47ee87a509f61ddc3e784ee9ef3187c94984fb1fb93dc62f5863b0ff21fdc3f887a90f423dcc302865d073613aa12fc25f1e6f42b41524c1186fe48ea3c4c1690c7602cc60887890b9e3cdc8fd47899dea0b24298863b23f620143d081630c7647ec40287a1016641a43198a610f122d5277ac0b30c6641a45b24dc78c761a52608c2c90c7618cc77a8c11154a47ec1c085330a6220145418a9b0f42371c7f98a14982305a405983810bf2304277ac5f902d202cc1ba8fd5182330448348aa29b8f17e40b4863b201a201c40287b70f42436c2c08410982318ec29492ed20192dae1c492c087db1fa48b041698c7602cc31083ed1f4205a45b5834f06b641a48fd88030d76451c596852b14d2477c4b04b6b81663e8431d90d70d2b30443f8416982d245240598fa107da0b2431d8695157a2bf48fd852b25d90fb6059863307da3dc234ac53320d22cb21f6c0b30b9e22a42fc83810166173c31d9131213e4ee45b542c987da0b2405990010b9e17e4951834f0c761a5440186bb0b9e4a8c7c38b6b27720e547d54b6b951e2dac4bd421b8f52086a16dc1ed27a90b2631d8b6d0c3e0fb4059900110061aec89f91471ef20b2431d914105b629323c4c38b1fe50b6e8408dc715450b2680080b30592417c2f592731ef2421416d8faa8593187c1f6913f0592400431d914122ea13f45a342c9a00218ec05985cf1f663bd416491750c6a187c30d84fb0986131427787891acd391671c853d1c893bd680080b30b9e18ec31a861f0c360dfc1879175231613ec2618ef509dd4006800837f27ce46a2800c633200202cc8348a60a00340041bd91a9100a1e847d0863b016618cc30f865b02021cbc804d06916a940068408fd49fe7188430f8ff29fab02cc3199069156d3e8605986331ee341a45a04ab3a7e228ba3e1c58b083a17fc3e1912692934fc453047d5a1be3ff21f6cf711f4218ec33280b30c66187c3ea8ab302d64efc1f685f90d2a201c7ea89492002420451350018c7617e434a88072162152c12f9000929305ac9df908112914006332820727c62c6a7eac54b15aa4ea44be91d116052ace3ea8f711f4218cc559908114752ace7b88fa10c7602cc3198ab3144e293c3d8912b204e1e4452285f10bee1e8452e8581145d2ace84087d59ee23e8405986350c66187c8a48fd52002285453a8aa5156644ac27d87d5153540063198f71016645247ea837b200241a457b50018c761a6440390b104be478c5b24ff3a29640227ead1491ee218ec059854b0c662b545488b2f0ba2108c7dcc37b0d321d044034f718c3e1e8c7d0863b1ee23fcc7ea8fb914353f568408fd49fe73dc47ea8fa1210228ca7b8cfd51f4218ec8a08f712102287a7b8c63b0166173c7b84fd58166371c2e7863b1faa45045368f718a5a3dc27eaca891faa29a26e3c63b1b8d3f5631d8fb89f43452431d837f061e4edc7d04fb386fe462a782c3871e093e8631d8fa11f662b4c5968fb99fe62db27d9c0b30b9e18ec8a08b9115ce451c1e591f69f4318ec05986330c3e186c5b28b4115ee3b3c895902709f62d542f885f7231a13ba25ec4bd15a93e6e2e98fb89ef32a8482f4f718702462a79bc807100a200c85887a10d763abc8a34f3394e64eac54c4f05841a3dc2743c42127b5371e1a790d70fe23dcc5a94b6d8bf21a525b5c361042a1f1401e88e302c12d4e1bd86988b4b0dec2d24b51a00a1a6a5a7c37f166b40dc4f847fb8a523de435f87fa96670d3c05985cf21b9169634d86990b4a47d2271cb5309c52c5e10686c4962743542949108899f12a41e58527099d2bfe30f861b09f12b66070812b23992b06299904a955b162c7b441698c3e05a253ec6452325109e2ff86350c3e186c94983f30a12473c2134a4b8bd61a6a4c7c05f1f7925d625485292541243e0a4851a921b292c87e490b8ff2241e3d48ef08e3b198c2a585290d8a1fe48a3415f8952057a162c3ef224909667b9903e816702cc31a8259058a28d438e88dd951610fe47a843e8e3b18d412c80b3058a28d418788db0e3a25e246dd0011f0d1c7631a82590e3a2ce41c791448e3b096431a82c527e228d2162c63504b21c7454582c51dce2ce2162c38104b218d42fc863b120e2ca438e8a8b058a237446d80b3226240341a488030d7619d42958acf02c23e1c4bc490784b218d438e8a8b11ba236c8818b390702096431a80b30c4218ec2fc909f24ae25e238ec2c504b218d4059871d167222a61c3834f23d51c7612c8635041a0b1405988a91652151c1c88aff0e3a2dac554471d8cea1fc438e9241166522a645481490c3e50647e748a981660b143f5c34f20aa22a2162c63504b202cc2e48b3484b309643f88f7324620b122c0c61f2265109e2c38581224a07542ca432983863c1212cc61f0f46096216ec34f1f41096612c80b30c6a0ca41b582dc8653109c54f926913110b7612c80b3058a0a9431d82dd0c6a187c1948529228244d429886750b921fac8578ac115b204949d847eb8c6a481c5894329858a18ec059863506522a7a12cd3c104b105862f2816084b318d405982a5084e3e1c12c8988858b0b7416286d580be44e2162c6350daa017c79b82c501661fac5af852906c24f0c78f835b13291fae488890f10e1072e87681b503951b5616280b30c6a0e2c557834f0daa0524454907b0ffa))) (q (q (ReplayFast.packedGroup 6 0x17c55441c78c3618cc0b4809f02c6263c8a481610c6a017c0919139038e08441e48a4f0a5e28ba0e3c4fd0822071c5414161813e097c213816302d202cc30d81610a0a0ce422785cf00be1f5487d85b90bce088490b8c231e1618f44f8444f867218d4282858b02c2109c0b18169016618cc2ad84b30bde017c6118f668673058421381630c660ce413b855a867314140b0825f013e109c0b181690166186c2e7805f0faa09dc87d85b90443088419c8a13145a113c5264339842227c455185290671141604f87df02c512ce31e864114b9097e21381630966097c2b58a4284bf02cc0b1850504be17bc213861f27ba09dc50e92170a5244fc51f44b3813e0e3c282842702c6027c0b480b3228a017c353834921ae1fe43fe87a90d8212cc5219003130514160b1816900be18cc0b184270a0a291404f830f06fa0e3c28b456b84222a62282c5051489156e5308211156d14161088a9a8443173c7c081490fd608847994501808a1d3a227c20d0e39109e04f839105b7058c0b4805f0c361aa404f41d1869e3fd20b1c0b305b6173c0b0861f084e14042ad888d11162a2489f8a69151e12342f6844f0a0a4d843e6867712a21e7c3d0834927aa058c28e81a31416059c12a9235278e0744447455b8a020b6c05985cf069e19dc2828b2d05b60d3c05985cf0cee1fc428284270a96187c89f832915a514163fc87a909660b6a280c427084a0b6c05985cf0cc605842a585010bf62a3c25982770f9a1f2c90b879f0d760c7c29593d50cee3e1c1028a6903460d243e289508a03173c331854b069e19dc58b87f8884f0b6c0b0809f084e29e42a384ff951e12ee9ee8a0a884f0b6c04f80b3084e151c2e7834f276619dc24f8a38884f3c2c58043c9a2722ab2197c54b06521f2422742db8c660b6c51d809f07223a9216dc633016619045a08295861e171c13b85ef24fd07e630b851a838f18fc1f285f3250d06567c3904720d90586773809f82d2071c04f8ad7016618cc5a2819502c21fe40fc8b4282c30dac47788eb21ae0d3c0b08a92832b05a40e3897f02d2071c5a182070c6602cc0b481c704f6065404f8ad7168a0d6c2e790d70ff242c438d87a90ab6502c3028609078e02742f6848b08b610a4582419582d2071c5a1827b02d218cc0e38b45013e2b5c5a180b3032a2a4c1aa90d70ff21ea410585cf0c12122c43e41958b6a052e0ac8830813f027c3f186bb0a09027e05981690c66071c5a285cf0cc623b447482ad0c3e0cbc593863f0a02196c32e84ff0a0a1fe43f890b10f1a4e842ad82db07921e8c59891e7084614ac8b98519032a039c0b18a3d21022a4c1a7814b0d6a0a54031809f0e950cbe05981690c66071c5a285cf0cc6152c0b18505147a1fe43f887b7084e2c14210832f065249c44bf8a93040a0d7c7fc4427838e05a430f861b084e2cfc31e865b09f613bc1f084ba8a0b05a431981c7168a188487e8f7d1f0e14ac1a7897f1662495c54945018c7e140432d442782d2071c2c084270c8228f225dc5f50ae90cbe2a58f9a865319a495d421d8332087214bc5cf12e9088679b8ffc838f05a405986330c3e1c7c0e38b5902c6298a0e3c71f065205a4059861f04be071c3f186bb1542163489f93dd14a1071e059832904be1c7c0b4861f038e1fdc550858d227e058c52841c781660ca412f871f0b9e05a430f879f038e2a842c69147227e3abc3208a50838f02cc19485cf0f3e15749ce80370ad6097c38f866302d2152c30f87f90fe21e3411084bb0cba3abc0ca82db02c615ac059832904be1c7c2e7866302d2152c156861f110228a489f8a51052e28c48c481c714bd0a5e32d85050f5217b42128cdd265e1efc073832f052d08863f8878d0ff21ea4331860f0c7a190452f8a29231244fc5188a510bda109429486050f7e1464110814928ae252a2b5c1690e3e241c059832904be2b84523861f227e2d2c2b5858c8e3f02cc194890702d22ccc38f8b56966702cc19485cf02d218cc30f872f16662d647cf865b15721844106834f06f24ad433b4b598fd21f8c85886bb1ffa3e82599c0b306521c7e2e7890b01660ca412f81690c3e2a845998329920e05a405986330c42187c30d8b7916b2171c7d58abb0422299439781250bde0834778837904ee1f343e487a10e3e198419482689f5702cc319816916f2171c4838b591f563ece3e68ef09f5705a431987a11f3e058c5324f9f8c42187c30d872f024a0e2c8d28660920f02cc30f863302d23e7c08087e30d763e842e389070fd12cce30f82d902d202cc8a390d7069e2cca7d0cb7915f2163489f8b669f3f02cc7fe87ad0f020f2c0b486330c3e13f425391511fba149c8d741f383e60a1a7bcc61f0c36142c08e84f29deb2aec1088a64966714a489f8aa721022942550c58d0f462baa3efc5fd02d2186c3eac05f0d491ef67cf8fed081e1f7a164c63b059105a68a481688f131f5481b4777a7e228aa2c6c529228d144e1a7837b22610b269d3865a82d305a4599878882d30b2405986331dea14c480487890c3e05a439785f906f618ec948900c82d305a41648ef50a6612a43c493f10c7602cc3198a2f0eee289c8c485f9041a0e1c5308a5d201a171c55093b90f7a200c289858c8eef0b242998633145e05a425480b30a4e3de43bb8a5c8f9f0dfc96581628eef02cc0b4861f0c36) (ReplayFast.packedGroup 6 0x1bc43b283e6812703345fa80cd16b22e040678bf10126012401c808d203e037c02c8a5f020a13245cb86e9175e148c231847917f22fb428884dd0dea0452291cb8116b202f49624105819a2d645c080930222012401c808d203e16f4314862b0b5e18740828beb03062ebc07d852317f214440b9810b0d1a2f9c4ef8359165d04165ff810502e62e5a082c1110c5218ac07e907e8127012401c808d203e188c314862b0c3a2d5c5cf8339175e184c5fc810501261b8437b8bf50a2203bc090818514660ddc5f54105809200e4046901f16ae297c2648bf48147426437181050145038e07192e49bfb10048314bfb8aa2155c5fd91d52175371610190669a0f012c6834b81819a031c5c04d9989b203d261bcc31088e2e12614ca410d612e360678b8c984f16dc2de848101a52efe61a92e1185d297e6138a5f273215025d4c155177d2e9e095927a8ddf144426e86ee974730dc61584dd175121064208ba709aa135c5d14ba7985213745d34339809603c419c4a7b881e29ea6b6c0c7264d13d631186290096013c27a4d5b80d201ac2c04d5980924612683c0e9203d18562a985550c290ce62ab855500720ce2649c083014131f622380a498f70ad40814c238b7a16bc1208c229883038487b4c2791b6309a611c45724112f8e11591d6977f055c80f4b898b5e18743464b59818203345c44b57973e03a45cb4b3f8c0a40542b54b339dea2d1251eca93065628f2593c383138d2c1620e8b0184021602112cbbb044a2f0255ac34b15752ab61ac834f138d2a8602f897e94f7154c2aa84e707f11e2e2a985570f15297e2098fda948f1ea47f540a98b7a16bc0544a458b5e187434247198aa2154c2c58718946317a494e494b80be2d1238cd16f00be16bc518894b0c3a1a342a8855306de1c6251fc05f167128c68ab894b8d623102476cbe317822efc1d08bba91b715442a9858a9157017c5a14105801204122bbc63d223a15da44cc419211d1c664f48b3f12fe2d0c38c8b38911b01bc874838b20ae07d484083249073105c9ab47cf869e19ea219c61b0c3e149210cc06700d61434219804f009613ec44688391112252c10c88ab112a12b427c86550cb227c43e7885a9073236c219804f009213ec24188ed0a7a228444291212512226210cc8db129622ac2fb82190a66201481387a1110a197c22983111071252e027804900d201ac35788810b263da468784711eb510ce027804909f6229421988ed11121f1c9d5888d112a236c2949135115622044f884e11141241e7af8d0708d23d4a476c499090510ce452804f0092221421988ab11da2224241853d120e3d94296888c920f01240278889090614f40258907112a14ac2988d091b72390490988171119241e027804b1f2e2234448852d156a36e2476c8852062225431ac04900960c62219c8a511422214032806b0d1e18d4219888909461234476805f111923b602780491a0211c47a74433910227c44508885009e012427d8433112a14ac2704635910222844428065009e0124034806b0c6a222424184330a7a22542958f648c6b118c24684a30b263d8a219c4330c69236e31d863d115622044f8488f8bee4072440c5fd0c9e2ef23e3c06700d614323dcc40f0832120210dc5c90bd618ec39d821b072a0e5c93f421b8e7617242f5863b09d64edc10d88068e7717247b886768c1b00f498a4455881e001c273802b07e90bb663d8c93191a0bb40fa81d885d7081c2eb83810bf2199429584230f8e1fe43f887bf1ee618348c7416985d611540b488b90e764acc5aa853511d22c6a39dcb79124e248c81945258096013c27c416b893211620b4c45505d61cec440838b14c6249c0b589230a4a05a4502830911b6495c4cd4169924e05ac49181688e7711543f9845507160dd439d87f11ee622e43dc903f14851ee6322918e8e771ee429a88b90e751ee64748b07158a0a94580473b960e2b741528b2288ab0bac55c92c3150214d46cc42eb8ed20e3c347888f0ed20e3c0ad82eb1532493c7c042eb8ed20e3c89c89f106ea0e4450984551502073432584270f721edc39d87e9061e3b6c26b82ea88ab1da41c78a8f1482056c22a48e982ca0692447c05f151d220655c892712464aba43ec08318f920c622387df88da1b6a3a7c3a5073e3c323a5c04f269916d62e085b525d11c967888d5b098e3c6238fc37b24c11b0e97e86c321d509a62fa82688e3b19146b646b584e23ad2353c52b21f919f617e8181060118d630084888c6702746e24615881a0fe2213c649084d184e3378dfd0a45183e25386450c3118260eb938285cf192c17345f3a4c23e4482c45a58a96498a054c0a908bd164633486770ff21fc47038b168b1b184c30686150cf9160e1a584ae8b03154c2a8859084b309643f8457984160d541bd8fe48ad7172433b45178d7e20243cb907b0b4914162c38583077e4eb2134c38321a6073485e8268889f07d48f444278be615e2208c4ab24050f261be93648673023c01742db8cde1c9212fc6170c1e0d3c110c37b270a4bc49c48676838f1fc433b41b3813e00f401d82d282d33db44184163a0ea0ae20b0c5df036502ce6ac84c91e1d027e0b1809f02d2186c4c780b302c605840e39149013e05a416d838f00be44e408087e30d76163486b834f13e22a8c7a88a7a838f058c04f8169038e)) (q (ReplayFast.packedGroup 6 0x5ac48e82771d2a05ac3028355105e18ec0b5891d0bf241a488891fb1212213c403809f0f5215c21aac16b00de01c4a2a835511460d7c427832506223a6a302c06d00e20a1a2b8c5710b8a18122c1c4471d6d117e14784ae88b70dbc379442d851e18ec2c143558c760d240b584af051e0dac42742798992394a0b5c81106aa05ac1b082d482d71c6443685eb02d600e401f827908b105ae436871906aa1cf4406816b1106200a0b5c71906aa1cf42168821203605ac40d442d86aa22344084355902221b42e4835516ae10b45ac8814885b1c6443685c9106e20ec445845f0692116c216842911262c04443445b90da1c6422f83490ad61fe43d485c90bca00e401f845b09163ba222fc5e5007200f401f845e906f1c642f2881116ae21b42e48039007a00fc41b90dd0692117e12a845e90770d4c86e4355902221b42e485eb04e62d5c80b83549023204443685c9107622a442c483b907621b2408c71910da1cf442e8811107709dc41d485d90da09cc2e485eb202e3e1a41dc71910da17242f58039007e40fc40387a91dfe181a39ec06d007200f403885e5042a0a1c1284719870221b42e485eb0e3220ec39e863b09d644c440183490d760b543538b7f11ad1cf639e883b8e3221b42e485eb0c7613ac89888030692250c41d473d90c221b238cc86d0e321cf442e8861a3060a9239ec73d10da17ac01d80391f0642141a4852d0a52218445947198e7a21b401d8039115a218c38c8f8310d20d24430c16502f51c6643685c90bd6005c29590310e3240ec960886110ce4814437486990da17ac43488d70a5a42124a1c86d11071aec91c473d90da220c4a1873d16d621624a1c86d0b9222a2441c86d0b9222a4441886d1286222a5abc86d0b9217ac16a834916ad220e43685c911060e1c8f591ab069220ee16a883a97031aec2b54b7f869201b401d803900e205ec143816528aa474a5bdc21527d12d6684b90dc96af0e0431d913096270dac379486d90da2382580c5331625229e3f88f73112f18ec8c7486d9b8e17e4036803f00e218ec15288bb050e3e1c41593d3209e23f426d889c90830d6489847e789f635323f2c09f2195140e28187b08f7f14a42ea91090f611e9e2f586048f173af42228c888ecb17ac810475780862e9a3a3d013254d0d567c9867706aa20da38cc4230a56448a388c043220d1bd62e4867a8de70b549e846ed9bb20ad470246e9861e0c4441a46e79c56229c69446e187ca3fba359c87b0422228a349c8970836228a348c86d083621ea318c5cf0bae209a30ec1a70a4e0f2c7344549a22e198216dc659013e0a6416d416b807200fc0b545238b9240ea26dc37b07b1106e31887e688170dbc16a43e78e8e498216ac09f05320b521ecc529069e0ce680690050cf1089606b8224865b102c1ec4225881a11e42514105a48e1b9c119409382ea05dc12580ae8117174493a408981123d042348f3c811311c42368f3a80b3016400a80bd020a022c0498bc5018a2e1c0448bca8353273429489c881270054049808b80b204140b680150c5616fc0b983450b5e18743468bc914be2eec06180d1170e2f14045810b0352130c5e3853d179906a65e085bf0b5e06a41278bb9044a24d44be835312a106a683c8bca820b016401c8015020a06a45dd80c3170e01245d441a9802a06a4196410580b20054314862b01f6022c5c380c5018604145e2432d970e03140498bc48353016401c86290c5601240458ba901f5022e01c85570aaa356202cc0590352022a186c5bd0b5e117a0d4c0c9002a04165dd809383522f2a045c059019600545e2405996fe00560638093002a2e0c0d48b84802b024c06780bd14be0f1c00a8b8d18460124046878b182a2f6c02c830d020a0614045430d8aae15448ea8bd314be0f1c2de85af0dd22e64969821f08ae02ba082c0cf002a024c6188b8d009200e4046901f017a18a4315808901f5022e1cc8c208113080401c86230c52154c2aa8c2726763efc0a284f280b3033c00a8a5f0aae024c2a891d517a630c45c6878b17b6012401c808d203e037c1e38c2300b2154c384870f0dca02245d2924505b20b843f28c048113305401c8d0718f62e6202ec05900ba041200ac093035203045c7801500b711e40284015812600540b880490dd20ce40d485570aa2475402c8bad17ae30f45ce8c1d185e137415a830c802b023405e8015017501462a9855526b5005600a80490072023480f80df01261e2c0d485570aa24754028805900ba016c52f80370c4616dc2a4846308f230f46178bad17be2edc5eb8b7b0766341c0c28193173a1ab461287190d221a4c20d81030dc21b943b086f70d661c3c1f3808b01123edc26d85310f7e03bc196875688372e742ab855123aa2f5c15a8bab0f4e30720d4c41b16010056049808d009200e480f86290c56044407d81730aae15448ea80df0a461e2c02c805d017a297c05d846308f200545ee8bd907661374082c10502290056314862b022203ec06f809300b202f40d490ff02262104170801503fe302c26e8c028353024c02e805b0de61bb437887110df21d9437a8b57185a2f3c6098511032603bc1a6834b03512d5e0888a5f07660f9c26e8841187a106458046f594be2ed498b8bb28c2700341e64523817a02ec088805900ba297c2318479174630ac08a83b3020b) (ReplayFast.packedGroup 6 0x10ee04d843a8f173d749d1475f878612dc1e084808e8b152c3eb473d96a215aa398c5fd03b51c66009841920f91c5e2ea890c893f011c24f40a3818e028a37dc0c7273d140601a85008de71a3c3ea46e98bd61f4a0e2c64503890ba632082e88dab199c58b45058b721412362c68f0da90e0e2e886fa85cf0e0c17341038256040a003c40f000d043604f810c8d67027c9294693813e499a167c09f059d0b4604f82d08c6f027c31b4691813e4462318c6670d8918161b5943687a70dac1e945d98c764eda2dac37f27ad15c604f92848a330ee4917410381c2040a24fc0cf1bf9121e70f839d1dc9116e35d873f051e49342cf833084b3096487e42218c8a0882205c4c901c204ac3af42fb98e238dc2228e2a85db176c18142d586c615ea169c13b0272197a141cdaf08d236ca139c04f009238e466284691c65099e3d892771ff9098e04f82d284b7004c508425389ba4c9a118c3b307fe0f420d9c3b309924c620ccc2fb23420bfa0bdc0c7265905ae2028f3e80e700cc0188c4e80e31b0c59c406f80de38941cd8e1480df0e9c38b406d8e8a41ec35f87fd0a32167433d403f8bc609341298199037900f6009804b2155001e273800700560fe201dcf2b192a111479240398a52442447f40198fc61aec3534017a1a641d47be4013802e006400980391626205200bc013162600ec00b8013007a00fc2e284870c6100ee00b8379069e083400986770fee1fc43d08fa706620a2c30893e1036500e601c8379007500e600b80190072227201dc01304e2005c1ad85d70076099c33b88730ffa0a643608ceb036500ee00b80398bde4a7200cc7e50025005e009809f007600f4864817b1146005c35988e4802f0de4009829903660c1c0bd82d50692027c00c882f04e224742f780170ae248dc1d44019802605ec01f9165123a005e13b817b02d601b403880730b2a0a1c76c805f11c9004e0368071050e004c205816b00de006445d8017105609c4192849e803301b40388287081605ec0b5806f04ee106c19288e50622017c74d401780da01c41438039007a17942da82508027005c22d801302d6017c462401780da00e401f8071002e0064143878a8033116c00982771199005e22d8013119a09dc0368071050e116c0368073087a128c76540138462176410384210c0a102c0bd8013091a2474331835d1f261fe43fe87310d82244c9208375062245a2009c06d00e20064141807308b610f425180130176102c01c825b04e61bcc11380171891096e2ec820700da01c400c82830bf61084039845b087a128c205817b007600f45f98d3f1ca22fbc15a831f1aa21f2c3fc86070cee2472118c01902f620ac348882e802f00ec01c8017007a315463a8c810566098412e82ec803308c412d837504c601b4039845b087a128c3028013017600e400c803f24820fdc04484451896119c623426386ea181422d8017003201c4039846d08d2099492081db07ee3a0a12dc6e90e3108c60bd86e9123a175420586630bf601b4039845b087a128c3028013017601bc01d80710de6098c6538b8b0d260acc87e8cdf0ff21fc41188329050e0c6c44e8cd5071a096c67442638dd205ec48e85d50816198c036807308b610f4251871906ea0984131873d24e21fc492686a7113a1fcc47e473d80da01c41438bee8e3305ec48e85d50c0a102c8d58d1311391bce0bd891d0baa198c2fd806d00e6116c21e84a30c0a004c05d8039007a00fc5e88e67199631d422490fd0ff21fc4118832904c622741c78e628dd301b4039845b087a128c30280130176005c01e8071091a1ba45e88bd519961bcc73192fb1c8e0a1c12e8e508de7172c1308263076a49c43e446e98dd201b401d8071050e09dc69f46e9881601b403882b30dd20a1c13b8e908dd301bc03883248d2312342e5806d00e6116c21e84a3081600ec01e803f0d2219dc33a86e90892399c15a8d648dd300ec01c803d18aa0ad463a4693807200fc677844918911a4624685cb0bf64a5222dc45b0c0b05ac205817b1252106c491445b8c0a09dc22d460588b609bc01c803d0c0a09c4415824d0d22102c0bd891d007200f48d585c50baa09442da88ba8c0b0df4302469186ca227222dc40b02f601bc0368071050e116c48e8547063621ec184837d1d160e3c9c988a28c0b151c439445b881601b4038828702d601bc192845b093f0c4474d805f11c1116e205841b893e48e2205c17b02d6215442788490b9217bc13b840b0a8e20d4374864124fd102e41e801300da02ec424827700e20a1c0b58855003201cc2058cdb22723b5c23883f71d81102e0b5805f107d0ade14792fd23020ada1afceab191208ac72b432f8b8e0cba1aac3111e0d09a61068268811302246778cf108ce33b20bdc16b02f61abc02f88ea82f72c6485b807100de245c192841b02f6211c413831104e23a6a0bdcb19216e245c20d807100e605ec40682710b2a3b620bdcb19216e01c40378917064a05ec188882b04ee3a6a0bdc03d21a105ae1aa816b06be116c0bd435f82d601b4038828706aa00f4811882b22220d7c424416b80da01c41438355083605ac01e906908161a4c811882722220d7c423440ba0d20d5420d816b27e216a4348840b108d0d7e1b186f282f718ec01d8039113a21241c3828f08be463c1a488030e7e3fc40a4817a86ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c96b8d8a814700cc3ab80a3056636946598c6126aa010485240a38eae00cc62f8caf1b12111c02080a300c52ea60208cac974f032c05f8d00909f00cc964484798a632946b38083257111165d281090dca2e9c2228deb1af6213c70644458eba1b4c202934f088a211a5d3cd771c12213c6f44b17819e2c5a1e2c3fb07892e9609a8133025635d21e8c40507a12e365c68d3e9747326c6498d00973f4b74050808319e51b2e6bb8c6d0d963302309cd37074634e206ac04901a91116222861326612e6698480ae972f380c75583a31d352e367488d97109e39d25c5cb8b018e033c6404b8b98d2032c6fc49ff93fe32f405f8c68818b2e2c5c680cb018a310a5c6cc6f017e330a5c5c0c7019e03046244b7f96fe34da5c4ce91073a3ab25c3ce99073a3aca5c1cd91073a364a5bfc39d1a752d666a08d3f18a234746518d4316af111c9914b5198ba35f44188d7e967f04e40968d148ec713743b14b279a32350469f8ca32446350a58bc0c11a012c4e8f991ed19a929c60c380f3031503e620980f89423063c4ffc0c7018231124cacdbb1a32372c6b891ed2655264e74d8e03073a3ad207cc0db01f126466a78c8d19be1b2c6d0498984de43c41d283a11c29030e0618cc2930b164c44080808f0b03943c249818046049a079c66d24921a84079497998c631f46db4153819a35ac68b8c591a6a111c4ad81530df525be6b4932b1b69259e695839f1ac1256e11380a492af010465a494581860324621411781c2045a4a1c13313fe04223eac0430fa91b2e04186ca81f34c2407c493b8aae16bc315918704c524a61cb8e0492470e8470c40f181e2049a48ecd271a4a14f4696491398b6315429e8c56921b0e9477149098ca60a6417e48ff9a561d5c6c048fd88864bd2475ce111bfe0e8470d48e5847e50e2470c1ed03de394a466c8cd11c2079c73e48e19d3223360f481ef1ced231673f81e71d3504fe177813e908f319c0f48c6a8e9705043a5454986b20c442a486768fa7079c0f78d8c8d9729c4050435f826a1b2a114c35f04521f4a239c20d12b50f8e1f1847289bf12ac26f905c8e8b1d1440147758aa2177c2e145bb8b8216ec61d475b8092211a000c443080a032c24a87750ee61d6c84c800126091e1e09d8786879f10141e784949167038487f4221851e0d2c11048ada20a25ea446c09f22bd20f687681f7111920a629887b08fe738a42248c6e8f57330c6f5825d1bf102de05b883c81ab0354040477b8bd64e5a24ec04d03ee020224dc77b251912262f586452215104624e849b01010f662d985ad0092013c24443b5a3321eac7c6407193d225fc0388a92867300ac01682aa85b70b6c1ba88c5132a0ce44a2830f0bb226421a3c09f05360d8c88f433985b60ce41c5895686730b6c4628995132218ec8fd88070f523f8c2fc833912f2441449d809f06ea0dbc229868d12ce16b42d985c507690ce646289950c7625e44c982db06ea23144ca85f907b20ce4456898885b70b6c4c988291166255c46682a1068e26244bc88c5132a14a4208434782ca1fcc1a348b385b6264c45988c5132a235e1a7837b0cf21fc42fc820d0d2d22ce16d899311662624294897891670b6c4c98979115b14b435c896685b70b6c1b4836f12ae24ec4628995220a25e216dc8c5132a0b6c4b3897908a624ec466910511650b6e46688c5132a25e431d82db131222b4462899506f622ce8da8956915b149c46688c5132a478c7848531115a22cc4c042db92f2233446b8829107e255c5c488c5132a264488284eb1276201416d87a10202260246bc829107e0de44ab48cd932223144ca89450c8e0dfc9f3900e918b233434788c4919b44e44c8858b050209dc76c48c580be25e219ac20d070e0cd245dc28f06960cc2459ce9f12ad22b61a78993069624ec229896706f60c0c4c885ad0b66171427585eb100e3f8c3d483b584ee3ba48ee83b5091602c4242896e8f271abc48b441188223a7c4c0465da4d61e4a2aec79f0f42157432e88a383460c1c16747cf8d121a2c31091c6888317ac105827b06f60d3497c83dd24321f2422045b586fe191c1a782910b6a4e143f887ce8c1f0a3c307489d8be20ce244cc37b201a3e448e0489387122c9a126c1ff03f60932446c883059e0a740ec488b80620324831445b86a6116a443c0e5029d220e14c82ce8c2f0e4c0c443338c2e0cca1eec20b0bd609ec91f940a865b0cb41ee8eeb09dd21ee8d38cdc90e716b4352486d86f221b2438c27710df172459f486d869e1642434c34f1d61219e2e4890b0cf5218e333919e84ab02b412a913690c3036c251485d8b4e150219cc34f06f60ce242cc6bb0cf1215607693f28007002400180c5258d213e1708bc290934b4c15a870f0dca040a009c0131751211e00988988e97004c3a5483f802640ca41ec0131f1d0fc600983f08bbb004c2ee42a380260a8a41dc01310e120de0098dfa906b004c7cc482f80263ec2415c0131309209e00993ca82cf004c0b3482180263f1a343c0130d0d0a7e009829e9037004c845481580263eb2408c0132391203600990248fe7004c7b64435802610d2217c013085d0fae00983ea8fcb004c80f47d780263f0a017c013005d020600980808fab04c46cc45838faa160c76284451d71160e22485828fab3214640844318fd1f4e64882271cc1) (ReplayFast.packedGroup 6 0x15cc99a824504824b9c29e93af22c6187c31080fb00ae34c410f868f030e025c23e8463086a0644082818f01c61bfc0308761026a0fa41d98e5b03d607b47464135826a07ac0f68e8e826b36147328d33267e39aa082c0cf019a2642071c18f0dfe1c0438287990e1606ac082849f01c6010c6c241059cde361c3b18e6c81c7127c9a78e6480af10742868141028a01ec8d8866d0b2617f42e193af22c6187c31080fb25ce156409493350a7a13ec9208881043e1a3c0c3809708fa118c21a819101c604d408281b300ae0cf41d983cf08862384707433d9bea07ac6ee41059b8237847068105123906ce23186c5092504d66918dbf1c1604146ef40e3808e010c6bc40579c4e34c483180630f3a1c2c3ac8bd70356378c68d8de10366377a022cc03015a300c125823b048a0904357853d0cda0dac0b983bb1dd618dc071869f0d42193c32985c31816015c022807d02822e1c59340459a6214340ce807f07fa0cf4093802903ba04d45898045268a04cc3aa4045808e011474241359a5638fc7108e131c5e370c71a813511f90cf66988bce81c70eec7758d310d5e18dc973853d0cda2e0c35180f30b86305403e8129028e015c59383f915e615f423e833d0d1e1b145e080e287f31a3c589818f0dfe1c143cc809708c610c45ea83f902d6127c3838f3f08863d52593c53d0d1e2c9c579857d08fa085a593cb27042e11f41fd4c159a6214f4286819d07fa4afc02b8bcf932a2c9c589818f0e062f3c3644b27932a34ac71d8e3f164e38ba5c1c53d0d1e4bfc92080d3042e2e0c0a38b869707143495f8b8287774b9c29e866d0ade105499983d70a1a0eec0a08775152e1a8c8594c039806107460a4c038d5e300c31b85df013e14f40ba81451fbe043c286819d005201fc1fe8415257e15bc11e80c50312091c3ab818f0e06307497d8c21919a2cfc3644c1d806e00c464c4c15a37a14322c9c41d0b26304e03d850c9807300c350836b02ea3f7c0c44c038cda300a605c147180b4f1498f4c0386d621540ba4bffa08a46fc2864bf9828203c21fad12915e6497c1fa802d03b12eee0cb8730932334fc7488e51020a372a02bc99100ae3a625dcc613074e0e946a440d584020352491cbbb124524365dc890c97e73f3c0934b5798b235bc6b58ca916ae35a2123ce4318e638ec71f82471c692fc62d6926e97df0e3c0c64bed9f9e03c25d2d1290af926564ca8ba497a3103c1fd4bb5846e459a079c14101e5085e6e18e3b1c7e331c9118e42812f1a8c33681870176085c04b4b838b162e1a5bfcb8f187a2edc61c922318612c9e2218e3525ea370a2bec66d24be2bcc5da857c950b179422e484f9f9e16c485a47df9c5e38fc6398e43198e38ec22187de8dbb2e0c9958754878b393474482b31a710926124935086bf16cc542419987220662151d2410282012c07886531ed6151c17e82a30b7218b487183c4800747b417988cd1a56384c43e8033026a0d7c031884f0d92002484c82b10dba02840018c4302e232fa001c0092606000c2368e328ddb1bb468d8d1f055e34823aacb2716fd0cee2e492950ad50bce023804500823342123cd81088e1d520cdc66d0d421544317819b0d460cec1b98237048e4c2c3ba92b705e622044088504978b00cc01b803118a5155e99c92290aad03460ac815506e606c401740c581a203125d5c16b1e9a0ffc7a14957808e255a5d2cba51a2204bc68f4b87970e2ea61cf83a71dd92e2e796839f1d911d5626e87549323015c5e24757825a04e46d446cb81a226544c8818f0e021b8c3658bd11a7d1b2e91593731b0d111636987670b06029424a840518fd054e4ca8baf031e1bfc38087050db21b8c9a78847245604246cf82b31b05028e4ca80a302a62d62051c0d10146250a068c0cd171503165c580d1019231ba005cba9018a1b2c222922b0eae2eac372840500161c3c70692471bc12fae2c18df918d237fc3ef8cbc97a30e9c13d89909253120c2078bd0873b0dcc5f5839d073e0e6c494439d86e62f4c1ce83991d112fae1b9941f04ee4ff48e98e9c96a335ec5a88cac82d710040b541998ca606625f3c1ef03ce379a5efc0fb0fc92f761c8818c97b7151c0694bd9819e010c096934f26852f566ea8f6317aa3d823b1c5390a76144426e8dd2892703442498df51ae637fc3b18df697af38b47158dbd17ab144429c4bd39be237bc8e993fc975f010c5d74bc1874e2f0477e41f183e2384a5ddcbbb1dba0e9474848ff9c623f4447f49239bf2248c7064bd18c021214241843107f12ece6988b3f12de033c0c787030e0a1b2424f816a967f010c5d94b13819a033c764433d819a2c4a061c0c3162509f65e6827d16250aae19e839105552c9e1d3839f1a9526560998b3e81c72c9c0718994867719b4350833b0c5d2f365e68e3a81870344061405783d607bc02b8e5c978f2f1c7644bc580ae2f125e7c047008636c25e6c8ff080238d22abc5570c5d015e0f1805711992f1e2028eba978b07b472a4bc197823552486c90d1d312f0670980cf265636a25ddc3a3074e3a825dcc1f107463aa25dac3bf07e92ece02380451b1d2ebe022804119612ea60218ba897574714632487d891638c420092251c691bb637682b10566376a051c0a3091e2eac1598c8f10fa338a5d5cc7710fa3332051c0a317564c6c6d44bab83da)) (q (ReplayFast.packedGroup 6 0x4284009859324820dd432785fd266a2654071841d0b2a023c00092e705121f1c357853d0d1e05540ac815717ba015c03981710bba00b498e8587038643b441e805f04ee20045e98935026a184a02bc15702b205542ca86af02fa0dcc156805708b217742b3806080af028c06186e304ee1c045088bea808b2d5c02f89428027023c00092e701c60a243e3853d0cda025c009815902ae06345ee86a118160fd40ef805700e605c4486804480af26540c686a10d5e03140be8373055a015c0c787010dc6030e347805f021209dc5ac408fa0e605d2022c0c3020a011410e845080af265446680570f5501ce04780ae80af0314039805681ef061c0de818a81e72eec13140ed871e25cc0c58189017605044c040998b5e16f422b400b873637c2000c00b015a0002001c62b0c522f7a000c00b000219b43e3853d0d5e000c0a2819d02da03cc30084810b6616f404c863701ee1a845ff885501da450c21a4099801614f4001814501e618040cd850d083a00043368099121a05aa079c003028a143420e800b02da14f4000868f01ee1a8c069821701e60514286841d01c63fec48640f7831606245ed809181d24c32029cfdf20e5000e29e80e30f8e002c00080030c02014c20e859323621604327924102ee03dc7fd809081f70d3c4dc4091a46a060c2424053801614f4001819b0c021a3c02f86af0f8e000427d80530c6e404404886a117fe054c0bb40918c021a3c02f86af24824bfc8438f6b0c4e453c16881ea80a7180407187c725ce19b42a885df00a60264048892303661214241892923da03ec1f584310e9623fc0d8802f1772037c97241b3830605da001c68f00be1abc29e80e30f8e002c00084fb0006107499a85932362160432785fd248205dc07b8149059a3fec4919235097a402c2e485490fd626e2001c1b30d46000c079cfcf1815000e00581b301a61abc00186371dd614f407180011ff623b4491890d01e647b408241b38006076c0d941eba1c207ac87289e714762c94900878a83d715244d281d11371076e34786af00be000427d830718163e240ed8a91166e2b541978b0283b72b9433041b381c6002c0008ffb03232e1c0b5c1f11c01000e071800b0cda041c7f4816b03221a8c04c80d30005064600580d3032105ae2ef8af3174a4ccc11c856e80072f440b580010bbe05dc29e89230d421a3c02f80e3043e093c7e5890d000505ae5e8800b0aa219b435180010a7a248c347805f01c61f1c0d8824903b6059c07d90ef02d606cc0dec141249106ce17988cd124647b44ca827d268a00cc5dc419181c6041c7f4800b000206440bb419b828e302c0ce8bdb090503de3368565049206c40db80f7101a0aac3174099a70208d46a280fb0ee9011646689951a56030c3d5887d0dda00cc02240538cda1ab430d809900a5064604780e302aa06340a08bf30a1a10547fd811317764dba0a9c66d11da03dc0c18485125216cc91a843524be450c16b4135878a0ad41588e4a82270a8c0c640999dd603ec8e5400b80024b9c071800b0a7a02640a2819d0a1a10740bc8bed048e044c5ff890c82270514075810f17fe181204cc00102f9015e43e80459a5636040218c4080170a1c5f840018d1e002c2aa85530b7a2a342c980010a7a2a5c0b880d316fd0006005800102de14f407191f117962e1461c8c37176e226c60640018016154c2aa8a8d14be14f45ce8c3d170a30e46188c2f08ce0002005c04502de05c43e3804525ce14f40058459082a14340a08bff08b22a1421583db0bca510c921866d04a215a40d8842f01ee1a84859400b97fe011402b859301c646c420e92e7130a050409493350a7a031435792410146177c33685fd0132156410f868f02aa056c7e781830226094410993ef104e0ec4005818f0dfe1c0436c86e30eb2017c36583d102a6211c91587d31b29002e0628b5117d62f9c3d5800b080a12442478cc10db631b2005cbaf178a018c84c800b1a52313c9aa8ca08017017c0054113a2ca19b42b28bb50786066a051d2410bfa193c99983d70e46161a02bcbff00ad026e021895680af015c1b580e3008a05540ab809b028249240788bed064a213c5dd82a28137011404d805701c64b9c29e866d012e2ed47e7811301464902089c53d018a4b9c04b8fcf18160414071821f026a118c3dc8485152e060c7e0811317522e22089c8cd018a26540c7870121321bfc3758705088a25e44b380e117b2044c77b82df1e5104d629e92e7012e3f3c60580e317a22654082868f03be233402f8bb2813701141b5853d018a015c5e2809b06bd04166958e3f11fe1324717409b8b72038c3e3853d1f9e2fe46058933132a1a3c357815b0b723f3c082818f0e0605541e185c10b6619b47da809b0c6e155c0de86a1005a063421d847f1756308204dc5b91f9e3ed40c7870301361abc34780d1077e30840b5805f12dd041602f88fe81f710549d74057882a015c0a0850c81c701fc60940a3830612141fa40978d4618048594061853a098a02bc53d018a4b9c20a8eeb266644ec1eb93af0a1a01ec0a38057152e009c5798107043e1a3c0cc83650672018411b80bb00be028c36540618bbe19b412887750ad21a7c31740578d1e3f4402f8bcc808b300c0568045083a143403d91b10ab2164c9208c03047619b412585fd0b8605040a281291102) (ReplayFast.packedGroup 6 0xba40e843fd8a9a198c2e4863d0ad61fe43db87a90aea180c232872c87f33e9c1bc8be90651075e0eb8504846f152c11b42e99c7a23d4269873505d10cce199858887eb138c21343c986120f221f8cef90c050fbe78d8dab09ae3c821f5c38724fa0cd21f4c30f05cd0f56212878e87a3193414887d8879f0dec5c9869a878b121c78642f391d60bcc77083a71d4d07be0f481ef1cf102fe07580bf19910f0e209913a877f105c24e42f3874a0e8c74b400b85e6385c0058e0487771d3c75583991d69054e0a986df23dd02ce39280b3098613146ab43b189561094952439d80f23c721cdc09f24c90e5e1088a5c86bf4fc4513433d8bd6409a19cc5eb1f46146a197c28f069640aa17ec3a30732468c32f42fb92fa0d3454842f58bae15e2179c2f3072e0e546f742f3a83e0e846f942e5884a1e3c9c542df818230cc8f742d786f61862168d3f104222d0a166cab90656298a155d3f1143d0a8e52f83c7015a0c3214fc63b06f60a3c87c8f7a822b36e47208dd7193a04b4072817b212a045213eca5f07fe30ba13ac30f0622268a131c7fb1ede168c401869a84a341ec7e2424f824a0e4a124caa321a62932123c0b11d99090656685d521b908e61bc82b8846f3fdc2e786d50ff1087633c87f10f1a3dcc3a942178b8e49fa0e0c45d085607020f8c65909f218b433e818683db422445941eb8dfe1c043759099243e04520f0c0e521fd077e2f5873c83b70dac64140f7a2d603da064c0c912b50766293849a83971a3c4c741bd8b9611020d9c6510de5045e095811682bf17440af41b1836e072a0cfd0b90945066e32a83f0833344ec99984f880df01bc4c94191881e0fda0a9c087110d04d69f88a488253403c80987a681db0bec07687f28227033c0608cfc81ef43b40f0829d059d03462e385cd05b503160b98060805f2af455f8529158d0006000802f028a4d72061c51f0a42189483840b98d121a2c30d88728147061c04dc4190269024e07b8f4a811f2a0c1a589da805f00bc0a0937902a5023620e8fe0805f00bc04680930872023a049c14700022aa4602408f800201840178171011a00040178187221e034a046c001005e19b4047809b01a602349048fbd2622180431181830a8a024c0bb84770171026e000802f030e05c45ff936700c1023e06d8544805f00bc0a080c526f2030a017cbff000203140ba81572272164c0be85450942126405d80a317a2122c0aa8159155213ec0c887c701c64d749b381df0252044c04d8875106a0f541b980d1011e00ba0c8c0330062244a0b5c41925ce128a0a9c0010a89031600092e722722ffc2a28419094605d4988818326f22aa407181df08c604a498f80a3018a063c37f86d9257a4c8413b8c88826b035c25141138146162c062818f0dfe343c64f8f5b1ed21b640894123871e048c35586272375044e2389320821317249af856a8147028c4ff4105884600e204dc8cd013603149a28f4907fe3d6a07bc47119f503ce85e91dc81db111c2218c6c81d703040638c4c818b380c664825d1bd9030e99b8458817308ec2e140a3819a2512047c5e504260942040c309272101ce1d18f0280c326245cb40579daa351c2648ebc808b0b945e14013a0ca053a001c2770c15000629e8045028a000c075810f02b605bc00985470002015c0c192410502164c6058190808b4b9c00180130c0200040228061030650a4039406180020114001818302b605640aa86af002605f41b9853d00af027c3008483090a24a402783c310423eea022c00302b21abc00985470c02000435680e325ce302c3138289008a05c4168839c808b000400992e701c60a2429e854700062fe460592410b261a3c062805f04ee1b7470040038a7a000400980570c02018490484290902204c009800100ae180403092090852120417c80010026015c0bb860100c2482421487b9090202e402486af0a8e0624350838f06e6027c0718c0b0006011413187c30ac2159c22b4003932a027c1568189071e1a84300842909020a0421e854708c619b4316829d053e000c0ec83b907de3f2413b8e01171a2f1c383406184ea061a02bc53d0026151c0ba80910d5e00040d281790c0219b40c38189009202e4350838f06e6027c08582bf0fca1d7c31740458cda098c49990f28007061c02480b9000618bc0cf85c28027004c022816d01a6061c07480f6808b4b9c009814501c61f1c0408415083a0004144853d008a03ac0b78057249205fc0308b8b04ee4a647698cd91062321a030ce1d1c460e5c5f540578026051402292e702ae05bc07187c70102105420e912907fa067400082890a7a025c7e78c0b01763074062809b03be233402b81f117d5015e3ab9344808b000497380e305121f1c00981450102105420e853d183a1abc89483fd033a03b40bc91f106e6042c15f80f7008a4c345f992490ca60bf405d80250e6101160628199048e077c3ab8b3f119a4d12009c04501a6004c022817f02e9011607187c725ce004c0a08081082a107429e8001008a015c0788bed00e616c42af405782821abc076818b02ee47941b9809f127629c2022c0e30f8e4b9c00981410102105420e8001051214f434780c500ae3fa415680450fbd015e07187c725ce004c0a08081082a1abc000817502b2055c0be80f117da0604089837305ea03ca009d2e7011e))) (q (q (ReplayFast.packedGroup 6 0x117c4e88645201e20143d081011391117e1b6834b0c8a117a2d8c38108c20b24539436d86da2b841c0859315be0db45708add0bd613ac40387a90b62272c919902112c516c656e836d15c216be27588050f42168e31d89c08b27168c33985928b470db457085af143a414484083650b4516be1b68ae10c8e16c44e583590b5e0c243f789628b630db4570837f0c8e4f044b185a78bf2427a2b3c09b0b4e159a2d7c365210641441ba8a1d130e2b722d1c9cb12c6371c7c945938b2629ac56f834f15ba17bc437459384ee2b721b6c5a314d6164c5549139143a2b6c187836d05cd168e1c7924115b6164c5548a1d28562b721b6c34b13960d341a7896315be0db42c9ca411595163e3fe86c10ff21c6c11788a3075113b614e84ec8b13270c19589ae8b0327f402d8aaa8afb0c442ab41318262038436784c5244115d626c84d71df515c62998f38881f0ddc20745698baa173c576402f87ca00ba2b3c407030d03ee1ac80fa8abf293c1088aa48aab027c9e744918c8e17e4248455386b227322a8c35b12a914962ea85cf15c5131e7978f27098e357a28ec5d70baa259227acb2d1546084452644f3942a13bea1589f084bf28e4547825f1645005e51c8ad3002e2a3a276c1af059d137e4608b2085d70bac4c144d58a761d2436b44b1869e0d644e144358bfe44f494983f30c1212c421a44c38f621afc4048a4a89230e24885448184ee366a23fc37b0696183a230ca6909fa29aa221d08d09d5005e1a7801688530d3c1f4440f869e2d82201c09526d50ff61a783fc847703042018786802b005411d439b802a0e6a203c01508c1101600a930087ef005423f42bd802a0af21f0c0150ae10f7600a8692879b005431743c78bae17544b643b38bd617c45ba43458ee2125a168cf7305a10ce62fb903c861b017c51e42d18b6a2d3a151d3f114490a7e5b393f11499067e214863d033d09f602f8b4084a328e41688a8e833f17a42ba41918622124207ac531067102fe2fc825080db0d3c03640418a7a0102054c6af1155026604e80be80b70d2c14f4059869a0f72028c34f10cd010620c819e805f14bc26f40158c4618a400a802f0082356c027804d0096297c1e380f5061a2fec13e805914be00dc61a8bad0afa30ba020cd5b187100be29287c6802b15442a9802f148a162c020853d09ea297c5e58c35002a101c261805b00a2185202dca5f186a101c00a8c3d185e13543c34041805e455c2a084f50aa615442c58a5f078e02642db85bd179630c40208463090229ec054404189f6154c2aa819114be110c2a985510b1630f46178467158a2b0c340895e805f00bc020853d22dd00be02085530aaa016c46d802f081e29ec1fb8bcb08c602a652f83c725aa30c45d68443180d00be46d805b0b7a16dc24086290a3a297c1e38099186230bc61e844308ce00ba02dc041179230e42a88553160a10745fa858f074e3022028c4d10f0d010652f86230c5215442a9858b0abe13d41d980a90c2a014402d84d109e604f42088bcb186a078c00a8407098604ec02040a989ea157c52f83c70b7a15442d78555079a396415180a902da05cc3f2810b06890f362a985510b16297c61a84c309dd0ece27a85530aa2162c52f83c701320ecc1f08bcb186a30c4261844315aa2b3c5688ad30b9e18f42f485750f661ed435d87cd0cee0e9444f43b394be13d42a985510b162f2c61a8c31185e0f34261813b08860ecc26884ec879b297c1e392d50132154c5e58c35186230bc00a84c308860ecc5688acb079a0f943ac87730809157e2a985510b16297c2af84f5179615a461a8b9d0a8230f42b38c2f09de0ecc26a843d09d9159e52f8407002a185426892f289df30f42de86290a3a30d431184ef185e13545658b210a562c9227ac5530aa2162c61c40f58096013c6ad84f5177e159a020ca5f006e30d45c7804101e915f626187d48ad315a452f457995a62e4457b456f8a6a14c44654569898613245cd456794be154445888d5079623ca1a2c5bf0c560d1452f8fdf0ac2305c5d88ba11836306420384c30f09159616191fc8ac3474c905920e8abf4b445ca41ef83de23122adc35f15f5155e31d92150cbd152653182bb1685092e5518533150108ee11d824b0b85124e1888492892b152422b4093892a024a2a4c2750a66505a24ac46708da33d2202c4950812101228bc077017514164988935042224ba202c4051e89138e9c081f30341134e02f89e889430494839449b8ab62d02249c30f1349124618789a6888f192c2fa844688830e042208f75231d11661408458890f192437043f58c5a12941f286490f061ed41fa448593c627c410889ac8573277c4de8211135109461c3825105710ce6255833888fb0c44395446588ca14cc2988b0888cb2c3c29a8b4687ab12ac1ea4305860a0bfc95f87d688bb017c5984451861e114222cc3810d69115e188830f135111461be83a8888f07341be828d06121ce2222c37d0bea45fa220c38120d50cf63228531067910ee2f5889888734fc45194431884a108c533442f861e2822215c211145510a688d854e883f49b4303809d083e265a1e7d09d21450cce91e84591f524402174c18d01e2062a001c20d06f2000a12fc37705d107e628b81f9079d01b612f837b00da1fd47f38332884f4fc44d844138cd20a3c7ca42e98522) (ReplayFast.packedGroup 6 0x33ca015c2ad009632e4096804719ca013c67c804d19a6008403582c7199e01740158c4d04562f8c280870d07fe1b446798257014900ae02e804d19a6011c67282c7199e079401a804b197204b40278cf9004200140378d01268e00aa037c401268900ae0158cf280bb011c67282c7199e0ab40278cf9009a334c0258cb900ce0194034806b01d603340b6800d197601745cc821f23ae1c2437581e109ba343202ec06500d209fa023c04d009632e42ee8083013a011c02e8caa808f02d462680310106013c67c802100d6332404c804707fe343c67983d7244e4cf421e8ccf0ab201ba023c083009a012c6698cb9025e011c07283a3197605bc67340b582e602d4664409d803e01a4156809d199e06e405e8245047e339c1d0800c817b01a4156801f013a333c0dc8083009a012c2ee8cd303d232e4097804f19f2001462680bd1956045c15886f119ce08f4006888b07fe343c9ba8cf2817b0ab48fe40b58746339a04ec083009632e415982af1956339c0b9816f199203ac9938cba812b489c6794083809632e40278cf909b2341426887c680ff47f4655406f809a334c0258cb900ca01a42ee806f195647f415692eb0e1a1b440648077850e0032037c2b300bb2b6408b405783c6079c00680dd050d011e0f482e10e2101162648d08806f0ad4081402b808e00dc1ff934480270e0448f400d80260034768813b1c050036009800d1b3a2ff4701813902663a6c6a380e900ae13a400ac4e50579004e0068d9d17fa4f3476881411c06004c6e78ed70a8a05fc66d80c124aa1bfc38086d90dc6060475a801501e200ac23184711d822f4498e865707820e6c022806e80574c8405a82651912002473c816d02e20bc46a38eab25b63a6a00ac00d1b3a004c6e781811d6a380c9e68ed11dae05fc66d92550dfe1e6426890a91d8211c41c0853a8027380c0068d9d1daa151476b851100560b7c66d81851d6a0054009818f0dfe1bdc3cc80ef06f614e200aced700563b542888149001a367402b84d102a2049429b8afd0f3610ac37c80ee8027380c0638c89001a36740c28bfd093211dc23d8013002a0eea015d3cd1da215140068d9d0282012c015818501ae01bc12d8ed880af00346ce93cd1da205049ae402b88c63b549e68ed11dae14440a48e03001a367466d818b010e495423886ff1d821bdc38984e717a211540a7857305b20bdc177800f1cf207bc0e74013818e0304644920919b50036701812d00863b5476b85430a8a00340098cdb01ae00ac75e803700ae351c0a2816d02de1d6c64481e3018e1bec22493450e020ffc84c8ed91d82466c306822880af03849b880c700ad00ae0098cdb00ee00ac02e81ed1a8d01de26884dd1d820ee49a4405d8df6015e644817103060eea015c01319b602540968ed5028a05b43ad8c89018e1bec9168ec109ba07ac0158ed8802704b476a80c124aa1bfc38086d92132004c644808326a64c84982843d08e23af49998ec0802704b492a86ff0dd603040b68d4726561b3c02b84dd26d23b02006cdcf01ca380c76a8ed70a22003464486fb010a004a006c111001a1264839400d9c06373c76a8ed7083214444308463001a094c0a98ec108f2336a006c0e5025a030466d82251d821374377800d00b901160a3841900fe02f406380c100ee1f5c6448cdb03f639e40b6817102fe060c72b8d471d56367475a82b5008901fe03f8d9d030205fc75a8cdb0642099473c407f828e0554087812d1a8e3b5c995818f00ae1bfc37588b309a2137428c8ec080ef033c0608ecb0eb6336a015c43d0402080c74d81fd1cae07dc73c802b1d7a112464480770e1e1b940628d4700ae4dca03bd209043e064c04e92471a8d00ae21e807f005601dc2ac83de813b48240b9821f1d560abc8eb402b8402080c74d81fd1cae01fc38786e507be158c2a1802b1a8e0acc11981031b9e05fc6ce402b84022ff4101807b00fe508499b913b00561344087806102e605bc15f8c891b9e0f346b684e91b3901de10082031d3607f472b81f71cf2064c0f1807b00ee06ac0d6821f055a0acc9048d471912097411383bf082e027402480d51b8a08a47018e791d3605bc09c8dcf1fbe043c6ce802b01be0b841eb9245087a1b340bd425d9bca184c72b825d199e01246e283a71cbd09763098e57077e09747244613840247f4833460f974e2e8c5d38b9e8aeb15d46d14283850632da154c36502ba413ca1a91bf021d0576154815d2229182639489b287e317bc1f892a88c0f1abc2a144598d1e1ac422c4605839a09c410387388be314b433f45e98a5a23622eeccd305c232e21d5d0fb062b00042a142d385a60c541d545c38c761c7c8a989c0845f175c8f093a5045d16fe02590e681e70de407982388b730de47564341a53e0e3c3138369068116ce1a7856a8b5741ec2d5424f8316093c0c344758182033c23a445f88be16cc2dc85bda80a41a456745b986da16cc1c084fd059116d683482da8b67117c1c0836d0c8a22f441f8ae70a621a6440287a10b6227441888f9d15a516c60ac834688bf16c422f85b50b66117c1b7838106da191457385310d322014401873f06060bb491985c515da25a41a6820b06620a2c2ae45b3860616cc0ad85208b6f48cc4b045b586da19141c0900f100a1e8440387a90b62117c3b292330202258222fc38106da)) (q (ReplayFast.packedGroup 6 0x18d40c38905029214a440b88c30932234c7ab84711ec905461ec84a280b3174402c412f9232073443f40f98ca60e3407c411384ee0032049c0930a890446219850c81f30a8485f40f1a5f21f243b240eb8aea369a049c049009e120c04980bd00ce0194034806b130a03c4033806500d2024c03589850092013c24180bd01f211b407540f98092013c2418093017a019c032806900d62614075846719ed02f6347805f118d024e05e8111022603e40278049025e05442df84fb012614a447785330c764a444474151809e0124049852911a904be05e811101f203a429784250092012c80d8803205a4ab40c3411381f224b429988e7095204bc024804f009614cc141842509a209cc4478113264e1e3a088c0bd022218d4481412f91f2239c033804f009201ac28684fd1a05047e027804b095a22e427c88a50422196443f41178c6a2362088c0bd01f2013c0268049009618d448285f72826061c1ba814902b2225408888f10b7e13ec2ab93f1060e07c443541118a6a0b72082c04f009612b49d584f927e2196442f40f98092013c241806700d6234407c88cb191614342a040f98092013c24188d30092012c4638529030e05240ac806d111103c602780491eb2342c2348f6281d7013c0248f4d08e233fa05ec049009e120c033806500d201ac357854109f614342199159051203a407885f701d609cc05e839f074e155a05ec04f009202f475f40f1919e207431d827b0b9a504c077c375025103ae21991590bee14cca098c8b06ea240441284eb0e66201a074c05f11dd01de032806904ee01da072c5f705e9024e049890681c705e4994817c816f46cc20e903503ee19542ff8bbd0a16104405b40dda36640d40fb85bf023e104421a40bd99ae11a476340b9850224fc0064095800e02541a486af01710256003809d0502038c00380dd01aa02f42a3834113e2256410381cd088e270c1b7809481c702f41bb80dd061e0ea43a6873f21a5037600380d5017a0d041388959042225ea057c0db015d035e22989b881931a9430d90b8817b151c00380d5019226bc188834114260adc0d192c3149a02f451286070d5e21d458c8a391dd6295430e894681ab001c35783aa81931e4c00340bd800e114c05e40c5a08a3f8205ec007010602f40008606817b151c18e80bd010626bc35c8a4d240e0c44140894704e20d5c9a58e8902e2126419940bd800e027635791388107001c35790fa806f0ef48b240178c7e116c3f189c0800f020c003860100de416c01b85470d1e027402f8016814b12e433c409d810601bc300905b006e001c2a3868f00be462403f8a8e8107001c01b8547093501fe1a78a3907d22cea037c037000e151c300868f0936097c02f81cb0d8a1aac31c837500de284c54c89f109fa17d40e6857680df0d3c1088a4314b6129c2a684130a8626bc97380e3050e4c7c006806104e20dac4a340378c0201fc01b8277069e17241bc8677041a17bc33487f90fe23f8c3d48fa70c163ba45f480b109164ef201bc0370106000403f85470c0219b4347809d1476239c1d58dcd0b5250ac052806f167a20aca26864f04260b1204ec03700021a3c02f85428107020c01b83148107151c347805f010603449039010806f151c300809d036600dc6e690110107020c51d40378a16142401b8a3b016b50ac59e409d817a02d4300807f0a8e06cca15809d06962cf49029189005a51344f340bd8a8e18040d98a3a816b180482d807f0a8e1a3c02f8a3b014b51644be409d8e4e28ea04ccfeb1071025607b8e7280ff001c03f89f10a8e1a3c04a805f07550256a158a0a80ff001c03f85470d1e44e402f84ba810717bc4ce407f800e151c27986c51521001e3009007071e151c68981590312062c048817524120e3c92086010a8e44046e6800702b20622037c05f13cd018e5038aad156901761a4815b02f205dc0d2805280b312a4211912c80af17ac2e6827b04164be41a680590f92107a023c27b008b0a040064037a06a46cc1ce849c806b058c33b402b8b9e22a200fc271040e08ba00dc5d502090056074812726fe0052002c00519ce011c672801b0aca32aa00dc04b1972011c672806700d2006c16c8bc3055a0c9200dc04719ca019c0348322800b33241a4801b000a47f40be4005803600146678069003e06e411f83a50019001600d804b197204b40278cf9009a334c0338069006a07940028cf3005647f46558849006e087c37280f9093e3402015c04d19a6006c0258cb9189a08ac424807e800b013466981e5009632e4096804f19f200141ff802b189a03ac1158f8b08923422015c02b1956006c8fe402b809a334c0258cb9009e33e4033806500d201ac424821f173210f402b401b809e33e40268cd3009632e4033806500d201ac0158cab008a03ac0668b17001a006c6678849043e03e402e8b988037013c67c804b1972019c00d8069047e239407c805d887a33cc02bc40b1a110116156804b197200ac65581030dca1d7436986e3006604b40278cf900420014687805d199e01bc031922719e6015c2ac80450461015e0268cd303ce003400f80690376475410f8c4d00ae183a037c04f19f200841ff809480bb0ab40258cb9005632ac08186e50e1e00cc096804f19f20134669806700d200140f2819317c606b424f9063189a156468083ff26da) (ReplayFast.packedGroup 6 0x3a456b40f995a603e44e4835900de1cec56b40f980de2b5c07c8a690222420450d411195a601bc56b85eb022501be08b86af15aa020c5658ad300de2af40888ad10c9e17f41428fcf14d210fc50d411795a62aa450d913928562b42041c11715aa2b4c04185ed0226286c7e78e9f0bfa29a41fe8ad0822f2b4c357809d15522b44a158a1a8227303c569408381062af2082c15b0f7903c62f580f081f322a42e48ad281d303a431d837b01d720148c740e98c760dec3d089c1139218ec569900f0436201c56a87a90eca16da015cb2d003a03a4597401d820a2cc400e836f13be00ac54480f90b8625da00ec0eb165e00744bb80f9a466277c0158a890b522cb200ec0eb165e0074598857b165243044ef86af06a100760758b2f00562a2459681bd003a2b32075cb2d01d317bc2e4802b151209dca38834f170100ae075802b020a2cc2015c3810d1e00ac4ef831101d100ae0158a331dce2cc41c4830f01d103ae07580f9005700ac82840eb965e25dc015827106b63e1c3fe86c108a24144519402b80562cc42fc834906d20d841b28b2f13be25dc13892f701d628ca015c34906d20d8459789df165a0f24519838d00562c849878afd165a17ec43840e996621764596402b82262cc40748439166200ac8288a88805719cc110834f005503a60898b310ce60d2408b8a89044200ae4ef80e900562ca208bc11702262cc41c5836113be03ac8418976822f044c21c8b30822713443398b21165a01bc57e8111165617f43278fcf050a28cc21f8a88822317243f683e50f661ed40cf86bb0f9a15ac1d0889e820b2cb43578aa9146644e4a158b2a80d701ac15440f9842a28cc689814b02b2420c1548b3113be44541ba8acd0c8e18842fc80f922b22cba07cc5d5108103d61c5908281d73e4c3f88f731f4e1c7c5448e9f09bd03761f980b701ba13c2074cb2f21b225dc0268240817b04b48538118816f0fcc05b4005800a502204bc0050821024e002871880ef001441d406b800a076a034c005106d019e002882e80cb00140b04061800a0f4a027c00502cd013600286868097001440d4049800a2052020c005102100860578174800b0014024804b030d00762f08056800b018431d80bd0042001400e402181260194035845302a20c0a00ec14900c2056c0ac8901108a10ec44a4005817a0014049804f00960104278814900c2019c034801d09320f6422f83030a4e108c19280210a622352010c061004203d403b831110950086027804b09e2012442183111e02384477d823b19c1007628780bd0126013c025804109e20524030806500d6128c229801d06d20dc4a0983750042025c4218891220a2352010c5310a66232200ec06900ce01ac04980650946114c19285e100820184347804f009a0074010804b0d1a15ec1ed810f0c3618842ca9435060216149b1816305e612546a640418a7a010205ec00502920184049848b017a03a407588f911a216fc2fb84fb11ce18ec08f890302b214cc21288a51c8a0bf40fc40eb81d203ac29488d500c2024c24585bf09f6231c471863b0bee14cc2e48e4505fa4a8a075c06101d203ac2df81170a5a041446585f70c76056448082190b92144a075c63511e103a6049849901d205c4075852d11aa3e5c46c40eb80c222d4082859281d323e445f8f972792240a05ec159000a18d403086450292024ca098375017a1264074853109561a64401902d0a36108c45f82dd110903a648185e9116902f62b780e906f60b7448180bd11a103a644a83b11111025e04b88cb112a21142f98824812f1c7404b8889017b0f5482c4097a3824554407406da7fa124c2948456800b0524030804f0096504c0ad815906ea001410c889509e222440e285eb114100160ad814928260dd4036809720f61ff4030868f017a1ac400240bd920624041a786f4812f41ec40580610126013c02580bd0a7a13c4074809709d623da074c4eb120102f6020854280db504c1ba806d00c247048aa8845104a48cc481834f066901b6036800580c2012402580051c823d946dc80c10a6604b40c786ff0fb64d62020c06502221a141ec804080db0184049804f009614f4278809700da47048aa88432466208a04bc645229901b603688f880ef013c02580ea80c30184074863500ca018403b809300961abc440848b012e001c7e780bd00be03e445089f12856216a07cc0f904ee248448a842910ed03e6473834f01f22454134887681f3172443688fb07e221aa03bc04b00922fba030c15300ee044c1b0806500d20a1c07c806706460182089c07701f205bc440806900ce0c6c0328287009a04bc089891510ee212c325837d06b20c2414685f5039a181473d8365105904be026892110fe214c184812f04ee39c203bc17b0692060c554888100ee245443b88a110960c24173418386d62aa4032806905122204089891510ee228441690c30e863f8c222417b82f605bc554887f114a0844473417b955222040268077122a21dc45081cd069e3a020b9ce8105c23b920b8c52b0a5222ba0b7c16f163202520b7c09300ca01ac25190b90a860446033806b0221058e46f881f11c6246c432415380ce0074010806b11de054c48b91211632215c08783db122231e441981a7106601940348927051209ec72782791a5d054e49688ef0126013c024804b000a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c3467382611e46012475540599e420164038854309ce3c542388ce702fe05da038c05908c63c84038818102fe3c34673846d08e23c5c78a840d07f6150c5fc817d04ca036c74081d50e9501c602c817680c7031c0608c9101a6339a02cc5431fbe04f47908c1f05f23c5423384711e2e339c0c2875b078a0c5c00a4055a412307c11a8243080a034a023c047005614b45b140478a4e14ac59e401d803a2ce201ad345027604b4830403186f6082c1a69210803f00c400f801d002200d402f80b905522ae420d8aba806b007402f80d68063007c4e380110552250450280470039007e00e801f006200d44a0804780be011a01ac01f0b5200c650286c31335007e00e80110062173c294834f0cf61fc47d3878d0fee1df4056920700be00d407e81750292007c66e828f13b900d629484a9279a1332018c03f16f2171c503832700c6004400e854b051e00fc2549207163e10942f68379041a08e42d58412803f0cdc01c401d8ab2143c018801d152627a42e78353051e0de401a401d93d20154287801d168a25fc1ae81a7003d01561548010806300c45a2401180aa01640088071007e106c57d4071a18225b202ac0550952149c7ee84fd002201541c182670a4e108c04580cb1ffa1e943c6928d091a01c426a92cc80e3430402c40558022016428785590062106c5a2401180222d0a018c0ab007e01c2008caf900b23ff43d68781099e03fc1c187a50f1a4a3404283cb0a4e12a4075879f0fee099c7ee84230116122c20484fb019600c42e8854b0cce0154077917b015224ac00890910dfa0282054c0a90a7d03be7fe87ad0f020e0c3d2878d251a149c25480eb1fba108c0458409019600c496686d1124a1b2202ac0591ffa1eb43c084cf01fe0e0c3d2878d251a02141e585270952099c7ee84230116102406580310ba2152c333805500221bf407792cd0da21b5c3bc849708d6119c0a68795076e083c35b40ef8cce152c2548423079617441c1826700b2149c0458ffd0f4a1eb47ee84090f021e349468085099e03fc02a80110dfa032c050840909fa0d12050c78d251a108c33380ee8023032c01887670da6125c050846b08ce1e541db8209002103be235814d04161e5202cc05913a903ae25485270796133c09b84ca80b327a426985270a86151427d848b00b1035e01f80b8815716c4055401d815600747738b42815700744f28311007e25ec1ab8369050209c474491b50639007601f80ab003a1abc43a80b3808e0b6a055c01d0156501416d8b3922222782055c01d05aa0b6c59c863b04f617340778fd6803b171c05580b312fe035c04f836326ee2b5c00e93a10f3e3eca00ec0ab016625fc00e80d706c60a6c04f937715ae152c7eb837501d6108c3338223284503ae13d85c70f5e068c167830707521d443d487bb27c9035e86089e881671abc07440ab8b8e007413b92510f4e0dd43e585eb0b8e152c33380d708460c7c102834280eb084c171403fa466506c03a803f06e2178c05586af163102ae549805f0d1500fe03a803f16321abc2d484d2811329bc88289ce80f71e7c85887cd07d901d603a914922b101d601f906900ea00fc9cd8a8b0b52278203ac03f273601d40898371007e4fd4834861f273626fc1bd93f113561ba4164872f13d501d68348a9f220a27ca01fc37124662c64054941b02a64fd430f87a300ea00fc075815502920dc4919939b163202a4a0d815327ea187c35785330a6201ec04489ed13b21cbc90389d103b227f2044d10515321cbc1c085f90af901ee29881530952187c3d186650c360c742c491050622284c555824b1532152c9038f79065a3e9408787e6807f0dc4919939b163202a4a0d815327ea187c3d1863b0cca1abc01f829f0b1212a48828a1315560dfc3a287c0807f03ac1b8923327362c64054941b02a64fd430f87a30d5e00fc0928181023605fc7ef9435022e18ec03d84fb0a7a067428684150b02120c1e58ecf01122c3a03dd4350a823f6405984c702a2046201fc0eb28362c6435780a927360dc49fa9233007e02ac0b680ad02a6187c3d1863b0c42186c03d82ff060a051c95f8f7907be045c059807502a3149c8f183990dcd01ee0a9861f0f4618ec310861b06ea46a440287a100f61cbc32f8307060207cc179407b8c76045c8f1807593ee4414551403f81d605541b893f50c42187c30d939b246619ac0be82bd021e0c0403d807503e600fa075c5e306e248cc9cd8b190152506c0a993f50c3e1e8c31d86af0cd64f640bb817901fa3f7c07581510c2e061c0c4837523520584402811702c6478c18889f682a341cc0bc40eb830e0624069837502a6187c3d1863b0cd60e4c0b0811702a203ac0b1c77d0f423e745a384cf169905460a883110a6227da0b0c0b10c76188430f861b0e5e2bfc1fb85f9040a40342ab8807060e3f8c18081c304d9054e4f2842d151d054618889ec825f0aec528411f862e06d4441411986ea0dec8418aa2822f117c57c40e984ee011206bc06f01d2044c06b8117246641a42bf89e081af178402b80d6822f114c49a4113870216ba074d40504ee178444680e920d22782074c3110c7617ac03580d124fd01be569806f15ae03e456a80e90b7a29a2088c0e914d203e456a8367042a178c0378ad707022b4c0889259159d04460748a6901f2501456a40e980de) (ReplayFast.packedGroup 6 0x32c2bd80310b69032e1b7803f01be002c1a4803101ce032c076837b09d6201c7f18805064e0fac00181490162093c2b6893681db00c41a480df01ce24d4065c37b0195039e456893c81bf00c406f836901a5037e1a48369007e00c449883810195034e01f895881970c4413b8442806300c42d880cb01a6444431d8737135d02ae95980aa8063032c01880d30c7619940058a13061e037c2a580e701da0c744e1917122da0d5c1da8edf097e0942076c0e70062034c0658a1306fe037c2e9854b0c76002c04f9377054603b40b48f7f154503b61518a1306fe18ec8d488050f4203b455191e304a103b65098c8b15322f8454740e78062034c0658a1301be1a0c18190c71385037e01880d30196284c187863b155615ec1a487ee819718ec13d85cd01960dfc09440cb870209ec01880d309d6494440580770d82176c2bd834907520c44a028303133d00c61bd80cb06f60d34862820b00160cac069863b0bf2403440388030e7e1c7c4d7830308a61714151803110c628b49618a4c81a717e41c080d301830834043c34d0c764034401873f06620a4c8aa80e70e3e201c7f1921b25f21f841698715218a09c48ee87ef0882021c18980c1031e1bfc38086d90dee1c2c8f7814f006218c45f285d3035a08b2069d1b501a618ec88891fb13860a64181836f05da17143488aaa81b70dec1f340d38702032e2e6827b018b18ec094407b8c7617ac03d87dc816b0e0481d402f8c9200ba053c00b0d61020e21181bf102d00e62118529095200e433d81490ff21fdc3b5877d089a18cc266407f92922de2029c37f061e155a01dc17700a605e2016c00b1155009e056831d06d6354c065400b804e1a3c02f800b01a61abc016803b00fe09f201dc03b067e28ea01dc43f016900b654784ef1415009e357868f00be002c069802709fe2a42013c02d0d1e1abc069805f0bfa193c9208375001619b4041849b1476029c13b85ef061e1904148820d0b520d2403c873913ce009c0d881c300760f840cd402d8d1e1abc069805f001600b40538083151e09dc2f780011a7a0422041c43f0105029e24d8a3b0e4e2a42041c33f147100b6357868f00be002c069802d00f30bec1a7835b12a100b61a4864f0bfa001c03c912f0b0e2bcc9ca819703a64fbc20b802d0f8a0f5a03cc079093628ec548827701be020459b916513cd01e61a780fb151e282c8b280df01b500ee0ab80a6804f0a749e381af059e07d42aa400586d6047c6a985e5015a019c03a80048017002c013814907221da47e786af000e034c347805f007600ac54787eb10d217542bc807901de3b345914079869e12ac31f87eb041a0de42ce85d70b363ddc147852f13b22b1403089708077002c357868f04f9002e013814907221da47e785e70d5e490400380d30d1e017c005803b000215042458b3d00562c0c07c8b2480773f3c1c88ecd024a100c0778ef3152212f413b85b88017055c0a483910ed23f3c2f3865300163b340928bdb080602ec0778ef3005601e40cc808301da160c295839f0075002e2e480010a82122c07e833b0c061f343d0854f072a0e8c00580c51c4503f62e487eb13e103e621283e50a5e197495540ef97b6100c91e402787221da47e786af000e062c0c484f717b604840bc81751fbe0f7416184b71212009c01685170e61002e18383490746002a069c1590d5e0e3c003818b0312034c773946281d709c44bd40e180be01ba06fc641052902764bd89590422251a03bca5501be01dc02f8a3480ef027452b80df14b244e4529858b14620b6c070836b00120d3c507807700d6292406783ae813b037c52c86af013a245c2c580e193560c741aa40df81d6037c52b80e10fe216cc7c38a0f27820b6a06fc45301be2882075c113135503867b9838109d5037e01f82db037a283c0ac8347222226aa06dc68f24820e3c89c805f11b9035e05b8540803f2d9c00f8b70819f14a42958110819b0d64358800881970934191401180222bc2054c52d005502861f980b709e1022e53e80f8810b0dcc2b0800880e319a41e840638c8e304202cc66908e501560b4824a80930c9c1e740478b9215a2021c52702bd00ce06c84e2802b18941fa400f93ca08444e140098086002400780151e3600cc6ae4015802a36ac004921d1ab9010e007801507dd00ce2628f1e801f00546d580091aba04ac70f8049001e063c37f87010dd61b8c36792d9020613441858ee5266a3c8a007ce1f009200546d580091aba038409580330086063c9a286ff001e1bac78b86cf09a23c8478f84dd26e23c5428c8f12801f387c02480151b5600246ae812b08023c54791818f0dfe1bac36792d909a2003a004c5430012134479080151b5613744098f14801f0b6400a8dab266a3f340b94009802a36ac70f812d0092063c38090990dfe1bac2a18145264e02f487f8dd101be0024007816d1e3e15146489305083207ac789843d2842043c1e18437055a143421e93331dd63ebc2ac9421005a1c04385801509f219540238055035a3c8c2838e6080ab0b640f181c903ba3a0200ac545279a3c6c0a0801526f1012606780551e2d00562a285431c3e015478f814109a2049402481411c3e307c09c81331dca00546ae4055819a031c06080631d563244673849900a9012602c8e1f1e42063c37f87990a6e14446e8818102fe)) (q (ReplayFast.packedGroup 6 0x3ee0dc84b10b920d3c1ac805d240e26dc299897501f5015e2a58056825f14a433c411b841a0e1c2fc8696810f07340154023801641343548aa90236150c2a28023010e0ba2011c40326d60624011937e81d709dc0754127871e420c091c0a70089046e0059310816b0564005812280bb01744de408b9f0e0d6c13890cc806700cc03a405394e601bc0938a770236022c1b68a7d14da4b0c08d812714ee022c1b68a7d14da014c5048a67009e1e8c0ad8625016a14840eb89f0816b0db40938a77203620143c1853508c2121a045c11b016a14a404540b58236049c53b85c900a628240978a6701ba02d44f8412f8236049c53b92ef0fe21e34837808b991629b2029c06f024e29dc08d8a7300a6322c536852916d5014e1b6812714ee046c02992c3011629b2029c12714ee299c2fb8053024e29dc323811b00de1184645913514d9049e53980df001600fc554842f13e2509450440858cde1e8c35c92c302b6187c31284b5031201c442e8126806325544a8902f129d004e0a38013154e0d3c04289fb0056017c004836b0061004e0098085210227ea009c013010a27ec1b0829b23be2634138814706b6175c0a582050b1e4782042c14706b202144c6812f06ca1174004412f954e08345538147025e22ec83d87fd24722d9a097c379154d0216156821f025e1174042403188ba00c2097c14706223e1c3fb87a1025e3a7c5a58f9d005504be156812f005501160d6804483bb0d3c2a8407f85824d02008c01100fd01b6008806c819b004406641db8022426a0ecc011093507560088c2883a7004422c41cf80222aca0e6c0110abd072e00883b2839300442ad41c58022252a024c011009106f6008835e8377004459941b980221582047c011011d06d600884b2836700449fe41b1802248020d6c01121e906ae00890e0834f0044588419f802221320cec01110a1066e0088b72832f004450a41938022293a0c7c011150506360088b0a830700444ed417f80222a6a0bdc011138905e60088aa482e700445a441718022280a0b7c011168905b60088a2e82d70044532416780222aea0b1c01116ed05860088b5482bf0044530415780222dba0a9c011163505460088afa829f00445bc414d80222ada0a3c01116d105160088b64827b00445ba413b8022281a09cc01113dd04de00889f882670044500412d80222bda095c01115d104860088a26823b00444e9411b802229d208cc01112d5045e0088998822300445ae410f80222c52084c01115dd040e0088a3a81ff004459b40fd80222d0207cc011167903be0088b2481db00444f340e7802225f2068c011152103260088b028187034400780e70422032406180df135d039e4e180c90186003c06fc00101a7002c2a1400f8192030c0688c8b001600fc15c8543090a13ec069830f284a003a069c011136226bc29484e081a300444d289e7087e26e2064c0c927e22692064c0110192271406889bb14fa0ae400889c50d724b0c4da92df136d034600880c9138a267c31d868f19160ae42949135136e025c4f880d1136a481c282889320850346294825881930044064842727e218ec64582b90a5244d44d18097113a121204bc0a1016e40d48d9811d0a8207dc04b40c98022109c9f889a714fa0ae406486b913410326008842727e214b496792c31345030e4e389b3042227a2049c54301261512059c00b02b6030a055c09d014f0044053409d81d2251a04ac35b069e256203cc01100f102160088084811300441cb89f0800f004400340878282063203dc5f9010d01c60a0840680af129c038403f8bfa002c82d402d869e216200fc4fb00a500761c08b34802300440168aa9003e00b402b800d007e00742d6904104e2027200ec01d002200b482d803f0c0e0254064816a80af00fc140401f805a039a008c011003b00b42a2401181de00fc06f80ed015600b400890190692007c00e815300ae26e4545847d12a1007e06f802d015603b40089019069212642878089003e01ec4e1911101a5022601680e880af02ac2f0848b06f6015c07c407b86f644143bd89d913fa24f421285d304164862008c48b1fb203f4008852701123d1a008c48b01fa004405980d100f502ce539910513a1022624580fd0a1e0f2c059801f020627f203dc011011203fc03d4103a20a2aaa07fc37b2496022203dc9b500f6253207ec06f003a054c07e89b9151643044a840fd86f606f407cd24b05b503b60168b5b01da03bc55380ab16be00b448b89fb007e1b0c4c640ed81da03be016836902b21f3a076c02d16b6037c07785eb01da10b44fb40ef805a245c07c837b0c76403440287a101de00fc2d189f701e224e207cc0df01de26f401f911112a903b607680ef805a2d6a076c02d1546039e01f80e881bf00b448b40ab805a4482018c28109020032016c031005a02ac018805f001600fc06f80e7060e0c4451e897f09a609ec1a6836f05da220c59c81a30f5d039e01880df0016017c01f897f069a039c13d85a90bde134c10b82ed147d039e308844a81bf02ac018805f00162a4a055c03100be02aa065c8070f521d92018c03f01be032c2bd80310c760b6c073895923f62014076893d111a0a6c2e2855c81db18ec84940e78062037c065800b06560dec2168947127a027c34685c5053215ec16d863b0bf21a4480640df807e) (ReplayFast.packedGroup 6 0x28b452d802f1499007e00880011486029454c400f8022000400580230a8613ec1ba80071552322c33c87f70fe21e847d38edb0492284c516886d046e1f4401985d700ee003c512804d01390056232941116390046053801500223a7c0a68075029e0dec00f863b008200440328145008a0dac07e810d023e478c04a812c80eb2aa400840418a8605c4008801509f62aa474f814f00b60532008c011016a076200fc065028a007c0a98533029e008c1c7839103b1007e00a8007029e029c020815f012e150c0e5801e808301940a28007029e005407e84a901ba04f43218e9f029a010409280a7008a40dc401832f240e05c409680270f1245940ab406599160056032801502b6051200ac075002a0584298807c80eb005403a807d800e053a03ac065029201d40a6837b02c201f40a2871d22aa045c00a91a9100640b49558423240e04b203ac15900c90056032814902c2054c03a814f0a6a00541d88144802b00540b2806480eb02d400ac15300ca05240b0814d00fa0514297842525561e443cb86bf20f6202403f814f002a4bf40b8401580ea057c1c8816107ba0054920813c80ff19142fb837b0d3901f60ad806580ea057c0328019029d0196032816100fa14c4961814480fb01940d2806507020584322807502be051403e838b029a2db4401902d00fe04b441480fc80ff17e4903807e80fb0e040538f3880cb054c03e814d0bee058429a864507021a74401873f25fa05c40328083278e0dac02793d9028a04b488580fc810717dc03fc0c1022d01f603a815f07164fa410a81d3022d01960e181610a6a191403a815f0d7a045c0328b7b029901960b085350c8a1af408b85f70d3a201c7f18fff04de01d40af85f702c214d4322869d10061cfc97e81710532201c032836b02ae3a1c9ec812c80eb01d403e8127029d01f60b0807d028a14c403a812300d604b424880fc80fb199403a832702c219340b48b07103204b41b288e90bf22db408b8281035a054c403820717ee354203ac2d903b101ce04480f880cf056c0c5404b827603b409b8489023900f60338e2507463bbc0ff803d0286024a01ecd6300ce38941d18eef03fe0d2479a817d01b201cc025803d1e6236b409884d71e7101ce0338e2507463bbc0ff807d0125019e1a483bb1c490186751817480bb03ac00640418702053a01cc5d5007100ce2ea800107f2071a018c0010011009e999865909e210540cc401d8d2a04ba00cc39100450006000835b0032009c55080010032009c05c400180020d24828835b00324fc4055401980620d64030863b00660174000806b0032007402091151f0a0a2c1ba85a1134a4b044f2404182b20002019c05d00620004035801906b201844d485530082275c2fb803320790106018801906b2017403089a906fe000402089f3277227da020c9a902ba085433885df00ce01044fb942b13e9019e15391de80c3000402e846f006100ce40186bb00650176000834920a100c6000834920a200041ac802727821822013c0b50001007606780a90351006626080018062007400c800100ba0d3c1a4807301060184033802700a61754019809f0ff21fdc3f8876b0efa1e843c68f7300ea004c3bb8339141901d6029843100ea29e425481bf251901d6299830d27ee285a033c349069e01740008019003a00c4039806100ce01d40294067823e0434056806700fe095203ac0330fe23dcc3fb877d0ff21dac44b801300ea2a4a04fc5d5236e004c2818a9280c301840138005021650d204ac04d0bca02b403381c1208a21e2041c083069e00649038053003a01cc18380310002017404f834900661fdc3f887a11ee6035c04a8f9d153a02dc2a789f0812b0d3c00e80310032481c04a40b7a06a0fcc06e80b71fa6113a06bc8971525020e1a78019240e014c00e806100e60c1c018800100ba068c0db80330ff21fdc85887a10106229c54940838baa46547ce8aaf152a40ec06b40758baa12a4041407380ea0d3c018801d0032017403980e3009a2a2c9dc8a8e81c700ac02980610baa1454818903b150e29e406bc09713e101ce0538072812b014c453803280e701d402e83490d6600c400e8019069e01cc0308529009a001455193b9026901d600e8001069e004c549805f0a5201ce0398e4080c3014c06780a880670a94353802a80630e6400e8001069e0e040098a9300be14a4720401d814e0d249bd401980020d6c1a7895d00f20064645895325861ae44a792df129900661a7835b12b201e4000895d0b920774018852914fa19d48ff87f11ee64a9c05580dd00390006000805d069e0d24011800b0066018402983912272150c07b84fb278e013c5098aa300323b6a030c0330016000402e834f069201342f280ad00c2481c03a905b009e2a045558a99154614bc000834f052e2a3a019c0950003035c019848b00ba0d3c071805300c2002c82d80010a7d038e019834f091a17bc13b88b7000e29e2019c03301af002c074403380ba0d3c019805300c2002c82d8314806701742e483491dd21f2c35d82a500f21a9c015804f001616ec61f829d0066450a02ec359069e017425880e300a614ac06b8aad0e2e014c2468007136d035e258834f0bde0d6402e80e300a614ac2119031224626dc4dd87170916035c1d789f081c706e41a480ad01f62ab400580e30a85))) (q (q (ReplayFast.packedGroup 6 0xc7c43186c70e421d0c3bf876d04d64bf4058813b053205bc0c5818705de00dc1b58c010086066a005c0df00021944059800b002644e4012803f13e2123400c854d0b9600941f88421032e01643e48a7e80030004008802302a1000600b8053004600440008a2901ea038405c4001800200441be8033002e014c011801106c20d944ea896d0612022a00bc02300220de400f836d002e2754013896d078e022c0ca8ec311361faa013c00100220dac019401f86f2008c008832b14520004092802715ea0284564802115d601bc0708591003e00241e387d106d62752013c02300220cac5148573020a2bac31e854d06f2000403780e1003e12a42098009005a21a44ea836b0e9a1f8c4b6906d05a62f947614023804202d401480528023003c1c0806f004e0044010803a8023004401185310a6614a41b692c10a463a7c5118097143100ee011801100023e0c8bb8a1f0c8a3a7c1b6402780820042011c04f06da00ec0378125004e00840298011004614a446b40238022000402988d7115249e4011852522ca1472027c053002201bc000811b0fc2040201dc01100a60084155863b00de17e426d401180a200ec1b68645004204ac298804f00a62d4c401873f25fa0474007836b0021014608c804f00a60dec105807a809f013c090908101ea04748888118807700ec08e800f009e048474f85a900a500ee007803b06d600da01dc04f0242003c74f80530246004601d8010809f1a3c16c81c880770dec0008349037a18ec27593b90532201408487a127c24432014c00f000f001c0234025808e063a010cc8b00424b0c027802500524dac18c4029809e009401092c30a82056c01d818680430084961804f004a1504014806700774b9c05d40298f46189433780210a82187c038804f2586056c29085c10c5a061417b81a100aa06bc01d824500c10086010814126f10086961804f0a8600949b58067030214842e0851f0c5a4ac40278029027e002c012802105ee06840288fdf059613b402ac037001d01460ba8177048a02ba010c3930122013c0128b0d02ca2c1c010404781be00fe01f85ef008e02d40d5800b0032034c01b84fb00a201cc0da85a904ee0834a1580c3001a05b40468425020e196c03b85a50fd101462e4805100aa18f432d87e900b7291c2a24055887e28da028c52900a1011e05a8019067e021a020c00103bd00c6018800e80670384004403186ca02d401880cd042a4fb40198041042a4fb405a816b057605ba018c04706ca029c0184047842a4fb405a813b006601069f585d880734e140944037814e03a200ac5c912160052019c033016a0c440614033806601b4a0b81b30002371c33c4033a586322c0c881b304ea02cc0ad94170076372429a834906ea077c007402f8a660b92011c1a90239007e74981da803b002c0e2401b8002023a00ac0010ced004e0058fbc8023029c004400f801e029c00980110002003c004836b06ca2794547854309f6074402d8b43155228e2009c28100b9003e007801d0022000400980150cee1fc47b9801b2586322c35c806911820044584836d00662a6200dc011000219dc3f88f730036007c011802f13162c3c5a380e51d3e2a8a017c011000219dc3f88b0116123a7c01740238022000433b87f1003603d40118b01005f046c540402381ea0044000811b1545007e0088a7d20362c3a00dc011000219dc3f88f73003e006c07a88c102362a6200dcab11182006a00fc011000219dc3f88e9f01ba0e0481c811b13e1006e0088b4705d60db200ac013001e007400a92c3156200442ea85970b3e00045c8917d0cf203d43f88a7306f61a5a00ac0110baa004c007801d002a322c35c87a300d20db48be8047006e29cc23f89d0802b00442ea80130002006c0ea8014803700445c88ae7043a2b1200ac0110bae165c2cf80130002003c00e8381002a0e2c00d8263025e1ffc02a401b80220004004898b15460dac88289f6802b004400080130012003c00e82d91e6a3894294898b00d602b41b58aa3192e27dc0638221017a2d1c0928dac8027003c009801b06ea017c00a8b670d72019c2a1809b0a89005600780130a1e0052009c05f0022000496180130a8613ec2a2848b093200e457c401b801e00740088001003e0056007801d0022000402f8013003610f42948b1d002a008c0a4887a802b00440098529002a3d92011c4d1024a128408a401b80222be400d87bf029200542a18545024a028a00fcb1d00221ae40348af9157214b42ea85f10b1a0ca43f8401d803a19bc961815b19161ae43d180850c3e12943128375003e017c2a185670a89007e008801f0a5a2894562838500c629cc5868968803f004400086790fe23dcc00f8b090672290a00fc0110c8a406c8148599145a0a440b4401d803e007401182cd00220004294821d14fa0e140978a8115321fc404b82d0804700442948a1311ae298a00ec0110002007c294801d14c6087453e812f145a290c3f880971ee60e0481b8a5a803b05640088001003e0df4011802f0c8e0072017c05f0171008e00893bf222a0a2c2a486470b41007e0088b67149a0e14551801f131601ac5c8825915cd007e008864706fe169a007c011001602d455480b3001e14a427a400f8166002c2a184fb2272001c5548011001e007c011840f15462a0401789f08047) (ReplayFast.packedGroup 5 0xc13b8037003a005400c837b004200340b98645201e20140118001009a515c00f815500ae00140c940238c8a172c094400d86f6009400680210bd6069c0c6869b09862014000804d28ae043c0aa8057000a05b200cc5eb02fe00842538179003214c419e8803000240b4a2b9207029250bc0c74003822609dc01b801d002a0084001817b02f20e04006818f240e025c000802313e10036212853309522b042618803000240b448794568007005400e8113004209dc01b837b001a04dc2548027030614cc2128ac10986201c40180011fc640b4056851b029201840588002804f481c04b80010266008e2e58022801b009c1bd8015004200dc00380a7001a021c9e18571039d003601b85430a1609dc006836b023e024a013c37b04ee00dc012d2070002172c06240238c8604a200fc021022100660bc90cf02fd002e00b8030800f007400a8007016a1a3c02f8019032e44e42774007802a02d400586b9000d004e24780128037060c0c7801b06f60a3c01c401d803a005400f80ed0192008c0778021036218fc01380d1016a00940b7402780420d2c147802905ae05ba012c02301de008401585ed219e009c01240238046034405a816f004e3a7c07393b50205009e05a816f00d603d400081030e8e29fa011c5ed06960a3c011816f04ee020407982470205008e147834b004200ac29980be803f005400e80ed01aa05bc01180ef012e03e401380e70062007a013d3b501b6040c74f80d080470084015801501aa05bc2f590cf0046009606580e68047005406a816f004200ac9038001014e17ac86785cb00b6201a00fc0d1051e0d2c13b84af0102190c08180dd01f1007600a801d0192007c961802a803f007c00a801701a2007406480d502de0dec01187c91ee64a0c81b80ef012e03e2011d2070002108c2e580d502de005c0688669004a47e401180f9100e025c94180ee804b005c10680d0804700042e585eb23f2169407c80ff0bfe459404c8106803f005400b80d1003a032406a816f01e2039a00ec015002e007c0738079003a005c068820b0b9a143c212926d005205ba00fc015002e03440118021005200ac21280d1020605bc95385330c8e201c3d4801f009a03fc2a585c71f71008e00e8463002a005c068850f084a011c0b7837b1582201c01183070bb1008e14c801701a2300407f854b0b8e1d0200fca7f00010076010802a802f4f0401b4013884a0f8a008c5ef0022002c0dd4011801600040108147002205240b3837928ce05ba008c00b02ce00041bc80110a9615340cd8163002616a409d40138cae00740228b7d2339004613b820d0042051c21186690b96)) (q (ReplayFast.packedGroup 2 0xdac0b3801127b200240aa800500920e4c01e4003800e000400a8037027600c42d48166800300dc00581130bd609dc01b8007003a00540018001033a067c0bd813900420dec2538645026e403c2988807100a202c025876f0f061b04903801b084a00bc009814927b20d241d683a908ea00d40f48f048003) (ReplayFast.packedGroup 0 0x1e00dc003801d002a000402f8003002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28647 : (runProg 6 (evenMask 217) (s28647,get4 s28647 0) p28647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h52 h58 h60 h64 h78 h79 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28647 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),Z5410,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),Z6497,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2846 117),(R (R Z7432 u52 52) u80 80),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4367,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5538 u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2024 u111 111),Z6823,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3197,(R Z7596 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z456,(R Z4636 u120 120),Z456,Z456⟩,⟨Z1391,(R (R Z5713 u106 106) u120 120),Z1391,Z1391⟩,⟨(R u60 Z2252 60),(R Z7026 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3470,(R Z7724 u111 111),Z3470,Z3470⟩⟩,⟨⟨(R u79 Z743 79),Z5159,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5982,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2660,(R (R Z7200 u52 52) u80 80),Z2660,Z2660⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5448,Z1077,Z1077⟩,⟨(R u53 Z1874 53),Z6578,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2934 121),(R Z7455 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4408 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1274 121),Z5561,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2071 112),(R Z6886 u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3244,Z7646,Z3244,Z3244⟩⟩,⟨⟨(R u79 Z531 79),(R Z4716 u120 120),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R Z1444 u124 124),(R Z5753 u106 106),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7072 u80 80),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3538,(R (R Z7767 u64 64) u111 111),Z3538,Z3538⟩⟩,⟨⟨Z859,Z5315,Z859,Z859⟩,⟨(R u32 Z1617 32),Z6194,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2726 53),Z7242,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1116,Z5475,Z1116,Z1116⟩,⟨Z1928,(R (R Z6710 u52 52) u64 64),Z1928,Z1928⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u4 Z339 4),Z4510,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1325,Z5657,Z1325,Z1325⟩,⟨Z2143,(R Z6938 u80 80),Z2143,Z2143⟩,⟨Z3339,(R Z7672 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z581 68),Z5087,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R (R Z5784 u106 106) u120 120),Z1496,Z1496⟩,⟨(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),(R Z7114 u110 110),(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112)⟩,⟨Z3593,(R Z7805 u111 111),Z3593,Z3593⟩⟩,⟨⟨Z916,Z5335,Z916,Z916⟩,⟨(R u65 Z1700 65),(R Z6310 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2751 117),(R Z7301 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4326,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1137 23),(R Z5504 u120 120),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R Z1976 u110 110),Z6753,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),(R Z7530 u64 64),(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4574 u106 106) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z5679,Z1349,Z1349⟩,⟨Z2212,(R Z6989 u111 111),Z2212,Z2212⟩,⟨Z3412,(R Z7694 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z633 78),(R Z5128 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1532 78),(R Z5828 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2599,(R Z7143 u52 52),Z2599,Z2599⟩,⟨Z3642,(R (R Z7838 u52 52) u110 110),Z3642,Z3642⟩⟩,⟨⟨(R Z969 u87 87),(R Z5376 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1765,Z6449,Z1765,Z1765⟩,⟨(R u117 Z2787 117),(R Z7405 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1030 53),Z5419,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1836 4),(R Z6518 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7436 u80 80),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z192 1),Z4380,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5543 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2029 u111 111),(R Z6828 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3207 u110 110),Z7633,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z466 u14 14),Z4686,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5721 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2273 112),(R (R Z7033 u64 64) u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3488,(R Z7737 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),Z5166,(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u23 Z1571 23),Z6054,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2696,(R Z7211 u110 110),Z2696,Z2696⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4168,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z5453,Z1090,Z1090⟩,⟨(R u117 Z1900 117),Z6634,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2942 121),(R Z7462 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z263 78),Z4419,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1280 121),Z5572,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z6899 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3260 u111 111),(R Z7650 u52 52),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z546,Z4730,Z546,Z546⟩,⟨Z1453,(R Z5762 u106 106),Z1453,Z1453⟩,⟨Z2354,(R (R Z7078 u80 80) u110 110),Z2354,Z2354⟩,⟨Z3563,(R Z7774 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z885,Z5319,Z885,Z885⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6218 u110 110),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2735 53),(R Z7246 u52 52),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,Z5482,Z1121,Z1121⟩,⟨Z1942,Z6725,Z1942,Z1942⟩,⟨(R u57 Z3013 57),(R Z7500 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4520,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1330,Z5662,Z1330,Z1330⟩,⟨Z2154,(R (R Z6945 u64 64) u80 80),Z2154,Z2154⟩,⟨Z3353,(R Z7676 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z599,Z5100,Z599,Z599⟩,⟨Z1500,Z5794,Z1500,Z1500⟩,⟨Z2507,Z7118,Z2507,Z2507⟩,⟨Z3613,(R (R Z7817 u52 52) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z926,(R Z5353 u106 106),Z926,Z926⟩,⟨Z1718,(R (R Z6334 u80 80) u110 110),Z1718,Z1718⟩,⟨(R u53 Z2755 53),Z7334,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4338,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1151 23),(R Z5522 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1984,(R Z6781 u80 80),Z1984,Z1984⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7542 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4585 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,Z5685,Z1364,Z1364⟩,⟨Z2225,Z7003,Z2225,Z2225⟩,⟨Z3420,(R Z7701 u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z640 79),(R Z5134 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u78 Z1536 78),Z5837,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2606,(R Z7161 u52 52),Z2606,Z2606⟩,⟨Z3671,(R (R (R Z7852 u52 52) u64 64) u111 111),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z978 4),(R Z5381 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z6457,Z1788,Z1788⟩,⟨(R u53 Z2807 53),(R Z7415 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4130,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1043 53),Z5426,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R Z6531 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2922 57),(R (R Z7441 u80 80) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4388,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R Z5549 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,(R Z6847 u64 64),Z2042,Z2042⟩,⟨Z3230,Z7637,Z3230,Z3230⟩⟩,⟨⟨Z493,Z4692,Z493,Z493⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5730,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2299,(R Z7038 u80 80),Z2299,Z2299⟩,⟨Z3495,(R Z7744 u110 110),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z5179 u120 120),Z811,Z811⟩,⟨(R u79 Z1598 79),(R Z6098 u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2716 u124 124),Z7227,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4186,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,Z5463,Z1100,Z1100⟩,⟨(R u117 Z1909 117),(R Z6666 u52 52),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2977 121),(R Z7468 u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z281,Z4480,Z281,Z281⟩,⟨Z1300,(R Z5577 u120 120),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z6904,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7657 u111 111),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z5074,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1469,(R Z5767 u106 106),Z1469,Z1469⟩,⟨Z2413,Z7087,Z2413,Z2413⟩,⟨Z3570,(R Z7790 u64 64),Z3570,Z3570⟩⟩,⟨⟨Z897,Z5325,Z897,Z897⟩,⟨Z1659,Z6254,Z1659,Z1659⟩,⟨(R u117 Z2739 117),(R Z7276 u52 52),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4307,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,Z5487,Z1125,Z1125⟩,⟨Z1957,Z6736,Z1957,Z1957⟩,⟨(R u121 Z3037 121),Z7506,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4548,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1337,(R Z5667 u106 106),Z1337,Z1337⟩,⟨Z2189,Z6964,Z2189,Z2189⟩,⟨Z3375,(R Z7681 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5105 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1505,Z5806,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7123,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,(R Z7824 u111 111),Z3617,Z3617⟩⟩,⟨⟨Z945,(R Z5359 u120 120),Z945,Z945⟩,⟨Z1736,Z6377,Z1736,Z1736⟩,⟨(R u53 Z2759 53),(R Z7361 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4352,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5527,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1995,(R (R Z6789 u80 80) u110 110),Z1995,Z1995⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7567,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4592,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5697,Z1375,Z1375⟩,⟨(R Z2237 u111 111),(R Z7013 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3427,Z7707,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z686 78),(R Z5144 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1546 78),(R Z5859 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2611,Z7176,Z2611,Z2611⟩,Z3689⟩,⟨⟨(R u68 Z999 68),Z5389,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1805,Z6470,Z1805,Z1805⟩,⟨(R u53 Z2817 53),(R Z7424 u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z5443,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),(R Z6554 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7447 u80 80),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u65 Z218 65),Z4400,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),(R Z5555 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2058 112),(R Z6861 u52 52),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3234 u64 64),(R Z7641 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4704,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1423,Z5745,Z1423,Z1423⟩,⟨Z2320,Z7056,Z2320,Z2320⟩,⟨Z3530,(R Z7759 u110 110),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R Z5188 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1609 32),Z6146,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2722 53),Z7233,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4260,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R (R Z5469 u106 106) u120 120),Z1108,Z1108⟩,⟨(R u117 Z1917 117),(R (R Z6694 u52 52) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2999,(R (R Z7476 u80 80) u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z322 79),Z4496,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R Z1311 u58 58),(R Z5583 u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2137,(R Z6916 u64 64),Z2137,Z2137⟩,⟨Z3323,(R Z7663 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z563 4),Z5080,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1473,(R Z5778 u106 106),Z1473,Z1473⟩,⟨(R (R Z2425 u15 15) u48 48),Z7108,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3577,(R (R Z7795 u64 64) u111 111),Z3577,Z3577⟩⟩,⟨⟨Z911,(R Z5330 u106 106),Z911,Z911⟩,⟨(R u65 Z1689 65),(R Z6294 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R (R Z7289 u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4314,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1130 23),Z5498,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨(R Z1972 u110 110),(R Z6746 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3041 121),Z7512,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4560 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1341,Z5674,Z1341,Z1341⟩,⟨Z2198,(R Z6980 u52 52),Z2198,Z2198⟩,⟨Z3382,(R (R Z7687 u52 52) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5111 u120 120),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1513 32),Z5816,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2560,Z7132,Z2560,Z2560⟩,⟨Z3633,(R (R Z7830 u52 52) u111 111),Z3633,Z3633⟩⟩,⟨⟨(R Z964 u87 87),(R Z5369 u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1761,Z6422,Z1761,Z1761⟩,⟨(R u53 Z2763 53),(R Z7400 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4361,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1193 32),(R Z5532 u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2010,(R Z6805 u64 64),Z2010,Z2010⟩,⟨(R (R Z3181 u58 58) u64 64),(R Z7577 u64 64),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4616,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,(R Z5704 u120 120),Z1387,Z1387⟩,⟨(R Z2241 u111 111),(R Z7021 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3443,Z7713,Z3443,Z3443⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5151 u106 106),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5871 u120 120),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2639,(R Z7195 u80 80),Z2639,Z2639⟩,Z3696⟩,⟨⟨(R u68 Z1008 68),Z5395,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1815,(R Z6482 u111 111),Z1815,Z1815⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7428 u80 80),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),(R Z5413 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z6506,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7433 u64 64) u80 80),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4374,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5540,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R Z2025 u111 111),Z6824,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3199,(R Z7615 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R Z461 u14 14),Z4644,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1392,(R Z5715 u106 106),Z1392,Z1392⟩,⟨(R u60 Z2256 60),(R Z7028 u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3471,(R (R Z7729 u64 64) u110 110),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z745 79),(R Z5161 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u23 Z1564 23),Z6006,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2661,Z7207,Z2661,Z2661⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,Z5449,Z1081,Z1081⟩,⟨(R u53 Z1879 53),(R Z6593 u52 52),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2936 121),(R (R Z7459 u52 52) u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4414,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5562 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2079 u120 120),Z6889,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3246,Z7647,Z3246,Z3246⟩⟩,⟨⟨(R u79 Z532 79),(R Z4718 u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5757 u106 106) u120 120),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2346 u110 110),(R Z7075 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3539,(R (R Z7768 u52 52) u64 64),Z3539,Z3539⟩⟩,⟨⟨Z864,Z5316,Z864,Z864⟩,⟨(R u32 Z1618 32),Z6206,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2728 53),Z7243,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4280,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1118,(R Z5477 u120 120),Z1118,Z1118⟩,⟨Z1935,(R Z6716 u80 80),Z1935,Z1935⟩,⟨(R u57 Z3010 57),(R (R (R Z7486 u52 52) u80 80) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4512,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1326,Z5658,Z1326,Z1326⟩,⟨Z2147,(R Z6940 u80 80),Z2147,Z2147⟩,⟨Z3341,Z7673,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z586 68),Z5094,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1497,(R (R Z5785 u106 106) u120 120),Z1497,Z1497⟩,⟨(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),(R Z7115 u111 111),(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112)⟩,⟨Z3594,(R Z7806 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z917,(R Z5336 u120 120),Z917,Z917⟩,⟨(R u65 Z1703 65),(R Z6313 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2752 117),(R (R Z7305 u52 52) u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4330 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1143 23),(R Z5505 u120 120),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z1977,(R Z6762 u52 52),Z1977,Z1977⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7533,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4576 u106 106) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5681,Z1352,Z1352⟩,⟨Z2215,(R Z6990 u52 52),Z2215,Z2215⟩,⟨Z3413,(R Z7695 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z634 78),Z5129,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1533,Z5830,Z1533,Z1533⟩,⟨Z2600,(R Z7144 u64 64),Z2600,Z2600⟩,⟨Z3644,(R (R Z7840 u52 52) u111 111),Z3644,Z3644⟩⟩,⟨⟨Z970,(R Z5377 u106 106),Z970,Z970⟩,⟨Z1770,Z6450,Z1770,Z1770⟩,⟨(R u117 Z2788 117),(R (R Z7407 u80 80) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R Z5421 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),(R Z6522 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2919 57),(R Z7437 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4382 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1235,(R Z5545 u106 106),Z1235,Z1235⟩,⟨Z2030,Z6830,Z2030,Z2030⟩,⟨(R Z3208 u110 110),Z7634,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z472 78),Z4687,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1396,Z5723,Z1396,Z1396⟩,⟨(R u112 Z2275 112),(R (R Z7034 u52 52) u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3489,(R Z7739 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R Z5168 u120 120),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u79 Z1591 79),Z6077,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7213 u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4174 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z5456,Z1093,Z1093⟩,⟨(R u117 Z1903 117),(R Z6638 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2943 121),(R (R Z7464 u80 80) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4420,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1282,(R Z5573 u120 120),Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z6900 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3261 u111 111),(R Z7651 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z548 4),Z4731,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1455,(R Z5763 u106 106),Z1455,Z1455⟩,⟨Z2356,(R (R Z7080 u52 52) u80 80),Z2356,Z2356⟩,⟨Z3564,(R Z7783 u110 110),Z3564,Z3564⟩⟩,⟨⟨Z887,Z5321,Z887,Z887⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6222 u111 111),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2736 53),(R Z7256 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4300 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1122,Z5483,Z1122,Z1122⟩,⟨Z1945,(R Z6728 u111 111),Z1945,Z1945⟩,⟨(R u57 Z3014 57),Z7501,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4524,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,(R Z5663 u106 106),Z1331,Z1331⟩,⟨(R Z2157 u58 58),Z6953,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3355,(R Z7677 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z619,Z5101,Z619,Z619⟩,⟨(R u32 Z1501 32),Z5795,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7119,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3614,(R Z7819 u110 110),Z3614,Z3614⟩⟩,⟨⟨(R u23 Z930 23),Z5354,(R u23 Z930 23),(R u23 Z930 23)⟩,⟨Z1729,(R (R Z6342 u52 52) u80 80),Z1729,Z1729⟩,⟨(R u53 Z2756 53),Z7337,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4340,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1153 23),Z5523,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1985,(R Z6782 u80 80),Z1985,Z1985⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7548 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4586 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1366,Z5686,Z1366,Z1366⟩,⟨Z2230,(R Z7008 u64 64),Z2230,Z2230⟩,⟨Z3422,(R Z7702 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u79 Z641 79),Z5136,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u78 Z1543 78),Z5855,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2607,(R (R Z7168 u52 52) u110 110),Z2607,Z2607⟩,Z3675⟩,⟨⟨(R u4 Z982 4),Z5384,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1797,Z6458,Z1797,Z1797⟩,⟨(R u53 Z2808 53),(R Z7417 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4132,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),(R Z5427 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z6542,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2926 57),(R (R Z7442 u52 52) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4390,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1253 57),(R Z5550 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2046,Z6850,Z2046,Z2046⟩,⟨Z3231,Z7638,Z3231,Z3231⟩⟩,⟨⟨(R Z514 u15 15),(R Z4694 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5739 u120 120),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2310,Z7041,Z2310,Z2310⟩,⟨Z3498,(R Z7747 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z814 1),Z5181,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6100 u64 64),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7229,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4188,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1102,(R Z5465 u106 106),Z1102,Z1102⟩,⟨(R u117 Z1911 117),(R Z6678 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2979 121),(R (R Z7471 u80 80) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u23 Z291 23),Z4482,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1302,Z5579,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z6906,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7658 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z557 4),Z5076,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1470,(R Z5774 u106 106),Z1470,Z1470⟩,⟨Z2415,Z7088,Z2415,Z2415⟩,⟨Z3572,(R (R Z7791 u110 110) u111 111),Z3572,Z3572⟩⟩,⟨⟨Z899,Z5326,Z899,Z899⟩,⟨(R u1 Z1663 1),Z6266,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2740 117),(R Z7280 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4308,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1126,Z5494,Z1126,Z1126⟩,⟨Z1963,Z6740,Z1963,Z1963⟩,⟨(R u121 Z3038 121),(R Z7508 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4552,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1338,(R (R Z5668 u106 106) u120 120),Z1338,Z1338⟩,⟨Z2193,(R Z6970 u64 64),Z2193,Z2193⟩,⟨Z3376,(R (R Z7683 u52 52) u110 110),Z3376,Z3376⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z5106,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1507,(R Z5807 u120 120),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7124 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3619,(R (R Z7827 u110 110) u111 111),Z3619,Z3619⟩⟩,⟨⟨Z947,Z5361,Z947,Z947⟩,⟨Z1741,Z6378,Z1741,Z1741⟩,⟨(R u53 Z2760 53),Z7377,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4354 u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u23 Z1186 23),(R Z5528 u120 120),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z1998,(R (R Z6791 u52 52) u80 80),Z1998,Z1998⟩,⟨Z3158,Z7568,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z427 65),Z4600,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5700,Z1378,Z1378⟩,⟨(R Z2238 u111 111),(R Z7015 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3428,(R Z7708 u110 110),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z695 78),Z5146,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1548 u96 96),Z5862,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2613,(R Z7190 u80 80),Z2613,Z2613⟩,Z3690⟩,⟨⟨(R u68 Z1002 68),Z5391,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1808,Z6471,Z1808,Z1808⟩,⟨(R u53 Z2818 53),(R Z7425 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4146,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z5444 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),(R Z6558 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2930 121),(R (R Z7450 u80 80) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4405 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z5557,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2061 112),(R Z6873 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3235 u64 64),(R Z7642 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4713 u120 120),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1441 u96 96),(R Z5748 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2321,(R Z7068 u80 80),Z2321,Z2321⟩,⟨Z3531,(R Z7762 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z5189 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1611 32),Z6150,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2723 53),(R Z7234 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3752⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4266,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1110,(R Z5471 u106 106),Z1110,Z1110⟩,⟨Z1919,(R (R Z6697 u64 64) u110 110),Z1919,Z1919⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7477 u52 52) u80 80),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4498 u120 120),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1312 u58 58),Z5586,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2138,(R Z6931 u64 64),Z2138,Z2138⟩,⟨Z3331,(R Z7665 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z564 4),Z5082,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1474,(R (R Z5779 u106 106) u120 120),Z1474,Z1474⟩,⟨(R (R Z2426 u15 15) u48 48),Z7109,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3579,Z7797,Z3579,Z3579⟩⟩,⟨⟨Z913,Z5331,Z913,Z913⟩,⟨(R u65 Z1692 65),(R Z6302 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),(R Z7295 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4316,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1131 23),(R Z5499 u120 120),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z1973,(R Z6747 u64 64),Z1973,Z1973⟩,⟨(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),Z7514,(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4566 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1342,Z5675,Z1342,Z1342⟩,⟨Z2200,(R Z6981 u64 64),Z2200,Z2200⟩,⟨Z3384,Z7688,Z3384,Z3384⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5113,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1515 32),(R Z5824 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7133 u110 110),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3635,(R (R Z7832 u52 52) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z966 u87 87),Z5371,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1762 u106 106),Z6426,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2784 117),(R Z7401 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4362,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1197 32),Z5534,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2013,Z6812,Z2013,Z2013⟩,⟨(R Z3182 u64 64),Z7578,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨Z1388,Z5707,Z1388,Z1388⟩,⟨Z2242,(R Z7023 u110 110),Z2242,Z2242⟩,⟨Z3445,(R Z7715 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5153 u106 106) u120 120),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1557 32),(R Z5947 u52 52),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2649,(R Z7196 u80 80),Z2649,Z2649⟩,Z3707⟩,⟨⟨(R u68 Z1010 68),Z5396,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1816,(R Z6486 u52 52),Z1816,Z1816⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7429 u80 80),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5414 u120 120),Z1023,Z1023⟩,⟨(R u4 Z1831 4),Z6510,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7434 u80 80),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4376,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5541,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R Z2027 u111 111),(R Z6825 u110 110),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z3205 u110 110),(R Z7616 u52 52),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z462 u14 14),Z4648,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1393,(R Z5716 u106 106),Z1393,Z1393⟩,⟨(R u60 Z2258 60),(R Z7030 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3472,(R (R Z7731 u64 64) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u79 Z748 79),Z5163,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1566,(R Z6022 u52 52),Z1566,Z1566⟩,⟨Z2663,Z7208,Z2663,Z2663⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,(R Z5450 u120 120),Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R Z6594 u52 52),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2937 121),(R (R Z7460 u64 64) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4416,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1277 121),Z5564,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,⟨(R Z3258 u111 111),(R Z7648 u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4719 u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5759 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2347 u111 111),(R Z7076 u80 80),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3540,(R Z7772 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z875,(R Z5317 u106 106),Z875,Z875⟩,⟨(R u32 Z1620 32),Z6210,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2729 53),(R Z7244 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4284,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1119,Z5479,Z1119,Z1119⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,⟨(R u57 Z3011 57),(R (R (R Z7487 u64 64) u80 80) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4514 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1327,(R Z5659 u120 120),Z1327,Z1327⟩,⟨Z2149,(R (R Z6943 u80 80) u111 111),Z2149,Z2149⟩,⟨Z3351,(R Z7674 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z587 68),Z5096,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1498,(R Z5788 u106 106),Z1498,Z1498⟩,⟨(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R Z7116 u52 52),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112)⟩,⟨Z3595,(R Z7810 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R u23 Z922 23),Z5338,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1706,(R Z6326 u80 80),Z1706,Z1706⟩,⟨Z2753,Z7332,Z2753,Z2753⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4332 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1146 23),Z5508,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1978,(R Z6779 u80 80),Z1978,Z1978⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7539,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4582 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5682,Z1358,Z1358⟩,⟨Z2219,(R Z6991 u64 64),Z2219,Z2219⟩,⟨Z3417,(R Z7696 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z635 78),Z5130,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u78 Z1534 78),(R Z5833 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2601,Z7146,Z2601,Z2601⟩,⟨Z3645,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3645,Z3645⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5378 u106 106) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6453,Z1782,Z1782⟩,⟨(R u117 Z2789 117),(R (R Z7410 u64 64) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4126,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5423,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u68 Z1851 68),(R Z6526 u52 52),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2920 57),(R Z7438 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4384 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R Z5546 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,Z6833,Z2033,Z2033⟩,⟨(R Z3209 u110 110),Z7635,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u78 Z478 78),Z4688,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u60 Z1398 60),Z5727,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7035 u64 64) u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3491,(R Z7740 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),Z5171,(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨Z1592,Z6078,Z1592,Z1592⟩,⟨(R (R Z2714 u120 120) u124 124),Z7216,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4176 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,(R Z5460 u120 120),Z1097,Z1097⟩,⟨(R u117 Z1905 117),(R Z6642 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2944 121),(R (R Z7465 u80 80) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4474 u106 106),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1288,Z5575,Z1288,Z1288⟩,⟨(R u121 Z2121 121),(R Z6902 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3263 u111 111),Z7654,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z551 4),Z4732,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1459,(R (R Z5764 u106 106) u120 120),Z1459,Z1459⟩,⟨Z2365,(R (R Z7081 u64 64) u80 80),Z2365,Z2365⟩,⟨Z3566,(R Z7785 u52 52),Z3566,Z3566⟩⟩,⟨⟨Z888,Z5322,Z888,Z888⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6226 u52 52),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2737 117),(R Z7264 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4305,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,(R Z5484 u120 120),Z1123,Z1123⟩,⟨Z1948,(R Z6730 u64 64),Z1948,Z1948⟩,⟨(R u57 Z3015 57),Z7502,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4538 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1335,(R Z5664 u106 106),Z1335,Z1335⟩,⟨(R Z2159 u58 58),(R Z6957 u52 52),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3372,(R Z7678 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5103,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1502 32),(R Z5803 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7120,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3615,(R Z7821 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u23 Z935 23),Z5355,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1734,(R (R Z6346 u64 64) u80 80),Z1734,Z1734⟩,⟨(R u53 Z2757 53),Z7338,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4346,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1155 23),Z5524,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1986,(R Z6785 u80 80),Z1986,Z1986⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7553 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4587 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5694 u120 120),Z1372,Z1372⟩,⟨Z2235,Z7009,Z2235,Z2235⟩,⟨Z3424,(R Z7703 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z683 78),Z5137,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1544,Z5856,Z1544,Z1544⟩,⟨Z2608,(R (R Z7169 u64 64) u110 110),Z2608,Z2608⟩,Z3677⟩,⟨⟨(R u4 Z984 4),(R Z5386 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1802,Z6466,Z1802,Z1802⟩,⟨(R u53 Z2809 53),(R (R Z7422 u64 64) u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),Z5429,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6546,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2927 57),(R (R Z7443 u64 64) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4392,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1254 57),Z5553,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2052 u48 48),(R Z6852 u110 110),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3232 u64 64),(R Z7639 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4696 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5741,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2316,Z7042,Z2316,Z2316⟩,⟨Z3527,(R Z7753 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z819 1),Z5182,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1607 32),(R Z6110 u80 80),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7230,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4254,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R Z5467 u106 106),Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R Z6682 u52 52),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2981 121),(R (R Z7472 u52 52) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4484,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1305,Z5580,Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z6910,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R Z7659 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z560 4),(R Z5078 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1471,(R (R Z5775 u106 106) u120 120),Z1471,Z1471⟩,⟨Z2418,(R Z7093 u52 52),Z2418,Z2418⟩,⟨Z3574,(R (R Z7793 u64 64) u110 110),Z3574,Z3574⟩⟩,⟨⟨Z901,Z5328,Z901,Z901⟩,⟨(R u1 Z1672 1),(R Z6282 u111 111),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2741 117),(R Z7281 u52 52),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4310,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1127,(R Z5495 u120 120),Z1127,Z1127⟩,⟨Z1969,Z6742,Z1969,Z1969⟩,⟨(R u121 Z3039 121),(R Z7510 u52 52),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4556 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1339,(R Z5670 u106 106),Z1339,Z1339⟩,⟨Z2194,Z6976,Z2194,Z2194⟩,⟨Z3378,(R (R Z7684 u64 64) u110 110),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5107,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1509,(R Z5812 u120 120),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7126 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3620,(R (R Z7828 u52 52) u110 110),Z3620,Z3620⟩⟩,⟨⟨Z952,Z5362,Z952,Z952⟩,⟨Z1744,Z6379,Z1744,Z1744⟩,⟨(R u53 Z2761 53),(R Z7386 u52 52),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4355 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5530,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2001,Z6800,Z2001,Z2001⟩,⟨(R (R Z3179 u58 58) u64 64),Z7572,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4606 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5701,Z1381,Z1381⟩,⟨Z2239,(R Z7018 u110 110),Z2239,Z2239⟩,⟨Z3430,(R Z7709 u111 111),Z3430,Z3430⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z5147,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1553,(R Z5864 u120 120),Z1553,Z1553⟩,⟨(R Z2634 u52 52),(R Z7191 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3691⟩,⟨⟨(R u68 Z1004 68),Z5392,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1813,(R Z6478 u110 110),Z1813,Z1813⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7426 u80 80),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u87 87),Z5445,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1864 68),(R Z6562 u52 52),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2932 121),(R (R Z7451 u52 52) u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,(R Z4406 u120 120),Z228,Z228⟩,⟨(R u121 Z1270 121),Z5558,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2065 112),(R (R Z6880 u64 64) u110 110),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3237,Z7643,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z526 79),(R Z4714 u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5749 u120 120),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7070 u80 80),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3534,(R (R Z7764 u52 52) u110 110),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),Z5192,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1612 32),(R Z6162 u52 52),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2724 53),(R Z7237 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4270,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,(R Z5472 u106 106),Z1113,Z1113⟩,⟨Z1924,(R (R Z6702 u52 52) u111 111),Z1924,Z1924⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7479 u80 80) u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z334,(R Z4500 u120 120),Z334,Z334⟩,⟨Z1317,(R Z5653 u106 106),Z1317,Z1317⟩,⟨Z2140,(R Z6934 u80 80),Z2140,Z2140⟩,⟨Z3335,(R Z7666 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u68 Z574 68),(R Z5084 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,(R Z5781 u106 106),Z1485,Z1485⟩,⟨(R u112 Z2497 112),Z7110,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3589,(R Z7800 u111 111),Z3589,Z3589⟩⟩,⟨⟨Z914,Z5332,Z914,Z914⟩,⟨(R u65 Z1694 65),(R Z6305 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2747 117),(R Z7299 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4322,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1135 23),Z5501,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z1974 u110 110),(R Z6749 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R Z7520 u52 52),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4568 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1343,(R Z5676 u120 120),Z1343,Z1343⟩,⟨Z2207,Z6983,Z2207,Z2207⟩,⟨Z3385,Z7691,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z631 78),Z5114,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1518,Z5826,Z1518,Z1518⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7136 u64 64),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3637,(R Z7834 u111 111),Z3637,Z3637⟩⟩,⟨⟨Z967,Z5372,Z967,Z967⟩,⟨(R Z1763 u106 106),(R Z6438 u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2785 117),(R Z7403 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4363,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1202 32),Z5536,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2016,Z6818,Z2016,Z2016⟩,⟨(R Z3183 u58 58),(R Z7586 u52 52),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z440,(R Z4634 u120 120),Z440,Z440⟩,⟨Z1389,(R Z5709 u106 106),Z1389,Z1389⟩,⟨(R u60 Z2245 60),(R Z7024 u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3446,(R Z7721 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5155 u106 106),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u32 (R u23 Z1558 23) 32),(R Z5950 u64 64),(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2658,(R (R Z7198 u80 80) u110 110),Z2658,Z2658⟩,Z3710⟩,⟨⟨(R u68 Z1012 68),(R Z5404 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,(R Z6492 u64 64),Z1818,Z1818⟩,⟨(R u117 Z2843 117),(R (R Z7430 u80 80) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5417,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u4 Z1833 4),(R Z6517 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2883 u64 64),(R Z7435 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z4378,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5542 u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R Z2028 u111 111),(R Z6827 u52 52),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3206,(R (R Z7632 u52 52) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z464,Z4685,Z464,Z464⟩,⟨Z1394,Z5720,Z1394,Z1394⟩,⟨(R Z2264 u48 48),(R (R Z7031 u110 110) u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3475,(R (R Z7732 u52 52) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),Z5164,(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u23 Z1568 23),(R Z6042 u80 80),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2665,Z7209,Z2665,Z2665⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4166,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z5452,Z1088,Z1088⟩,⟨(R u53 Z1888 53),(R Z6622 u52 52),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2938 121),(R Z7461 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4417,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1279 121),Z5565,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z6895,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3259,(R Z7649 u111 111),Z3259,Z3259⟩⟩,⟨⟨Z543,(R Z4720 u120 120),Z543,Z543⟩,⟨Z1447,(R Z5760 u106 106),Z1447,Z1447⟩,⟨Z2353,(R Z7077 u80 80),Z2353,Z2353⟩,⟨Z3553,(R Z7773 u111 111),Z3553,Z3553⟩⟩,⟨⟨Z882,Z5318,Z882,Z882⟩,⟨(R u32 Z1623 32),Z6214,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2732 53),(R Z7245 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4290,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1120,Z5480,Z1120,Z1120⟩,⟨Z1939,Z6724,Z1939,Z1939⟩,⟨(R u57 Z3012 57),Z7495,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4516 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1328,Z5661,Z1328,Z1328⟩,⟨Z2151,(R (R Z6944 u52 52) u80 80),Z2151,Z2151⟩,⟨Z3352,(R Z7675 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R Z5098 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,(R Z5792 u120 120),Z1499,Z1499⟩,⟨(R u112 (R (R Z2505 u80 80) u111 111) 112),(R Z7117 u64 64),(R u112 (R (R Z2505 u80 80) u111 111) 112),(R u112 (R (R Z2505 u80 80) u111 111) 112)⟩,⟨Z3596,(R (R Z7814 u64 64) u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u23 Z924 23),Z5339,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1712,(R Z6330 u80 80),Z1712,Z1712⟩,⟨(R u53 Z2754 53),Z7333,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4334,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1150 23),Z5521,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1982,(R Z6780 u80 80),Z1982,Z1982⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7540,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4584 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1363,(R Z5683 u120 120),Z1363,Z1363⟩,⟨Z2224,(R Z7000 u64 64),Z2224,Z2224⟩,⟨Z3418,Z7699,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z638 79),Z5132,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1535,(R Z5834 u120 120),Z1535,Z1535⟩,⟨Z2602,(R Z7149 u111 111),Z2602,Z2602⟩,⟨Z3647,(R (R (R Z7851 u52 52) u64 64) u110 110),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z976 4),(R Z5380 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,Z6454,Z1787,Z1787⟩,⟨Z2806,(R Z7412 u80 80),Z2806,Z2806⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),Z5425,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),(R Z6529 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2921 57),(R (R Z7440 u80 80) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),Z4386,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R Z5547 u106 106) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2036,(R Z6837 u52 52),Z2036,Z2036⟩,⟨Z3211,Z7636,Z3211,Z3211⟩⟩,⟨⟨(R Z490 u106 106),Z4690,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z5728 u120 120),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2295,(R (R Z7036 u52 52) u64 64),Z2295,Z2295⟩,⟨Z3493,Z7743,Z3493,Z3493⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5178,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u79 Z1595 79),(R Z6094 u52 52),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2715 u120 120),Z7220,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4182,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,Z5462,Z1098,Z1098⟩,⟨(R u117 Z1907 117),(R Z6646 u52 52),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2945 121),(R (R Z7466 u52 52) u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z277,(R Z4476 u106 106),Z277,Z277⟩,⟨Z1299,Z5576,Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6903,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u112 Z3293 112),(R Z7656 u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z554 4),Z5073,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1464,(R Z5766 u106 106),Z1464,Z1464⟩,⟨Z2412,Z7083,Z2412,Z2412⟩,⟨Z3568,(R Z7788 u111 111),Z3568,Z3568⟩⟩,⟨⟨Z895,(R Z5323 u120 120),Z895,Z895⟩,⟨(R (R u32 Z1631 32) u64 64),Z6246,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2738 117),(R Z7275 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4306,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,Z5486,Z1124,Z1124⟩,⟨Z1949,(R Z6733 u80 80),Z1949,Z1949⟩,⟨(R u121 Z3036 121),Z7504,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4540 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1336,(R Z5666 u106 106),Z1336,Z1336⟩,⟨(R Z2161 u58 58),(R Z6958 u64 64),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3373,(R Z7680 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5104,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1504 32),Z5805,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7122,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3616,(R Z7822 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z941,Z5357,Z941,Z941⟩,⟨Z1735,Z6374,Z1735,Z1735⟩,⟨(R u53 Z2758 53),(R Z7342 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4350,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5526,Z1182,Z1182⟩,⟨Z1992,(R Z6787 u80 80),Z1992,Z1992⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7554 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4588 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,Z5696,Z1373,Z1373⟩,⟨(R Z2236 u111 111),Z7010,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3425,(R Z7704 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z684 78),Z5142,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1545 78),(R Z5858 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2609,(R (R Z7170 u52 52) u111 111),Z2609,Z2609⟩,Z3684⟩,⟨⟨(R u4 Z987 4),Z5388,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1803,Z6469,Z1803,Z1803⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7423 u80 80),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1059 117),Z5430,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z6550,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2928 57),(R Z7444 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4398,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1256,Z5554,Z1256,Z1256⟩,⟨(R Z2055 u48 48),(R Z6855 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3233 u64 64),(R Z7640 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z517,Z4702,Z517,Z517⟩,⟨Z1422,Z5742,Z1422,Z1422⟩,⟨Z2318,(R Z7051 u52 52),Z2318,Z2318⟩,⟨Z3528,(R Z7758 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z840 65),Z5185,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),Z6122,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2721 53),Z7232,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4258,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,(R Z5468 u106 106),Z1107,Z1107⟩,⟨(R u117 Z1914 117),(R (R Z6690 u110 110) u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7475 u80 80) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z316 79),Z4494,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1310 u58 58),(R Z5582 u120 120),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2131 u106 106),(R Z6914 u111 111),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3321,Z7661,Z3321,Z3321⟩⟩,⟨⟨(R u4 Z561 4),Z5079,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1472,(R Z5777 u106 106),Z1472,Z1472⟩,⟨(R (R Z2423 u15 15) u48 48),Z7107,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3575,(R (R Z7794 u52 52) u111 111),Z3575,Z3575⟩⟩,⟨⟨Z908,Z5329,Z908,Z908⟩,⟨Z1680,(R Z6286 u52 52),Z1680,Z1680⟩,⟨(R u117 Z2742 117),(R (R Z7288 u52 52) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4312,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1128,Z5497,Z1128,Z1128⟩,⟨(R Z1971 u110 110),Z6743,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3040 121),(R Z7511 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4558 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1340,(R Z5671 u106 106),Z1340,Z1340⟩,⟨Z2196,(R Z6979 u111 111),Z2196,Z2196⟩,⟨Z3380,(R (R Z7686 u64 64) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5109,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1511 32),(R Z5813 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7129,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3629,(R (R Z7829 u64 64) u110 110),Z3629,Z3629⟩⟩,⟨⟨Z958,Z5365,Z958,Z958⟩,⟨(R Z1760 u106 106),(R Z6394 u52 52),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2762 53),(R (R Z7394 u64 64) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4356 u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5531,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2007,(R Z6804 u52 52),Z2007,Z2007⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7576 u52 52),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4608 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5703 u120 120),Z1384,Z1384⟩,⟨(R Z2240 u111 111),(R Z7020 u52 52),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3441,(R Z7710 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5149 u106 106),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u32 Z1554 32),Z5868,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2635 u52 52),(R Z7194 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3692⟩,⟨⟨(R u68 Z1006 68),(R Z5393 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1814,(R Z6481 u111 111),Z1814,Z1814⟩,⟨(R u53 Z2820 53),(R Z7427 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4152 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5446,Z1076,Z1076⟩,⟨Z1871,(R Z6568 u64 64),Z1871,Z1871⟩,⟨(R u121 Z2933 121),(R (R Z7452 u64 64) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z244,(R Z4407 u120 120),Z244,Z244⟩,⟨(R u121 Z1271 121),Z5560,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2067 112),(R (R Z6883 u52 52) u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3242,Z7644,Z3242,Z3242⟩⟩,⟨⟨Z529,(R Z4715 u120 120),Z529,Z529⟩,⟨(R (R Z1443 u96 96) u124 124),Z5752,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7071 u80 80),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3536,(R (R Z7765 u64 64) u110 110),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z854 65),Z5313,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1614 32),Z6186,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2725 53),Z7240,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,Z5473,Z1114,Z1114⟩,⟨Z1926,(R (R Z6705 u64 64) u111 111),Z1926,Z1926⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R (R Z7484 u52 52) u80 80) u110 110),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u4 Z335 4),Z4508,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1320,Z5655,Z1320,Z1320⟩,⟨Z2141,(R Z6936 u80 80),Z2141,Z2141⟩,⟨Z3337,(R Z7670 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z580 68),Z5086,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,(R Z5782 u106 106),Z1495,Z1495⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),Z7112,(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,⟨Z3591,(R Z7801 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z915,Z5334,Z915,Z915⟩,⟨(R u65 Z1698 65),(R Z6306 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2748 117),(R Z7300 u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4324,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1136 23),Z5502,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨(R Z1975 u110 110),Z6750,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R Z7521 u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z387,(R Z4572 u106 106),Z387,Z387⟩,⟨Z1347,Z5678,Z1347,Z1347⟩,⟨Z2210,Z6986,Z2210,Z2210⟩,⟨Z3386,(R Z7693 u110 110),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z632 78),Z5127,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1531,Z5827,Z1531,Z1531⟩,⟨(R Z2585 u58 58),(R Z7142 u111 111),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3641,(R (R Z7837 u110 110) u111 111),Z3641,Z3641⟩⟩,⟨⟨(R Z968 u87 87),(R Z5374 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1764 u106 106),(R Z6442 u52 52),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2786 117),(R Z7404 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4364,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5537,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2022,Z6821,Z2022,Z2022⟩,⟨(R (R Z3184 u58 58) u64 64),(R Z7587 u64 64),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨Z450,(R Z4635 u120 120),Z450,Z450⟩,⟨Z1390,(R Z5711 u106 106),Z1390,Z1390⟩,⟨(R u60 Z2250 60),(R Z7025 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3469,(R Z7723 u110 110),Z3469,Z3469⟩⟩,⟨⟨(R u79 Z742 79),(R Z5156 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1560 32),(R Z5970 u80 80),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2659,(R (R Z7199 u80 80) u111 111),Z2659,Z2659⟩,Z3712⟩,⟨⟨(R u68 Z1013 68),Z5407,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),Z6494,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2844 117),(R (R Z7431 u80 80) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28647 ok28647)
