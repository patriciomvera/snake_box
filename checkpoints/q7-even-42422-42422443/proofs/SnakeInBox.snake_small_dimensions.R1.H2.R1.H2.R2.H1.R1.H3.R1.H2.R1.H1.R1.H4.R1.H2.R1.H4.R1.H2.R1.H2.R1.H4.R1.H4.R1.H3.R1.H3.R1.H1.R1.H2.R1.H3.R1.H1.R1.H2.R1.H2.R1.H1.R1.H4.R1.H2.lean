import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s14963 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14362001462) (lf 548869) (lf 548869)) (node (lf 8707709976289488486564) (lf 999902481301864468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832771233) (lf 86870479323166)) (node (node (lf 81000834017446539126980612) (lf 981902374967394390) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716906541208) (lf 122058407657532) (lf 101716906541208) (lf 101716906541208)) (lf 2007267) (lf 102258474139676)) (node (node (lf 84023517438318590189256710) (lf 1022413883174158368) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 127008023060679) (lf 3326223) (lf 810734802667208734)) (node (node (lf 999887088878010510) (lf 990873291277369356) (lf 999887088878010510) (lf 999887088878010510)) (lf 12544308434414017740820) (lf 3293529) (lf 981879285223211052))) (node (node (node (lf 106501) (lf 12482887738) (lf 106501) (lf 106501)) (node (lf 1071953480082833550) (lf 122055857520662) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 909421) (lf 1089590)) (node (node (lf 711647915559436422) (lf 1022398488668962828) (lf 711647915559436422) (lf 711647915559436422)) (lf 33538661785629) (lf 958517) (lf 102262903357468)) (node (node (lf 3825410069) (lf 138003608764448) (lf 3825410069) (lf 3825410069)) (lf 14698504331) (lf 3195173) (lf 7896125284738862252062)) (node (node (lf 8338730055520019054755) (lf 990888684440387596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103367511405016791359471638) (lf 3252619) (lf 981880384600621102))) (node (node (node (lf 139271) (lf 102263038115898) (lf 139271) (lf 139271)) (node (lf 12550824083) (lf 7969786161343779700768) (lf 12550824083) (lf 12550824083)) (lf 1859787) (lf 1884295)) (node (node (lf 10805715087) (lf 1022399588314824718) (lf 10805715087) (lf 10805715087)) (lf 69823216672799) (lf 1040507) (lf 119855223881756)) (node (node (lf 6107160605) (lf 1022431476971077688) (lf 6107160605) (lf 6107160605)) (lf 8707854109071898132620) (lf 3424567) (lf 963857190132301854)) (node (node (lf 127005338427555) (lf 720654009865863182) (lf 127005338427555) (lf 127005338427555)) (lf 5973385241) (lf 3473791) (lf 98964368638004))) (node (node (node (lf 1646761) (lf 981902372551442510) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759956) (lf 7969930276531855818784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 8523735087) (lf 837764092583575580)) (node (node (lf 1220629) (lf 1022425976996937748) (lf 1220629) (lf 1220629)) (lf 14161600707) (lf 3416479) (lf 774706005782396958)) (node (node (lf 33537050976269) (lf 124809469542470) (lf 33537050976269) (lf 33537050976269)) (lf 6107586627) (lf 3342663) (lf 94563234922540)) (node (node (lf 11745452195) (lf 7674566191972782178324) (lf 11745452195) (lf 11745452195)) (lf 14967070935) (lf 783713199668314117) (lf 102263037575222)))) (node (node (node (node (lf 548883) (lf 119855223881782) (lf 548883) (lf 548883)) (node (lf 8707709976289488437388) (lf 990900779605344276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1777825) (lf 954857687928700972)) (node (node (lf 112711552868493) (lf 117656200904790) (lf 112711552868493) (lf 112711552868493)) (node (lf 1126003273486450858) (lf 990906280519008326) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 2023651) (lf 117653515976732)) (node (node (lf 118208171532435) (lf 87967574507552) (lf 118208171532435) (lf 118208171532435)) (lf 1035945575395639430) (lf 3293461) (lf 963857187447685150)) (node (node (lf 1297054836638056472) (lf 990874390789013516) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 119311307415701) (lf 3318163) (lf 810743594062610478))) (node (node (node (lf 1155205) (lf 954865383906115642) (lf 1155205) (lf 1155205)) (node (lf 1369121227842879504) (lf 6125057710773940551712) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 909411) (lf 12483338298)) (node (node (lf 1187857) (lf 1022413881831981068) (lf 1187857) (lf 1187857)) (lf 11658900734476825231388) (lf 16443408564) (lf 112158508154908)) (node (node (lf 5973155865) (lf 1022435873675477028) (lf 5973155865) (lf 5973155865)) (lf 12249124497688531386380) (lf 3162407) (lf 918821193858514974)) (node (node (lf 1315079680977813508) (lf 990895281510252556) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 118211661586583) (lf 3187075) (lf 837768490630168628))) (node (node (node (lf 1253511) (lf 112158642389068) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 990893083829141536) (lf 31339638464533) (lf 31339638464533)) (lf 9224444023323630321834) (lf 8926511228)) (node (node (lf 11879456909) (lf 1022413881966198798) (lf 11879456909) (lf 11879456909)) (lf 12685025441) (lf 2056379) (lf 15436054556)) (node (node (lf 6107389983) (lf 124809335242812) (lf 6107389983) (lf 6107389983)) (lf 100949364581849158054887438) (lf 3359035) (lf 10604216350)) (node (node (lf 11342766245) (lf 990888684574605326) (lf 11342766245) (lf 11342766245)) (lf 1794139) (lf 94566925828124) (lf 963869284760207412))) (node (node (node (lf 9597722763) (lf 119855223881806) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 999917875270189088) (lf 34638441930791) (lf 34638441930791)) (lf 1657385143260282928) (lf 981879282806915100)) (node (node (lf 83418980732527781374738436) (lf 138003474448404) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1459208065340948484) (lf 3211529) (lf 7527055295275178770462)) (node (node (lf 4228128799) (lf 124809335406672) (lf 4228128799) (lf 4228128799)) (lf 14295916691) (lf 3178833) (lf 837764097012875308)) (node (node (lf 12550758539) (lf 7231862348601457147924) (lf 12550758539) (lf 12550758539)) (lf 122610177982622) (lf 86865042718725) (lf 112158508154934)))) (node (node (node (node (lf 1138823) (lf 15436070966) (lf 1138823) (lf 1138823)) (node (lf 34637904994319) (lf 6125039690877872898070) (lf 34637904994319) (lf 34637904994319)) (lf 811043) (lf 95666437537838)) (node (node (lf 918828891648401540) (lf 126458467942490) (lf 918828891648401540) (lf 918828891648401540)) (lf 137451504287914) (lf 2056403) (lf 8321941532)) (node (node (lf 963857191877664902) (lf 1022431475360464928) (lf 963857191877664902) (lf 963857191877664902)) (lf 14027399365) (lf 3277079) (lf 86869740535838)) (node (node (lf 10805829785) (lf 720652910354235404) (lf 10805829785) (lf 10805829785)) (lf 9003002018649834406036) (lf 3375473) (lf 837765193437495342))) (node (node (node (lf 122887) (lf 963872583160873018) (lf 122887) (lf 122887)) (node (lf 797232803100295312) (lf 6494001599448057430048) (lf 797232803100295312) (lf 797232803100295312)) (lf 109412288176133264657432618) (lf 112159112527948)) (node (node (lf 5435957263) (lf 124803965501452) (lf 5435957263) (lf 5435957263)) (lf 103916332548268) (lf 974903) (lf 8322138140)) (node (node (lf 14563877015) (lf 124809335062566) (lf 14563877015) (lf 14563877015)) (lf 121509793849485) (lf 3457325) (lf 86869740732446)) (node (node (lf 810740302977712260) (lf 990906276626694156) (lf 810740302977712260) (lf 810740302977712260)) (lf 9076798002144061571270) (lf 3416479) (lf 837768491972378676))) (node (node (node (lf 1253509) (lf 963882478899740748) (lf 1253509) (lf 1253509)) (node (lf 103915996995733) (lf 990895282852429856) (lf 103915996995733) (lf 103915996995733)) (lf 8389501005) (lf 86866653331484)) (node (node (lf 172051) (lf 124809334865934) (lf 172051) (lf 172051)) (lf 1515697) (lf 1711436586065690684) (lf 6641602572536254922782)) (node (node (lf 2214830093) (lf 15235514430) (lf 2214830093) (lf 2214830093)) (lf 1513254010252525584) (lf 3277117) (lf 86869875327006)) (node (node (lf 12416524453) (lf 990906276760911886) (lf 12416524453) (lf 12416524453)) (lf 1126021967399051466) (lf 98965106622492) (lf 98964503232564))) (node (node (node (lf 13624270987) (lf 8456732750) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 990888686185218086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 974947) (lf 11677319196)) (node (node (lf 117110136316053) (lf 1022408384944848918) (lf 117110136316053) (lf 117110136316053)) (lf 918844288368394372) (lf 3326217) (lf 1035923582410407966)) (node (node (lf 4228112399) (lf 124809469689944) (lf 4228112399) (lf 4228112399)) (lf 14698569923) (lf 3424597) (lf 11543363628)) (node (node (lf 90673421238057828838834188) (lf 792714902438805524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14967054545) (lf 963857190736281630) (lf 119852807864374)))) (node (node (node (node (lf 1335443) (lf 918836587021303866) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 990888685111476246) (lf 131403384938639) (lf 131403384938639)) (lf 1108016365720846534) (lf 954862085975212084)) (node (node (lf 81605370651179753903570950) (lf 1884286) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 68723570860085) (lf 9224480056518695862450) (lf 954865381221548060)) (node (node (lf 2214797335) (lf 120957017284640) (lf 2214797335) (lf 2214797335)) (lf 6107537483) (lf 3211553) (lf 8043618172535514284062)) (node (node (lf 2886000675) (lf 990882087370522636) (lf 2886000675) (lf 2886000675)) (lf 1761367) (lf 3359091) (lf 116559910174766))) (node (node (node (lf 1171591) (lf 981886981804605498) (lf 1171591) (lf 1171591)) (node (lf 12550840499) (lf 6789194540624220913696) (lf 12550840499) (lf 12550840499)) (lf 1941675) (lf 14228168788)) (node (node (lf 3288604689) (lf 124809334849548) (lf 3288604689) (lf 3288604689)) (lf 69823216705583) (lf 16577781975) (lf 116556688949276)) (node (node (lf 14563942553) (lf 124809335144496) (lf 14563942553) (lf 14563942553)) (lf 121509793800333) (lf 3260721) (lf 954849990877544478)) (node (node (lf 10846928735012479320070) (lf 5903633721598635327502) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9076798002144061472918) (lf 3359103) (lf 8043699249423435006004))) (node (node (node (lf 1384593) (lf 13691224140) (lf 1384593) (lf 1384593)) (node (lf 134702591025301) (lf 122056528609312) (lf 134702591025301) (lf 134702591025301)) (lf 1040495) (lf 126454440640540)) (node (node (lf 14161191059) (lf 1022405086275698708) (lf 14161191059) (lf 14161191059)) (lf 4765294659) (lf 3162371) (lf 7895981169550786134046)) (node (node (lf 4093878285) (lf 124809469526084) (lf 4093878285) (lf 4093878285)) (lf 1728595) (lf 3293509) (lf 98967589650476)) (node (node (lf 3959791659) (lf 6493974571253223391252) (lf 3959791659) (lf 3959791659)) (lf 14832853197) (lf 1105948) (lf 963872580610506806))) (node (node (node (lf 42333143965709) (lf 14228111444) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655861) (lf 120958627594296) (lf 3825655861) (lf 3825655861)) (lf 811059) (lf 954862082686615580)) (node (node (lf 954862087250813060) (lf 124809334931478) (lf 954862087250813060) (lf 954862087250813060)) (lf 1468216364241534982) (lf 3326221) (lf 7527082316872943042590)) (node (node (lf 87971601760398) (lf 6493920523659648335884) (lf 87971601760398) (lf 87971601760398)) (lf 46734814781461) (lf 3178841) (lf 963864886579478572)) (node (node (lf 97318390243469) (lf 7969822183543728963604) (lf 97318390243469) (lf 97318390243469)) (lf 1826977) (lf 126454441500702) (lf 963886874261880886))))) (node (node (node (node (node (lf 286727) (lf 117656066375734) (lf 286727) (lf 286727)) (node (lf 8707655931444491223180) (lf 936830091722735636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1810593) (lf 783720902088310828)) (node (node (lf 81000834017453136398098436) (lf 15436791894) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1531963) (lf 999913479102660668) (lf 1531963) (lf 1531963)) (lf 2007251) (lf 112155286749212)) (node (node (lf 84023517546404981246148614) (lf 1022418281220735008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 127008023044291) (lf 3178773) (lf 810734802801426462)) (node (node (lf 122056462221454) (lf 999880490532110348) (lf 122056462221454) (lf 122056462221454)) (lf 121510330785989) (lf 3359067) (lf 11543740460))) (node (node (node (lf 172037) (lf 102262903521338) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 990906277297782806) (lf 1450033) (lf 1450033)) (lf 893027) (lf 102263507501114)) (node (node (lf 783705509597364358) (lf 1022399588180606988) (lf 783705509597364358) (lf 783705509597364358)) (lf 68723570810925) (lf 8389566549) (lf 102263037575196)) (node (node (lf 5972893717) (lf 1022420480512458788) (lf 5972893717) (lf 5972893717)) (lf 1679437) (lf 3227941) (lf 8043699237328807100446)) (node (node (lf 1351717) (lf 990893082486964236) (lf 1351717) (lf 1351717)) (lf 122610110881991) (lf 3375481) (lf 981880384734838830))) (node (node (node (lf 204817) (lf 963882476215320652) (lf 204817) (lf 204817)) (node (lf 837768498751226002) (lf 990888685782564896) (lf 837768498751226002) (lf 837768498751226002)) (lf 1859755) (lf 1089660)) (node (node (lf 11879456911) (lf 1022405085873045518) (lf 11879456911) (lf 11879456911)) (lf 69823216607263) (lf 1007707) (lf 1884188)) (node (node (lf 6107389981) (lf 1022435875017654328) (lf 6107389981) (lf 6107389981)) (lf 8707854109071898083468) (lf 3178809) (lf 981871588507598878)) (node (node (lf 783718705347707014) (lf 990879888481452046) (lf 783718705347707014) (lf 783718705347707014)) (lf 1549287205854937112) (lf 3539327) (lf 116560312827956))) (node (node (node (lf 7379454317793767374980) (lf 117656066375758) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002839869819446395028) (lf 990906277968871456) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16040911023) (lf 94563234840604)) (node (node (lf 29139004497941) (lf 1022431474555158548) (lf 29139004497941) (lf 29139004497941)) (lf 8338874188302428700867) (lf 3514795) (lf 6641611579735509680158)) (node (node (lf 1302559) (lf 972891875365814352) (lf 1302559) (lf 1302559)) (lf 14430150867) (lf 3375437) (lf 11543167020)) (node (node (lf 12550791339) (lf 7969714097152671875092) (lf 12550791339) (lf 12550791339)) (lf 14967070879) (lf 783713205506916382) (lf 112155421147190)))) (node (node (node (node (lf 548899) (lf 1015862) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 990906277163565076) (lf 1433647) (lf 1433647)) (lf 1712289) (lf 11543814188)) (node (node (lf 774698310208405636) (lf 15436824666) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 137451571470514) (lf 122060556255302) (lf 137451571470514) (lf 137451571470514)) (lf 2023635) (lf 119852807667740)) (node (node (lf 711652314142883974) (lf 124805307678752) (lf 711652314142883974) (lf 711652314142883974)) (lf 13490512069) (lf 3162391) (lf 981871586225602590)) (node (node (lf 1297054836638056464) (lf 6493974566855176880140) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 121510330671253) (lf 3514795) (lf 95662746550318))) (node (node (node (lf 1220741) (lf 954865384040333370) (lf 1220741) (lf 1220741)) (node (lf 11879702701) (lf 6493992592248802672672) (lf 11879702701) (lf 11879702701)) (lf 909387) (lf 112155421147141)) (node (node (lf 1140973581) (lf 828739303894351884) (lf 1140973581) (lf 1140973581)) (lf 12685107381) (lf 2023543) (lf 112158642372636)) (node (node (lf 10268893333) (lf 124809335046180) (lf 10268893333) (lf 10268893333)) (lf 12249124496039062568972) (lf 3211559) (lf 954849988058923038)) (node (node (lf 99517413531813) (lf 999902480764993548) (lf 99517413531813) (lf 99517413531813)) (lf 135804653068487) (lf 3219847) (lf 98961281433652))) (node (node (node (lf 1384583) (lf 954875279644983372) (lf 1384583) (lf 1384583)) (node (lf 33538661720085) (lf 999900283083882528) (lf 33538661720085) (lf 33538661720085)) (lf 1024109) (lf 9060728956)) (node (node (lf 14026940557) (lf 1022418280012775438) (lf 14026940557) (lf 14026940557)) (lf 1548465) (lf 1711436586065756268) (lf 15436070940)) (node (node (lf 6107389971) (lf 138003474776124) (lf 6107389971) (lf 6107389971)) (lf 1712209) (lf 3391803) (lf 10604232734)) (node (node (lf 11879653543) (lf 999902480899211278) (lf 11879653543) (lf 11879653543)) (lf 1558312547387064394) (lf 95666437472284) (lf 1035947773142974516))) (node (node (node (lf 11476770955) (lf 1015886) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930775) (lf 122060555943968) (lf 34638441930775) (lf 34638441930775)) (lf 974965) (lf 11543085084)) (node (node (lf 83418980840616371656237060) (lf 124809469132820) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1459212463857246212) (lf 3227913) (lf 783713201815928862)) (node (node (lf 34636831121431) (lf 124809469624400) (lf 34636831121431) (lf 34636831121431)) (lf 14698602707) (lf 3244369) (lf 918828890305691692)) (node (node (lf 1417261) (lf 990882087907393556) (lf 1417261) (lf 1417261)) (lf 14967087321) (lf 918821194462494750) (lf 112158642372662)))) (node (node (node (node (lf 1204359) (lf 8456732726) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 720658407912374294) (lf 34637770711055) (lf 34637770711055)) (lf 1892579) (lf 837765197128482862)) (node (node (lf 1171471) (lf 126458467958874) (lf 1171471) (lf 1171471)) (lf 1548349) (lf 1859795) (lf 8456159260)) (node (node (lf 963857191810515078) (lf 972865487086747680) (lf 963857191810515078) (lf 963857191810515078)) (lf 14564270277) (lf 3293463) (lf 86869874753566)) (node (node (lf 1319071) (lf 7674566187574735667212) (lf 1319071) (lf 1319071)) (lf 9002984002601856041108) (lf 3457393) (lf 8043618181331607306286))) (node (node (node (lf 188423) (lf 963872583295090746) (lf 188423) (lf 188423)) (node (lf 1466419) (lf 747685503234785312) (lf 1466419) (lf 1466419)) (lf 1958125) (lf 112159246745676)) (node (node (lf 2214731789) (lf 1022425976460066828) (lf 2214731789) (lf 2214731789)) (lf 34638576148527) (lf 8523800663) (lf 8456355868)) (node (node (lf 10805780629) (lf 124809469280294) (lf 10805780629) (lf 10805780629)) (lf 121510062301381) (lf 3522861) (lf 86869874950174)) (node (node (lf 810742502000967812) (lf 990910674673270796) (lf 810742502000967812) (lf 810742502000967812)) (lf 8191327264458147414166) (lf 3441021) (lf 8043618184630142189620))) (node (node (node (lf 1384581) (lf 981896877275037772) (lf 1384581) (lf 1384581)) (node (lf 103916265447589) (lf 999902482107170848) (lf 103916265447589) (lf 103916265447589)) (lf 8389500973) (lf 954849988058529820)) (node (node (lf 188435) (lf 138003474399246) (lf 188435) (lf 188435)) (lf 1515681) (lf 1720444884832141422) (lf 774706000950558750)) (node (node (lf 4093911069) (lf 16846127166) (lf 4093911069) (lf 4093911069)) (lf 14027432137) (lf 3350935) (lf 6862999537914772619308)) (node (node (lf 12416589993) (lf 122060555796494) (lf 12416589993) (lf 12416589993)) (lf 1126020867820241098) (lf 8925921308) (lf 918836583665713206))) (node (node (node (lf 909820592747806859) (lf 981901275455766612) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407855638) (lf 120957419634726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 974931) (lf 95665833492508)) (node (node (lf 810731505810817156) (lf 1022425977131155478) (lf 810731505810817156) (lf 810731505810817156)) (lf 954873085387358340) (lf 3195149) (lf 783713204902936606)) (node (node (lf 88521357582479) (lf 15235530972) (lf 88521357582479) (lf 88521357582479)) (lf 14698569875) (lf 3490133) (lf 94566322126892)) (node (node (lf 97318390292621) (lf 7674638249566820237332) (lf 97318390292621) (lf 97318390292621)) (lf 1827033) (lf 981871586225405957) (lf 639030)))) (node (node (node (node (lf 1597587) (lf 954865381221711930) (lf 1597587) (lf 1597587)) (node (lf 792729753094504590) (lf 990895282181341206) (lf 792729753094504590) (lf 792729753094504590)) (lf 1108016365720846502) (lf 102263507337270)) (node (node (lf 96216999387275) (lf 1032316) (lf 96216999387275) (lf 96216999387275)) (lf 33539064438813) (lf 2007157) (lf 963872580610506780)) (node (node (lf 3825410071) (lf 124809335013408) (lf 3825410071) (lf 3825410071)) (lf 6107553867) (lf 3244321) (lf 837756400431480862)) (node (node (lf 11208532131) (lf 747674508118507532) (lf 11208532131) (lf 11208532131)) (lf 48934106587159) (lf 3391859) (lf 8043744282121173909550))) (node (node (node (lf 1237127) (lf 15436562490) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 6936768493214165762080) (lf 12148170915) (lf 12148170915)) (lf 2056431) (lf 981902375571374166)) (node (node (lf 5436088337) (lf 138003474382860) (lf 5436088337) (lf 5436088337)) (lf 69823216705567) (lf 729145) (lf 117656066375708)) (node (node (lf 14564139161) (lf 138003474677808) (lf 14564139161) (lf 14564139161)) (lf 130306960629901) (lf 3309873) (lf 8043744273325080887326)) (node (node (lf 1324083581831888902) (lf 675618013592076302) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 9076798001593970114710) (lf 3383707) (lf 918833288352202804))) (node (node (node (lf 1646737) (lf 13691240524) (lf 1646737) (lf 1646737)) (node (lf 103915996881045) (lf 990899680899006496) (lf 103915996881045) (lf 103915996881045)) (lf 909391) (lf 86869740339228)) (node (node (lf 12013723795) (lf 1130500273425743892) (lf 12013723795) (lf 12013723795)) (lf 13356277955) (lf 3195139) (lf 8043555122140730982430)) (node (node (lf 18143888187405) (lf 1022431477910601798) (lf 18143888187405) (lf 18143888187405)) (lf 5839167571) (lf 3342661) (lf 810742499248603180)) (node (node (lf 3959808043) (lf 6789122476433113088020) (lf 3959808043) (lf 3959808043)) (lf 121510733455565) (lf 8321728517) (lf 981886979388424246))) (node (node (node (lf 42334217805837) (lf 126458065305684) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655833) (lf 122058139222072) (lf 3825655833) (lf 3825655833)) (lf 679987) (lf 12080021532)) (node (node (lf 1237015) (lf 124809469149206) (lf 1237015) (lf 1237015)) (lf 1468220762288046086) (lf 3162383) (lf 810734799580200990)) (node (node (lf 999887088878010510) (lf 6936642381429482881036) (lf 999887088878010510) (lf 999887088878010510)) (lf 48933972254741) (lf 3211609) (lf 963864886713696300)) (node (node (lf 103915728511117) (lf 846758097967349780) (lf 103915728511117) (lf 103915728511117)) (lf 14832836817) (lf 86870345089054) (lf 14227767350))))) (node (node (node (node (node (lf 155659) (lf 14630469686) (lf 155659) (lf 155659)) (node (lf 8707709976289488486540) (lf 120956211675156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1777873) (lf 810742499852582956)) (node (node (lf 95117487743115) (lf 14362312790) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228358203) (lf 122060556173372) (lf 4228358203) (lf 4228358203)) (lf 2007219) (lf 5234933788)) (node (node (lf 118207768879251) (lf 1130504672277626912) (lf 118207768879251) (lf 118207768879251)) (lf 1035937878814244998) (lf 3195157) (lf 837756396002263070)) (node (node (lf 10625473221738958618640) (lf 6124994649384040972300) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 121510599237829) (lf 3391835) (lf 11543756844))) (node (node (node (lf 303109) (lf 102263037739066) (lf 303109) (lf 303109)) (node (lf 3288719405) (lf 990910675344359446) (lf 3288719405) (lf 3288719405)) (lf 893003) (lf 954865384510095418)) (node (node (lf 783713206245908614) (lf 1022405085738827788) (lf 783713206245908614) (lf 783713206245908614)) (lf 68723570810909) (lf 8389566517) (lf 112155421147164)) (node (node (lf 3825475609) (lf 124805576114212) (lf 3825475609) (lf 3825475609)) (lf 44535388872717) (lf 3260709) (lf 1035940075085070366)) (node (node (lf 10773132750418740527108) (lf 846753699920838668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 119311441649815) (lf 3424633) (lf 11677974574))) (node (node (node (lf 1188963496839135236) (lf 981896874993238092) (lf 1188963496839135236) (lf 1188963496839135236)) (node (lf 1482805) (lf 7674674284960909033504) (lf 1482805) (lf 1482805)) (lf 2056363) (lf 1089662)) (node (node (lf 14026940559) (lf 1022407284896333838) (lf 14026940559) (lf 14026940559)) (lf 12685090977) (lf 1007675) (lf 1015836)) (node (node (lf 6107160595) (lf 124809335210040) (lf 6107160595) (lf 6107160595)) (lf 44535523106831) (lf 3211577) (lf 981871588641816606)) (node (node (lf 8486285992611741450374) (lf 999887087736193038) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14564384981) (lf 86870344319004) (lf 954862085371232308))) (node (node (node (lf 106507) (lf 117656200593486) (lf 106507) (lf 106507)) (node (lf 9002857884217955877012) (lf 999913477223612448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16040902830) (lf 954857684640038940)) (node (node (lf 46732801187861) (lf 1022435872601735188) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 3383707) (lf 783713200205316126)) (node (node (lf 2214846487) (lf 1022435876628267088) (lf 2214846487) (lf 2214846487)) (lf 14698586323) (lf 3457357) (lf 8043618180232095678508)) (node (node (lf 11745452171) (lf 990879888884105236) (lf 11745452171) (lf 11745452171)) (lf 14967038111) (lf 783713199668314119) (lf 981896874993221686)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1032246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994343) (lf 990910675210141716) (lf 34637904994343) (lf 34637904994343)) (lf 999920078052524192) (lf 11543830572)) (node (node (lf 918813498284261508) (lf 14630748250) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 137451571470506) (lf 990910679236673616) (lf 137451571470506) (lf 137451571470506)) (lf 2023603) (lf 442396)) (node (node (lf 7895918115861830975622) (lf 1022424878290599968) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14027399367) (lf 3211543) (lf 10603642910)) (node (node (lf 1297054836638023696) (lf 6789122472035066576908) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 9003002018649834406084) (lf 3457387) (lf 981880382318624814))) (node (node (node (lf 1351813) (lf 8043744288718243676218) (lf 1351813) (lf 1351813)) (node (lf 11879702697) (lf 990882088712699936) (lf 11879702697) (lf 11879702697)) (lf 909355) (lf 112155421147143)) (node (node (lf 2214731791) (lf 1022418279878557708) (lf 2214731791) (lf 2214731791)) (lf 12685107373) (lf 1040503) (lf 116553870327836)) (node (node (lf 10805780631) (lf 1022425978204897318) (lf 10805780631) (lf 10805780631)) (lf 12249124497688531337228) (lf 3260711) (lf 963857187447881758)) (node (node (lf 6641602578041397330052) (lf 936825693676224524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 122609976533143) (lf 3375485) (lf 12080037940))) (node (node (node (lf 1646727) (lf 8043744298613848326220) (lf 1646727) (lf 1646727)) (node (lf 93091568025198314593337380) (lf 846764695037116448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 893005) (lf 86865042718748)) (node (node (lf 14027071633) (lf 1022431474152505358) (lf 14027071633) (lf 14027071633)) (lf 1548449) (lf 14020088513050675347516) (lf 8456732700)) (node (node (lf 6107389963) (lf 124809469460540) (lf 6107389963) (lf 6107389963)) (lf 5436465229) (lf 3440955) (lf 126454441410590)) (node (node (lf 12416524455) (lf 120955809021966) (lf 12416524455) (lf 12416524455)) (lf 9224371956933029675210) (lf 95666571690012) (lf 981883683135504436))) (node (node (node (lf 13624254603) (lf 1032270) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 120957285416996) (lf 31339772698647) (lf 31339772698647)) (lf 958547) (lf 94566321848348)) (node (node (lf 99516071190675) (lf 1022405086409916438) (lf 99516071190675) (lf 99516071190675)) (lf 117111747322053) (lf 3260681) (lf 7822203200455068467230)) (node (node (lf 2080563215) (lf 120960775381080) (lf 2080563215) (lf 2080563215)) (lf 14430134467) (lf 3342673) (lf 963864884029276204)) (node (node (lf 26941055082509) (lf 6494001592850987663380) (lf 26941055082509) (lf 26941055082509)) (lf 1827037) (lf 86870478929950) (lf 116553870327862)))) (node (node (node (node (lf 1204363) (lf 8043699252721969889338) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 990879889018322966) (lf 97318524510351) (lf 97318524510351)) (lf 1859779) (lf 954858787440328750)) (node (node (lf 43433863553039) (lf 119855224160346) (lf 43433863553039) (lf 43433863553039)) (lf 33539064504365) (lf 1859763) (lf 918836583665713180)) (node (node (lf 1253401) (lf 1022435873407041568) (lf 1253401) (lf 1253401)) (lf 972891882211819716) (lf 3326231) (lf 837756397344473118)) (node (node (lf 1319057) (lf 990879888347234316) (lf 1319057) (lf 1319057)) (lf 9003002017000365523092) (lf 3482023) (lf 837765196524503086))) (node (node (node (lf 319495) (lf 119859250413626) (lf 319495) (lf 319495)) (node (lf 3691421747) (lf 7231871362397781671968) (lf 3691421747) (lf 3691421747)) (lf 1941731) (lf 638981)) (node (node (lf 3288473613) (lf 1022431474018287628) (lf 3288473613) (lf 3288473613)) (lf 34638576148511) (lf 8523800631) (lf 14227767324)) (node (node (lf 12416393365) (lf 1022420481317765168) (lf 12416393365) (lf 12416393365)) (lf 114912724033677) (lf 3178801) (lf 7896161313535881281566)) (node (node (lf 1368103) (lf 122060555780108) (lf 1368103) (lf 1368103)) (lf 9076798002144061571222) (lf 3473789) (lf 837768495059386420))) (node (node (node (lf 1646725) (lf 981896877409255500) (lf 1646725) (lf 1646725)) (node (lf 103916265447573) (lf 936836688792502304) (lf 103916265447573) (lf 103916265447573)) (lf 7315497005) (lf 963857187447488540)) (node (node (lf 10134659219) (lf 124809469083662) (lf 10134659219) (lf 10134659219)) (lf 1450145) (lf 14093884496544902529086) (lf 6862963501421172195358)) (node (node (lf 1946329101) (lf 16846143550) (lf 1946329101) (lf 1946329101)) (lf 14027432081) (lf 3547567) (lf 810742496161595436)) (node (node (lf 1400875) (lf 6789077440436839301140) (lf 1400875) (lf 1400875)) (lf 1126021967331868874) (lf 8926117916) (lf 102259816349750))) (node (node (node (lf 1155085) (lf 15436775508) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 120958090723376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 974899) (lf 98959670804508)) (node (node (lf 954846693886673028) (lf 1022431474689376278) (lf 954846693886673028) (lf 954846693886673028)) (lf 954875284410613892) (lf 3244301) (lf 783713205037154334)) (node (node (lf 122606352326799) (lf 5903624713299868942348) (lf 122606352326799) (lf 122606352326799)) (lf 1744981) (lf 3359063) (lf 954857687324721196)) (node (node (lf 103915460059277) (lf 990888684977258516) (lf 103915460059277) (lf 103915460059277)) (lf 1827025) (lf 981871586225405959) (lf 8322138166)))) (node (node (node (node (lf 1597603) (lf 963872580610670650) (lf 1597603) (lf 1597603)) (node (lf 1071953480082866342) (lf 999902481436082198) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1071983720075411622) (lf 8926117942)) (node (node (lf 96217938911371) (lf 15436071036) (lf 96217938911371) (lf 96217938911371)) (lf 68723570860077) (lf 1024117) (lf 981886979388424220)) (node (node (lf 5972893719) (lf 138003474546720) (lf 5972893719) (lf 5972893719)) (lf 14698520779) (lf 3277089) (lf 837756400565698590)) (node (node (lf 12013838499) (lf 990883186882166796) (lf 12013838499) (lf 12013838499)) (lf 48934106488855) (lf 3424627) (lf 963865986091106350))) (node (node (node (lf 1368199) (lf 12483264570) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 792721499508572192) (lf 12148170899) (lf 12148170899)) (lf 1958091) (lf 14362386518)) (node (node (lf 5436219409) (lf 124809469067276) (lf 5436219409) (lf 5436219409)) (lf 34638307647519) (lf 1693418338862694456) (lf 117656200593436)) (node (node (lf 7969822190145161576596) (lf 124809469362224) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8707854109071898132676) (lf 3424565) (lf 117658348077086)) (node (node (lf 1324087979878400006) (lf 990874390923231246) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 1777753) (lf 3408255) (lf 963869282075787316))) (node (node (node (lf 1384601) (lf 112158642765900) (lf 1384601) (lf 1384601)) (node (lf 6936804533563976614036) (lf 999906880153747488) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 909359) (lf 86869874556956)) (node (node (lf 14161207443) (lf 1022418280415428628) (lf 14161207443) (lf 14161207443)) (lf 13624713411) (lf 3260675) (lf 94568603549726)) (node (node (lf 33537319477269) (lf 1022435875957178438) (lf 33537319477269) (lf 33537319477269)) (lf 6107603027) (lf 3162439) (lf 810742499382820908)) (node (node (lf 11745468587) (lf 6936696429023057936404) (lf 11745468587) (lf 11745468587)) (lf 14832804045) (lf 8321728519) (lf 12482723894))) (node (node (node (lf 80999653353768227677749252) (lf 116556689277012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1405154423445291032) (lf 122060556140600) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 111830139851395718072385586) (lf 98964368424988)) (node (node (lf 47832447049751) (lf 1022407286104293408) (lf 47832447049751) (lf 47832447049751)) (lf 1468220762757849094) (lf 3244303) (lf 8043591150937750011934)) (node (node (lf 122056529404054) (lf 666609714825691148) (lf 122056529404054) (lf 122056529404054)) (lf 12544308436063486623812) (lf 3227993) (lf 119858310889516)) (node (node (lf 103915460010125) (lf 7674692292762348781588) (lf 103915460010125) (lf 103915460010125)) (lf 1810649) (lf 86870479306782) (lf 116556688949302))))) (node (node (node (node (node (lf 548875) (lf 119855089664054) (lf 548875) (lf 548875)) (node (lf 8707709974640019669132) (lf 122055723302932) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14564335777) (lf 94566925910060)) (node (node (lf 112711552835723) (lf 14362329174) (lf 112711552835723) (lf 112711552835723)) (node (lf 94905178124558541550665770) (lf 14899970110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2056439) (lf 116553870131228)) (node (node (lf 118208171548823) (lf 1022420480244023328) (lf 118208171548823) (lf 118208171548823)) (lf 8486466154191170060422) (lf 3277077) (lf 86866653528094)) (node (node (lf 10625473221738958618640) (lf 675616914080448524) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 121510599237781) (lf 3490139) (lf 94566456721452))) (node (node (node (lf 565253) (lf 116560715481146) (lf 565253) (lf 565253)) (node (lf 3288719377) (lf 122060555862038) (lf 3288719377) (lf 3288719377)) (lf 892971) (lf 963872583899070522)) (node (node (lf 783713206178758790) (lf 1022407284762116108) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723570745373) (lf 16443416757) (lf 963882476215304220)) (node (node (lf 5972959257) (lf 1022431475628900388) (lf 5972959257) (lf 5972959257)) (lf 12249124497688531386436) (lf 3309861) (lf 918821193724297246)) (node (node (lf 1315075282931302404) (lf 7969840193544191967244) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 135804250415255) (lf 3449251) (lf 95665968349230))) (node (node (node (lf 1187975) (lf 112158508171340) (lf 1187975) (lf 1187975)) (node (lf 33538930286629) (lf 7969822190140798730272) (lf 33538930286629) (lf 33538930286629)) (lf 1663147) (lf 1106046)) (node (node (lf 10805715085) (lf 1022408384407977998) (lf 10805715085) (lf 10805715085)) (lf 1548473) (lf 2056411) (lf 1032220)) (node (node (lf 6107160587) (lf 1022431477239513148) (lf 6107160587) (lf 6107160587)) (lf 12322920481182758551622) (lf 3309881) (lf 15436333086)) (node (node (lf 1035920284480454790) (lf 990883187016384526) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 977398781112287384) (lf 86870478536732) (lf 963869284625989684))) (node (node (node (lf 122891) (lf 119855089664078) (lf 122891) (lf 122891)) (node (lf 9002857885867424645268) (lf 990910676015448096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 663601) (lf 963864884028997660)) (node (node (lf 83417800140907063963435012) (lf 124809334915092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11953868503918561476612) (lf 3178761) (lf 6862972508620426952734)) (node (node (lf 2214846479) (lf 120960238510160) (lf 2214846479) (lf 2214846479)) (lf 14295916739) (lf 3457359) (lf 102266124582956)) (node (node (lf 12550758563) (lf 999887088138846228) (lf 12550758563) (lf 12550758563)) (lf 122610245099679) (lf 783713205641134110) (lf 13690830902)))) (node (node (node (node (lf 1204357) (lf 15436054582) (lf 1204357) (lf 1204357)) (node (lf 26941189316623) (lf 122060555845652) (lf 26941189316623) (lf 26941189316623)) (lf 811075) (lf 810743599364210734)) (node (node (lf 918828891447050372) (lf 14630764634) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1126003273486450858) (lf 122060556337232) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 2056419) (lf 15435481116)) (node (node (lf 963853893275631750) (lf 1022425977802244128) (lf 963853893275631750) (lf 963853893275631750)) (lf 14564270279) (lf 3227927) (lf 126454440837150)) (node (node (lf 1297054836503805968) (lf 6936696424625011425292) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 8117540287063797563540) (lf 3285391) (lf 95665833558062))) (node (node (node (lf 1613957) (lf 117660227125306) (lf 1613957) (lf 1613957)) (node (lf 11879702673) (lf 999889287967440928) (lf 11879702673) (lf 11879702673)) (lf 811051) (lf 13691297868)) (node (node (lf 3288473615) (lf 1022420478901846028) (lf 3288473615) (lf 3288473615)) (lf 12685058221) (lf 974935) (lf 639004)) (node (node (lf 12416393367) (lf 1022431475763118118) (lf 12416393367) (lf 12416393367)) (lf 114912724082829) (lf 3309863) (lf 981871586225799198)) (node (node (lf 774711505958748292) (lf 120955674804236) (lf 774711505958748292) (lf 774711505958748292)) (lf 135804116066455) (lf 3391869) (lf 98964502659124))) (node (node (node (lf 1187973) (lf 963882478765523020) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337364) (lf 7674692299359418548256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 892973) (lf 837756396002066460)) (node (node (lf 1204243) (lf 1022435872199081998) (lf 1204243) (lf 1204243)) (lf 12416589985) (lf 1711436586065756220) (lf 6420241643651337650206)) (node (node (lf 2214830101) (lf 124808529051710) (lf 2214830101) (lf 2214830101)) (lf 5436448785) (lf 3522875) (lf 126454441426974)) (node (node (lf 11879653541) (lf 122055320649742) (lf 11879653541) (lf 11879653541)) (lf 1126021967399051474) (lf 98964972404764) (lf 981883683269722164))) (node (node (node (lf 11476787339) (lf 15436070990) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 122056797044772) (lf 34638307581975) (lf 34638307581975)) (lf 958515) (lf 94566456066076)) (node (node (lf 117110136283283) (lf 1022407285433204758) (lf 117110136283283) (lf 117110136283283)) (lf 7822338331541218279556) (lf 3293449) (lf 8043564129339985739806)) (node (node (lf 4228112407) (lf 124809335472216) (lf 4228112407) (lf 4228112407)) (lf 14430134419) (lf 3375445) (lf 981879282807193644)) (node (node (lf 90673421238059478307651596) (lf 6936768486617095995412) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14967087265) (lf 954849991481524254) (lf 117653516173366)))) (node (node (node (node (lf 1335435) (lf 918836586887086138) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 999887088273063958) (lf 97318524477583) (lf 97318524477583)) (lf 1859747) (lf 837768495663366196)) (node (node (lf 81604190059559036492267526) (lf 1884284) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 33539064504349) (lf 1728691) (lf 102259816349724)) (node (node (lf 1677910037) (lf 1130522264463933472) (lf 1677910037) (lf 1677910037)) (lf 5302231115) (lf 3178785) (lf 7896044219945569435678)) (node (node (lf 2617548835) (lf 999887087601975308) (lf 2617548835) (lf 2617548835)) (lf 9003002018649834291348) (lf 3539313) (lf 963865983540903982))) (node (node (node (lf 581639) (lf 981886981670387770) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 990883188224344096) (lf 3959873587) (lf 3959873587)) (lf 1941707) (lf 1089614)) (node (node (lf 5435957261) (lf 1022435872064864268) (lf 5435957261) (lf 5435957261)) (lf 69823216705591) (lf 7986667575) (lf 116556554731548)) (node (node (lf 14563877013) (lf 1022431476434206768) (lf 14563877013) (lf 14563877013)) (lf 121510062301325) (lf 3244337) (lf 954849990743326750)) (node (node (lf 30239724199971) (lf 990873291411587086) (lf 30239724199971) (lf 30239724199971)) (lf 9076770979996205891734) (lf 3506557) (lf 837768495193604148))) (node (node (node (lf 1253521) (lf 15436709964) (lf 1253521) (lf 1253521)) (node (lf 101716973625493) (lf 120957016981536) (lf 101716973625493) (lf 101716973625493)) (lf 15906480301) (lf 981871586225405980)) (node (node (lf 12013707411) (lf 1022399588717477908) (lf 12013707411) (lf 12013707411)) (lf 103366442483872) (lf 1720444884832141374) (lf 774706002561171486)) (node (node (lf 4093878293) (lf 124809335308356) (lf 4093878293) (lf 4093878293)) (lf 114912656949392) (lf 3227973) (lf 8043591158634331406380)) (node (node (lf 3154485291) (lf 7969669061156398088212) (lf 3154485291) (lf 3154485291)) (lf 14832853205) (lf 116557158711324) (lf 954865381221548086))) (node (node (node (lf 42333143932939) (lf 14228095060) (lf 42333143932939) (lf 42333143932939)) (node (lf 1515577) (lf 990895284463042616) (lf 1515577) (lf 1515577)) (lf 811091) (lf 837768490630152220)) (node (node (lf 954862087049461892) (lf 1022435872735952918) (lf 954862087049461892) (lf 954862087049461892)) (lf 1630279) (lf 3260685) (lf 810734797969588254)) (node (node (lf 122606218043535) (lf 6051198665889813790732) (lf 122606218043535) (lf 122606218043535)) (lf 48933972369429) (lf 3424599) (lf 8043744281021662281772)) (node (node (lf 103915728511141) (lf 7674674278363839266836) (lf 103915728511141) (lf 103915728511141)) (lf 14966988961) (lf 981871589245796382) (lf 8456355894)))) (node (node (node (node (lf 7158066364012550996100) (lf 981886979388588090) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071953480082866318) (lf 120956345892886) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1108012517094375590) (lf 116557158711350)) (node (node (lf 6420178585566483398790) (lf 1022395190134030348) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 68723570860061) (lf 958549) (lf 12482723868)) (node (node (lf 2214797333) (lf 124809469231136) (lf 2214797333) (lf 2214797333)) (lf 14698504387) (lf 3178789) (lf 918821190637289502)) (node (node (lf 12013854883) (lf 792710504392294412) (lf 12013854883) (lf 12013854883)) (lf 12618104419557713788950) (lf 3539315) (lf 963865986225324078))) (node (node (node (lf 1630343) (lf 12483280954) (lf 1630343) (lf 1630343)) (node (lf 12550824099) (lf 7231916398394055458848) (lf 12550824099) (lf 12550824099)) (lf 1958059) (lf 14630821978)) (node (node (lf 9731956877) (lf 1022398488803180558) (lf 9731956877) (lf 9731956877)) (lf 69823216672815) (lf 1024123) (lf 119855089664028)) (node (node (lf 3959676957) (lf 1022425979412856888) (lf 3959676957) (lf 3959676957)) (lf 8117504253868195217548) (lf 3359031) (lf 963857189998084126)) (node (node (lf 127005338443943) (lf 999881590177972238) (lf 127005338443943) (lf 127005338443943)) (lf 5973401685) (lf 3441023) (lf 981883680853704756))) (node (node (node (lf 1646745) (lf 116556688949326) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759972) (lf 990900780410650656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523735119) (lf 810742494416699420)) (node (node (lf 945853788350218387) (lf 1022420479438716948) (lf 945853788350218387) (lf 945853788350218387)) (lf 14161584323) (lf 3326211) (lf 774706005648179230)) (node (node (lf 33537319477261) (lf 124809335324742) (lf 33537319477261) (lf 33537319477261)) (lf 6107619411) (lf 3260743) (lf 837764092583657516)) (node (node (lf 12550774955) (lf 720657308400746516) (lf 12550774955) (lf 12550774955)) (lf 121510666338508) (lf 8455946247) (lf 102262903357494))) (node (node (node (lf 81000833945388945089052676) (lf 981902374833176662) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416622761) (lf 120958896029756) (lf 12416622761) (lf 12416622761)) (lf 2023669) (lf 98964502642716)) (node (node (lf 84022336846697872777953286) (lf 1022408385615937568) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12027664488512300269574) (lf 3260687) (lf 1035926880945340446)) (node (node (lf 122056529404046) (lf 7674512144379207122956) (lf 122056529404046) (lf 122056529404046)) (lf 12544308436063486623764) (lf 3277145) (lf 981879285088993324)) (node (node (lf 6936768500368374268044) (lf 990895282047123476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1810641) (lf 86870345105438) (lf 981902372551442486))))))
set_option maxRecDepth 524288 in
private def p14963 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1332565c19d035915ce2b985b68137079404d821e95932bbc1e54ab3894616aa554c12f02152a5629784e89523078c14745c3959213322ddc45309990e5e57784e1072d08be28584de845b08bc116806287b70f6c1b283cc8b57114456745a9893a169e22885a10b4b2b2456745a186be167e18c83ca8b330f641e6459586360f2a2c9c3191529020e01080828b1f130c5654397897e0e5a2c5c4c7152116260148ab28aeb00fc554421589920852052c03b01490da6260836881cf008c07341a7804a069a0d4c0250351069601281a485d3009c17442e7804e0b9a040c021010101f6010807c80ff008403f41038066040a080c033020103fe01980fe812f00c404b4099806202620ddc035037506f601a81bc837300d40dc40eb804603aa175c02705d503a601180e885f300dc17c42fb806e0bea17fc03705fd0bf601b82fc89df16ec277455f8b7615d229fc5bb0a7d13762c784dc8a5b163c29645258b1e149227bc58f09ed14e62c7853889ff163c27f45578b1e157a2aac5a10aad14ce2aa85328ae7162c2b944318b2a10c22b8c5950b2515b62d385a48a7b169c29e455b8b4e15c22a9c5530ab515862a9856c8a77154c2b0452f8b1214ea294c5890a5d149e2c4852689b716ac26d44d98b521362278c5a90a5111f62cf847c89df166423e404589e20112274c4ef0089139e274804489bf139c022400d89be003226ec4dd0019136e26d800c8a9f153c2aa85c315b10a1e262828689a312fc26843cb89860f2a038c03900e12c1e20a8b06960300ec5804ac383922b0a562c03d1589022e064808a958300fc5604b0f88be2b92573c4c715cd2afe2638abe8513132414441c3807a070a0e3c03d038d0c1e01f8306861300fc1844305807e0c120d7c02d035d0f4626383d0879f131c1e743d5898e0f521e6c4c707990f4e26383d2811f00a4047408d805202320d0c41703410b8e20a82e281ef00ac07b40f5805603d2079c02b01e5028e01c80a2814f00e40534aab80562aaa086c03b0219043e01d810e822700ec08941118076044204fc039013d028601c80a0812300a4048410b8076042a07cc02b01f1107e209841e883b104c20e441b8826106a20cc413083106b601681ac836300b40d841b3805a06ca178c02f05e10bbe01782ee85eb00bc17a42f3805e0bca145c4c905150a36264828c851f13241474a9b897e2a6a585c4bf1615071601e81c489b3136400642e1860e1054170849886df110c0f481e709320db61b6836f003d2c36221844100e62ba2038c07101412c2e26184c111292c261b18392960f0c3c18982e29497283c0ad89b4945f28bc4f3824914952c1650a816d138511d625f8474899b12fc26645318b2a14c2563c31b1529262e4ec81551315133e25f84ce88eb133456384748acf16542b342b3829e05544c7424384861262148c4c503b60acc1434215842a0a42041c045160a020a275c5a109d601122bec0450afa06922d8c5790a1716a4285459b8b62166c23e4aff830e143e57f850e8af715ec282c5ab0a092c1627984e89607146c0c74b018262042a2a0c5a70a8116762d3859d08f913ee2d484fa95ff168428d44f38b5613ca569c0cd00c515f629084e889db0114276857e8ad715f42d0856a8a47168429144cb8c8a191c03144838276018a1cbca9509461094265438f871e120c1cb45b9898a0adc1b445778b4e15da2a4c5550a9d135626282b715a511d62dc85490982135423a828695fb147457dc4ed0089151e2c4854695d71394269458d88b2134a218c58d08612b562648497047e090457583d48b5f0dc400f44e189c216ba2c2c34d08d1139626185b90b7a139427085ad0b0a2b5421284d095bb130c18c845115b9160e26481e30519135e2dd858286d312d426b436786ce0da400f4af989920a421dcc4c915cd0ece1dc848b0765161e23084c1096a0afc26a41c58826105c0e244e389c6161a57bc45115eb130457884cb15e716b427285830b722a72578c31b08be1304235846d09a62a941e54aef8b621612576c32115d70c7c00f4aa5954a1612574c415082e007a573c36b07ce0f52572c4b309a52b8e56f8ae18b6a15962ca856495bf113c1a6831700f60ca22c8ca930b212b762de84e10b0a16e427285ad099611b41e54adb88b22b6626084d495af2b1c2dc4ad589860f2c23684ce95a708dc1434ad188962b3e25f84ca89a713042694acb87960ca45658582959b16e4565c5bb0ac52b262c18ac78b7616b2052c0a7014a005402b810c958b070c23181c6958700f40e18463155d13b62c784ec95830b6c1824267805a07240cd81b084bb09742428266811700a40fd808a957f0dac1e740d781b2035c24c428984720a2255ec30d06ad2aee246849707612ae6015813500c52ade0e581c904012ad60fe8ab095672ac4046845704012ac6014808a8a4316ac2904aaf839200f40cd81c68abb16a42ae4aad86a6018a555c0d501ed2aa61b584c707aa0c7c1824aa78b761522552c4e10b792a4654883d4954713240ef82ad051907c622a81f0954308e41324a9f898e0c741e94a9d8982117c18d84d308e60f2a54dc4a508a60a8c2664a998b7a152e2d8854a83e301ec0f84a978982160c2c284e509c216b42de84cb0842134a2b4c4fb0b5215a254ac4c306ba0f2a549c5bb0b712a461b88373003d) (q (ReplayFast.packedGroup 6 0x11c259ac4b716690a1e11b8286820704740814bd182422fc2096c03b02592f3e0908bce972702c45eb457b816a15ea2a9c11d17a103be08f8552801f03bc00741f9839e07e25b5c06917a52b0e1858b6a956f02fc55b438586260e120cdc19b15852b061858ac08a9f0adc2a784d4850f076415b828696272c4c5c94483847a2faa213cb11172503a609180e8884310842138b6884b3074c24140d7826a03e412c80d68a4f02f426f42eb811a2ac419181eb05d6149c5f94103873a034c0814bf3832e069a2b4c56906a12fc612480ea97df059c04b4539886610fc100451d8a7214725f6c0c501450d9e065836697d708ec00f4b7183362dc2569c45106320c9a096c12d15a52c7e2648b1e861b0c5c1934221861a0c1210dc221087e086a174c2e906790bce20a82f281b304cc07a80d907a52fa624e8b8e85d3115c558833e836707ac0d9400b85d2002c0d34be7832e06e25ebc06717ad06160a88021017604640c24be5806e2c0a5f1c17708f10d9e19a808c866f032c19b4209818a02820ffc1ff0872082200cc0570501003e00a8013001e00641b3450f8a1e06325f0c15517b90bbe19c808c85b70b6c18582ee97bf02dc192807e97bb019403f4aff8232059457f81008a8f151c2894bdb80d202fc046460186ca0f3a2ffc6010bfe018a5ecc03709d52dbe007801300c5035e06b80f48a2b13cc5b74185806605940c241c9823e1452035c06b00da11220d6c1c903592f5e1a28098978b008c5e24bd582e611e217cc2d905f12f4e05f8ab085bf0b7c17a4bd1873a04025e7c0d10492039a2bdc1ed010103a6074857b078506a60cb81a88003155c57d800105fd2e6e05c8b9a979b009c57d409780ce025a5e5c14f02a625ea466c0ad11992f2646c812312292f1e093811f11c92f1657d850701d122be0a98151115d2d9e20b8b66978702f405788cc978304ac06a80f4977f12ec4814bbd80ba06ac07c4337866e02322bec1970af9237e0a9814f11bd2eee05980bb11692dbe2828b6e97730e2c19c82f4976f0044023808c976b095c5d148c7806a00c44634bb39222119c4804ab780d2028a1d1cab7038d0c3e18783a291af23841ce88d69763119c49c4baf8826220a361c4130d8516c608085b107852e760958b9c975b13ec04b4ba3882e2e8a4a2c945097625ba5d5c11902012ea601b803311e52436046801501e5174624484930826105418283b68b9f24341bd8914870b10541c282f28747104c20a83a3060d17362e785d100c5172e2e585cd00c50cce199831105e12e9e13688ec974304d407c4679974219e25d2c8b902b6239a5cdc4eb17352a5654a822884cf099c10e4ba383a206c25d0c90311fa092446c4b9f92c225c41ce88fa870f0e1c5ac44ed89da0f0a5cec0d501e52e6e28d818c839b07340e34b9981aa04ac08741ad833606b25cac0c91561081e22b8206830700ec01c81828b5f2b545ca41e7888e079c2d783cc972f0c741ec83d0972b162c57c4ad5892e2b522c5c44703ce07a42c54b93896a2b621b7c4b906dd2e4620984b9168b0d8c5a24b8f9622134a0e1c01903852e362708b60971704bc0884ad587aa0c8456a4b8986d60ec2581c4eb16052e1e5898b0e970b0f8455f459987c216625c1ca9316f92e0656c842d050d0dde29e856d0b3a093c1bb84bc883312e420c44ef846a13ba5bfc5c10ace0d1a2dbc3b50a8203ec13944e38b2a138c2db84d096fb11645bdc4ad09a52d862258b368b2f2a4c56c45338a66165a2c8c29f09a114062c884d286df13241b741a589462b3a082c019002a04145b040dd8492069206dc0dd01b61262004c009000a0d1404c82ff0a7614025bcc1e103821566231821c86872ddc26f433f868610dc19f433b86760cc4224423f847e079c14745278a4e156259fc219167d2dde28584f101fe06e40b1820b013d2dd601080b709bd154e0ad80e88a2b03440a780e889f314ec28a42e785ce154c27c43db863a0f6a59fc457167d2dce012803302362bea0cec19d03612dc60e481c296df039c002807c96db03440aa80e88a13149c28441bd84da065c0de4b6b85b60bca23cc069017e0282238c47108f22da656c8a9995320a1a5b3c1cf03610d9e253836707252d962108ad896c7019c04c4b6186da0ed25afc197034907e60fc81ae96bb0a9c5adc45309a12d6609b80f896af2b5c2684b5595ae133a4e0c16d13812d4e29e824e96a303941274b4f95f209040894b4d893a133a59ac35b166916ee25185ba89ef13dc2834b4b83c62be2195c31906552d262568ada968f08d41394b3d895a2cf25a2c4a709310e5e1ae839696430ab45904b4383ba08125a0c1dd043d2cfe0ee844886df08e41b78288967b2b3c56b8ada967712e424c4b3980d2007a59bc49d159d2cd607e839f877e0e7a1bec3bf06f92cce095810a966308e41454b2f83d20a3254bc1e3152d2cb61528b2b894a133a57ec11301b60a2a0c2cafd03092ca624e85aa964f111c102413182620442592c36307212c8e096810a872f12b41cb4b2183be0a3a58fc23909311096256849d0849029e03780a6963b077c54b4b1980d62ac258ac35d072d166618e8598952f0aac1444425952e0f2c212842b16290e5e2518397152e0f2c2de8b1896372a4c1e58b198856134a58bc2f708312c562698b138b7a13845674b1195ae) (ReplayFast.packedGroup 6 0xd6615783590cd90e6e3e68377828619f2186c30d05260ddc16f84590a9e0764157877485bf12c416f4377861a0a4c25881170f8a0b7e24e82de822f128408b424f87c6180208bc29309620adc11b847d08e215b42a0853d16d20c3413c824f049a12f41398271022e0e6c0cb83c30b0214a40dd430d8526127c1bc82b7096208dc1868377055e13043bf83b983b22c5a1bbc30d0526127c15b84b1046e130424f837906ee1f321d0c28702861dfa1bcc4b105bd0dc609f870086b304fc36f430d893e0a4c15b84b1046e11f41bb835b05be0c343e38459055e153c0ec8778861b0a4c166830d055e12c424f82df08b2153c0ec8782861b16641f084b10526127c16f82b7046e11f41ac8377084211c41ba867d0f762d2409f85c106e215943e08b8502fa0d341ff8aab14060de418642df846e0adc21084cd07ce10b2121c4b90835006602c801880f301e412182df11190e7e3e38b3b0d75090e03c8243056e08dc258849f05be2d242df855b0d8a22141ad842908f90dc61de870084870b7c43582b7169217042b2859907c21b1412188588693100c54342df856e10620f3c2c105bd01e603c81e7069220dc2cb8822869312c458a88348513079404e821e83cf20e4420849f08962b3c2d684d718150756563882280f30dd403c83a1047e2cbc2cd81d506922bf40f386330c96192436687511112007c15e80fd077e0dc418f87a7152e1f4407b827901ca27544eb813b160e0f1a0f3c34905822d1c1cf873e83ab0e8429a83b907c20b040ea85fb0bfa162a0eac459057e0b041dc8599093e112c0ea81e7159e16d42d985650ace15c429e84bf0dfe1be437180770df5079e15f82c107c20dac2cd8b2f047e19c42e385c51522007c5eb848d07fa0ec4181865883ab0ee42cc83e10b362cbc24f8a97163a0a2437485e70ce217942f185e1011e1b3c0ea81e70b560a9c03d840307fa16d44c789a70a620f045cd81ee8743111c318889b0692127c2258acf0b6614f42bb83a10c8e14fa1d0c44b093e2b3c2d9856d0aee156c1a484b104722a5c443835b077e300c5fc80e104ee09741308b7108fe1d2c44c80fd083e0bdc1d04647897e1f2459a87028a7f12c424f865d0d7a19fc07e8279046a14fc5fd463388960d2424f8acf0b6615dc3a58b35110d18c6223853587c2191c322858a888f111c1a48419110a0b7c3a443bd8ada1504258849f04f208d425e8273077a03ec1da84b9112d111e22384190b320f845a485c10aca14d4121886a8a6b18c4319858a888f1b1420cc49f16c90ee61dc844705190d261f181930302166c2d7817d00a2043a03cc83f168e20f203bc317069a2b7c2c2832900f201dc20c822905ee14d45d68348968f127c60d4381970616b2121c44d062e0d34194838102be090a2a4c2a109ab075c11281ee885f09e45a3442d88422c42211c35d08450f9e2d6842d154e135211dc3e7098e08ec21744bf893e2d42217c413085d106623184188853055c6014423897e108c2148549159d0b7e59a857705bd109e22c84269807127c6014b3185562cc25f8c28d0516111c5f8423180ae08c25a8c279046a0a945a84c1f807600e40bc4b5396a616ca59dc29706ed10be1b58b3a86ef09e415b8237095a1314238842f06ed307614d828697e708ac5f94b1788b2153a2cbc59716f90e7e1ad8b7d073e16fa0c5c317162e0d1a0c4c1890086062a1cfc5770ada2fe4135839e983712b460cc44b159e16b4549858c825f04bc0874b6588b22c4a2cdc241051512fe25f859b0b3a16f42d98b64982f11645724b69857211840ed8b68887f10fc102437f8b66156c1bf4b6596ca2b3a5ebcaad17ae0f3260ac45f09a5304e14f84ce85bf16fc1b442dd85ba0b7c1ea4c118ab616cc2d54c0f805a00ac1324aed82562bb22cbcaa5158d13061ae847d898211f22a6c5ad15262d222a4c5970b5911c62a6847088fb10bc23e859d0a9211c62df8b80885f10bc23844ef896213ba603cc070201300e1ad8c02981b0d6c1cf423d8882126211dc23b047907060e0841a98172b1c4124a8382aa2652296c14f06fd06e60dc852d0a210dde258823506ed10ae1a780b308d210ac1944381950a0ffc54142438486100c1ff8a6484872a3c2058a6a803b008c01383808037006c00e824298130d341864c0789ba14425fcc49f17f10df61ad837c980b005407a45338a6611a25cbc3e3172d2fce0ee8bf517e6066c1004c03877e0dfa1bbc49f06ed07860f081c103413006016802903fd12be09f81490d7d0e7e257839e83df01ec22a81ee839f073c0d74bff93fe26a40ad8a5095ab0584528458588b616122c5c58b15aa0a3a2d1ca4902a2268a035c06b011914fe139853f0b452ff6064809085bb0b7417a4bfb8d7a2fe625783bf09792fde01f8303003d2fd61028bdb04352fce1028bdb1681060601d803903012fc624b83d287772aec58083ba97d7130c1ae859a97d30f8c2d74ac995ca0d7c56485bc8837118c20d4aed81aa043211ec497047a2bb41ea4373879e0f441b98bd78642007a556c371063e0f321aac3551559199614f829d0cc916661b5859896232c4456c4b1388962c4a213c44b084d079e0f481e6800300dc00042e1807e0b822c7c3190b1d153e25a854e95ff034c57f4bd3895a2fa2004c0b10011041602881049667035459944718852))) (q (ReplayFast.packedGroup 6 0x81405b81610a2a1ad40e288fe827300e40178441086a1054189838502760bc42d88340825b105c20a803900d2007c249849502e6037a049c0930d85045e19c891a819b25bc1ce88f88157124c20a848105ea0bc418983908127085c04980ab12360cd420a8bb906722364178815700b6241c04881fb176502ae45285e302b20e2448d8907122a0e2c3008bbe8127085c3ba8403012600bc2098ac1019a013418980ab0b2d03362208435082a0bc41a0840705e6104c5608493012600bc2408391019a012c055cb0d019e0354018895f117225bc47c8021015605b408e822f0aa5033624982f3086a110420a82f10682033408b841315820f4c017812d0f32018c2e8895f12de23e41ce84a70c76050c3134117805e124c20a805f00ba012402b813905e6045c178477587f21dd208bc1170f33124c24082ed072204cc5b780f2894f110c24a84a68eeb085c19a80c712d61dd44a68973067202440fd846712791dd620a815711d62ee44b94335882a0c4419a476b92d60d144b046ff8666246a318c30b0c61085e10b89568df7034c08046f980722ce2378c30906291ba606a8ae8842f0fb44ac41cb8396071610b81c48d9f005408546b5806a139a34ec495090207dc1308b668ce707f45b5466580d2022a325c0ad01722322323c64702ca059c46046498826105c0e581c68c6718cc481464791da05b4461459d829e16022a5c495082e12042a5825f04c207e42ce4633974e23fa23fc47f10f90cce20a8332839b104c20b81cc8c63104c20a83048b9f173c46c460184aa2e822fdc7eb1096007440c45e382a2178a0e7c417039d179610788fe848f23f44818247120d178e0aa88d88bc324e449581ed1171177e1728392866b0cd41784307882610541d2830687130e242d245cd849224a22e3c2af035d171622d886e8b6302fc03145a586260bca2cec0d5161907de20b81f7039d165e2208493086a1054240831106260d041c882f48b2b0014077458f854a2f4a2c5c44b15e9161615182a70b9916065a984cc884b0d7c212457d951e274c1a28a8a8aef117c5bd4373955a0dca1ddc48d077511ae1eb860088c31184235453382b6269222ecb2f013d08960b389ce83df113422e82250a6607ba23ac4b315b108f6263823d07a911be2d684d0888f111c2d6446b88ea11ac2378a9888d72b6423584748aa312d45c0454f8a6216d4268454b851600b4015826286df0a2c11c8c0f06dd14fe38b801d0e1114d601a857c89bb016404f44c5803a2022260c01d0fed129e155828e88ff210400e881288fb10b441d4473952e1bc2238c7f100f2207a223ca930b0d10c641b8079100d10b603c880e8857135c58d4429958e2a9460a442780f21fe2211c3191591106e03c87e888330b0c15f864c881f01e434843cf80f21c421a7c6eb152e1c52196c34f065a02d4234428b894e0a2c43c83cf0936129c145840f0f321fec208c2bf16c9103e253828b0ff621e403c8a97104d0a2e1e78b4705150f363b18adf0fe5069622581a485170a2c1e6406d80da0f521f3c3d9153d0f3e2538877079e0a2e24282ab05150f3e405801d10790f36406801d107d0f2634e801d0d150f1e228847308d616942cf43c188aa01ec2c743bd86ca0f5c1e643b995ae2aca1d0c1f703590966189802f0072030c12c439f84822be20f4c08f03d20a3a036c06d011d0e6e1af8594849f0f5c1274377863210c21a1c15b15a904160248104861b00d41a1428784560a1a126c1ed04990aa65258a6a850702e4215401d855201e400e835b110d007624f8079096208dc262828315a216cc2ad856d0b3a007418683bf17f209ec1cd83ff07fa100c4b1837712250e6e00e896d080a10244b3891906ef02ec29685df16050c3603c888705530c3403c82a906ed01de22d80768553058c154844d061a127c03c889b053e304c2da85ad0aca159c2b88aa704861e94436845b00ee2262154c2a90b3201e442d4377827e1d2a1acc08f06422b9a186c0790d8d0aa603c888f00f2050c3634291958e1aca141c079113509c65638730848708dc14841b7889a16120dac44d0ed5062615b8b64829704742d84079856e0dc403c81430d89045e253838d07220bb41864079856e0dc43628079027e22341b283d7079e0f8c3a44079856e062403c8371022e127c1ac4117822e09140f58877056e2d242de84b1046e0d740a18beb08fa17742ed82a9081e10442a8814d0296137208bc37709420adc5a4837702861adc13c8149022e0adc5a485bf0a8208dc2588271036a15b40a18bf90d9219cc121839e822f0f242df856d0a8216f415b84b1046e050c1cd814d02961adc2ee85db04f22fac5fc840f036d01e615b8117050601e443b8371893a2d920c4c2b7169216f408b84b1046e0a0c1b8849f00f205240a1842317d6196c2ee85db081e10440c9814d0296136428b818912110dc615b8b490b7a152c1b8849d0cca109a1b8c775183a1ada1acc8770d6a0b7e14f82de836f12c41388273097a06dc08e8c06861b03c4031428783ba080208bc29309620b7c08b830d06b20adc1d0845f15b216f42a5828707350d6614983b8861b0a4c16f8117061a0dc414983d7077218041f183590cf90e863e082af0ee50dc6149830d022e0b7c1dc83d706ca0dc41f183ce86e30d641b8428785260a1c15783a10cd9) (q (ReplayFast.packedGroup 6 0x65c01c802900d22ba40678665128e010c4a780450a3e1494283807311ea129c46f88e30496039a039c043015209bc5bb4045832e069c0f58b94806f02b401b8045000a0b4409c88ce808b02b401b83f111a900de01c802900d22ba400281cb082e07e402080a9092a104c01b80a30416085403e804500e6249441d82850596248a022c0cf00021104249841311de23c44798337032e0b640dd883b07a60114295407d88261054110407380d2001401484a717c601f44758069007200a457480cf039601cc1258665129901f604588de80e7010c07385070a4a06a449940458002009c209819709b605344454037800a01a401c802915d2105c0fc80cf066e00140e58043015224ac498819702ca028c105895104de06e407f4005817202ec3258259126e01a419b89388003024c01b811f0046001410b8001070a0e2405583230b4a0dd4022833504b22e942b5807d0a32146c0398bd9116501f6049821700020e241c28045066a2e940028259006e047c0c7407389e614142ca807e808b001410b8001070a2ec40394005800a085c0008385071202ac19185a506ea024c01b88b90166072427b8082800b085c00083850712239c10b80010b4a0dd41c28093000a01f4468897303920c3c281895f09f60c32002c093023e085c00280010b4a0dd41898389005e124c24a803900d2072c57480cf01be0c1c0fd8045178901ce10b8073000101f610b8001066a01ce1c28968808b085c19a8001070a14a40494037842e00041c4838511cd001610b8001070a0e2428e4001842e0e441998093082a00044b2800507162ee445b8185178223da002c0010ad62574049821707220ccc4b280bb082a2f1c472802317b2146c002837505ea0ce402288b6800b00044728093178e00142b58073042e0e44199896501760342000c005042e0e442b580730126049c13b841500020c8c17a8375071601f401b80eb09d613b428d839901de228446b8151030e058c5c540ef80e6049c1ba80d0806f0e4410b80050ad61054000832305ea0dd41c5807d006e01cc049812717b6034409388e1117e0d1418684fd0c6a13aa01bc0730126049c10b8333006e238c01184ec80fb085c1998093039e2f6c5dd4001842e0e44199809300fa0e44002856b000201cc049812704ee04ec0d980eb01de139c27980828367085c199841517720ce447188e1068a2f6c45f413b8722085c002856b00e6024c093802309d6146c02280ef067204ea077c217066622d423382d111510116049815b031d00060398093024e09dc10b8333082a00041ba82f506722eec07584e7008a13cc2b08351010622d2075c023004a00842d888a080e707340fd40018126085c199800101d600dc1a88561024e104c03983dd10e901ce315862d008900de0498127042e0ccc0178441088610544ad8037073a23d406888e31772129c2a9807281a3053c06840eb842e0ccc049807d8152073c5dd806905dd000609383c30af2157400080bb05fa256a000c3c30afe0d04000895a800b085c1c88005012607dc199841500fa0dd41c580eb128222b446e80bb0672008c178830b127e00dc2738505039103ae10b839100fa0e2c0d9809303ee03bc1c8821707160dd419980930976259405d80ea81a303445e241b3804612ec47240ef842e0e440028031097622dc0e288ce81d7024c273850509760724472407d842e0e44002841505ea0ce42cb88b6800b024c0a882170722001404980b3004207dc03e8be5127d001604980b3004207dc10b8391082a001425d88e507160bd4561832312ba2f6427a808382a22f72002c09303ee085c1c8807d097600144ae407d882a0c2c56183dd05e10016049815b0166008410b8417006e2f6427384f50a0a020c1ba80ef01d62f440028245125206cc03e40838042139c2828417082a0bcc17a8061064601fc041800503d6039c0d785cc8ad718c410b439181260e442b545b1914e2ed44564597897622b22b5c6c3115e0b1c4a2455387320e7447a896b02ee2bb2294c0bb12d11476049814f11cd1456209864089d3054c4a444a780761ba21c8c6c30126085c19a815312d225241658bb086830d442b583c2861b059c5c942ed8a3a08a212cc0b9016622a2129c127023223da0fdc037006a24b2066c0cd12bd07de09381d3824a250a0e7c0bb119904ee20988568127024c09d81bd88120b4c4a2414b8d1201e434d413b8806024a09cc4bb1195045e069814a8127024c10b88c30dfe2ecc08b8911082a04e405b88a51772246a09cc13911fa072c47f81970186045c1c48915004a00e40178417082a04ec4528069003e033c06a88ed023a073a09dc8ff006a23f4012841503a613a429482d1120604ec03a88ff088210d41a0838b178206f447641d387122454094811d120623b40e98ab903ee0bb45e041f7882a04ee17a838b1235045e48888d9022e229405b8bb302760484091890304b2245209dc13911fa072c47f8035004a105427384f30a0a2f8409d8b6c839f0c34137890a82770dd419182f4822f045c5ed4139923604e448186ff1222105c20a8385122a04a45d9869d03f207dc0e7838b114a241c0f582f5158602dc191890f02b200dc04141398dfe244420b81d117462ed40d7824504a6236409c89150246246c09d81c586722f6a09dc023120e07ac2218435114a) (ReplayFast.packedGroup 6 0xbb603d832a8567055c0ac897481070acc0414093812605c40b4816f1371024e049816702ca26ea04ac2ed012a05944df42ed812a27120c8c49d183105e60838190821f043c0bc42eb855e2fca173c49d18350ad615a869285b32a9c5498237056e1542091c123024e04a44ed409582ce0252118c05d04610b3e1a683c0858b295c0a78a04833f067c0e342c38d061aac15b8694850703ec0b28b048323064409e4263936a0554507416182c2057c4f3422f845e2644526816113bd08be131815d045d09de4d58a0102b6294a137c6d50eca0504330426584ca1e2416186f684cb0afc16086e284c714cc4fd42618f061d8c3c2860d00f212743b382610efa07ec05486dc84c31d8c3c280790ece12d459887590cd60a942728c150ee1097e24c838d05ca0002117c9df02be25f20f7c279096212f20ebc1d703dd040e019822f020509665ef832505cd07c622882a70a9e07c2125c4c306ed00960108025004e008c4f58977067227a2123c31106ad08ee2e0856700f908b60b78221823609ac0e6854704f906ce10881b2805300a4253421780520dca10ac0290475083e01485ae840f00a45fb41fb80522fa20fbc02906a907ce014848283bf00a41b641db805208b20e7c02915d1007e014801e80c700a403141cd823603fa0e5c44d050507261f0846a838b125c1dd41bb804a14d203ec34d00f906e624f837c836702b45f741a985162c7a0d3c28b04bd066e1458264832f0a2c130418b851612a20c4c1dd17e9061e25084ee830b1134604414d84b60e8209dc2a7054619fa09cc4470b5504b60b389bc82030a2c131409982ca0402003c4ff0aae026400382fe81df0dec3e140eb8896202a06ec367066e0e3a05bc4c904722e42055c45b0ace0d340c5407d862e116c1a340558422083c53940539392271c10689cc80a308ac5a0821b033614e2027c11d020100be1248a2a805300a4322402d93e2267c0ad8a3c805300a4321402b85162a82014c029093a00bc015861303121842015c0eb00530374014802f00560144016860f0546013a016c0dd005200ac028802d01ba00a4015807d00a302ac2258459005e180c30386090c0a12d415f84a3016e2c42016c0ab0c7200b42dd404f815600bc02786150c321294077404f805e0144027805300aa128c26785b30a7a03bc308860f097e172a077c4cf005b16b454985870c4100a6014802d03be0ab410340eb815603ac312861b09461042075c44b0572034414f80ab0bae11642518b130ba5039e0728c0281a30ae406840dd81ba18ba055c0ab01bb0e0459440d183b61182015c02b005a0a2c1558aa0815f128c22885c30b2502a622c82c1162500be0178381015100be321802f08a62cda03ec051009e014c02a8584805f00bc05480af0c1201f431280790c3d02be32180af152e01f430285c9165a16cc29e84bf0c0d02de15285c8815f18a405480790c4101ce2258b8e805f190c0688629015200bc1eb80ab0c7e2bdc0a185d4805f02dc0558455005e126c14580d101ba16b45498073015d037654d84cd053a185a057c0a9015e2c3c31e40af815e02a2068c1e3005e121457c402f805e0344321863f0152109431e402f805600bc1b183c507250346015802f06ca0f5c1ca40b7816e182c014802d03ba08ac10184370c7e033e1b283d707a502de05480ab0c862bdc31b40ab815618ba057c62300f21872055c02b005200bc1ee838f080a0cfa054c051009e014c02a84ca81470d7c271407d855a01f204ac16d142d024e4e08a1281172a0c4f2408392f605444ee407f824a27e203ec22b180101ce015802f078a0e3a033c0c515790116176818c808303742848bce806f07cc58c400d800a0034476803700020b942208435081623d405888c100e62f6a006c00d0816010416a800c808301040068037005201140968478808300dc006804100ce02a400a843508820004172808d00e7100c19e40678266125420b8481008603cc02281f90592097a020c00d006e010402182cf008b2f0c46480b1126d01065da800d006e02a42218015058a0b3c2c4400d806e001405480010926110c24a8417008a034c0068911016202f4461890100d2072c0218b6b03f2199447f80df03d623f4147807300822e841ba82ea8083241c12386330f520a7c33a400d800a034c01b8083000a00dc20b8043118602bc033890103f223f4324807d0002001448782d90082009c47f8197001a136c29d852b05f202540dd4045806e01fc021804480ff01fc00280370107005419b891a80ff001401b8443092a244405880bd118624040e5866511fe241c147890b04de0a143ef4073800a23f40e588ff032e09145af851f00e6242a022c64702f21d22021c029082e105437c4037806e00140218045080e0fec48d4045816e00142048910808700dc05b80050912124c02183b7076a01f41fc8910808700140218045010601fc476840111f1020e48a840112dd01fe00284130816243c1ce8882808b00dc05b8005122225a41f7896a8087104c20a8308806f00dc45a80bd1152001416a88a4806f001445283f71179001600080b3000a2eec03e88b305b200dc45180d302ca010c17d84f91755010e03e88b3073a22f41f888b6806f001405980ad113e104c45881690e8e05dc45e40058176105c00281f9006e249c0e781cb125e)))) (q (q (ReplayFast.packedGroup 6 0x28c44d8c170b7a2bbc1cd886a8147112c5a680a30b5a2a4c60b886c821f043c0da877f05421f320dac2a7054a1d5a087c88f08a62232055c073166201cc5518193021e02ac2c18083066a04d411840ab83262a8c0878c1f03f60a4c16380ab036a222443287c910a21dec5718b2a836b0bac25681b503ae2d2c119821707023054427824f0ef1085e43187bd10861db43f7807b063d02ae16382cb0526064c60f81fb0156085c1af81b504ee028c3c382cf10b909de43885a91091085e259835f08b22b9457585bd15de167c1cd8846821f023c0488b6b002a015c08740ab836a09fc13b81b5042e078c16f8b4b08c62f6c119848d05b22c3c2e085bd015613844298b2d0f710b6643387bf05b21fc418fc27906ee2632186c7c705421de2175c87f0eee0a9c1754277912a21a442a82770f010b7e231821e842f0b7c0da844e83af06d410b88630f3a213c0eb8778842f13442da8531042e1e7c42884d50ef5085e1c08217108613543b642eb90fe21843bb827710990b66422807b0edd09fe13f82d885bf1dfc3d0886703ae214a16cc8930f96163c448429b8ade14b2127cacd15bd075e1a681d684870a5c14d875a846f01e43c741f38982217a0f0cae1030901ce0f0807311310786039883b00e610b4039827f1076112c14f8bd280e701cc0f081f31066050c44041f383e6112c11b882d15ea207211bc29f046e0e0416f87fe846f050c430421788961e5c57a879a83c3221c0f081f3906201e440141e1905e0a7c127842709460de440041a584861e8a0d1c44b074103460d18ada80e701cc06881e111350346068883f034a034625b80d1093a117441041e180f220f20d2c01d10da21e414f844b0146093c44741a3971a16f2068c237053e0b6415b842108dd01ce405807301a2203422a87d5161e16f427081a50fad034640680d10faa2c3c2de8aef09c20e6c3ed83e307b62ca43e940d1853e112c0688143034610fc58741a38fe2064c1f183bd07ae0f6c0c0843706420c7c10b878b0fc60bac0f9876103460782039c30d00e60d443db882b054a0d6a1a8c30d00e60d42223c57318050d4614f844b0f5e0d443fe4073893a01cc223844908bb112c5c34447893a111c5aa8b0e888f1ec41ad881a80e70a7c259849d088e117c03944478fda1eac1adc44b06a30d6c07283bf06a10c3618687e1061a0a7c127844710110c36186845288ab0a7c229c44b089f11645e9444d8946209a224c2a5053e1ec2223c44b169a028c2d687f71526305a186c29f061909de56f85650b6a2d3212fc0b10ad22d8a0f8c183041d0766244825e834707640d181f0825b04b453141bf91be241a0b0c1bf0ab1057613b8161132e05744c1409b958a026a21fc44b16ad10c657c82b0863b131c21b843d063a01aa20cc4190862296221cc4810926177c000425f89021254249825e8867160c22e416d886605b40b789be84cf0774133443382e205b220cc431083105b64e7816d144102665cf809911f508960b48224886305a40b28a20883709ac0e6423184620b5a19cc339123910660b78a168233049c08c8a24852b1a8433e82950cd9104616082bb0d010af633884190579103e2598407896a1a221fbc44b089e19b21f8c6cd027619ba186c30d0f510f4e29f8734857b197415e8692879f0aec16087de87830a9c3a9429d853a0a8c33b43bb8836205a1d0c49d167909265038a7b049229ba1cac71d0e26007439c43938dda1b9400e86e687230f3c38d438f923a054445d438d90aa205403c87e487130e244f38155132d0e260a7815113050c1e35c86a3003a1a4a05ac30702ca05a450f40b38166290c05a8994816702e405989a0870b10c444a438195e22bcc267437f8d661a5c03c868486fb053c4fb409981a602621b2c3651241047e32e864f00f2193203fc11f00fd026608c809884bb0abc12e4077889a01da1bbc4a50b390cb6226832c86e700ec2a5436d894a160210ac28b04290d960b4895486ab23a40a7891c86a31344251837e86671224243833315610d1e0fe8ab500b206ba1a1cb9d02f90876219843904390d061a0834302a627921a1c157068327fc0a78a50867f283c0a78a6a867b26d40a88a6a8673054c4a543378a0211a219ac59b166203ca146caa316320a32192c32514d50c3e225844d0d510be618782f913c10c4e1898a548667115c0fa844886230c444c542838bca230a13dc15502ae26a2109c6a9069a1ac2096c1511361022e13d808a80ab0a0c0968b0480a70154029821314e90c960b28a2682b7298c505815b13610c4e4d6815b140507a611c81e886170c2c0a9815113510ace1598a428623053c0a88978861f053c0a8897e856726840ad89f48427084c538427b829e05444c0408384f60acc041430d852e0a943ef430b94a205644ca4307942a05bc52b405580aa014a102c43508860812174c2e901190bfe0a789fc85fb10dc59342fb886610fa0afc15f05f627920afcbff02be05744c042fb8686265217ac2f514c50be60aa899285eb053c505427f88b21712017c9d9005e28e20dac44b089e06d20cec1b1033a09fa00dc415003509fe20b849880ff048c03f425d835609fc12e419f807202fc031419b833e2abc0cd422d81a608b2179c2b705721e32178c40f0d41071612081c484f7020c0af8bca84e709ec139811d0979) (q (ReplayFast.packedGroup 6 0x17e398834d0e4d010e15a86a280832b741e3858c8053082c03b4027896209ca006c11d0205000e10e81888003000400181bc8003000400183f312e5000600083f5000625ca000c0010006104c014800d082a1b0c182802700b6017c03082cb046606740424029891e000c0ec8bc0801b000c2448493076e03345d74001891e000c0ec800112de239c1bd800c804f095c001c51507fe0ff4001400d882621d2002c1731665000e2018005000607dc36140058006010c1f6800d178200a45ce83dd00d200141688372800b00a40348b9d092a105c01381a7000a06bc02c8090800b1b0c5ce8495034e06ac09580d500c607ac0e9800517820dd400082e50826105c20a8281062a0c241cc81c7118e09b410c80c8804f03542448493088610d42098415176a0804048805b060a0ec4097400d87da010c0018001004e12242498443092a123c21a8413082e120400681fd076a02f404381f905a2069c1d181bf09be010428583dd01f2017c1708098810f000c02183ed017a110c21a820101be06ac1f6849309120ed4006800105ca104c20a8041010e02240e780ed0de22dba06fc4170362048c1ee8bbc817b124c24483b5092a120411e8443051e104c20a8b6b0c8e05ec1848b9f0caa1cec0a187168087000c0ab86c28007000c1f682310d85000e00183ed0912124c209841500862f040148b9d07ba01a4157817f01222bb402d83050761010e1f6817d08f205f420980950e8d01062498489076a07f424a8481047a00040138413082a2f6c1ef817b012a0dd41848ba9173e13b4396876b119d000e16583ed092a0b1c02180030ce6040423c800b0d85000e20b817f000606741a3805d0d9d000e0028443092a040421881eb017a00c4001824f119622fc02088c4817b0a34000802709d6146c13f818f0179010e163813d07da124c24483b5092a104c06f8043021a05f43a34085888610d410185e104c1018e10281ab176e018c04281ce821b058c0868646833b1224249848f082e12042e3819c817b12540808439050619e2002c005122202f448041fd84a607f2119c00105ca110424781d9180a0ba20e9c23303a62452146cbc717910a0e00082e50b9d0a0649a8153120109fe48f814f11d509de14f844d15a109b600080271529095e274891a849f230c0a788be846704a409389028463247c0a888bc8133026448f4219918e0004013800509da25c20fec915023a23b20dfc035006623c20abc1bf11be055c46c41f7915e0b3c0ac88a481eb095c16b40138026012407a41f383e61c1a027c511009d07d61c8875083e71c5403c873283bf05444ce4113802a044a0b0c46702c107761508700837706ec1358269130a054450841bb837609b44cd8151146506ee5098151130d068625884ad0e25062e15282a70da100b6233802c82f30eec42e416182c2054c14b41619476053c4f7412380b2017448641218daa1b8403c86d282130e4c1ca82bf05721c12083c467062104162628838817f2e745ac80f900be02fa064c283120102e65368a7503da26ba01bc0c9006d01ae05c8104806f00dc03540f784621e9a077ca7702b2268a06eca1502a2262205fc36b07660ed425c857481730d8c07b402f88820c7200dc24f1351002e0c9800b01460f9413b80a307ca0d0c00580a307ca022c017840505960b1c0bc817d183e05fc0848b6b00d22f6c55181f503fa0d9c1a981f7065e2fb40b081a1075e0ea418280b906aa006a05cc08b00d203740c5407f94ae05444d7404593660544533402f81460f94005840d078a2d6419f4019829e2822005c3ff08060b64005812300320b2c064828c803300bc1638019051900be16b82ad0561002e20182d90466048c005822b05d5002e05181f30246041c119840305b2077400581fd05ad009613f82e28017028c16c8403046607cc0848107024607745ce83fd02c605fc05f806917b6010c177833107ba0094175800b01de0a0409080b9029e27ca005c20b00fe07ac0058045031a146c2758035005e2cfc0a789ec805f053c46d400b84160c8c03f81eb03be2cfc0058a31145600bc0dd400b84522a5429b80350a461554514800b1469077e48284bb122d06860fa804300d22aec10c81a103bd08665ed8069017e086459f833309220ec2175cab702fd03be05e80bb1482276401780ef147d0a061be8a4483bb0b1c00c828102fe0744034858903ba2ada091c1f308060b6417541218976298203fc07f02460482175cb9d071108ce20182d904660ac65b5817e8467100c15881f3173a0b640ae4217842e075c11941f385b2100c0be412583e62092090ca47024204944f142e385fe293a16cc3e501450b3e457890683bf007c0ef82e2852f055c4ec427f82a6055c4f0427782fa2e741a04105973a0e1c1da40f781f203dc5ac810482ab28040aa89aa806f032401b833a849f05544ff424395120e745114237856e1fd20f7c4a103dd08ce14f83c0846308dc3ca421783ae090c3da41d785420a5c1528768836b085c09d82a50eb906960a789b6821f20e40d288088157290c0a889a0814701cc598807301562e5c551810f014606d40eb831b08b6085c564830c842f1f44150878683af1f041508772836b0a9c152844b0eba2bd43aa40a380e62a8c0558b97021e028c44281b50702221a0dacb4d0b5a2a4c5be88648147) (ReplayFast.packedGroup 6 0xa2c0078363161203c40148179070a028c1f2806d00d612e41d8830103b62de410381e5013a0b7a036c0f700d612e41d882f7028621043ef88230476161a035c47d113900a6598800a803f007c00183d70052014617386c08053007c2258027000600a41f2806d00d601442258b210d5e0c6c57a86ab093a2b442d9853d0b6a15c42b2844b0d6619fc349866f069a06dc13c823502760934194406d88962cc4028c37f15ea1b1a015c09b0d5500a600f849d00a2112c015802880a31aac21286a68053169c35e401f803e000c013800b02c60f5c0518051071a01b424e8ad10b5a2a9c54985b50ae2159c2b2802d053e222c014810f05e62d22036c47110d100b624e8ad10b6a15c42b385650fb620e4016881f027200a43c94051816e222a016c49d15a216b454987db011220e200fc003004e028c00583e51662050c24e8ad10b5a2a4c005828b161203c41b1800f089620ec25c83b106060c0441f8af516921f5415f879108c6076c0e08289003d009e00183d706ea00b402886bf0d9a196c5be85c108b20c3c35483190b7a2bbc1e5847704960d8423d846d028e05142df856d0a8215c42b28ac9095a176c2ee86910582009c1f6807303962bfc0c782750a2e066426c405187ae0144360849d0cae02a4345405180a20c3c32e8af50ca101461f6849d15a216b4549805116fa1aaa028c49d15a216b454984d70b42014403680410d2501b61ba8147028a127456885ad09ae168418c85b30a8202a40368073879629a452e8a6506c203a412c89e7132e2ccc5ed809480db052435184b102d20594217867f016e1b2a028cb7d0d7900b600183d707da01440368895070a1d0c429807306c6201c1608b490b82159c44884b9076200b443340738e862df42df854110fe12b440380fd058210bc59887cc80db01b41b181410ea2017e3a687270632116425c83b10e62017c17b8b7f0aed01b60a0801c80a3000c1eb806d00a201dc3a2807d07ae1d1424e8ad10b6a159439183ed00e62cc456f806b16421b6a03bc00300da127456885ad15260f5c44784ad015230543f8405187ae01dc028407d8e3201e4385407787ae127456885ad152601dc60b80a90ffd01de1eb888e80db000c1eb806d0282127456885ad09ae2a4c3a58a9d0e3e127456885ad1526135c54e807300eb127456885ad09ae2a4c54e81f280e70fb4598806b1696127437581390e0d01ae242848d00d62c22036cb0b0282127456885b50b5a14c403684250e7901b63a0872906be050c38e8b3115461c0c370807b0a921bd42c180170e26023c16388ab030d00763a8845900390146173874480572bd402086a4803b1d0c39f84230e4d000e001801d0d8d000e00e800307be00ac1f181f100a202fc10a82f116c216b4549807480a307c407082f116c216cc2ad814b180600de34380790d3100ae0018bc1003a11641ef83ed00560dac05f83b5095612e432c803715b216f42708b610d9100de2088a97057900ae07083df00a200ac5b085ad041e2a4c208803680a3196c32a8653088e2d8200ec3df00a201b40fd800b00e60854408883b003a21ea036c05100060fb45e083df00da0dac1da84b908321d3a036c05100060fb45e0806d08321d42036c05100060fb45e080e108321ca43a08739088e2aca028c00307da2f040be800307da2f041ef805106d602fc1da84b908321d3424e8ad10b5a2a4c392870f011204e4239405180060fb45e0841901c2014439b873f180615bc5498b0f0e6101461ef80e1041e01b41e985ad152616cc2ad8c03161e1caa001c00307be0fb4028820f060d01461ef800307da01440fd82e705e101d6044868e80a3037c04c402b8d6e1aec0f3869080070f7c1f68003005607ec005847f00a205742fd8293055e2d342da81250aca2b7c3c24051889617ec03a8125062e0d3419485650b6a01b2015c00307da01440158085072901460428024805b0bdc03e40258e061ce43898751011e0a94072823508960db2001c3df07da014403b81fb00160854012800306b200b404880c9101d024604880c9856e20ea048c453053e0322001c22b055e09740cd8002804b0f7c10a8024811316e441d406d84ee2d32012c36b098e2b9c0368465086e0abc012407780ee021604480cc80ef014403b83df06d6033403683d517b608ac21e8b4080ef068406881a107be01441b5802b00ee1c4438086f304f208d415f85870e9a16fc25c85b680ef06840c8405187be028c028820f010a01dc16082bb0fb21f5c3e983b9182d01de03b813f089902161e780d480a3039c10580ed07220f4c042805102420a9c5ad85ad15262c3c1a780790e0d005e0488bfd00b2005a028c2af00a211e40664085895a116404240ed895a116454b8085810a134a073c4ad01be03461c8810901a1037e10783de80570aac11c802b032e0744590823f035d02162df85bd0ab613845b0808481ab0224016406d80da033604182f90596041a016c22f06260b2c016403788b22b6c23a8406804b00040418025006e058205ec45906d202f456c40c9854e1d7a05ec4b30e11026e1618b488133047c17884110345023e38182790e2502265ed8062810f0f84107401797b6023c048821b002e026a042c7010e7e039c39b40778a9a2b42034c729069a1cca031c063044a05c44e24063844a2962030cb1d03d1))) (q (q (ReplayFast.packedGroup 6 0x75c5424047848a00f401ac2d30615005e00b82d3003600d400b8005008e091401ec0ef009200f40ac822d14fd011e1668017806a006c185806104aa168c00b826900fd005e0238061003600d4185825b00a609542d18251071e091402680dd178201a400b8045025209f42a1854509e214845f38b5f059602ac0f6805e80d32e6400d404d81f60b640be4047803600d418582550b46091459980b501ba06ec0268046806b006c5ce80690616018405a80dd006a034c0358115026a168c0dd81cd0a220b2c5ce80b5001617a40598afa80d7006c5ce806901ba034c0308035016a0c2c00580f300d60314061812d01560b1c2d1811b037603fc2f4850b0a4d01ae00a800b014101a600d800b018204cc01f80f307f20b3416a8015013e08745a182171509011e00d89af02a2295c0028a1f02b229fc12a8a790236096c12280d3007e011c16482af04fa02e42a1826f0a1604fc07f406183be28da029ca2d02a22662024c049131101360698220809708b453e404982b2286a023c0c100e2033c06c4025804a1d0a01fc0c102662cc4079801504822d2c04f401b81160b3400d827b02b2260201ec989135e08b44d14017874e005a014c029157d00ee2008002807327fc015c3ed00530ffc20183fd002300440154013802200a2001c003002300e401f8053002200ec03485d90092011c025804d014617c42f685fd0bfe2c3c2be858b0b7a17dc27083d715a2128c2f7401187e600ec2ec80a300d217b4034803b007e00f41f485f9002600441f3848b083d004e01f803d019e10f420e401180d21764009803b0be2014c0238011011a17ac1a6806d07de0be201dc03f007601ac0398061076501ce2ec83c500260fcc1fe8409067d01ae0c983e50301018603485fd08960124023804b009a0f842ff85f715ea17b2029c07300d2011c026806100a6179c035807480c301cc03485fd0092012c023804d0bfe17dc2c585ec80a7011c0268357007a00e41ec859900a6088c03480490096011c02680730bfe17c425985fd08960d2c030407580d201240258047009a01cc2ff85f1096617f4225834b007a00e410d822300c101ce2ec82d9030501ae2cc835680d301cc0358039007601a2039c3f900d501b601f803b04862a32035c039007605b2034c3ed00a9018622c833680bf26bc4d0820d133901465998092801f003c1d38130805b07fc17d8266803f085c00f400f801e2c02014c3ef005100ae001840c803f007c14a400781620d14003402987d6000e1ff8002804b05040a1871a8003000406b401d800206a200bc0011689003e00080da8007000c1ec800f002e1afc1ec8050802f003c00183dd002e1b3435b84ad08521ac200bc00f00060f7400b8397002e128c56885ad09ae0a4200bc6b908962bd4356400f80060f6400780171119003e0a08017001e000c1ee801d005216f45778143004900a62568c1515b608dc411401d802e003c00183dd16fa16f45778029003900960ea8828803b09c439b401785ce003e00b800307ba11fc01483d9001d005e00183dd093a005c1ec8ad10b6614f40128873003a21cc08282ab06de224a012c00307ba0504015800b004900ae24e8ad10b5a135c598802b158e0492015c143105500763e784bf1011005e00183ed07b20f7400b82e7111a028c0a08737095a1cfc1ae83bf093e10ac14d8a68802f028c44781410e95003e44a81410ea1000e007800305ca005c00e830705e22d842da85ad0aca2a4c015818506fd0076001801705b60f7c007801d005a0f845c484ab09720644364402d802e0f7c0fd801d001e103c00b800305ca0fb401686bb0d6e196c1df81b914d215bc549855f15b605ac606402d85ce0076001801707be003c17286b90d56007404386bc803b127c3668c110371005e00183d7001e0b9400b801d0d7e0c3c354831916fa17042b28213064d007617282e7002f1b34355849d15a20784359400f80060fb4036807300060f5c0078017003a0f5c1c28179005a050c1c282e500be158c0c2882280bf135c5498a9d104500b60a18840803b028c172801d00be1274568802d0b6a01e42b287e5030a1fc202fc14308962bd4410402d805a205200ec01d10aa127456885b50aca01aa00ec49d00be0a7c00e8ae115a1017e5a685b50aca050c00ec819030a209200bc1f5002e0a7c38e80750e31005e1728b4d0b6a1594030807500f9003e001838307ae0fb4039800f002e2c740054017963a017c00b801d054a1c0c37b826506e1017e034801d8ea21d0c02f801c80d306841728b4d0b6a16b42b28a930b1a0186394874500d22b4a00bc2ad0b05003e001838307160f5c1ba83ed00e60b94030800b001e005c0ee86de802f002c0c5400f801601dc007801700be1d0a00bc3990016112c5a685b50b6615942b8856d08b2005c38585f50e4617cc37e8279046a07bc196836d01c613b200bcb4d0b6a159400583810dae0bb438f400f801601dc00e844b169a16d42d68565152601ec00780170711003e05e8425001d01ee39d872105da1b62030c0030716018203bc7290ea21d145a686e108a201ec570832a80c30aac030808280e7000c1f6807300c62f6c1c44073871601b616e83de80d706144344027828212bc41b401f853a198414c865e801f1c2c15f86ee8007007c362801f004e000c1eb800b0146) (ReplayFast.packedGroup 5 0x11e4031400b8016008a018c0390e91009e0158027052611e418540278806001200ac19301822c8c00a809e80471a7c01a86c68033002457c4017800a001c045400983c6029a003c16316660152000c009007a0fd41fc801307ca0f8400289c314c6000450a83ad14be0d14397803b0e61000600483f900260fd453183f314ce00144e180b100620f9400b803d0732047400386fb022e297c2888375075613fc04b80010682279401182cb004e290a000c00109762922004c1530031001e0038009009d00661f28013000a00f41fa83f907e60f841cc804500860eb459980410032053c4db83450e5e1cc4057825e80870e641f2801307e60fe41fa803d008a02ec08c8043000a26f450d818d0596145c50c8a1f09f606ca021c1190176010a022c005151a274417a8127015a2ccc51180438a1e1bea020c00507320eb4599801905ea053c50689b7024e0f0c003857e807b004c00283f900260f9402a803f166600f201fc9c300aa2ccc0d2403d82e20b1201dc34504be0104399403985ce1d2a014c3e1005100d603c8034806f0dfc1838037095a10a41e44035901a00ec01c87dd006a1c3409f868c806b00d401dc03d0b5a00ec346403d952615dc3f940398f5a00e42de84e10d1a2cb4405403990161a34005870d0f5a0a945968c170b6a20042b28141100a07242cc83e10ff61f9c05f80e500720ab41e6403b901603ac2c88b5d0fba2c74130403580161a32019c411008500b657a8662804f089c57d4025836a0fc2010c3fb0075006e50e816f1501005e00280170672234c00b891d02ce131c222843b09920b2c4a9821f1276084437381430ddd005e26488d3088a10ec16a82cd12a624ec10f894b02e2084414286e6800b001423c800516d6005c157800a802f001400b801b00422a1a00dc17500350086002801700160084122801b02ea289c169804a8037002c5b58bdb08ae006a010cb6b17b6115c5ea801b86822adc11580f5050d005e23c8004801b009c0124005800a0b3400d800d166605dc19e400d800a0b3405a80dd01a601fc00b8045023a0b1c2d1800d083626542858517031a0b2c0594017800a0b1c00b8005059a006c06e807f059602cc055813701a602d42d1841b045a144c28882450a5e002c0798021041608a40f581ad16e6014a010c01509ba070a006c0050596005c00282cd0036037401985a30236034c05a807f0836144428684f300ca05442858b75025a00b4029802104d602ac059857b001a0c8c0338a5e805b031412d814d035a02cc0f58bcd0102296c1918246800b006c18580c1026600d40028047001603cc01f801507f20b5404f803d005a)) (q (ReplayFast.packedGroup 4 0xe001800b166600240088479001d00460018031002205c41a440118006100c4e940098016000c018802b150e05c44e980090061002e01880110016006a008c003006205b406082930866009c34f82850691003e201826280130024019400b859a000a004c01503c6004a001c03106ca00e4018800316661062001c4790012002c003800f000e00a41458003164a022c01b400b801611e40088021011600240188aa3002e090411c810b155219ec02e8acb049205a451740179546005c1d483af041200740378431051d0046004800b00220e9400b40098032001c0048b4f00150066005802b08f2022c0118a970149003e015828b0062003c1924017838a0062009c39f1645003615782ad000d002e20c817d0061001e0058031000e003401a800d001611e40118013000e00c40498b9d058a00c40b8803e801b001c011800b0062003401e8388801b001c011800b0062004c00b400787f2001c1668023001600c4540801b02e22e744e5847902a9001e003819505aa007c14983f9001a0104017803a80830bf401d400d8046002c018813f0282003415287b2807700ac1e8400780760a4c011800700260c2a003c03b0526008c005803108f2004c00383408077002c0188035001600c401d803d973a106201dc389004500e60318030806b) (ReplayFast.packedGroup 3 0x1c01580050006000400480510061002600182d902fd0006000800387f2002a000c011001200ac1a0808b000600040078031001a2ac40898092801f00ac045800f0681004601583410022022a004c02b0012102c1fa80cb055100260ca802b0026057c16580088027015c02c805b0056031c0cf8341002200c400180010222024a008c2d902fe003e0068b6a8017064c001400982b6119c159400780462cc40038aa30d8e116400486c507ee2f4a004c00b001e009400486c4801f2a8c003400b800e19ec362802915460a8c2258669005a0092004c67b05460a4c0038aa30056199c2128bf10cd1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14963 : (runProg 6 (evenMask 217) (s14963,get4 s14963 0) p14963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h13 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u56 (R u52 Z2671 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2677 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2683 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2684 52) 56) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u112 (R u96 Z3300 96) 112) 128)
  have u126 := (R u128 (R u112 (R u96 Z3306 96) 112) 128)
  have good : Claims4 f s14963 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5475 u50 50) u91 91) u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1124,(R Z7134 u47 47),Z1124,Z1124⟩,(R u112 Z2495 112),(R Z4120 u127 127)⟩,⟨⟨Z251,(R Z5795 u127 127),Z251,Z251⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z7738 u47 47) u95 95),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u121 Z2932 121),(R (R Z4799 u78 78) u91 91)⟩,⟨⟨Z515,Z6302,Z515,Z515⟩,Z1799,Z3390,(R Z4950 u126 126)⟩,⟨⟨(R Z756 u95 95),(R Z6744 u46 46),(R Z756 u95 95),(R Z756 u95 95)⟩,(R Z2161 u46 46),Z3730,(R Z5171 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5536 u50 50) u103 103) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1180 u95 95),(R (R Z7262 u47 47) u95 95),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u53 Z2721 53),(R (R (R Z4346 u50 50) u91 91) u114 114)⟩,⟨⟨(R Z329 u103 103),Z5958,(R Z329 u103 103),(R Z329 u103 103)⟩,Z1517,(R u60 (R u57 Z2950 57) 60),(R (R Z4824 u78 78) u126 126)⟩,⟨⟨(R u4 Z560 4),(R Z6340 u47 47),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u117 Z1917 117),Z3489,Z4993⟩,⟨⟨Z859,(R Z6825 u46 46),Z859,Z859⟩,Z2213,Z3854,(R Z5290 u126 126)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5586 u126 126) u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1280 121),Z7429,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u117 Z2747 117),(R (R (R Z4676 u50 50) u51 51) u114 114)⟩,⟨⟨(R u68 Z365 68),Z6034,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1572,(R u57 (R u53 Z3116 53) 57),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨(R u13 Z603 13),Z6510,(R u13 Z603 13),(R u13 Z603 13)⟩,Z1974,Z3575,(R Z5028 u127 127)⟩,⟨⟨Z956,(R Z6937 u95 95),Z956,Z956⟩,(R u60 Z2258 60),Z3884,(R (R Z5371 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5717 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1337,Z7474,Z1337,Z1337⟩,(R u53 Z2821 53),(R Z4754 u78 78)⟩,⟨⟨Z440,Z6142,Z440,Z440⟩,(R u65 Z1700 65),Z3331,(R Z4920 u127 127)⟩,⟨⟨Z669,(R Z6642 u47 47),Z669,Z669⟩,(R u57 Z2100 57),Z3651,(R (R Z5091 u91 91) u103 103)⟩,⟨⟨(R u117 Z1062 117),Z7076,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u112 Z2428 112),Z4053,(R (R Z5430 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5487 u91 91) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1128,(R Z7154 u46 46),Z1128,Z1128⟩,(R u128 (R u112 Z2499 112) 128),Z4150⟩,⟨⟨Z270,(R (R Z5816 u126 126) u127 127),Z270,Z270⟩,⟨(R Z1495 u95 95),(R Z7819 u46 46),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u121 Z2936 121),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z532,(R Z6313 u95 95),Z532,Z532⟩,(R Z1817 u103 103),Z3418,(R Z4957 u91 91)⟩,⟨⟨(R (R Z781 u32 32) u48 48),(R Z6760 u46 46),(R (R Z781 u32 32) u48 48),(R (R Z781 u32 32) u48 48)⟩,Z2177,Z3756,(R Z5193 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5549 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1203 u20 20) u32 32),Z7398,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u53 Z2726 53),(R (R Z4398 u50 50) u114 114)⟩,⟨⟨Z334,Z5982,Z334,Z334⟩,(R Z1526 u32 32),(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R Z4847 u78 78) u126 126)⟩,⟨⟨(R u4 Z566 4),Z6382,(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z1948 u46 46),Z3498,(R Z5001 u127 127)⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z6844 u46 46),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,Z2230,Z3866,(R Z5313 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5662 u103 103) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,(R Z7440 u46 46),Z1302,Z1302⟩,(R u117 Z2752 117),(R (R Z4730 u126 126) u127 127)⟩,⟨⟨(R u68 Z372 68),Z6054,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u96 Z1646 96),(R u121 (R u117 Z3149 117) 121),(R (R (R Z4896 u51 51) u78 78) u126 126)⟩,⟨⟨(R u13 Z615 13),(R Z6554 u46 46),(R u13 Z615 13),(R u13 Z615 13)⟩,Z2000,Z3589,(R (R (R Z5045 u50 50) u114 114) u126 126)⟩,⟨⟨(R u68 Z999 68),(R Z6978 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2295,(R Z3978 u78 78),(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5731 u103 103) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1346,(R Z7480 u47 47),Z1346,Z1346⟩,(R (R u56 Z2883 56) u64 64),(R Z4760 u78 78)⟩,⟨⟨Z462,(R Z6156 u46 46),Z462,Z462⟩,(R (R Z1735 u36 36) u50 50),Z3352,Z4925⟩,⟨⟨(R u13 Z708 13),(R Z6658 u46 46),(R u13 Z708 13),(R u13 Z708 13)⟩,(R u121 Z2119 121),Z3689,(R Z5113 u126 126)⟩,⟨⟨(R u117 Z1069 117),Z7087,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R Z2453 u103 103) u127 127),(R Z4061 u91 91),(R (R Z5452 u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5502 u51 51) u91 91) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,Z7189,Z1137,Z1137⟩,(R u57 (R u53 Z2525 53) 57),(R Z4194 u91 91)⟩,⟨⟨(R Z280 u78 78),(R (R Z5830 u51 51) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,(R (R Z1499 u77 77) u95 95),(R u121 Z2940 121),(R (R (R Z4811 u78 78) u91 91) u126 126)⟩,⟨⟨(R Z544 u91 91),Z6326,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u68 Z1857 68),Z3427,(R (R Z4964 u91 91) u126 126)⟩,⟨⟨(R u96 Z790 96),(R Z6784 u95 95),(R u96 Z790 96),(R u96 Z790 96)⟩,Z2185,Z3826,(R Z5224 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5557 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1231 u120 120),Z7411,(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R u53 Z2736 53),(R Z4506 u126 126)⟩,⟨⟨(R u4 Z341 4),(R Z5994 u95 95),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1551 u78 78) u126 126),(R u60 (R u57 Z3003 57) 60),(R (R (R Z4857 u78 78) u103 103) u126 126)⟩,⟨⟨(R u68 Z581 68),(R Z6434 u46 46),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1959,Z3531,(R (R Z5010 u103 103) u126 126)⟩,⟨⟨(R Z914 u114 114),(R Z6870 u46 46),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2236,Z3875,(R Z5329 u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5679 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1320,(R Z7449 u46 46),Z1320,Z1320⟩,(R u53 Z2761 53),(R (R Z4740 u78 78) u103 103)⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z6086 u46 46),(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,(R u128 (R u96 Z1650 96) 128),(R (R Z3182 u46 46) u64 64),Z4905⟩,⟨⟨(R u13 Z654 13),(R (R Z6586 u46 46) u95 95),(R u13 Z654 13),(R u13 Z654 13)⟩,(R (R Z2052 u36 36) u48 48),Z3602,(R (R Z5056 u126 126) u127 127)⟩,⟨⟨(R u68 Z1010 68),(R Z7023 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2345 u77 77),(R Z3988 u78 78),(R (R Z5417 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5752 u103 103) u126 126) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1363,(R Z7574 u46 46),Z1363,Z1363⟩,(R u57 Z2920 57),(R (R (R Z4778 u50 50) u78 78) u114 114)⟩,⟨⟨Z482,Z6182,Z482,Z482⟩,(R Z1761 u114 114),Z3359,(R Z4932 u51 51)⟩,⟨⟨(R u13 Z719 13),(R Z6678 u47 47),(R u13 Z719 13),(R u13 Z719 13)⟩,(R u121 Z2126 121),Z3710,(R (R (R Z5142 u50 50) u103 103) u114 114)⟩,⟨⟨Z1101,(R Z7109 u95 95),Z1101,Z1101⟩,(R u112 Z2485 112),Z4088,(R (R Z5456 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5531 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,(R Z7234 u46 46),Z1174,Z1174⟩,(R Z2660 u116 116),Z4274⟩,⟨⟨Z303,(R (R (R (R Z5856 u50 50) u51 51) u114 114) u127 127),Z303,Z303⟩,Z1507,(R u121 Z2945 121),(R Z4816 u78 78)⟩,⟨⟨(R u4 Z551 4),(R Z6333 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u53 Z1879 53),Z3470,Z4971⟩,⟨⟨(R u1 Z823 1),(R Z6802 u46 46),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2189,Z3833,(R (R Z5271 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5565 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1268 121),Z7423,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u117 Z2741 117),(R (R Z4566 u50 50) u114 114)⟩,⟨⟨(R u4 Z351 4),(R Z6014 u46 46),(R u4 Z351 4),(R u4 Z351 4)⟩,Z1568,(R u121 Z3039 121),(R (R Z4867 u78 78) u127 127)⟩,⟨⟨(R u68 Z590 68),(R Z6478 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1968,Z3548,(R Z5020 u127 127)⟩,⟨⟨(R Z938 u20 20),Z6902,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2240,Z3880,Z5355⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5696 u50 50) u114 114) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1330,(R (R Z7458 u47 47) u95 95),Z1330,Z1330⟩,(R u56 (R u53 Z2808 53) 56),(R (R Z4746 u51 51) u78 78)⟩,⟨⟨(R u65 Z422 65),Z6110,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1663 1),Z3317,Z4912⟩,⟨⟨(R u13 Z660 13),(R Z6618 u47 47),(R u13 Z660 13),(R u13 Z660 13)⟩,Z2083,Z3639,(R (R Z5082 u50 50) u114 114)⟩,⟨⟨(R u53 Z1032 53),Z7070,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 Z2376 112),(R (R (R Z4028 u50 50) u78 78) u114 114),(R Z5422 u91 91)⟩⟩,⟨⟨⟨Z243,(R (R (R Z5778 u50 50) u114 114) u127 127),Z243,Z243⟩,⟨(R u60 Z1398 60),(R (R Z7701 u46 46) u95 95),(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u57 Z2927 57),(R Z4789 u78 78)⟩,⟨⟨(R Z492 u78 78),(R Z6218 u46 46),(R Z492 u78 78),(R Z492 u78 78)⟩,(R (R Z1788 u36 36) u51 51),Z3380,Z4940⟩,⟨⟨(R (R Z752 u77 77) u95 95),Z6736,(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,Z2145,Z3725,(R Z5163 u126 126)⟩,⟨⟨Z1114,Z7123,Z1114,Z1114⟩,(R u128 (R u112 Z2490 112) 128),(R Z4104 u51 51),(R Z5464 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5479 u91 91) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1125,(R Z7139 u95 95),Z1125,Z1125⟩,(R u128 (R u112 Z2496 112) 128),Z4122⟩,⟨⟨Z254,(R (R (R Z5802 u50 50) u51 51) u114 114),Z254,Z254⟩,⟨Z1447,(R Z7756 u47 47),Z1447,Z1447⟩,(R u121 Z2933 121),(R (R Z4801 u78 78) u91 91)⟩,⟨⟨Z517,Z6306,Z517,Z517⟩,Z1805,Z3412,(R Z4951 u127 127)⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z6745 u47 47),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,Z2167,Z3733,(R (R (R Z5181 u50 50) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5540 u103 103) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1182,(R Z7279 u46 46),Z1182,Z1182⟩,(R u53 Z2722 53),(R Z4378 u103 103)⟩,⟨⟨(R Z330 u103 103),Z5962,(R Z330 u103 103),(R Z330 u103 103)⟩,Z1518,(R u57 Z2952 57),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u4 Z561 4),Z6362,(R u4 Z561 4),(R u4 Z561 4)⟩,Z1924,Z3491,Z4994⟩,⟨⟨Z864,(R Z6835 u46 46),Z864,Z864⟩,Z2220,Z3858,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5654 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1282 u91 91),(R Z7430 u46 46),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u117 Z2748 117),(R (R (R Z4686 u50 50) u114 114) u126 126)⟩,⟨⟨(R u68 Z366 68),Z6042,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1573,(R u57 (R u53 Z3122 53) 57),(R (R (R (R Z4889 u50 50) u51 51) u78 78) u114 114)⟩,⟨⟨(R u13 Z609 13),Z6514,(R u13 Z609 13),(R u13 Z609 13)⟩,Z1976,Z3581,(R Z5034 u126 126)⟩,⟨⟨(R Z964 u91 91),(R Z6942 u46 46),(R Z964 u91 91),(R Z964 u91 91)⟩,(R (R Z2264 u36 36) u48 48),Z3886,(R (R Z5376 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5723 u103 103) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1338,(R Z7475 u46 46),Z1338,Z1338⟩,(R u117 Z2845 117),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨Z452,Z6146,Z452,Z452⟩,Z1706,Z3337,Z4921⟩,⟨⟨Z705,Z6653,Z705,Z705⟩,(R u121 Z2112 121),Z3671,(R (R (R Z5096 u50 50) u91 91) u114 114)⟩,⟨⟨(R u117 Z1064 117),Z7077,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u112 Z2431 112),Z4054,(R (R Z5443 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5497 u50 50) u91 91) u114 114) u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,(R Z7159 u46 46),Z1129,Z1129⟩,(R u128 (R u112 Z2500 112) 128),(R (R Z4166 u50 50) u114 114)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z5823 u50 50) u51 51) u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1496 u77 77) u95 95),(R (R Z7827 u46 46) u47 47),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,(R u121 Z2937 121),(R (R Z4805 u78 78) u91 91)⟩,⟨⟨(R Z540 u91 91),(R Z6314 u95 95),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u68 Z1848 68),Z3422,(R Z4958 u91 91)⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z6781,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,Z2180,Z3763,(R (R Z5211 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5550 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u96 Z1210 96),Z7399,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u53 Z2728 53),(R Z4469 u103 103)⟩,⟨⟨(R u4 Z335 4),Z5985,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u96 Z1527 96),Z2999,(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u68 Z574 68),(R Z6386 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1949 u46 46),Z3500,(R Z5002 u103 103)⟩,⟨⟨Z901,(R Z6845 u47 47),Z901,Z901⟩,Z2232,Z3868,(R (R Z5316 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5671 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1305,(R Z7441 u47 47),Z1305,Z1305⟩,(R u56 (R u53 Z2755 53) 56),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u68 Z373 68),Z6058,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u128 (R u96 Z1647 96) 128),(R (R Z3179 u46 46) u64 64),(R (R (R Z4897 u51 51) u78 78) u127 127)⟩,⟨⟨(R u13 Z618 13),(R Z6556 u46 46),(R u13 Z618 13),(R u13 Z618 13)⟩,Z2030,Z3591,(R (R (R Z5046 u50 50) u114 114) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R Z6998 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2316 u46 46) u47 47),(R Z3982 u78 78),(R Z5392 u51 51)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R (R Z5741 u50 50) u103 103) u114 114) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1347,(R (R Z7483 u46 46) u47 47),Z1347,Z1347⟩,(R u57 Z2914 57),(R (R (R Z4762 u50 50) u78 78) u114 114)⟩,⟨⟨Z466,(R Z6158 u47 47),Z466,Z466⟩,(R (R Z1738 u36 36) u50 50),Z3353,(R Z4926 u103 103)⟩,⟨⟨Z711,(R Z6662 u47 47),Z711,Z711⟩,(R u121 Z2121 121),Z3691,(R Z5136 u126 126)⟩,⟨⟨Z1076,(R Z7091 u46 46),Z1076,Z1076⟩,(R u112 Z2481 112),Z4076,(R (R Z5453 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5508 u91 91) u126 126) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R Z7193 u95 95),Z1146,Z1146⟩,(R u121 (R u117 Z2544 117) 121),Z4198⟩,⟨⟨Z281,(R (R Z5831 u51 51) u127 127),Z281,Z281⟩,Z1500,(R u121 Z2942 121),(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨(R Z545 u91 91),Z6329,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u68 Z1859 68),Z3428,(R (R Z4965 u91 91) u127 127)⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z6787,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,Z2186,Z3829,Z5227⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5558 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1235,(R Z7414 u95 95),Z1235,Z1235⟩,(R u117 Z2737 117),(R Z4508 u126 126)⟩,⟨⟨(R u4 Z345 4),Z6002,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1564,(R u57 Z3011 57),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u68 Z583 68),(R Z6438 u47 47),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1961,Z3534,(R (R Z5011 u103 103) u127 127)⟩,⟨⟨(R Z915 u114 114),(R Z6874 u46 46),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2237,Z3876,Z5332⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5685 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1325,(R Z7450 u47 47),Z1325,Z1325⟩,(R u53 Z2762 53),(R Z4741 u78 78)⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R Z6088 u46 46),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,(R u128 (R u96 Z1651 96) 128),(R (R Z3232 u47 47) u64 64),(R Z4906 u91 91)⟩,⟨⟨(R u13 Z655 13),(R (R Z6588 u46 46) u95 95),(R u13 Z655 13),(R u13 Z655 13)⟩,(R u112 Z2067 112),Z3613,Z5074⟩,⟨⟨(R u68 Z1013 68),(R (R Z7031 u46 46) u47 47),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2346 u77 77),(R (R Z3990 u78 78) u91 91),(R Z5419 u91 91)⟩⟩,⟨⟨⟨(R Z225 u77 77),(R Z5767 u127 127),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1364,(R (R Z7601 u46 46) u95 95),Z1364,Z1364⟩,(R u57 Z2921 57),(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R Z487 u78 78),Z6206,(R Z487 u78 78),(R Z487 u78 78)⟩,(R Z1762 u114 114),Z3373,(R Z4935 u126 126)⟩,⟨⟨Z736,(R (R Z6690 u46 46) u47 47),Z736,Z736⟩,(R u121 Z2128 121),Z3713,(R (R Z5146 u103 103) u126 126)⟩,⟨⟨Z1105,Z7112,Z1105,Z1105⟩,(R u128 (R u112 Z2486 112) 128),Z4089,(R (R (R (R Z5458 u50 50) u91 91) u103 103) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5532 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1176 u95 95),(R Z7253 u46 46),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R Z2661 u116 116),(R Z4314 u91 91)⟩,⟨⟨Z310,(R (R (R (R Z5862 u50 50) u114 114) u126 126) u127 127),Z310,Z310⟩,Z1508,Z2946,(R Z4817 u78 78)⟩,⟨⟨(R u4 Z554 4),(R Z6334 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u53 Z1885 53),Z3471,(R Z4977 u126 126)⟩,⟨⟨(R u65 Z840 65),(R Z6809 u95 95),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2193,Z3835,Z5277⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5572 u50 50) u51 51) u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1270 121),Z7424,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u117 Z2743 117),Z4592⟩,⟨⟨(R u4 Z352 4),(R Z6016 u46 46),(R u4 Z352 4),(R u4 Z352 4)⟩,Z1569,(R u60 (R u52 Z3072 52) 60),(R (R Z4874 u78 78) u126 126)⟩,⟨⟨(R u68 Z592 68),(R Z6480 u46 46),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1970,Z3550,Z5021⟩,⟨⟨(R (R Z940 u20 20) u51 51),(R Z6908 u95 95),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,Z2241,Z3881,(R Z5361 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1331,(R Z7464 u46 46),Z1331,Z1331⟩,(R u56 (R u53 Z2809 53) 56),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨(R u65 Z427 65),Z6124,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1689 65),Z3319,Z4913⟩,⟨⟨Z663,Z6630,Z663,Z663⟩,(R u57 Z2086 57),Z3641,(R Z5086 u126 126)⟩,⟨⟨(R u53 Z1038 53),Z7071,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2379,(R (R Z4041 u78 78) u126 126),(R Z5423 u91 91)⟩⟩,⟨⟨⟨Z248,(R (R Z5782 u51 51) u127 127),Z248,Z248⟩,⟨(R u60 Z1404 60),(R (R Z7702 u47 47) u95 95),(R u60 Z1404 60),(R u60 Z1404 60)⟩,(R u57 Z2928 57),(R (R (R Z4793 u50 50) u78 78) u114 114)⟩,⟨⟨Z493,(R Z6222 u47 47),Z493,Z493⟩,(R (R Z1789 u36 36) u51 51),Z3382,(R Z4941 u103 103)⟩,⟨⟨(R Z753 u77 77),Z6738,(R Z753 u77 77),(R Z753 u77 77)⟩,Z2151,Z3726,(R Z5164 u127 127)⟩,⟨⟨Z1116,(R Z7128 u95 95),Z1116,Z1116⟩,(R u112 Z2491 112),(R Z4114 u126 126),(R (R (R Z5467 u50 50) u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5482 u50 50) u91 91) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1126,(R (R Z7141 u46 46) u95 95),Z1126,Z1126⟩,(R u128 (R u112 Z2497 112) 128),Z4126⟩,⟨⟨Z257,(R (R (R Z5805 u50 50) u114 114) u126 126),Z257,Z257⟩,⟨(R u13 Z1450 13),(R (R Z7763 u46 46) u47 47),(R u13 Z1450 13),(R u13 Z1450 13)⟩,(R u121 Z2934 121),(R (R (R Z4802 u78 78) u91 91) u103 103)⟩,⟨⟨Z523,Z6308,Z523,Z523⟩,(R Z1814 u103 103),Z3413,(R Z4952 u91 91)⟩,⟨⟨(R Z779 u32 32),Z6751,(R Z779 u32 32),(R Z779 u32 32)⟩,Z2173,Z3735,(R (R (R Z5182 u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5541 u103 103) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u56 Z1186 56),(R Z7283 u46 46),(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R u53 Z2724 53),Z4382⟩,⟨⟨(R Z332 u103 103),Z5970,(R Z332 u103 103),(R Z332 u103 103)⟩,Z1519,(R u57 Z2953 57),(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R u4 Z563 4),(R Z6366 u95 95),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1937,Z3493,(R Z4997 u51 51)⟩,⟨⟨(R Z885 u20 20),(R Z6839 u95 95),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2224,Z3860,(R (R (R Z5302 u50 50) u114 114) u127 127)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u20 20) u36 36),(R Z5655 u103 103),(R (R (R u4 Z158 4) u20 20) u36 36),(R (R (R u4 Z158 4) u20 20) u36 36)⟩,⟨Z1288,Z7438,Z1288,Z1288⟩,(R u117 Z2750 117),(R (R (R Z4690 u50 50) u114 114) u127 127)⟩,⟨⟨(R u68 Z367 68),Z6046,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u96 Z1644 96),(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z4892 u50 50) u78 78) u114 114) u126 126)⟩,⟨⟨(R u13 Z612 13),(R Z6518 u46 46),(R u13 Z612 13),(R u13 Z612 13)⟩,Z1984,Z3582,(R Z5035 u127 127)⟩,⟨⟨Z966,(R Z6943 u47 47),Z966,Z966⟩,(R u112 Z2269 112),(R Z3974 u78 78),(R Z5380 u126 126)⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),(R (R Z5724 u103 103) u127 127),(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1339,(R Z7476 u47 47),Z1339,Z1339⟩,(R (R (R Z2857 u103 103) u120 120) u127 127),(R Z4758 u78 78)⟩,⟨⟨Z459,Z6150,Z459,Z459⟩,Z1712,Z3341,(R Z4922 u91 91)⟩,⟨⟨(R u13 Z706 13),Z6654,(R u13 Z706 13),(R u13 Z706 13)⟩,(R u121 Z2115 121),Z3675,Z5107⟩,⟨⟨(R u117 Z1065 117),(R Z7078 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u112 Z2434 112),Z4055,(R Z5446 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5498 u50 50) u91 91) u114 114) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z7163 u46 46),Z1134,Z1134⟩,(R u112 Z2502 112),(R (R Z4168 u50 50) u114 114)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5826 u50 50) u114 114) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z7833 u46 46),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,(R u121 Z2938 121),(R (R (R (R Z4807 u50 50) u78 78) u91 91) u114 114)⟩,⟨⟨Z541,Z6318,Z541,Z541⟩,(R u68 Z1851 68),Z3424,(R (R (R Z4960 u50 50) u91 91) u114 114)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6782,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z2183,Z3806,(R Z5214 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5551,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1213 96),(R Z7407 u46 46),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R u53 Z2729 53),(R Z4471 u103 103)⟩,⟨⟨(R u4 Z339 4),Z5986,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u96 Z1528 96),(R u60 (R u57 Z3000 57) 60),(R (R Z4849 u78 78) u103 103)⟩,⟨⟨(R u68 Z577 68),Z6422,(R u68 Z577 68),(R u68 Z577 68)⟩,(R Z1950 u46 46),Z3503,(R Z5003 u103 103)⟩,⟨⟨Z911,(R Z6850 u95 95),Z911,Z911⟩,Z2233,Z3873,(R (R (R Z5321 u50 50) u91 91) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5672,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1310,(R Z7444 u95 95),Z1310,Z1310⟩,(R u56 (R u53 Z2756 53) 56),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u68 Z378 68),Z6078,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u128 (R u96 Z1648 96) 128),(R Z3180 u64 64),(R (R (R Z4903 u78 78) u126 126) u127 127)⟩,⟨⟨(R u13 Z619 13),(R Z6558 u47 47),(R u13 Z619 13),(R u13 Z619 13)⟩,(R u56 Z2033 56),Z3593,(R (R Z5049 u51 51) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7005 u46 46) u95 95),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2342,(R Z3984 u78 78),(R Z5395 u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z5742 u50 50) u103 103) u114 114) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,(R (R Z7535 u46 46) u95 95),Z1349,Z1349⟩,(R u57 Z2917 57),(R (R Z4766 u78 78) u126 126)⟩,⟨⟨Z469,Z6174,Z469,Z469⟩,Z1749,Z3355,Z4927⟩,⟨⟨(R u13 Z716 13),(R Z6673 u46 46),(R u13 Z716 13),(R u13 Z716 13)⟩,(R u121 Z2123 121),Z3696,(R Z5139 u103 103)⟩,⟨⟨Z1088,Z7095,Z1088,Z1088⟩,(R u128 (R u112 Z2483 112) 128),(R Z4080 u103 103),(R (R Z5454 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z7198 u46 46),Z1158,Z1158⟩,(R u121 (R u117 Z2550 117) 121),Z4214⟩,⟨⟨Z291,(R (R Z5837 u126 126) u127 127),Z291,Z291⟩,Z1505,(R u121 Z2943 121),(R Z4814 u78 78)⟩,⟨⟨Z546,Z6330,Z546,Z546⟩,(R Z1865 u116 116),Z3430,(R Z4968 u103 103)⟩,⟨⟨(R u112 (R u96 Z804 96) 112),(R Z6789 u46 46),(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,Z2187,Z3830,(R Z5233 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5560 u50 50) u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1239 57),Z7415,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u117 Z2738 117),(R (R (R Z4529 u50 50) u103 103) u114 114)⟩,⟨⟨(R u4 Z346 4),Z6006,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1565,(R u57 Z3012 57),(R (R (R Z4862 u50 50) u78 78) u114 114)⟩,⟨⟨(R u68 Z586 68),Z6454,(R u68 Z586 68),(R u68 Z586 68)⟩,Z1963,Z3545,Z5012⟩,⟨⟨Z917,(R (R Z6878 u46 46) u47 47),Z917,Z917⟩,Z2238,Z3877,(R Z5338 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5686 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1326,(R Z7455 u95 95),Z1326,Z1326⟩,(R u53 Z2763 53),(R Z4742 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z6090 u47 47),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u128 (R u96 Z1652 96) 128),(R Z3233 u64 64),Z4907⟩,⟨⟨(R u13 Z657 13),(R (R Z6592 u47 47) u95 95),(R u13 Z657 13),(R u13 Z657 13)⟩,(R u112 Z2071 112),Z3620,(R Z5077 u103 103)⟩,⟨⟨Z1023,Z7042,Z1023,Z1023⟩,(R Z2347 u77 77),(R (R Z4006 u78 78) u103 103),(R (R Z5420 u91 91) u103 103)⟩⟩,⟨⟨⟨Z228,(R (R (R Z5774 u50 50) u51 51) u114 114),Z228,Z228⟩,⟨Z1367,(R (R Z7656 u46 46) u95 95),Z1367,Z1367⟩,(R u57 Z2922 57),(R (R Z4784 u78 78) u91 91)⟩,⟨⟨(R Z488 u78 78),Z6210,(R Z488 u78 78),(R Z488 u78 78)⟩,(R Z1763 u114 114),Z3375,(R Z4936 u127 127)⟩,⟨⟨Z740,Z6733,Z740,Z740⟩,Z2136,Z3716,(R Z5155 u126 126)⟩,⟨⟨Z1110,(R Z7114 u46 46),Z1110,Z1110⟩,(R u128 (R u112 Z2488 112) 128),Z4091,(R (R (R Z5462 u91 91) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5533 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1177 u95 95),(R Z7254 u47 47),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R Z2662 u116 116),(R (R Z4326 u91 91) u103 103)⟩,⟨⟨Z321,(R (R (R Z5868 u51 51) u126 126) u127 127),Z321,Z321⟩,Z1509,(R u60 (R u57 Z2947 57) 60),(R Z4818 u78 78)⟩,⟨⟨(R u4 Z555 4),(R Z6336 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u117 Z1905 117),Z3472,(R Z4978 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z6814 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2198,Z3837,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5575 u50 50) u114 114) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1271 121),(R Z7425 u95 95),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u117 Z2744 117),(R (R Z4598 u50 50) u114 114)⟩,⟨⟨(R u4 Z353 4),(R Z6018 u47 47),(R u4 Z353 4),(R u4 Z353 4)⟩,Z1570,(R (R u60 Z3075 60) u64 64),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨Z595,(R Z6482 u47 47),Z595,Z595⟩,Z1971,Z3566,(R (R Z5023 u50 50) u114 114)⟩,⟨⟨(R (R Z941 u20 20) u51 51),(R Z6913 u46 46),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,Z2242,Z3882,(R Z5364 u103 103)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5707 u126 126) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1335,(R Z7465 u47 47),Z1335,Z1335⟩,(R u56 (R u53 Z2810 53) 56),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R u65 Z428 65),Z6126,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1692 65),Z3323,(R (R Z4915 u50 50) u114 114)⟩,⟨⟨Z664,Z6634,Z664,Z664⟩,(R u57 Z2089 57),Z3642,(R Z5087 u127 127)⟩,⟨⟨(R u117 Z1053 117),Z7072,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u112 Z2385 112),(R (R Z4043 u78 78) u126 126),(R (R (R Z5425 u50 50) u91 91) u114 114)⟩⟩,⟨⟨⟨Z249,(R (R Z5788 u126 126) u127 127),Z249,Z249⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R Z7727 u46 46) u47 47),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,(R u57 Z2929 57),(R (R Z4797 u78 78) u126 126)⟩,⟨⟨Z512,Z6294,Z512,Z512⟩,(R (R Z1790 u36 36) u51 51),Z3385,Z4944⟩,⟨⟨(R (R Z754 u77 77) u95 95),(R Z6739 u95 95),(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,(R Z2157 u46 46),Z3727,(R (R Z5166 u50 50) u114 114)⟩,⟨⟨Z1119,Z7131,Z1119,Z1119⟩,(R u128 (R u112 Z2492 112) 128),(R Z4116 u126 126),(R (R Z5472 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5486 u91 91) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1127,(R (R Z7142 u47 47) u95 95),Z1127,Z1127⟩,(R u112 Z2498 112),(R Z4130 u91 91)⟩,⟨⟨Z264,(R (R (R Z5806 u50 50) u114 114) u127 127),Z264,Z264⟩,⟨Z1469,(R (R (R Z7791 u46 46) u47 47) u95 95),Z1469,Z1469⟩,(R u121 Z2935 121),(R (R Z4803 u78 78) u91 91)⟩,⟨⟨Z526,Z6310,Z526,Z526⟩,Z1815,Z3417,(R (R Z4955 u91 91) u103 103)⟩,⟨⟨(R Z780 u48 48),(R Z6755 u95 95),(R Z780 u48 48),(R Z780 u48 48)⟩,Z2175,Z3739,(R (R Z5192 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5545 u50 50) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u56 Z1192 56),(R (R Z7287 u46 46) u47 47),(R u56 Z1192 56),(R u56 Z1192 56)⟩,(R u53 Z2725 53),Z4388⟩,⟨⟨(R Z333 u103 103),Z5974,(R Z333 u103 103),(R Z333 u103 103)⟩,Z1520,(R u121 Z2982 121),(R Z4840 u78 78)⟩,⟨⟨(R u4 Z564 4),Z6378,(R u4 Z564 4),(R u4 Z564 4)⟩,(R Z1945 u46 46),Z3495,(R Z5000 u126 126)⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z6843,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z2225,Z3861,(R (R Z5312 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5661 u103 103) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1299,Z7439,Z1299,Z1299⟩,(R u117 Z2751 117),(R (R (R Z4692 u50 50) u114 114) u127 127)⟩,⟨⟨(R u68 Z371 68),Z6050,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u128 (R u96 Z1645 96) 128),(R u121 (R u117 Z3148 117) 121),(R (R (R (R Z4893 u50 50) u78 78) u114 114) u127 127)⟩,⟨⟨(R u13 Z614 13),Z6546,(R u13 Z614 13),(R u13 Z614 13)⟩,(R Z1998 u47 47),Z3586,(R (R (R Z5042 u50 50) u51 51) u114 114)⟩,⟨⟨(R Z967 u91 91),(R Z6967 u46 46),(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2292 u124 124),(R Z3976 u78 78),(R Z5388 u126 126)⟩⟩,⟨⟨⟨(R u13 (R u1 Z186 1) 13),(R (R Z5730 u103 103) u126 126),(R u13 (R u1 Z186 1) 13),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1340,(R Z7479 u46 46),Z1340,Z1340⟩,(R u56 (R u52 Z2878 52) 56),(R Z4759 u78 78)⟩,⟨⟨Z461,(R Z6154 u46 46),Z461,Z461⟩,(R Z1734 u36 36),Z3351,Z4923⟩,⟨⟨(R u13 Z707 13),(R Z6657 u46 46),(R u13 Z707 13),(R u13 Z707 13)⟩,(R u121 Z2117 121),Z3684,(R (R Z5109 u50 50) u114 114)⟩,⟨⟨(R u117 Z1067 117),(R Z7079 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2440,Z4056,(R (R (R Z5448 u50 50) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5501 u51 51) u91 91) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R (R Z7167 u46 46) u47 47),Z1135,Z1135⟩,(R u57 (R u53 Z2524 53) 57),Z4190⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5827 u50 50) u114 114) u127 127),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1498 u77 77),(R (R Z7837 u46 46) u47 47),(R Z1498 u77 77),(R Z1498 u77 77)⟩,(R u121 Z2939 121),(R (R (R Z4808 u51 51) u78 78) u91 91)⟩,⟨⟨(R Z543 u91 91),Z6322,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u68 Z1853 68),Z3425,(R (R Z4961 u51 51) u91 91)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6783,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,Z2184,Z3823,(R (R Z5220 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5553 u50 50) u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1216 96),(R Z7408 u47 47),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u53 Z2732 53),(R (R Z4490 u50 50) u114 114)⟩,⟨⟨(R u4 Z340 4),Z5990,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u96 Z1537 96),(R u60 (R u57 Z3002 57) 60),(R (R (R (R Z4853 u50 50) u78 78) u103 103) u114 114)⟩,⟨⟨(R u68 Z580 68),Z6426,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1954,Z3505,(R Z5004 u103 103)⟩,⟨⟨(R Z913 u114 114),(R (R Z6852 u46 46) u95 95),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2235,Z3874,(R (R Z5326 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5678 u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1311,Z7447,Z1311,Z1311⟩,(R u56 (R u53 Z2757 53) 56),(R Z4737 u78 78)⟩,⟨⟨Z387,Z6082,Z387,Z387⟩,(R u96 Z1649 96),(R (R Z3181 u46 46) u64 64),Z4904⟩,⟨⟨(R u13 Z653 13),(R Z6578 u95 95),(R u13 Z653 13),(R u13 Z653 13)⟩,(R u56 Z2046 56),Z3596,(R (R Z5050 u51 51) u127 127)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7006 u47 47) u95 95),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2344 u77 77),(R Z3986 u78 78),(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5746 u51 51) u103 103) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1358,(R (R Z7536 u47 47) u95 95),Z1358,Z1358⟩,(R u57 Z2918 57),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨Z476,Z6178,Z476,Z476⟩,Z1760,Z3357,Z4929⟩,⟨⟨(R u13 Z717 13),(R Z6674 u46 46),(R u13 Z717 13),(R u13 Z717 13)⟩,(R u121 Z2125 121),Z3707,(R Z5140 u103 103)⟩,⟨⟨Z1100,Z7108,Z1100,Z1100⟩,(R u112 Z2484 112),Z4084,(R (R Z5455 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5530 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z7199 u47 47),Z1161,Z1161⟩,(R u121 (R u117 Z2551 117) 121),Z4258⟩,⟨⟨Z302,(R (R (R (R Z5855 u50 50) u51 51) u114 114) u126 126),Z302,Z302⟩,Z1506,(R u121 Z2944 121),(R (R Z4815 u78 78) u103 103)⟩,⟨⟨(R u4 Z548 4),Z6332,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u53 Z1874 53),Z3469,Z4970⟩,⟨⟨(R u1 Z814 1),(R Z6790 u47 47),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2188,Z3832,(R Z5259 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5564 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1248 57),(R Z7419 u46 46),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u117 Z2740 117),(R (R (R Z4530 u50 50) u103 103) u114 114)⟩,⟨⟨(R u4 Z347 4),Z6010,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1566,(R u57 Z3015 57),(R (R Z4866 u78 78) u126 126)⟩,⟨⟨(R u68 Z587 68),Z6470,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1965,Z3547,(R Z5019 u126 126)⟩,⟨⟨Z928,(R Z6897 u46 46),Z928,Z928⟩,Z2239,Z3878,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5693 u50 50) u51 51) u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1328,(R (R Z7457 u46 46) u95 95),Z1328,Z1328⟩,(R u117 Z2789 117),(R Z4743 u78 78)⟩,⟨⟨(R u65 Z421 65),Z6102,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u96 (R Z1653 u95 95) 96),(R (R Z3234 u47 47) u64 64),(R Z4910 u103 103)⟩,⟨⟨(R u13 Z658 13),(R Z6614 u46 46),(R u13 Z658 13),(R u13 Z658 13)⟩,(R (R Z2079 u103 103) u120 120),Z3635,Z5080⟩,⟨⟨(R u53 Z1027 53),Z7048,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u112 Z2375 112),(R Z4010 u78 78),(R Z5421 u91 91)⟩⟩,⟨⟨⟨Z237,(R (R (R Z5777 u50 50) u114 114) u126 126),Z237,Z237⟩,⟨Z1394,(R Z7693 u46 46),Z1394,Z1394⟩,(R u57 Z2926 57),(R Z4785 u78 78)⟩,⟨⟨(R Z491 u78 78),Z6214,(R Z491 u78 78),(R Z491 u78 78)⟩,Z1765,Z3376,(R Z4937 u91 91)⟩,⟨⟨Z749,Z6734,Z749,Z749⟩,Z2140,Z3719,Z5157⟩,⟨⟨Z1113,Z7122,Z1113,Z1113⟩,(R u112 Z2489 112),Z4092,(R (R (R Z5463 u91 91) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5534 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1179 u95 95),(R (R Z7261 u46 46) u95 95),(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R Z2663 u116 116),(R Z4330 u91 91)⟩,⟨⟨Z328,Z5954,Z328,Z328⟩,Z1510,(R u60 (R u57 Z2949 57) 60),(R (R (R Z4820 u50 50) u78 78) u114 114)⟩,⟨⟨(R u4 Z557 4),(R Z6338 u47 47),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u117 Z1914 117),Z3488,(R Z4991 u103 103)⟩,⟨⟨(R u65 Z851 65),(R Z6820 u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2212 u47 47),Z3841,(R Z5284 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5576 u50 50) u114 114) u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1279 121),Z7426,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u117 Z2745 117),(R (R Z4626 u50 50) u114 114)⟩,⟨⟨(R u68 Z361 68),Z6030,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1571,(R u57 (R u53 Z3110 53) 57),(R (R Z4881 u78 78) u126 126)⟩,⟨⟨(R u13 Z602 13),Z6506,(R u13 Z602 13),(R u13 Z602 13)⟩,Z1972,Z3572,(R Z5027 u126 126)⟩,⟨⟨Z950,(R Z6914 u47 47),Z950,Z950⟩,(R u60 Z2245 60),Z3883,(R Z5365 u103 103)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5716 u103 103) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1336,(R Z7470 u46 46),Z1336,Z1336⟩,(R u53 Z2820 53),(R Z4752 u78 78)⟩,⟨⟨(R Z436 u77 77),Z6130,(R Z436 u77 77),(R Z436 u77 77)⟩,(R u65 Z1694 65),Z3327,(R Z4919 u126 126)⟩,⟨⟨Z666,(R Z6638 u46 46),Z666,Z666⟩,(R u57 Z2095 57),Z3647,(R Z5088 u91 91)⟩,⟨⟨(R u117 Z1058 117),(R Z7073 u95 95),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2399 u78 78) u126 126),(R (R Z4047 u78 78) u127 127),(R (R Z5429 u91 91) u126 126)⟩⟩,⟨⟨⟨Z250,(R Z5794 u126 126),Z250,Z250⟩,⟨(R u96 Z1431 96),(R (R Z7737 u46 46) u95 95),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u121 Z2930 121),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z514,Z6298,Z514,Z514⟩,(R Z1791 u51 51),Z3386,(R Z4947 u51 51)⟩,⟨⟨(R (R Z755 u77 77) u95 95),Z6742,(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,(R Z2159 u46 46),Z3729,(R Z5170 u126 126)⟩,⟨⟨Z1123,(R Z7133 u46 46),Z1123,Z1123⟩,(R u128 (R u112 Z2494 112) 128),(R Z4118 u127 127),(R Z5473 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14963 ok14963)
