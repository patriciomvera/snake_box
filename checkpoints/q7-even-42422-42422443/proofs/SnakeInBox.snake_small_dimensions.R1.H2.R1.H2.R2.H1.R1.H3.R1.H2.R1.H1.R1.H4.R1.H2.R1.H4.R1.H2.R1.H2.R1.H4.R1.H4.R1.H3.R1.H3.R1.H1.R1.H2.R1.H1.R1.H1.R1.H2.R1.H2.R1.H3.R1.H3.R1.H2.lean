import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s27848 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 113258757996572) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 9150666026733141884986) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092016033906830) (lf 122060555862038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721)) (node (node (lf 9597722763) (lf 1117019160351539302) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 9298276029010826690656) (lf 11879702697) (lf 11879702697)) (node (lf 135804116066455) (lf 6789194543922755797030) (lf 135804116066455) (lf 135804116066455)) (lf 25502392428)) (node (node (lf 12013756563) (lf 1008923970718318620) (lf 12013756563) (lf 12013756563)) (node (lf 69823216705583) (lf 990876589812301836) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 13959299134) (lf 123710025113761) (lf 123710025113761)) (lf 3408175)) (node (node (lf 14966595735) (lf 8855274920576303972398) (lf 14966595735) (lf 14966595735)) (node (lf 8560262142083443769540) (lf 14899331086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 909355) (lf 3375457))) (node (node (node (lf 1597603) (lf 138547391594540) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 9298167931624653324364) (lf 11745452195) (lf 11745452195)) (node (lf 132505178595533) (lf 120956614328346) (lf 132505178595533) (lf 132505178595533)) (lf 2023635)) (node (node (lf 81000834017453136398098436) (lf 1144052852743716988) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 169328817668116) (lf 81370504740884) (lf 169328817668116) (lf 169328817668116)) (node (lf 123709622509769) (lf 118758396592166) (lf 123709622509769) (lf 123709622509769)) (lf 1720444884563640382)) (node (node (lf 963853893275631750) (lf 1135039055815114780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161600707) (lf 999902480764993548) (lf 14161600707) (lf 14161600707)) (node (lf 16443285669) (lf 118760544075846) (lf 16443285669) (lf 16443285669)) (lf 3391803)) (node (node (lf 10625756950164750401552) (lf 8855401021365870575662) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 100344827885064449117683724) (lf 999887088138846228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941613) (lf 3457387))) (node (node (node (lf 1368199) (lf 1035930177937129530) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 8855473096552094679118) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8855446076609906966672) (lf 999900283083882528) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1040503)) (node (node (lf 1187857) (lf 927837185984806940) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 12617277500) (lf 16711622809) (lf 16711622809)) (node (lf 23220273178) (lf 122060556075056) (lf 23220273178) (lf 23220273178)) (lf 3227913)) (node (node (lf 10805780629) (lf 1116994970222805036) (lf 10805780629) (lf 10805780629)) (node (lf 127007486189767) (lf 81373390077966) (lf 127007486189767) (lf 127007486189767)) (lf 1108016365787996326) (lf 3342663)) (node (node (lf 12013838499) (lf 9372062977818008420398) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 990895282047123476) (lf 121509793800333) (lf 121509793800333)) (lf 7584211023) (lf 3375481))) (node (node (node (lf 1253509) (lf 1144027564110495822) (lf 1253509) (lf 1253509)) (node (lf 131403519221903) (lf 9150621006130030886998) (lf 131403519221903) (lf 131403519221903)) (node (lf 1540295949585793046) (lf 91270471270436) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 13872496543862660726840)) (node (node (lf 11879456909) (lf 1144016568389681180) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 990869992742436876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967038159) (lf 990900782289698876) (lf 14967038159) (lf 14967038159)) (lf 3277083)) (node (node (lf 102264984453258) (lf 1144031961552699436) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416069) (lf 999895883829346318) (lf 5436416069) (lf 5436416069)) (lf 132506789404841) (lf 3424597)) (node (node (lf 127005338427555) (lf 9371873833230728282170) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858300559) (lf 990879889018322966) (lf 114912858300559) (lf 114912858300559)) (lf 17114718383) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 126452897726492) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 9372062984415078187066) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434569) (lf 6936696432321592819738) (lf 62127843434569) (lf 62127843434569)) (lf 1085498367919587504)) (node (node (lf 10403045515) (lf 1117024658043895920) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 9298240003512342544486) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 96768163708966) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 208915598770236)) (node (node (lf 1946361877) (lf 1135024762163740700) (lf 1946361877) (lf 1946361877)) (node (lf 12685025441) (lf 7674566187574735667212) (lf 12685025441) (lf 12685025441)) (node (lf 123709622460577) (lf 14899970110) (lf 123709622460577) (lf 123709622460577)) (lf 3309873)) (node (node (lf 14966546575) (lf 7600977388355065577518) (lf 14966546575) (lf 14966546575)) (node (lf 647243) (lf 7969669061156398088212) (lf 647243) (lf 647243)) (lf 13355938164704931299370) (lf 3490145))) (node (node (node (lf 303109) (lf 139647037456428) (lf 303109) (lf 303109)) (node (lf 12550758539) (lf 9372026965513663807564) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 118757591285786) (lf 123709085573265) (lf 123709085573265)) (lf 1728691)) (node (node (lf 112159850864772) (lf 102258474057756) (lf 112159850864772) (lf 112159850864772)) (node (lf 4228325399) (lf 10067140630) (lf 4228325399) (lf 4228325399)) (node (lf 136903762043033) (lf 127554489745446) (lf 136903762043033) (lf 136903762043033)) (lf 140204511707358)) (node (node (lf 3825410071) (lf 1144052852273938460) (lf 3825410071) (lf 3825410071)) (node (lf 112713432342723) (lf 107761535320076) (lf 112713432342723) (lf 112713432342723)) (node (lf 134155989450916) (lf 122060556337232) (lf 134155989450916) (lf 134155989450916)) (lf 3522875)) (node (node (lf 10625756950164750401552) (lf 8486511175887282241582) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 114912724082885) (lf 90169885884436) (lf 114912724082885) (lf 114912724082885)) (lf 8389501005) (lf 3408241))) (node (node (node (lf 335879) (lf 1144016568389681159) (lf 335879) (lf 335879)) (node (lf 26941189316623) (lf 9150666037728258162766) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 120957016981536) (lf 14430134419) (lf 14430134419)) (lf 17114800375)) (node (node (lf 5435957263) (lf 1080959575597105180) (lf 5435957263) (lf 5435957263)) (node (lf 34638710399003) (lf 120960238510160) (lf 34638710399003) (lf 34638710399003)) (node (lf 15034196172) (lf 990895284463042616) (lf 15034196172) (lf 15034196172)) (lf 3195149)) (node (node (lf 14563942553) (lf 1008918473160097836) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 990876589946519566) (lf 127008023044291) (lf 127008023044291)) (lf 66528037642343) (lf 3490125)) (node (node (lf 801734203301724323) (lf 8265060181606887161914) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 8117504253868195217548) (lf 999906879348441108) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449927727) (lf 3473785))) (node (node (node (lf 1384593) (lf 1117010363385823239) (lf 1384593) (lf 1384593)) (node (lf 1071953480082866342) (lf 9298239994716249522262) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881991) (lf 96768029491236) (lf 122610110881991) (lf 122610110881991)) (lf 136905641238713)) (node (node (lf 14027202705) (lf 1035940071326973980) (lf 14027202705) (lf 14027202705)) (node (lf 8389107771) (lf 6051198665889813790732) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 114361826410556) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 15944730714125) (lf 1144037459110920236) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047094345) (lf 990895281644470286) (lf 7047094345) (lf 7047094345)) (lf 16175145161) (lf 3424599)) (node (node (lf 1035923583082487942) (lf 9150548933142830039098) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131406606508239) (lf 91269531746326) (lf 131406606508239) (lf 131406606508239)) (lf 62129722695761) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 138547525812252) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 9298086866831360507980) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 990883187821690906) (lf 62128917192781) (lf 62128917192781)) (lf 1085497268139327664)) (node (node (lf 13624369291) (lf 1144046255204073477) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 9298276037806919712880) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 990895283255083046) (lf 6510288983) (lf 6510288983)) (lf 1139548161054703804)) (node (node (lf 83572884127876) (lf 1117015860944044060) (lf 83572884127876) (lf 83572884127876)) (node (lf 12617908384) (lf 990883186882166796) (lf 12617908384) (lf 12617908384)) (node (lf 1013431976446263456) (lf 990900782826569796) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473717)) (node (node (lf 122056529363094) (lf 7896134300734210031662) (lf 122056529363094) (lf 122056529363094)) (node (lf 13893198019) (lf 6936669407425293664276) (lf 13893198019) (lf 13893198019)) (lf 1941675) (lf 3424615))) (node (node (node (lf 1351813) (lf 1135002772535476270) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 8486466157483194499150) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 127553684439066) (lf 132506252353741) (lf 132506252353741)) (lf 2072821)) (node (node (lf 9961593105863934074886) (lf 123151745122332) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1396180759832100886) (lf 96763667529776) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 1008925627905540248) (lf 999902483180912688) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260675)) (node (node (lf 5972893717) (lf 1135002771930857516) (lf 5972893717) (lf 5972893717)) (node (lf 1630279) (lf 114358605185036) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 14765719640) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195205)) (node (node (lf 15100813457) (lf 9371954891426951331886) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 990888684977258516) (lf 112713566560397) (lf 112713566560397)) (lf 16980517101) (lf 3506545))) (node (node (node (lf 598021) (lf 1144026463994478597) (lf 598021) (lf 598021)) (node (lf 34637770711055) (lf 9372062995410194464846) (lf 34637770711055) (lf 34637770711055)) (node (lf 186922882859028) (lf 999913477223612448) (lf 186922882859028) (lf 186922882859028)) (lf 17114783959)) (node (node (lf 3288604689) (lf 918836583665713180) (lf 3288604689) (lf 3288604689)) (node (lf 1414163272302936090) (lf 1802339) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 138553499295948) (lf 114361557975096) (lf 138553499295948) (lf 138553499295948)) (lf 3260687)) (node (node (lf 1946378259) (lf 1080977167783411756) (lf 1946378259) (lf 1946378259)) (node (lf 8486466154191170060422) (lf 87970459942926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282196222757367775272) (lf 3490127)) (node (node (lf 92370051022980) (lf 9298077849736501100602) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898083468) (lf 114359142055956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194343) (lf 3375485))) (node (node (node (lf 1646761) (lf 1035951068658057312) (lf 1646761) (lf 1646761)) (node (lf 1071952929991475342) (lf 9372081014206750490710) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 103365099356196) (lf 119311441649815) (lf 119311441649815)) (lf 1121531563521933496)) (node (node (lf 1812127763) (lf 1144026463994478620) (lf 1812127763) (lf 1812127763)) (node (lf 4094009373) (lf 7674512144379207122956) (lf 4094009373) (lf 4094009373)) (node (lf 193520556769312) (lf 14765490236) (lf 193520556769312) (lf 193520556769312)) (lf 3309861)) (node (node (lf 33537319477269) (lf 1144046255204073516) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564270279) (lf 107761669537806) (lf 14564270279) (lf 14564270279)) (lf 136905372803241) (lf 3227993)) (node (node (lf 3825541159) (lf 8855446063959214129210) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 103364159832086) (lf 113813078204559) (lf 113813078204559)) (lf 13577312605488510992432) (lf 139647037456389)))) (node (node (node (node (lf 1335435) (lf 139647037456412) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 9150548943038434689100) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461298454544) (lf 990893083426488346) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2056437)) (node (node (lf 24740957921293) (lf 1144050653250650117) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825508373) (lf 666609717308719116) (lf 3825508373) (lf 3825508373)) (node (lf 53332287348761) (lf 11140579366) (lf 53332287348761) (lf 53332287348761)) (lf 69826975227967)) (node (node (lf 10256777027746147745798) (lf 1117019159478976540) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 990893082486964236) (lf 13356277955) (lf 13356277955)) (node (lf 811043) (lf 14899773508) (lf 811043) (lf 811043)) (lf 3424567)) (node (node (lf 1318945) (lf 9298086850338686091310) (lf 1318945) (lf 1318945)) (node (lf 44535388872717) (lf 6936696429023057936404) (lf 44535388872717) (lf 44535388872717)) (lf 2056395) (lf 3228009))) (node (node (node (lf 319495) (lf 918836583665713159) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 9371909873022863589454) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 91270202834976) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479)) (node (node (lf 113811198713999) (lf 138546786959388) (lf 113811198713999) (lf 113811198713999)) (node (lf 466969) (lf 12348842040) (lf 466969) (lf 466969)) (node (lf 1117015867454455960) (lf 107763951239216) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3547567)) (node (node (lf 10268893333) (lf 963872580610506796) (lf 10268893333) (lf 10268893333)) (node (lf 98531217785703672605851654) (lf 14899314700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 15571075176) (lf 128108608413863) (lf 128108608413863)) (lf 3162439)) (node (node (lf 1335331) (lf 9150666020136072118318) (lf 1335331) (lf 1335331)) (node (lf 130306960662733) (lf 6936804515414115024916) (lf 130306960662733) (lf 130306960662733)) (lf 16980484301) (lf 3473779))) (node (node (node (lf 1253511) (lf 1135020364117164037) (lf 1253511) (lf 1253511)) (node (lf 91277957943849737030778894) (lf 9150593984532266614870) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 14765260832) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313)) (node (node (lf 10805715087) (lf 1035930175722176540) (lf 10805715087) (lf 10805715087)) (node (lf 1126003273486450858) (lf 5534662810227242549260) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862863) (lf 14899675192) (lf 140202833862863) (lf 140202833862863)) (lf 3227927)) (node (node (lf 3959644171) (lf 1035945568885194796) (lf 3959644171) (lf 3959644171)) (node (lf 4899528773) (lf 999890386271125518) (lf 4899528773) (lf 4899528773)) (lf 15638257865) (lf 3293521)) (node (node (lf 6912598055) (lf 8486430117691059191866) (lf 6912598055) (lf 6912598055)) (node (lf 12322920481182758551566) (lf 14899380244) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114718439) (lf 3473789))) (node (node (node (lf 1812045835) (lf 1135030259721961477) (lf 1812045835) (lf 1812045835)) (node (lf 62125695672361) (lf 9371981940512506298464) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 114360215797796) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 14161191059) (lf 1080977167783411740) (lf 14161191059) (lf 14161191059)) (node (lf 16980091067) (lf 990874390789013516) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212113) (lf 972886377069330494) (lf 123710025212113) (lf 123710025212113)) (lf 3391789)) (node (node (lf 10805797015) (lf 7600896323561772761134) (lf 10805797015) (lf 10805797015)) (node (lf 15638012101) (lf 114358739402766) (lf 15638012101) (lf 15638012101)) (lf 893003) (lf 3473755)) (node (node (lf 7046766629) (lf 8855473085556978401338) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 990900779739562006) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312604388730732592) (lf 95660598853637))))) (node (node (node (node (node (lf 548875) (lf 117656804573212) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 9298239979323086733370) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 14765178902) (lf 1712209) (lf 1712209)) (lf 132507057660081)) (node (node (lf 10403029131) (lf 1135033558256893957) (lf 10403029131) (lf 10403029131)) (node (lf 132503030849705) (lf 9372063005305799114848) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798002144061571270) (lf 990888686185218086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 208915598770236)) (node (node (lf 14161240211) (lf 1035945568885194780) (lf 14161240211) (lf 14161240211)) (node (lf 8523341871) (lf 84671790792716) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 120960775290942) (lf 123709890961617) (lf 123709890961617)) (lf 3457327)) (node (node (lf 14966595727) (lf 9150422825756193669166) (lf 14966595727) (lf 14966595727)) (node (lf 1663051) (lf 127552879132686) (lf 1663051) (lf 1663051)) (lf 811083) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 139646432804869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 9371981929517390020684) (lf 12550791339) (lf 12550791339)) (node (lf 114912858316945) (lf 10335272986) (lf 114912858316945) (lf 114912858316945)) (lf 2023603)) (node (node (lf 79174300680324) (lf 1144052852273938439) (lf 79174300680324) (lf 79174300680324)) (node (lf 169328549068820) (lf 120956211978260) (lf 169328549068820) (lf 169328549068820)) (node (lf 136904298930391) (lf 122060555993126) (lf 136904298930391) (lf 136904298930391)) (lf 1148555360443678942)) (node (node (lf 1253401) (lf 1144046255204073500) (lf 1253401) (lf 1253401)) (node (lf 945866985711370435) (lf 103363488743436) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 134156258181316) (lf 14765572166) (lf 134156258181316) (lf 134156258181316)) (lf 3440955)) (node (node (lf 1297089471455658008) (lf 9150548926545760272430) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12249124497688531386380) (lf 87970862596116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8389533805) (lf 3539307))) (node (node (node (lf 1630343) (lf 1135009369739460666) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 9150621001731984375886) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906933904) (lf 101165807632416) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7986798679)) (node (node (lf 1140973581) (lf 963865983540641820) (lf 1140973581) (lf 1140973581)) (node (lf 136351858360472) (lf 16845865020) (lf 136351858360472) (lf 136351858360472)) (node (lf 23220273178) (lf 14765391920) (lf 23220273178) (lf 23220273178)) (lf 3260681)) (node (node (lf 12416393365) (lf 1135009369000722476) (lf 12416393365) (lf 12416393365)) (node (lf 127008023060679) (lf 6051207674188580175886) (lf 127008023060679) (lf 127008023060679)) (lf 1108013067185733798) (lf 3375437)) (node (node (lf 11476983971) (lf 9372080992216517935150) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 103364025614356) (lf 130305886822541) (lf 130305886822541)) (lf 7584210991) (lf 3408249))) (node (node (node (lf 1384581) (lf 1008923970718318599) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 9298194958719975735382) (lf 96218744414351) (lf 96218744414351)) (node (lf 122610110882003) (lf 6789194542823244169252) (lf 122610110882003) (lf 122610110882003)) (lf 136905775456473)) (node (node (lf 14026940557) (lf 927853678659469340) (lf 14026940557) (lf 14026940557)) (node (lf 1548349) (lf 78074720927756) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 108864268189756) (lf 17114587351) (lf 17114587351)) (lf 3440925)) (node (node (lf 18143888236565) (lf 1080987063388209196) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286981) (lf 96766553096206) (lf 5973286981) (lf 5973286981)) (lf 136904835915977) (lf 3473749)) (node (node (lf 783718705347707014) (lf 8265105217603160948794) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945543) (lf 87970996813846) (lf 122609573945543) (lf 122609573945543)) (lf 16040714415) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 131950455947292) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 9372080998813587701818) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192783) (lf 990879889286758426) (lf 62128917192783) (lf 62128917192783)) (lf 8892402629997261095088)) (node (node (lf 11476787339) (lf 1135039055815114757) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 9372026979807314968678) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 8560118003799113007142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664395965)) (node (node (lf 204821) (lf 1144031961552699420) (lf 204821) (lf 204821)) (node (lf 12416589985) (lf 990879888347234316) (lf 12416589985) (lf 12416589985)) (node (lf 8302034753247350751392) (lf 1802302) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3375413)) (node (node (lf 14966513807) (lf 7896125293534955274286) (lf 14966513807) (lf 14966513807)) (node (lf 13893214411) (lf 990874391325884436) (lf 13893214411) (lf 13893214411)) (lf 1958125) (lf 3514795))) (node (node (node (lf 565253) (lf 1008901983103090734) (lf 565253) (lf 565253)) (node (lf 837765199679471754) (lf 9372062994310682837068) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595473) (lf 122060555894810) (lf 132505178595473) (lf 132505178595473)) (lf 1126035163149123762)) (node (node (lf 1171471) (lf 112155286667292) (lf 1171471) (lf 1171471)) (node (lf 3825524759) (lf 10738229280) (lf 3825524759) (lf 3825524759)) (node (lf 136904298930377) (lf 999900284157624368) (lf 136904298930377) (lf 136904298930377)) (lf 1148555360443678942)) (node (node (lf 5972893719) (lf 837765192095219756) (lf 5972893719) (lf 5972893719)) (node (lf 13758931139) (lf 108861046964236) (lf 13758931139) (lf 13758931139)) (node (lf 134156257886372) (lf 14765654096) (lf 134156257886372) (lf 134156257886372)) (lf 3350935)) (node (node (lf 1319065) (lf 8855446057362144362542) (lf 1319065) (lf 1319065)) (node (lf 121510062301387) (lf 6494001592850987663380) (lf 121510062301387) (lf 121510062301387)) (lf 8389500973) (lf 3441009))) (node (node (node (lf 598023) (lf 1144016568994218042) (lf 598023) (lf 598023)) (node (lf 34637904994319) (lf 9298239990318203011150) (lf 34637904994319) (lf 34637904994319)) (node (lf 5973254165) (lf 10737926176) (lf 5973254165) (lf 5973254165)) (lf 16712130791)) (node (node (lf 2214731789) (lf 1116988373152940060) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371881812010) (lf 13959454800) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 16913268957) (lf 103366441533496) (lf 16913268957) (lf 16913268957)) (lf 3162383)) (node (node (lf 14564139161) (lf 1080976068271767596) (lf 14564139161) (lf 14564139161)) (node (lf 127008023109831) (lf 6493974567954688507918) (lf 127008023109831) (lf 127008023109831)) (lf 62129454243881) (lf 3359055)) (node (node (lf 1351717) (lf 8486421110491804434490) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 107762072190996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735119) (lf 3506553))) (node (node (node (lf 1646737) (lf 1135024762163740677) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 9372026971011221946454) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 8560118002699601379364) (lf 135804653084887) (lf 135804653084887)) (lf 136905641107641)) (node (node (lf 1204243) (lf 1080976068271767580) (lf 1204243) (lf 1204243)) (node (lf 33539064438813) (lf 6789068428839538032652) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 990910677894496316) (lf 53332287299617) (lf 53332287299617)) (lf 3244321)) (node (node (lf 33537051025429) (lf 1080990361923141676) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047159881) (lf 103363622961166) (lf 7047159881) (lf 7047159881)) (lf 16712016073) (lf 3473751)) (node (node (lf 1035923583015338118) (lf 9298122885732774887482) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122609573945487) (lf 96767089967126) (lf 122609573945487) (lf 122609573945487)) (lf 62129722499121) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 139646432673797) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 9371873843126332932172) (lf 15637881001) (lf 15637881001)) (node (lf 62128917192777) (lf 91269800181786) (lf 62128917192777) (lf 62128917192777)) (lf 974947)) (node (node (lf 7453250302387237781643) (lf 1144046255673950320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102266595197074) (lf 9372063014101892137072) (lf 102266595197074) (lf 102266595197074)) (node (lf 5973401673) (lf 999902482509824038) (lf 5973401673) (lf 5973401673)) (lf 1139548161054572732)) (node (node (lf 10000416900) (lf 1135030259721961500) (lf 10000416900) (lf 10000416900)) (node (lf 12349472928) (lf 7674638245168773726220) (lf 12349472928) (lf 12349472928)) (node (lf 1013430876934635680) (lf 8560181070686570725444) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506485)) (node (node (lf 122056529363086) (lf 8486430111093989425198) (lf 122056529363086) (lf 122056529363086)) (node (lf 13893197963) (lf 990876590349172756) (lf 13893197963) (lf 13893197963)) (lf 2056431) (lf 3457383))) (node (node (node (lf 1613957) (lf 1135002772669693998) (lf 1613957) (lf 1613957)) (node (lf 33538393350157) (lf 8855401038958056620110) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085556881) (lf 999889287967440928) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 96216999387275) (lf 126450682658844) (lf 96216999387275) (lf 96216999387275)) (node (lf 1396180759831953430) (lf 11811971120) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1117015867454570648) (lf 103365904662576) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293443)) (node (node (lf 3825475609) (lf 1144009971319816236) (lf 3825475609) (lf 3825475609)) (node (lf 56630687899719) (lf 118756651761676) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 14899937368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)) (node (node (lf 1843361) (lf 8855473078959908634670) (lf 1843361) (lf 1843361)) (node (lf 121509793849485) (lf 999895884231999508) (lf 121509793849485) (lf 121509793849485)) (lf 16175177933) (lf 3359091))) (node (node (node (lf 204817) (lf 1144026464464650316) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 9372081009808703979598) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 22817570836) (lf 114359947362336) (lf 22817570836) (lf 22817570836)) (lf 16577781975)) (node (node (lf 5436088337) (lf 927843783054671900) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814563866) (lf 2056412) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025162959) (lf 118759604551736) (lf 123710025162959) (lf 123710025162959)) (lf 3326223)) (node (node (lf 1946378251) (lf 1135020364117164076) (lf 1946378251) (lf 1946378251)) (node (lf 8486466157489772093574) (lf 999889286759481358) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13282196226605859799080) (lf 3178833)) (node (node (lf 1368103) (lf 9371864826031473524794) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 118757188632596) (lf 1695823) (lf 1695823)) (lf 17114734831) (lf 3391869))) (node (node (node (lf 7379454317793767374980) (lf 1117015861816655968) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 8855473106447699329120) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 120957285416996) (lf 135804250415255) (lf 135804250415255)) (lf 1121531563521802424)) (node (node (lf 10134659219) (lf 963883575726948380) (lf 10134659219) (lf 10134659219)) (node (lf 8389107757) (lf 990873291277369356) (lf 8389107757) (lf 8389107757)) (node (lf 193520556703776) (lf 1044957171957956668) (lf 193520556703776) (lf 193520556703776)) (lf 3227943)) (node (node (lf 33537319477261) (lf 1144050653250650156) (lf 33537319477261) (lf 33537319477261)) (node (lf 15638012103) (lf 990900779202691086) (lf 15638012103) (lf 15638012103)) (lf 9150666052579047833768) (lf 3359067)) (node (node (lf 7046766631) (lf 9150593969139103825978) (lf 7046766631) (lf 7046766631)) (node (lf 131406606491847) (lf 120956345892886) (lf 131406606491847) (lf 131406606491847)) (lf 111225344864161882050265136) (lf 2953019397)))) (node (node (node (node (lf 1597579) (lf 126450682658821) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 9298122895628379537484) (lf 3959791659) (lf 3959791659)) (node (lf 101553901350691461164236816) (lf 101165404979226) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2007251)) (node (node (lf 42334217805837) (lf 1144050653720461432) (lf 42334217805837) (lf 42334217805837)) (node (lf 4093943829) (lf 122055186735116) (lf 4093943829) (lf 4093943829)) (node (lf 8120967257) (lf 7969885243834116915238) (lf 8120967257) (lf 8120967257)) (lf 210015244697710)) (node (node (lf 118207768879251) (lf 1135033558256893980) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 8560117989505461846028) (lf 13624713411) (lf 13624713411)) (node (lf 15906709701) (lf 8560226107782356140102) (lf 15906709701) (lf 15906709701)) (lf 3473719)) (node (node (lf 53328528777241) (lf 9371873826633658515502) (lf 53328528777241) (lf 53328528777241)) (node (lf 59928820162573) (lf 7674566191972782178324) (lf 59928820162573) (lf 59928820162573)) (lf 2056363) (lf 3309929))) (node (node (node (lf 581639) (lf 927843786745823290) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 8855446074954330406990) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8855446076609906966728) (lf 7674638256163890004000) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 991351)) (node (node (lf 13892706443) (lf 139646432804892) (lf 13892706443) (lf 13892706443)) (node (lf 991289) (lf 16845832248) (lf 991289) (lf 991289)) (node (lf 2834506) (lf 108863462883376) (lf 2834506) (lf 2834506)) (lf 3383707)) (node (node (lf 10805780631) (lf 1008908577555300396) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 127552744914956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407143297191) (lf 3211591)) (node (node (lf 2617548835) (lf 9298239972726016966702) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 990893083023835156) (lf 121510062301325) (lf 121510062301325)) (lf 1957999) (lf 3506547))) (node (node (node (lf 1384583) (lf 1135020364117164039) (lf 1384583) (lf 1384583)) (node (lf 97318524510375) (lf 9298167937122211463254) (lf 97318524510375) (lf 97318524510375)) (node (lf 65426780905495) (lf 14899478560) (lf 65426780905495) (lf 65426780905495)) (lf 1693419988264484952)) (node (node (lf 11879456911) (lf 1080966172666970140) (lf 11879456911) (lf 11879456911)) (node (lf 1126003273486450842) (lf 5903597691702104670220) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321423) (lf 120958896029756) (lf 15101321423) (lf 15101321423)) (lf 3277079)) (node (node (lf 10404224881745549475850) (lf 1080981565829988396) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5436416071) (lf 91268994875406) (lf 5436416071) (lf 5436416071)) (lf 15638257833) (lf 3342673)) (node (node (lf 88859811084653856798556166) (lf 8855364999165921312826) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920480632667160590) (lf 127553281785876) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16040911055) (lf 3506557))) (node (node (node (lf 5033271307) (lf 1144037459580928096) (lf 5033271307) (lf 5033271307)) (node (lf 62125695672337) (lf 9150666047623862812768) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653068487) (lf 122060555976740) (lf 135804653068487) (lf 135804653068487)) (lf 2089211)) (node (node (lf 10403111059) (lf 1117005965339246620) (lf 10403111059) (lf 10403111059)) (node (lf 16912982202) (lf 82472767504396) (lf 16912982202) (lf 16912982202)) (node (lf 123710025212065) (lf 120959567183934) (lf 123710025212065) (lf 123710025212065)) (lf 3440941)) (node (node (lf 10805797007) (lf 7896044228741662457902) (lf 10805797007) (lf 10805797007)) (node (lf 14564335817) (lf 118756785979406) (lf 14564335817) (lf 14564335817)) (lf 892971) (lf 3490139)) (node (node (lf 3825606697) (lf 9150620990736868098106) (lf 3825606697) (lf 3825606697)) (node (lf 8781587041621250719886) (lf 114359276273686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507192074449) (lf 95660598853639))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 9372026955618059157562) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 14899396630) (lf 53331750412365) (lf 53331750412365)) (lf 132506789224625)) (node (node (lf 11476770955) (lf 1135033558861054054) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 9372081019704308629600) (lf 11879702673) (lf 11879702673)) (node (lf 8191327264458147414166) (lf 999895885439959078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 25502392380)) (node (node (lf 7748434236364146507923) (lf 1080981565829988380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685090993) (lf 6493974566855176880140) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961569) (lf 122060286918718) (lf 123709890961569) (lf 123709890961569)) (lf 3522863)) (node (node (lf 10403111055) (lf 9297996778346138517550) (lf 10403111055) (lf 10403111055)) (node (lf 5302231115) (lf 5903633724897170210836) (lf 5302231115) (lf 5302231115)) (lf 811051) (lf 3440993))) (node (node (node (lf 106501) (lf 139646903238700) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 9150666036628746534988) (lf 11745452171) (lf 11745452171)) (node (lf 123709085573321) (lf 990906277566218266) (lf 123709085573321) (lf 123709085573321)) (lf 2056403)) (node (node (lf 918813498284261508) (lf 1144052852877934716) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 169328817504276) (lf 9932922900) (lf 169328817504276) (lf 169328817504276)) (node (lf 123709622509721) (lf 14765309990) (lf 123709622509721) (lf 123709622509721)) (lf 140204511772910)) (node (node (lf 1677910037) (lf 1135043453861691420) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 120955674804236) (lf 1613893) (lf 1613893)) (node (lf 134156258181284) (lf 14899789894) (lf 134156258181284) (lf 134156258181284)) (lf 3473723)) (node (node (lf 1297089471455658000) (lf 9298122879135705120814) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12249124496039062568972) (lf 7231862348601457147924) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 7584194637) (lf 3285391))) (node (node (node (lf 139271) (lf 1144016568389681157) (lf 139271) (lf 139271)) (node (lf 26941189349391) (lf 9298194954321929224270) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609772716176) (lf 990895282852429856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974951)) (node (node (lf 2214731791) (lf 1008901980485435420) (lf 2214731791) (lf 2214731791)) (node (lf 1531963) (lf 118753900298302) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 14899609648) (lf 139103322218701) (lf 139103322218701)) (lf 3293449)) (node (node (lf 14563877013) (lf 1144016568389681196) (lf 14563877013) (lf 14563877013)) (node (lf 118211393151171) (lf 7305586271203111387150) (lf 118211393151171) (lf 118211393151171)) (lf 1108016365720617126) (lf 3440973)) (node (node (lf 12013854883) (lf 7600977394952135344186) (lf 12013854883) (lf 12013854883)) (node (lf 130306960629901) (lf 120956211675156) (lf 130306960629901) (lf 130306960629901)) (lf 8523735143) (lf 3424633))) (node (node (node (lf 1646725) (lf 1008923973335646294) (lf 1646725) (lf 1646725)) (node (lf 131403384938639) (lf 9371981935014948159574) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748167) (lf 999895885305741348) (lf 119311441748167) (lf 119311441748167)) (lf 136905775325369)) (node (node (lf 11879587985) (lf 963882476215304220) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 5682263784414951669772) (lf 4094124077) (lf 4094124077)) (node (lf 17114587343) (lf 990906279847919676) (lf 17114587343) (lf 17114587343)) (lf 3490077)) (node (node (lf 18143888236557) (lf 1117015860944044076) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028805) (lf 999900281875922958) (lf 7047028805) (lf 7047028805)) (lf 136904835915945) (lf 3490133)) (node (node (lf 8486285992611741450374) (lf 8486466146488078221370) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967751) (lf 90170020102166) (lf 131405666967751) (lf 131405666967751)) (lf 9372026984762097385646) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 136348502523932) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 7896134317226884448332) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 87971265249306) (lf 62127843434513) (lf 62127843434513)) (lf 1085498367919390896)) (node (node (lf 13624270987) (lf 1135039056419192944) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 9372063008604333998182) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 101166210285606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104127525053)) (node (node (lf 237589) (lf 1035951066443415580) (lf 237589) (lf 237589)) (node (lf 12617973936) (lf 87970325725196) (lf 12617973936) (lf 12617973936)) (node (lf 1013431976714764448) (lf 1818686) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391797)) (node (node (lf 87971266216078) (lf 8265060175009817395246) (lf 87971266216078) (lf 87971266216078)) (node (lf 13758980291) (lf 82473304375316) (lf 13758980291) (lf 13758980291)) (lf 2056429) (lf 3359079))) (node (node (node (lf 1155205) (lf 1116988374025961518) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 9372081008709192351820) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 14765211674) (lf 123709085556937) (lf 123709085556937)) (lf 16980582645)) (node (node (lf 9961448974183116652550) (lf 113254932512796) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4228177943) (lf 120957285720100) (lf 4228177943) (lf 4228177943)) (node (lf 136904298930329) (lf 8560118009296671146032) (lf 136904298930329) (lf 136904298930329)) (lf 3195139)) (node (node (lf 2214797333) (lf 963865983540641836) (lf 2214797333) (lf 2214797333)) (node (lf 13758963909) (lf 990906276626694156) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 14899871824) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 15100813465) (lf 9150593962542034059310) (lf 15100813465) (lf 15100813465)) (node (lf 114912724082829) (lf 990883187419037716) (lf 114912724082829) (lf 114912724082829)) (lf 7315497005) (lf 3457393))) (node (node (node (lf 139269) (lf 1135019264605519877) (lf 139269) (lf 139269)) (node (lf 25841409253391) (lf 9372026966613175435342) (lf 25841409253391) (lf 25841409253391)) (node (lf 22817734724) (lf 107762877497376) (lf 22817734724) (lf 22817734724)) (lf 16712130775)) (node (node (lf 3288473613) (lf 1135002771930857500) (lf 3288473613) (lf 3288473613)) (node (lf 1414164371881811994) (lf 120960775381080) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 138553499295948) (lf 120958627594296) (lf 138553499295948) (lf 138553499295948)) (lf 3211535)) (node (node (lf 7969822190145161576596) (lf 1144026463994478636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7896134315035445444742) (lf 7674566188674247294990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66528037642313) (lf 3440975)) (node (node (lf 3020234789) (lf 8855355991966666555450) (lf 3020234789) (lf 3020234789)) (node (lf 8707854109071898132620) (lf 108861583835156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523735087) (lf 3187075))) (node (node (node (lf 1384601) (lf 1144031961552699397) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866318) (lf 9298276023513268551766) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610110881943) (lf 101166076067876) (lf 122610110881943) (lf 122610110881943)) (lf 136904835801273)) (node (node (lf 1543675923) (lf 1117004865827602460) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860077) (lf 6936642381429482881036) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556769360) (lf 118759872987196) (lf 193520556769360) (lf 193520556769360)) (lf 3277089)) (node (node (lf 33537051025421) (lf 1144040757645852716) (lf 33537051025421) (lf 33537051025421)) (node (lf 13490512069) (lf 120955809021966) (lf 13490512069) (lf 13490512069)) (lf 16712016041) (lf 3490135)) (node (node (lf 1384489) (lf 9371909862027747311674) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 101165136543766) (lf 131405666967695) (lf 131405666967695)) (lf 62129454063665) (lf 136348368306183)))) (node (node (node (node (lf 1597575) (lf 139646903238684) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 8265105227498765598796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553310987325458780586000) (lf 990888685379911706) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 24831246434)) (node (node (lf 1155085) (lf 1135043453861691397) (lf 1155085) (lf 1155085)) (node (lf 4094107685) (lf 9372081028500401651824) (lf 4094107685) (lf 4094107685)) (node (lf 8120901719) (lf 103365233573926) (lf 8120901719) (lf 8120901719)) (lf 1139548160517701820)) (node (node (lf 10201768068) (lf 1144037459110920220) (lf 10201768068) (lf 10201768068)) (node (lf 1597507) (lf 990888684440387596) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 8560226106682844512324) (lf 843875) (lf 843875)) (lf 3522869)) (node (node (lf 122056529330318) (lf 8855364992568851546158) (lf 122056529330318) (lf 122056529330318)) (node (lf 1679437) (lf 84672327663636) (lf 1679437) (lf 1679437)) (lf 1958091) (lf 3506535))) (node (node (node (lf 122887) (lf 1144009971319816197) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 9150548944137946316878) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 90170691190816) (lf 132505178579089) (lf 132505178579089)) (lf 8523817079)) (node (node (lf 11745239183) (lf 131948911886364) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 16845766704) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 120958090723376) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3416479)) (node (node (lf 5972959257) (lf 918836583665713196) (lf 5972959257) (lf 5972959257)) (node (lf 56630687948871) (lf 122060555780108) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1818844) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293509)) (node (node (lf 15100813465) (lf 9298194936729743179822) (lf 15100813465) (lf 15100813465)) (node (lf 121510062301381) (lf 8560081965106489327636) (lf 121510062301381) (lf 121510062301381)) (lf 2072813) (lf 3391859))) (node (node (node (lf 79791760605869320014184452) (lf 1008919575289135182) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957880799342247591950) (lf 8486511197877514797142) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 186922882859028) (lf 118757993938976) (lf 186922882859028) (lf 186922882859028)) (lf 2039929)) (node (node (lf 5436219409) (lf 963872580610506780) (lf 5436219409) (lf 5436219409)) (node (lf 103916399648923) (lf 1818723) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862871) (lf 122060556140600) (lf 140202833862871) (lf 140202833862871)) (lf 3162391)) (node (node (lf 3959660571) (lf 1144027563506122796) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 90169483231246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175145191) (lf 3244369)) (node (node (lf 6912548903) (lf 7896134307331279798330) (lf 6912548903) (lf 6912548903)) (node (lf 44535523106831) (lf 122060555845652) (lf 44535523106831) (lf 44535523106831)) (lf 16175194319) (lf 3416479))) (node (node (node (lf 1138699) (lf 1117015860944044039) (lf 1138699) (lf 1138699)) (node (lf 26941189365777) (lf 9150621011627589025888) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609976631495) (lf 11006361636) (lf 122609976631495) (lf 122609976631495)) (lf 1121531562716496056)) (node (node (lf 10403094675) (lf 1008919572671741980) (lf 10403094675) (lf 10403094675)) (node (lf 8389107741) (lf 81373255860236) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401054597152) (lf 14899707964) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309863)) (node (node (lf 33537050976269) (lf 1144052852273938476) (lf 33537050976269) (lf 33537050976269)) (node (lf 14027399365) (lf 108861181181966) (lf 14027399365) (lf 14027399365)) (lf 909421) (lf 3391835)) (node (node (lf 3288670245) (lf 9298167921729048674362) (lf 3288670245) (lf 3288670245)) (node (lf 122609439662223) (lf 10066837526) (lf 122609439662223) (lf 122609439662223)) (lf 13577312605488510795824) (lf 2953019399)))) (node (node (node (node (lf 1335443) (lf 136347495268357) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 9371909871923351961676) (lf 3959808043) (lf 3959808043)) (node (lf 114912858317001) (lf 990895282449776666) (lf 114912858317001) (lf 114912858317001)) (lf 2007219)) (node (node (lf 80999653353768227677749252) (lf 1144050653250650119) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387141674337337364) (lf 9396051980) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 8120901657) (lf 108862791794726) (lf 8120901657) (lf 8120901657)) (lf 1720444884563640382)) (node (node (lf 14429659287) (lf 1144040757645852700) (lf 14429659287) (lf 14429659287)) (node (lf 14161584323) (lf 101164465455116) (lf 14161584323) (lf 14161584323)) (node (lf 16443580613) (lf 114362497499206) (lf 16443580613) (lf 16443580613)) (lf 3522871)) (node (node (lf 53328528777233) (lf 8265105211006091182126) (lf 53328528777233) (lf 53328528777233)) (node (lf 12249124497688531386436) (lf 7969714097152671875092) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1663147) (lf 3359083))) (node (node (node (lf 1171591) (lf 963872583764852794) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 9150593980134220103758) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8265082710607389065360) (lf 96767761055776) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8523800679)) (node (node (lf 13892968591) (lf 837765192095219740) (lf 13892968591) (lf 13892968591)) (node (lf 8120639529) (lf 103360737296444) (lf 8120639529) (lf 8120639529)) (node (lf 2834458) (lf 114361021104176) (lf 2834458) (lf 2834458)) (lf 3178761)) (node (node (lf 12416393367) (lf 1035930175722176556) (lf 12416393367) (lf 12416393367)) (node (lf 127007083520195) (lf 990873291411587086) (lf 127007083520195) (lf 127007083520195)) (lf 135805189808295) (lf 3227975)) (node (node (lf 11208532131) (lf 9372026949020989390894) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 999900282278576148) (lf 130306155323533) (lf 130306155323533)) (lf 7584211047) (lf 3539315))) (node (node (node (lf 1646727) (lf 1144027563506122757) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 9371954913417183887446) (lf 97318524510351) (lf 97318524510351)) (node (lf 1540295949653041222) (lf 127554087092256) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 1693419988264484920)) (node (node (lf 14026940559) (lf 1116994970222805020) (lf 14026940559) (lf 14026940559)) (node (lf 1126003273486385306) (lf 6493893502061884063756) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114603743) (lf 12616974396) (lf 17114603743) (lf 17114603743)) (lf 3326231)) (node (node (lf 12550627475) (lf 1117010363385823276) (lf 12550627475) (lf 12550627475)) (node (lf 5973286983) (lf 7674638246268285353998) (lf 5973286983) (lf 5973286983)) (lf 136905372803303) (lf 3375445)) (node (node (lf 127004935774371) (lf 9150512904345811009594) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912858300615) (lf 6789122477532624715798) (lf 114912858300615) (lf 114912858300615)) (lf 16040911023) (lf 3539325))) (node (node (node (lf 1812062219) (lf 1144037459715145824) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914795094032) (lf 9298240000213807661152) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976533143) (lf 14765293604) (lf 122609976533143) (lf 122609976533143)) (lf 2056379)) (node (node (lf 12013723795) (lf 1135020364117164060) (lf 12013723795) (lf 12013723795)) (node (lf 4228341807) (lf 5903651734897633214476) (lf 4228341807) (lf 4228341807)) (node (lf 123710025179345) (lf 13288128574) (lf 123710025179345) (lf 123710025179345)) (lf 3457325)) (node (node (lf 14966595739) (lf 8264979110216524578862) (lf 14966595739) (lf 14966595739)) (node (lf 15638077641) (lf 122060555796494) (lf 15638077641) (lf 15638077641)) (lf 909411) (lf 3539291)) (node (node (lf 7046832169) (lf 9298194943326812946490) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297806) (lf 990910675344359446) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074417) (lf 95666571690012))))) (node (node (node (node (node (lf 1138821) (lf 126450682527749) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 9298276008120105762874) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 127553416003606) (lf 62127843434573) (lf 62127843434573)) (lf 1085498367919587536)) (node (node (lf 13624254603) (lf 1117024657909678192) (lf 13624254603) (lf 13624254603)) (node (lf 16174686383) (lf 9150666050922397696102) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571222) (lf 8560081975002093977638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 208915598770236)) (node (node (lf 1946329107) (lf 1117010363385823260) (lf 1946329107) (lf 1946329107)) (node (lf 12685090977) (lf 6936696424625011425292) (lf 12685090977) (lf 12685090977)) (node (lf 123709890896033) (lf 14496235582) (lf 123709890896033) (lf 123709890896033)) (lf 3178801)) (node (node (lf 14966546583) (lf 9371783754641110941742) (lf 14966546583) (lf 14966546583)) (node (lf 630859) (lf 6789077440436839301140) (lf 630859) (lf 630859)) (lf 614443) (lf 3473761))) (node (node (node (lf 172037) (lf 139646432804871) (lf 172037) (lf 172037)) (node (lf 12550758563) (lf 9298239989218691383372) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353743) (lf 114359544709146) (lf 132506252353743) (lf 132506252353743)) (lf 2056371)) (node (node (lf 112159649513604) (lf 95660598984732) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228325415) (lf 16845537300) (lf 4228325415) (lf 4228325415)) (node (lf 136903762043081) (lf 14899527718) (lf 136903762043081) (lf 136903762043081)) (lf 140204511772894)) (node (node (lf 2214797335) (lf 1144050653250650140) (lf 2214797335) (lf 2214797335)) (node (lf 11953832472922519257092) (lf 9395748876) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757942939812) (lf 127556637229126) (lf 129757942939812) (lf 129757942939812)) (lf 3506491)) (node (node (lf 1297089471455625232) (lf 9371909855430677545006) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12249124497688531337228) (lf 990882087907393556) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 7584194605) (lf 3375473))) (node (node (node (lf 204807) (lf 1144016568860000314) (lf 204807) (lf 204807)) (node (lf 34637904994343) (lf 9371981930616901648462) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 103364830920736) (lf 14430134467) (lf 14430134467)) (lf 974935)) (node (node (lf 3288473615) (lf 1035923578652311580) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399019) (lf 14898978878) (lf 34638710399019) (lf 34638710399019)) (node (lf 138553499295948) (lf 127555160834096) (lf 138553499295948) (lf 138553499295948)) (lf 3326217)) (node (node (lf 12416458905) (lf 963882476215304236) (lf 12416458905) (lf 12416458905)) (node (lf 127007486173379) (lf 82472901722126) (lf 127007486173379) (lf 127007486173379)) (lf 1908841) (lf 3457357)) (node (node (lf 12013887651) (lf 7896125300132025040954) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 9932619796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449927759) (lf 3449251))) (node (node (node (lf 1253521) (lf 1117010364258517078) (lf 1253521) (lf 1253521)) (node (lf 792729753094504590) (lf 9150666042126304673878) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748119) (lf 8560081973902582349860) (lf 119311441748119) (lf 119311441748119)) (lf 136905641238745)) (node (node (lf 14027071633) (lf 1008918473160097820) (lf 14027071633) (lf 14027071633)) (node (lf 4094124061) (lf 5903624713299868942348) (lf 4094124061) (lf 4094124061)) (node (lf 1144037465621446862) (lf 999913479102660668) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178785)) (node (node (lf 33537319477275) (lf 1135030259721961516) (lf 33537319477275) (lf 33537319477275)) (node (lf 5973352521) (lf 101164599672846) (lf 5973352521) (lf 5973352521)) (lf 16712081641) (lf 3408215)) (node (node (lf 1035920284480454790) (lf 8855401027962940342330) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 990883187553255446) (lf 114912858267791) (lf 114912858267791)) (lf 1974385) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 138547391594524) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 8486430127586663841868) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418185) (lf 90170288537626) (lf 62127843418185) (lf 62127843418185)) (lf 1085498367650955440)) (node (node (lf 11476885643) (lf 1135039056553410672) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 9372081023002843512934) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 846767993571999782) (lf 1777753) (lf 1777753)) (lf 1139548161054703836)) (node (node (lf 83572884127876) (lf 1080987063388209180) (lf 83572884127876) (lf 83572884127876)) (node (lf 12617973920) (lf 90169349013516) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976714698912) (lf 7674737355146901635140) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3424565)) (node (node (lf 999887088542466190) (lf 9298077843139431333934) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13758980235) (lf 5903651739295679725588) (lf 13758980235) (lf 13758980235)) (lf 1941707) (lf 3408231))) (node (node (node (lf 1220741) (lf 1135002771930857477) (lf 1220741) (lf 1220741)) (node (lf 33538393350181) (lf 8265105228598277226574) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579145) (lf 14899429402) (lf 132505178579145) (lf 132505178579145)) (lf 2040053)) (node (node (lf 9961593089371192508422) (lf 117653515894812) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1396180759832100902) (lf 11140882470) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 1117015867454570696) (lf 101166881374256) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3227907)) (node (node (lf 3825410069) (lf 1035923578652311596) (lf 3825410069) (lf 3825410069)) (node (lf 918844288368394372) (lf 999913475881435148) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 127557308317776) (lf 57731273252903) (lf 57731273252903)) (lf 3178821)) (node (node (lf 1319057) (lf 9298167915131978907694) (lf 1319057) (lf 1319057)) (node (lf 121509793849541) (lf 91269397528596) (lf 121509793849541) (lf 121509793849541)) (lf 1974509) (lf 3482023))) (node (node (node (lf 335877) (lf 1135019265209892940) (lf 335877) (lf 335877)) (node (lf 34637770743823) (lf 9298276019115222040654) (lf 34637770743823) (lf 34637770743823)) (node (lf 22817734676) (lf 108862389141536) (lf 22817734676) (lf 22817734676)) (lf 17114783975)) (node (node (lf 5435957261) (lf 1144009971319816220) (lf 5435957261) (lf 5435957261)) (node (lf 11584834534455803985946) (lf 14496325720) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16913244364) (lf 12348538936) (lf 16913244364) (lf 16913244364)) (lf 3244303)) (node (node (lf 1269787) (lf 963883575726948396) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 990879888481452046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66528037642281) (lf 3457359)) (node (node (lf 10773096719422698307588) (lf 9150503897146556252218) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8707854107422429315212) (lf 999913476418306068) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449731119) (lf 3219847))) (node (node (node (lf 1646745) (lf 1144031962157006934) (lf 1646745) (lf 1646745)) (node (lf 1071953480082833550) (lf 9372062999808240975958) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135804250415303) (lf 999902482375606308) (lf 135804250415303) (lf 135804250415303)) (lf 1121531563521933528)) (node (node (lf 1812111379) (lf 1135019264605519900) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860061) (lf 7231790286609372577804) (lf 68723570860061) (lf 68723570860061)) (node (lf 1585320401054597152) (lf 122060556173372) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326241)) (node (node (lf 18143888187405) (lf 1117024657037197356) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399367) (lf 9529966606) (lf 14027399367) (lf 14027399367)) (lf 136905372803273) (lf 3178841)) (node (node (lf 3288670247) (lf 8486511182484352008250) (lf 3288670247) (lf 3288670247)) (node (lf 122609439695047) (lf 990895282181341206) (lf 122609439695047) (lf 122609439695047)) (lf 13577312605488510992464) (lf 138547525812229)))) (node (node (node (node (lf 1204363) (lf 139646432673799) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8855401037858544992332) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 96767358402586) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023669)) (node (node (lf 24740957888523) (lf 1135043454465704056) (lf 24740957888523) (lf 24740957888523)) (node (lf 4094107669) (lf 9372081032898448162936) (lf 4094107669) (lf 4094107669)) (node (lf 66526963769431) (lf 120957419634726) (lf 66526963769431) (lf 66526963769431)) (lf 2089087)) (node (node (lf 1237015) (lf 1080990361923141660) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 96766418878476) (lf 4765294659) (lf 4765294659)) (node (lf 811075) (lf 14765555780) (lf 811075) (lf 811075)) (lf 3408183)) (node (node (lf 122056126677134) (lf 9150512897748741242926) (lf 122056126677134) (lf 122056126677134)) (node (lf 44535388921869) (lf 6789122476433113088020) (lf 44535388921869) (lf 44535388921869)) (lf 1958059) (lf 3539303))) (node (node (node (lf 188423) (lf 1144009971790233646) (lf 188423) (lf 188423)) (node (lf 90671650296583557193433100) (lf 9298122896727891165262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353737) (lf 990883188224344096) (lf 132506252353737) (lf 132506252353737)) (lf 8121147495)) (node (node (lf 13892722831) (lf 136347495268380) (lf 13892722831) (lf 13892722831)) (node (lf 466985) (lf 120958627897400) (lf 466985) (lf 466985)) (node (lf 9150593986187843141784) (lf 11811668016) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3514795)) (node (node (lf 5973155865) (lf 927843783054671916) (lf 5973155865) (lf 5973155865)) (node (lf 98530627489893313900199942) (lf 14765096972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 15571058792) (lf 131407277777095) (lf 131407277777095)) (lf 3342661)) (node (node (lf 15100813457) (lf 9371981913024715604014) (lf 15100813457) (lf 15100813457)) (node (lf 114912724033677) (lf 96766955749396) (lf 114912724033677) (lf 114912724033677)) (lf 1941709) (lf 3424627))) (node (node (node (lf 1187975) (lf 1117005966212005966) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 8855446079352376918102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 122060555943968) (lf 1761367) (lf 1761367)) (lf 66528440164409)) (node (node (lf 9731956877) (lf 1008908577555300380) (lf 9731956877) (lf 9731956877)) (node (lf 103916399583387) (lf 2056414) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321431) (lf 14765457464) (lf 15101321431) (lf 15101321431)) (lf 3211543)) (node (node (lf 3959644179) (lf 1008923970718318636) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 990883187016384526) (lf 1646665) (lf 1646665)) (lf 16712016103) (lf 3260753)) (node (node (lf 3154436131) (lf 8265069188806141919290) (lf 3154436131) (lf 3154436131)) (node (lf 12322920481182758551622) (lf 14765162516) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16175194287) (lf 3441021))) (node (node (node (lf 1006739467) (lf 1117015861950873696) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 9298194964217533874272) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631447) (lf 990899681167441956) (lf 122609976631447) (lf 122609976631447)) (lf 1121530463204868280)) (node (node (lf 12013707411) (lf 1035941170838618140) (lf 12013707411) (lf 12013707411)) (node (lf 68723570745373) (lf 5682272791614206427148) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212121) (lf 127555966140476) (lf 123710025212121) (lf 123710025212121)) (lf 3375405)) (node (node (lf 10478020865789331144716) (lf 7527109347266800336942) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14564270277) (lf 990906276760911886) (lf 14564270277) (lf 14564270277)) (lf 893027) (lf 3440987)) (node (node (lf 3825541157) (lf 9371954898024021098554) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 7969885235038023893014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488242360368) (lf 9060057116)))) (node (node (node (node (lf 1597587) (lf 138546786959365) (lf 1597587) (lf 1597587)) (node (lf 3959775243) (lf 9150593979034708475980) (lf 3959775243) (lf 3959775243)) (node (lf 123709085573325) (lf 103364428267546) (lf 123709085573325) (lf 123709085573325)) (lf 2056439)) (node (node (lf 81000833945388945089052676) (lf 1144052852273938437) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 169328817668132) (lf 16845488142) (lf 169328817668132) (lf 169328817668132)) (node (lf 103972048137830297584074776) (lf 114360350015526) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 210015244697662)) (node (node (lf 14429642899) (lf 1117024657037197340) (lf 14429642899) (lf 14429642899)) (node (lf 13624729795) (lf 990895281510252556) (lf 13624729795) (lf 13624729795)) (node (lf 15637979301) (lf 990910678565584966) (lf 15637979301) (lf 15637979301)) (lf 3359035)) (node (node (lf 1297054836503805968) (lf 8486466139891008454702) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12248998395249496195084) (lf 990879888884105236) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1126030764565676202) (lf 3391851))) (node (node (node (lf 1237127) (lf 1035930177802911802) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 9298167932724164952142) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855378520966094717072) (lf 990893083829141536) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800663)) (node (node (lf 7600842263877932630150) (lf 918829986595848220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 120958896332860) (lf 16711622825) (lf 16711622825)) (node (lf 23220273178) (lf 118759067680816) (lf 23220273178) (lf 23220273178)) (lf 3211529)) (node (node (lf 14563877015) (lf 1080966172666970156) (lf 14563877015) (lf 14563877015)) (node (lf 118211393167559) (lf 999880490666328078) (lf 118211393167559) (lf 118211393167559)) (lf 1108016365787996358) (lf 3260743)) (node (node (lf 11476967587) (lf 9298276001523035996206) (lf 11476967587) (lf 11476967587)) (node (lf 130306960629957) (lf 101165002326036) (lf 130306960629957) (lf 130306960629957)) (lf 8523751535) (lf 3252619))) (node (node (node (lf 1187973) (lf 1144027563976278094) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 8855473100950141190230) (lf 97318524477583) (lf 97318524477583)) (node (lf 1540295949653041174) (lf 8560036937906308562980) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 1693419988264353848)) (node (node (lf 10805715085) (lf 1135009369000722460) (lf 10805715085) (lf 10805715085)) (node (lf 9224218816401005428890) (lf 7674485122781442850828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 107764756545596) (lf 140202699579599) (lf 140202699579599)) (lf 3162395)) (node (node (lf 12550627467) (lf 1135024762163740716) (lf 12550627467) (lf 12550627467)) (node (lf 7047028807) (lf 990888684574605326) (lf 7047028807) (lf 7047028807)) (lf 132506789404873) (lf 3391829)) (node (node (lf 127005338443943) (lf 9298086856935755857978) (lf 127005338443943) (lf 127005338443943)) (node (lf 122609573945547) (lf 7969714098252183502870) (lf 122609573945547) (lf 122609573945547)) (lf 17114718415) (lf 3359103))) (node (node (node (lf 2885804043) (lf 1080990363466727526) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914660876304) (lf 9372026976508780085344) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804653068439) (lf 14899511332) (lf 135804653068439) (lf 135804653068439)) (lf 2072701)) (node (node (lf 14161207443) (lf 1144027563506122780) (lf 14161207443) (lf 14161207443)) (node (lf 8523341883) (lf 6936669403027247153164) (lf 8523341883) (lf 8523341883)) (node (lf 123710025179297) (lf 120960238354494) (lf 123710025179297) (lf 123710025179297)) (lf 3506477)) (node (node (lf 10805764239) (lf 8486340039101441851438) (lf 10805764239) (lf 10805764239)) (node (lf 15638143177) (lf 14765113358) (lf 15638143177) (lf 15638143177)) (lf 909387) (lf 3318163)) (node (node (lf 7046897705) (lf 9371981919621785370682) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 118757322850326) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507191877809) (lf 102263641554972))))))
set_option maxRecDepth 524288 in
private def p27848 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51c55347b58faa1ed430a46d99d0e1b6274ac2e9127506a637581a89d2703b408c4dbf833e1b266df86c89d2312b4747c43900e51c663e387188f6f1f1c3db86148e1b1f5438647718f7e1dc2746c6e70d971f343654e8b83423a263b88e878f7e1baa742c7930e491dae321845d0ed614c273fc7cf0d912aee0a48aa781ca01ca30ccabb0c3e164c30c8aa70ace182430385230ce2149410780e9006601cc009820f03a12aee30f85930c3215bc303837b0cdd2a9e73f861f0c322b0c16086731576051414b8aa69d071d742274e819ab21c5a73fc67d05f539f636087bf0ea939ee06e80729cf3052c039477b8c7e12f43bd878b0e4e1fa416785810d4139de145828900e539d62eb826c9ce712ec2bc86809ce30b3c261ce6d098539be148828f1c05363e33d8d8e9cdb1ca4396877c9cd719ec32785d90d4939a617f869e9a9f13cc3b9cd4f0ee5392672486a48ed31f1c3b44e678f161d42732c0e900e5398e0aa82d09cc31cb439447938f5e1e4a72fc4dd1a85397617f82ca9cb735ec3e84e5985f21a4a72bc7d50f051d2e3e887e10e95375628a8dd49cab18f42e2869a9ca70cd429846918b621a426b8c37900e51a4e33e86930d2a18746b846df8f9a1b7a728c6ed0d871b0c02a46a98cfa1aa2727c5b30c0d39362df86411c971aec34d4e498c460b62723c5bf0d3539162eb860c8f431e842c446a38ba61a8a721c5d704d1390604d8b388fbf194435146b58d6a1f4a3bac4070be91aee3ef87e30d761ad43e88775097615e43434e3f8cfa088c16e4e3d8446167a170c67d04461784355862305c138ee6c887da9c7302f41fe4e379bd212f2711ce230ed137a66f487729c6b1f843b94e338ba61aa23c4c7e30d6a1dd425e46b78d6e1e226f9c5bf1be538c665382ab180938be2668d34896716ac6f044af895e01bc2594e2d85f2132a715c67d05c138a633e86510d4d122e3b986bb0f4e17d2242c48b0c421212713c5cd0c823896181869c9c471f1c3f24e2187260e440114e1f8d021c1470ec63d0b8a1a7229ac5150a69386e2ed834b1c33194c2a24e17840e0804292479f8f3e1a6a3cec6bb0f3a1622344c6890b121f443f0879c9c2b18746a08d9f040e1492709c2870621384635b877a9c1f16a47064dff9bfe1dd2706c6811c171f4435d87731ad5382622084ba9c0f1f543ba4e058b4616fc6f5869a9c070e3c1c680229c031a6c220c4410ee937fe2208df29bfb053c25f4dfb9bb61f926fcc63f0d351d1e3d787469bef13142dc86949beb1a1c3e886bb0fbe37ce320869a9be317c46f7c7d30faa1ea26f6cd3f0f4d37ae3ef8de98d761f443404de78b7e1a726f2c7e50d39378e31885b50a49378634387d11bbf1aec3ef869a9bbb312c5e3816f164d371e05e822304d91c166e387de8d731ae43824ddb8f8e1e426ecc21d04a5375e10c827704a5375619a85348ed71e4c3d7876a9b8b1a846e282529ba716243bc87af0f4135366a686a09ba308741694dcf8c6214926e6c4bb0746372e3b987e10e8537263b98dc78fc21f42381c7af0e05371638187af0fcd370e0f185dd03cd1b0e3d286c29b830c641a74dbf8f9e1ba26dec0cb033d03e607c80f70c55045601781149b77118c235862a9b5b14e41b98dac9b73010c18f838b06990fbe1f7831f069936de1b6836f078d36d62ed8db38716167a6d6c0411b5936c6020820500e5043e07a810e9b5f03d40a1810e9b5b079c01083509b5711ec23a862a9b530dbc1f184429b4f010c1b980729b4b31742f68c529b4719ec327862a814700b40514da1861632da6cec0411b39367e1008041037a079a6cec1e7001601ca6cdc041040607a239cc7cd0e71366633d86491b1d365e21680729b2b1aec3e886889b271c9c6c8c6b70ef612f26c7c5e10d49363633c85b50c621a426c5c2bf058201ca6c4c37d00e5361e6c386890fa21aec38f87b30596161430a4d878aee15ec30a82cb1b0b1edc3e387229b0703cc0894d559aaa161c1d24d8180ce12c26bfc49108b935f62f184009af71f8438f4d778c820b4c6afcd5b0d39353e3f0878088831ad43f1443b887601ac2204d3d868a008a43fc9171516353c35d875d0fa221fc0a7815513f219f44b58d3d151235dc17c86910b220b7243fca8b10fe357c4fc47218e421c9c35a86b70fc61dec34d8d798afe12fa6aac5ad1aa935366ad82ce90ff2a2c48b8d4f0d761f446a68a8b122e353c35d875d10fe35de3168a87093635d6086844e90ff12f43ba86b50fc621fc33e82f90d2235c62c882d89abf245c0aa84bd0ef61adc3938d5f1ae135ce2dc84c89ae30bfc1664d4f8fbe1dcc320869b0afe353c25f815513f135be24884ec9adb1b643df86ce9ad70e2425d4d6985d6086c1674d6786ee19ba6b2cd3f0f01358e3168d618cf21a4a6afc2eb12d535762d582f30d051a7e320869e9aaf355c35d87d10d09356e3f18d598faa1c826abc71f0599355604d823e9aa719e43484d518ee61dd435d86b50fa21f8c34085750d35353e33e869b10fe15fc2e684bf1366053c11182e09a9b2a2469e896a9a971a7c6a4c7e31a8f1ad43ba8d45870e12ea3cfc5890fc61f543cf4d438cf61aa26a0c28f03cd34fe3f087de9a7b16ac34382f7122d21fe320828f10fe1a7c34d83030b76172c4d98a41044602f4138826d0406079a69dc6b70fd1) (q (ReplayFast.packedGroup 6 0x192c2ab866f0ce2123c15f845d066214fc2a1858b1b863dce0de85249ee30c641a64f578eda1e8a79cc6391e72125425d83310eee3d5c29f4f19898a3c627b7c37106fe14fa7b6c7b70eee12ea6f4cde909753dae25585630cdd02ce11280b304d93da66298c4f07aa2d427b3c20703c53d962258bd89ec70bd43414f61892a11727afc5b50c621a3a7aec7bf1eb7196c7acc78b0f813d5e3b08f558a8e196a62acc55189e11645f14d678ad6359a196c5b7065a148a7a9c69d1ea31ed43f14f4f844609c27a6ce110f453c7e2da8f1e9e9718b4774837f0ce53d2635a87c29e8f0e143444f45885214427a1c01f069d3d060db8d8a9e7f126c73987c30cbd3cf67038d6a9e7709b4137822103cd3ce624a84bb1e6f117479ac7690eed3cce0a181109e63088c16c4f2f8d7e1c2413e4ee79dce3512796c41f1e57131428747e18fc234e2794cbf508b2341a793cdc90d053c962d586829ce7381c35a8e729e471ab43664f218daa1ac278fc6310a453c7632684a91e3718bc3394f198b721a3a78bc5050ce93c5620f838b07ed3c4e142828100e53c462a38f0f891e19d2786c5e10fbd3c2e2f08d429e1313243474f078b521a02782c6511b1d3c0e6e486849dfb087477e4f0185f2363277fc5a91bd2351277ec2ef0d063bee72d82ce9ddb0e2477684ba9df31d3c3bc4ef78b72354a77ac5df0fbd3bce24d84ec9de3151c19885309ddf177c26c86aa9ddb1de43a783d88d13087417786889dd706641894ee98c5a19c2773c44d1d871cdc3bb4e938936196a748c6bf0e1209fa729c4970cb5392610481d09c2b08442b94dd78c9235de2ef86aa95ff1d343b4845c954f08643d043f98b2a0fe23f0ccd90cb234ca3eac31906a11f3e1c387a08f8f125432d432180b20c823b5c5150ed51f1621b8e908f7f190c72947bd8cf639223ddc2ff1aed0f7e1d583de8f73188476147b382e22bfa3d7c0371d251eb61078aa68f4b010470a47998b86375a3c6c2fd1ba114c628a8530839f00a40e7432780560c9a04ec0250139027e012809e814300940504119806e0462056c035015902be01a80ae816300d405841db8072076a19cc03b06710cee01d833a866f00ec19b45338a2a14ca37cc7d50df11d7e3ea875e8d8b1f84362478b8fc21e32002c7a500091b463d286d08e7f1e9439f46af8f7e1aba39ec7bf0f311cce3df87328de71efc379472d8f7e1cf238ec72d0e391c5639687148edb1e2c3b647658f161d923a4c78b0e911b963c586e48f431ebc3d0479b8f5e1eb23b0c7c70f891c3e3e3870e8e6f1f1c3b0472b8e561cda3adc72b0eb51d0639587408eff1dfc3cd47098efe1c2237ac77f0de91bc63bf86f08d5b1f3c35647318f9e1cc230ac7bd0c291e8e3dd86148d8f1ee430a46c58f6618522c4c7a30b11015636380548d7f1b1402a46bd8d7e0152358c6bd00a9001635880048d671acc00246af8d5e0012356c6ad0009353618085cd02aa08746a6431f80860c7a752c67b1d493a8e33d8ea2988310846204ecd8b663b3230cc6790c3138ce33d8e328d2319e434846a38cf61a8a354c5e10d511f7e33d87de9b8701046e14ee581c2028a6e0c0431b81371e2f18dc69bef19e46fb4ee38b9637e21f7c04307dd36be0178dae9b5b081c6d6410f805e043a770c0830145078e02081e283cb01040f241e78082079a0f5c04103d50d46021835086ab010c1aa434f80860d3a1a6c04306990d4e02183528d4f19ec35346a58cf61a92355c67b0d5507a602081e89a8301046a040a7805a029a089c02f022502fe01e80be9b0700bc6c14121807e0482052c02d014902a601680a8822300bc08841d180620742197c033065d0b6633e82d885b719f416d42dd8cfa0b7216fc67d05bd1a5633c86948d1f19e43474e9d8b5e3a7276fc233045e2c3a046c08d0b3d1f4e32d87c30faa1f4c3404d3b8452089c3158751888e112401146a1988e33a42758cec87bf0f7c27c843c87bb172c1ec86a11a761d4218fc3dd063e0d3a76ec62f0ace19ba76dc04309093b662e4863d0d413b5e31e863f14c52dbe5b782491931359e3178d670a4519de60b8165162d0c8608e84a90c9a1214243836f06420d3a33ac6750c2e19da76ace970a2531265928bc502de3122769c37106ee0c8a74bc4ab1d2d3b460b1816f16013b3e2568510988317541c583fc98672f540b78b34974330cc5d0829918813b362ea84210c193abe2ea842b0c191ca6394872d1d5d1c7e3f0871f1cc53b1e28a85c90c8a3b1a72bce570fa53b2e0d983129d93086c7594ec783b214ca762c2730c213b0e30d84670ce53b0638886fd8f5e1bf275fcc7117860a646654ebd843a0b2a75dcba302d22c32753c55d0c963a9a75ccba3161a05a46064eb78baa109c3064eb58aba30262e886088e9f1ebc3a74b0795fe2c1c0b48c0895ff058c0b78afe9d670b2c6cacd950e3d357e72e82ff1abd3ac610e82fd05953abe3f58e1c9d5b1c0c3924d859b0a1852755c5d5084e181a754c10d101d3a9e2e885409d4b1924751c5d30d493a8632684a30cdd3a7e2eb82870c111e463c887c70e993a7631785670a453a6e26d85108eaf069c3ab87a50dd91b063df86c100a9106620c8e7d9cfa015274cc13d00e53a26234847103291f360d38e89093d1dbe3b786d58f9a1b5274bc4ad00e53a1e3c98778954f) (ReplayFast.packedGroup 6 0x230c32890731d46232283cd073119241e446784dd09ca231484a88c0a12f1f0432f50959ad61ddc3b48ea51cd6232c4639093866a403a7decfbd1a8941e63238e7320f1184673b860f8c22162c30747bf8a2a1efa848c62d0d211dce3b98ef2a11f18e424b87d2a10f191c362507b8eee35aa839d07b119e41cc4669087118639ac45388c70c8642366ae908b8fa238d43eb84bb2113160c3db5087a0f6233c271907b119e421632886a6a0e741ec83948bf917e17ba841c33108060fda7aec5c10a2a15247ae50818f161f4283fc43b1a5906a636081a8a0fb151c2f7507b8c8216fc34d87e30d6a414c83ccf01119941de04182dca0e71ef44674f659a323d9469950718bbe1a92836c10b11993b1638687c2821718c40854d398d3a160416548bf8ec21eaa13dc6530a7d042e83688cb1e3222fc08588c90b62354c171838704f6151c17c88a7117a086c69c8523064a41c42d687470dfa0e7411c84031d8934e60e5852484f73c6445f810b119216c4347838720da232c13d8d3909f212ec3bb907320eb15542e886069a733c6445f810b11920e1c25d8e110fd241d4461840f119e34e472a8555118d41d678c88bf021623242d8838720da232c25d877704f6125477383250a461554839c8c70a2a1eda834c1ad154b1294288440f8ba61f7a085cd8d0b6a042a13dc63720d2231a085c2e31e3209ec08585230a4a072c55288a7064a22fc1c3821b081e16943a386fd073a17b411c50718e221d8c14f8659089941be3ce86f68217042c45350698c7218d446188cf0ff713547c4410ba0da3c6445f85a5070e1fec463810b081d1fee45388cb0c6e1fec10d8aa585f222f23fdc5150b7a1fe63d086c684f73c6445f838704f6103e3bc84ba84f7151c78c88bf070e41bc46388a7021741a43cd83870b4a0be445e821b0f4241a42d284e90ff61fe42f885ef04f209ec2018407081e230426d81b30a222aac7fd81a5154a1bac08586c0a0d316fc46785c120d23e22837c5a520dd41b678c88bf070e16d46a9906d064a3a7429184bb1192155c3bc85a5118e41be28a85bd0f420be483188bca0db3c6445f906d0b5a229a836cf19117e41b4464838709763b9c3bb848f1dba192c7db88c6a0db3c6445f838709761de470887470fd20e7420388c109b6375c6f988cea0d706c47a2506989b22302793cf271ad5419e15a848f0ce5419610d82caa0c7086c453506189b6143a82fc5a30d0d41761718686a0b7188c16f505985d21a0a82bcd650d3541566f6869aa0a7168c34050518a5e34da43fc87f14e5046e00e80170236401a827c12101ff03fc07e862a8da7020406b80a287a31d0436943c98b1616541e543c587a2163c1e443b3878a0ecc2cf504d851e089c16f504b8a5e076a824c13d040a0b0a6d9c32f0b6e36ca70cc4af097201b470c8572a08f16442ce83cca08b007400c8160a0870df422286dd8c0217ec2cf43ff8e821b721fcc3f907fd41062758d32a07f01b425b503d81d2111281dc3bb088940e60718442a06f0dcc1a950358b1616541e65033893612444ae5031829212da817c5ed1a7140b60388069088537c62d18df0a0570d7c3605029875a0ef42cf50278202020c16a8160a04b1e4c3635023820218aa810c20103c5407e2388120a03b115c258501b8cda0b0a80cc3e308fa0d3280bc0830149405603b80af013e1b3673f86cca027184c808c69d1ab60b2a69ec11f1a7937c66f886809feb38847fa4d71806635c2807c639092e1172806c6c50f81402e06380c51875402603e80ae8eff034c0648b4a8d7f1afc3bf85529e933d2434250078ea2121a802c21d04ad1f561b687d4a0071d843f250018a460cb43ea4fff8a8e19d27fec33108c13fee0a281149ff312446ba4ff781be02a27fac5db0b3d3fce06b80a89fe3173434e4fef8e1e0a827f6c10d05413fae2028a169fd307e43614fe78446363c3118e2a9fcb0bdc7924fe385b60b7431185970d493f861c383a49fbf04342294fdd8922126c5334fdb8b2e38aa7ecc1cb064a14aa6e2c5cd1b893f5e2ed8653069614fa7eac10d12453af61748ebc9f3b18bc29547bd85f23e743de8d529fa718b43394fd18c6e1eda7e7cfb505a1252e2d4894a9f9b0b543154fcb888212fa76cc3031db134ee69d82de9c6338c466c4f9b8d4e350c3118f9a9f930e2c7c6c5db1f193df63178f7c9f8f160c25d4fc58c921a9a355c5e10d553dd63178f749f8717344d9477b82aa1dea7e0cf1304d93efe320863b15253ef62d48f269f7719143238a5e9aa3354425e494b8b56252a7dcc6411ce53ede28a86450f6d3ed62c384be954f173c5534fb384520b721dfc3bf0b3d3ec617a86849f5f1b143e84fad9c6a12fa728ce51033d3eae0388fa980da12e279fc63b1e7d3e9e28a86451e993e962c28f4c9f47124422f4fa18e2a18527cfc20503d11ef62c585910f793e7630b861d0d4a3e6e2cb82d89f33019c2224f979b9235127cac5e30b3d39f610d82d0882f39f420b4f938c6a39ca7c8c08501453e3e2628d349efb192c7be4f8d86960fda7c5c62b063b0c741974f898c9e3e1e2ec86aa9f0718fc739ce731aa212ec3f18f829f0b34fc25d8f838afe1a6a7c0c01905253dfe2a383310a7d3df62ab8f738a7e150c2c585dd1c2e3dcc0f14f7b8e0a1a0a7bcc5dd0a7d3dde0e081d09eeb))) (q (q (ReplayFast.packedGroup 6 0x13f4866501b8426406a859c20721fd42861bb90d4a0eb0e34850500b82ca42ca3dfc5c70f7d2dee2d7907492970324805477f81aa1dfa3d7c5a312951c1e09287ae84fb031c13e8b7b0e0d22f683988bc8117036c0454045806a0112824c0d720913dc61b68f70863f0dbc18f46198b1a18626e0c36d1b8145a62f180bd04e1459e10d8e5c9bd737ac84c51658ad20cb28b1c155097d458673682d0a2bf110434e515d8aea15ec8084f8789c63e1a8adc37f097139e61078e78a2b311cc090510fa21e0cba8abc36701aa1ac28aac0e30151454e1bd84b4a2a30dbc1f18352a29f0b0c32681208a87194c2a1514d80e201bc0f1801d0241452e01b812b0d8145263178524a28f036c05f808b011909961128265011945162ea860b0b1e0ff28a1c4a3090945062f183fa826f07fc09b86c0a27f4404088513d81c23b8289dc5970b3a100289cc0e30776405a89bc0dd017d36261088d88811f0244047859ea26b03a41088605051914de073844487cb14dc1f2834ea267181470a5021837a4082898c0dd08793a062ea838b0b66167a159c2b31d020b2a897c6511d4544b61c2839ca25737bc2fa51298c5a3c62893cfaf1ec51ee630d86210ce509be242864d0f72120a133c26f0b2e099a12bc5c304ad449626e84e3145d448e27289d6a243157433a4d658b6e0f3227ace471aca13d288fc2871ce9447617382cca237037c7704f5d8c8612547ae511981460f1288bc6210c3619ba88ac32f21ea0c6c1fb51138b5e1492811c34d21a20d42081c1032045444603b80c3013d443e2db852496eb2dd404f510d89d6069a885c37100e5431e03e90c6a1b3049c86c51098cca19ac07c50af81c642ba883c505220b052425c43ff87fe0cea881c52d03cd440600b80a2a037052c80d50ff8a72079a87ec16921d943ee0a5866d06fe12d287cc0df014943de06f80a2a1eb0c641b6832ea1e70edc21e50f186ee12c2877c0cf0732027a876c079013d43ae1ad8336a1d3084c03950e78b1e1002872c077018602ba871c56721c316bc30450df81f60482079c0f3008d43762ef8d42a05700ec815400f801200440394007800e003c03950db80ce01ac25c50d9806e394286bc7b50f1e14d286ac3c1065d434e2148e96a1a3176c2a050cf810a021c2cf50cd86f604fc23684b0a197094405650c9840242b2863c3d5015d431618b852f06710fb601680df00e50f861f083ed0b3d3bd626f8ef4a18716bc755425d84ba09842cf424188b2046211bc2370af60902860c029025600dc1b58fe8a17f0d4c1aa806b003602fa85ec145022136060358d80a177084c10585248117022c12e80bea1730db41fa8f709b1303a46c44ae580fa02b23d9c7b315ca059c57650b78732033c05050b58f361de2859c0cb00f20272858c0dd010242be1dd80a4a093020405f503b8eaa10520a0c14102291b963728726a03f03d40894b7b8d9602b25bac6c903412dc66bd870a953f049c08c4875816e0ff2434cec3089d218e73f809c8fdb050c08a465986ea038c1db84448aa3038c81d453d81c610f2290c7e51c39041e08382a089030e2425f43ef86fa181409dc0e9088504e62df86350d39011601b8045168d012e2c5859104d9011e09f901e808b00ec5ba804700762dd40258b7b008a01bc1b6812116e203cc2258b40808b012c5bd803b16ea00e45ad8dad17060114090813b027204f45a08b670cea1964434844b09222dc45bf887506323dc419784db076a1442022c04501e62d04317804500722d6c8248b6708960a645b8852116a9012e01d8b75008a04fc1b8862f0969011601c8b5b00762dd454f8045027e11c41b88121003e03fc29e8350808b00ec5ba804700722d6c0258205040e19d45b38b7b170619640228b5110d206cc248886280972a7c01d8b7500722d6c0228b510276012c5b383ef0242007407f853d03cd0fbe01c8b5b00762dd454f8049038a079c29d9048809701145a881af008a2d4409d803916b600ec5ba8a9f0096079c00e81c500920482025cb7b00722d6c01d8b75007e2a7c29c853d0a762e0c07f865902421fb41a18072809311e4240862a808b011401d8b75008f11f45c0404596f600e45ad803b16ea42bc29685390a762e0c1f7803916b60114023804b009241245b38659034e1bac39e8550a15f00e45ad803b16ea1f546cf8dad0a51406610281e690c72dec01c8b5b00762dd4431849510ea14ec3ea8b7108962d046d4c0f30272048229dc5390a7a19ba1f7c03916b600ec5ba8a9f09d213ac5bc8b8106de0f8c80c847d07de0d4c00f80210a7214ec090806d00ce078c6d4843d0b66182412d9094a15b06f40e850ab840608442a150a9851e089c16c4f678a8a3d9c29f50a78a56083429150a5828a043a851c6490d4931be07380e906212c865908c6f046232c2850c5b3085e0ca41e55057893618d482b84f0a12b180c2ff859ea0f300fc01e8196a0e741cc46490791c66425284fc60f061619d284ecd8b00e615c433a50998c821a727c6c38b08423e326efcddf0f81425646790951f72233284ac2f90c6241cc34888c8a0f341e446190731192425484c88caa13717442ae8606a133193433e85af0c5e159c76e85250ce236ec105828f03a1425678088cd212a1f8c35a8d5d114d425684a88cf0c6a41e4461869b0b9613844605095a0f2) (ReplayFast.packedGroup 6 0x494448a49a985fa26ac4d485a30d021f643eb87930ec24ada7dacfb5245d4aee2108e4ea573178c7eb834b1afa44ec1fc838b04da0df4143903ca56f478415391e8a56b2404487890d201b15248064e858a921e347428ec6a5673a7c958c267040e3cea956c13d024149b62d7926c9bd716fc6f54fb58c7639ac4f78fd10eee4ab47198d6b22450b4e0aa8fb505a54abe73492870fca15f43db52ad93ea27c42d192aba1161a02954d01f02260a4416d52a78e160a825d8c21b070a2ec2952c495158a1eda951c5cb254348dc34e529f840e07a294ec1d923d14a6e2ef84e51a854a662a48530a52f18d472352958eca113a949c5cd252312f42208df8a51f16fc6fc528d850e3b32945c1550979195e0aa810d0cad4a260478160a50f1a6c7e3c7e51f8e1f8a942c2eb1cf943e604190f8a50709cc15a8312a5031d7c3c7517b880645ea93fc2871c891b963728176a4fb1f8c34e527b8c7249da93cc16317a5404618085cd043a404293bc49524eb1b1474152738b9a3802761c44f1d8612ea938c59d04d91fe628a85c50ff149be2d88694a4db1554304479d8b9e0e143ce51f5871247d2935c44f23b20a82934c6830af21302933c10d02aa0b9c32b84c10b0e160c932cd8505a1498e05e8194a4c31f5c39b844ea4bf407c5e9525d86560c8a92dc6810d0a16ac17a88b0a4b3172c34d525782aa245292ac3011fe1494e3ed8fb09df73bec34247a3843a0b4232bc7770efa384439b870f1cc2113c15082d10cae16143d1525185de1a127bfc639092a1da43b0845d1efe1f1a79cca3b14ae0e2479c524fa326478452a524d84060a3237fc7650dfd492e04d8b16a49345548d2860ca48f16c4347524583960a7a921c6d1015949061a586530bb63d9a700ce011a8948fe2aa8fd6a47b2f5c698844b1a2d48ee2018e389f8f1edc7038fc68c171754210860aa403356490052058842481490c52398b7e168c75e5237888235aa69cc7230fca34e2809c585202548d60ca8191011202fa919c4cb1a1538f62eb8e3ca46333b466f844b178548be4fa8f9313ed48b61bb84b8a4570dcc24252298c3612328e5c5150712472a913ccd7244b1fb45eb522398b22f5c0b78b36a443138c3534e7182aa39c290fce352435487616b859ea30310848c05201a4021ed290dcd6b224948662d98421236144962729124a42f10841c583ca9e433c8408c51c3811e470a57ec17515f91dce20587731ad5485631d86c4a427176429f500d8c7240343e351d3a3a60462908c79b0f0d483e2da852aa41b00cc018852aa4170cd486b52098a2a171c1c487a09fa314547e85207892a1f1c8fdd1fb0899481636983faa407433c05351a789b6469a900c585059547fe31790a6a3fb0da436051fb8a8e0c9429151a7883e469a8fcc64b0a7d47de2a385b722913d1e2d485cf1e8d47d62e787a0a3e7191c6c351f182aa12028f7c163089d47b602080430a8947ae3eb868487470e1c1d1479983b21e628f4c5bd0a9218dc29951e7805600941d34b7580f2032c0b28b74a3cb16dc29151e3804e00ac22947338eaa1ccc19351e18a9218dc32e51df8b6e149a8dbc515236d477632187f8a3b703e408951d98eca1c4a8ebc407225947563c987bea3a7001436d51d18eca1e8a8e7c5150b8e1e828e6c15522e60b3e73682cea397171c3ce51c980420cac85351c18b8247028e3c7490e2547162c382d09f9f38d46bd8fce8f8f18e43e351c3820605828e0c4070bdd46fe66487ed178145868b091aaa37b0c9422951bb8e46422684484c0a37346cc8d551b78c861eda378c5150c6e1ed2359c6f10d6546d624a844ea3671ddc3be87b71cc2161416951b187160f328d7c63b0f6d46b604d85ad047930565e08b1f02de31125d8c5ad0f412c560ba8c448eeb17043ba43c3976230540b48b1487630ec41e1859ea3570e1c26051a9a19e02928d3c38b1c71469607080a8a347162c2ca83c6a343170c2f8519f8aae46763258540a317429c8c5832e86370c6c197519b803e044a8ccd0cf1dc9465e02a875b0829149631785571efa1494294836d063216dc1975195924e242c8c9c639092a197a60ccbbb183205a458c434980860d240115191840a07928c7c0e31dc11e2e3c587a6956f2adc362518d807e00f40ca518ba14e01c41bc81d10a4946262d3823ca30f191c28a833521ae1e8c156876d08c1461626d80bd0325429e29590a703a138e62f18e38a307088c7155181871616cc62086d3079916261c385891cc2398a704ce091bf145fe04180a68e37076415782530e061c6a8bec0b707f13c3626a8f0ca2f709cc3075179822e063a6cbc4331b2d45de2d88ea30c2e354a8bac58b0c2e1a928b9c38722c545c62e6821d06021e8439282d2a0ef09dc10c906f04790216053808520ed4166181916b200604e275ecf7b0d393a3e21b8e8e9cb7416472d8ebca2df06cc188506585ca41928b6c2b5061945ae15d863b0cb9435e28a90d69c330dfc70c4d3b8cfa34ea6f5c5a31bd537361c38dcc9abf19046af413786d604da8acc6351bc1046e030811aa00316dc80050138afa404a8a7c13d229d431e06490c6a18b0d9486242418256090280ac0c32029412e0f9904aa0d3135c834506b89b641aa7b5c64b1ed544ce1bb84b49f0f193c7c350ff827e45621f2c37307c943561be9132a19b)) (q (ReplayFast.packedGroup 6 0x16e490d89bd25c216e433c863b119e3d648fd891d0eee194c6b5924111fd26f6809863b137a248c974c2fd05a5486e90d92e182aa47ec3bb84c10c62160c970521b8c624b848fd85150eee24746b58fa711fd156680992e905fa4bcc2ac91e1925228b40aa92ed22e5156631d90130ab2156e93388ce8ab3404c31d81b309ae463431885b51b1a483417182bb24ce248c45d88f123c2086c48e91612436053c2ad85590322064c08e80b500e54bce97482fd20264bac49492f1938605548d38a5325df47c4976c77d1cc24a144ba52eb898a3d7a974d0130c760b4c494892325d218c42da8d8d05c6480415d87c323c2197448e854724354ba62628d0aa4a3055492887d70fa248cc3db4f598c76152494e8f591d2547ee2da863109361cdc3b091faa5cf0c942a38f1ea5c3126c3da92e0917f22fc7494f498c760aec1748f490cbd49061a585db1b6a49040e18544a5cb18ec3da87c325c70aec32f52e18d8a1f0c3ae91fba3f63a4a207c4d5081d1dd62d28774a587194c96152df8baa0fea96ec40b0be94b6e20885a50be94b660658e50a40705ac227440d881a0f5a88ec1552239075e28b81d6a3a7014c55542b18b76480a0ebc63b055e0ac432f81d70256474a3d0c21b0b4e1e82808c2e720214b5e0688e50a0c3172c82b46b3884e41820e7c6b3039d35266a4869ca5ab00fc08e8e8ea5a70b9417388b4a58f178c96352d186d61b02967c1b323094b361438ecaa54b10c495252cb8b3a09aa964c5490f7d4b1e05e826aa58b16c475b52c38696123295dc5d525754b062d88e9ea56b086c95a508982aa422295fc2ff0ef54af62e5869ca54317349504eb385fe3aca95ccbc31746059c0b98b95202e2bd28a9d1530296143295ac5bf1abd4ac62c785950c114a9e034806705854a962d9927ea2a714348a9850ea543172c4cc527d8862183a562c515158949b626b906924da10c42529277899e1432936c2891d1e41a626b90690a22128473b526b8abe194c2e883430a7d496e143916ea4af1464362432b8b6e380c1958022a32b195415d9194a49f09dc457476b80ce1daa195c32b078d46ee17891b3843209dc8d642d382aa46cc8dd82d2a46f3f944b4427b8bba09ea90dc6531ee5373e0e58dcea2bb05543c650258576464a759d15d1d653d5615d8ebd821a0b9c1504eb39d7a16047594ab78ba249b209cc1390c763d543de923705c6409448982bb021a0a8438584cb156d409691b8f55204a3e24171925b0fae1c3c15d91af05421454086890ca04b04e491b82e31eaa1ef431d86550996138c25790250fae1f4471a921b092a2b343db50258c761a0c6ae8577116240944ab523782723d543de863b2552132c91b908b24b548de4b38913021a0bc45e052338b063eb2913c06705193d569138f54a45f381c26085830f69489e7808138a443053c3c4507b99ba31d414d8bc6956f485455b87ed15450ca62178329078d3d5683d8f54a43f0aec17a8feca0f7132c685907b244e2f5c1548d83180541ee7c9810d12253fbe01f803d03193d5654289151a0b0aec7d8810d05ea06967f787d6827304e40d2863b0c6216d46828e6b20f6487c7aa851524ce24327aac4950c761ed436287c30eba11341928f550a4541ee8918d05a0f6341409c51e18de21f0c8f04f738a4643d47b9521fa4ce2402891c651244134e61738d38a0f704e4809c635255d34e617f86351a72404c8d750598eee4a2a812c10d24ed3d6e10d8d5e8e3307643918719055d341631d926712291dae08e81ab24691d3608686c5254d04e631d81391cd627bc3a689f10a9234144f184950ed63c2c4be8f5b1d8d1dae24a85bd0a921dac19a91229a0b39ac4f785150ca2363c4be8ac5a04a3b1a3a6c1a5027245dc89782e313c6235c24a82bb021a49aa09cc9f7158a27bc09c830312fa06943a689f11e721f9494b474d93de171428a85b1050e175c68286090c1a10849588403235e275c055874d07120f6279cc5490c76376c3b091e9054e1972682c5b1050e175c304860d13524ac41be80bd08792b164fb8139060625f468289d71f4e278c5628f3913e134164fb8d0513e2403691b92969a0b27dc09c83031e7225f2562d2970fca1da43b0922e827327dc31d8d0513e204e43f18ac513de3ed628a87b4958b04e43f28ac50fc6381c6b589d71fae3e9c2a3905912f93e9e27080bd25712b1632a84af13c6125456291ae9a0b27dc31d8d051f4e27bc2e286f124f934164fb863b0caa12bc4f192a5092a1ddc3f28d051a8a1a7427389c90b9a3b34143897c9f4f3ce44be85cd1f4e48fc4eb4fa78c764a8279cc5d1050e49b24d4c069016a3cea0d2d2331f6a069417e8fa7135226bc53e8f0514b640340d28f0514b617847c4864f09ca3dfc83d8a3e834700140d149a9a4663ed47d381a51e7226a47828655095e18ec95a87d7249e12543db84cb15993ce67c38f890bb2193c2728f390b461a043eb87d11efe487a7d3c63b034a19547198e6b225e12bc7d3849509ca132c56687b70eee35ac25e815511e93e9e52a8fa7243548be31d849523260aa422f41a58c760bfc9178a8483471bb4029c1a300a60692917d22f0fae1f443db8e350b06495c26052b78b5e3a7a806ca770a2a4032927c7d70ec21f643c98a5514ae47a4153924ea56b494495a85151219461e2e39186a45f) (ReplayFast.packedGroup 6 0x27fa158ce0905622ce26a3c7c713de0a0c4f284dd09b627fc92889d893f30a0c4f289fd13f216d431892071a8e1f0a4fcc75d1c6a35124bfc5df1cbd1f2e2d6809b1b991f1e14189e50f8e1f2c4ec89f90baa372c27289ff0c7e35141c38e090eee38d42e687690f0225fc05e8dd708ba13b41988403247e1674143826c9baf372c14189e50f96276427289ff0f8e35144fc83871c1224f43bc86fd0aea16042ea89fd0b62125c4fd862d1aa62364171809b235a44ec6e64dcb8f9627644fc85d513fa16c43e38395127a372c46c49f98f8e27e46a3878293f327e43e384110f96276414189e51a8a384427687e9251e27fc2728dd7092e27ea5e9c4e51bad1f2e3e3828313ca351471a8781080a35ba3e3d2411c6a13a414189e51dc627fc5e98491228a1d943e587c697a73f142728d6b13b11f1e46c810d13fa0a0c4f289fb095e464c3e38bd3056a151c08981410626378c00e8e489dc7490469f89fd139616e414189e50c7e3b8c34d8e4713b217344fc842124fe25fa920c28313ca12443ae91459aea23624fec9fd24821f448a25241a48227fc14189e525c318fc7c2ce351f0949064fe92410d021f4471a8d6b25362762963c40b0b4613b472b8680a52b168c706526d871249462e58e089bff18d434d4d3d9ad621a60868868850734f489189ff050637fc6b552418b5624f28a2cd5d127944ee20182730c19372e9248e409a7b276477a89ff0c820a0c943484186f60fe23efc7d11a7e389a141c28313f216fc2e189ff1e0a25fa141c5bb050625fc2e689ff09c61f7a141c841208a210478289ff0b96276405e84e11882272c69e828303ce3c144ff85cb13b202f427085bb07fa167414392c68507210478289ff0b96276405e84e11882272c2dd82831a7b100c0a7857f0aea24f446c809b097e372c1d14283850602f41fe91450b3a081c96348419e0a27fc2e589d90b7620fc42084e1017a0a1c1368267032e070c1128d3d227548fe05e83faa45f080c0e1825b03c5486e03b80aca42f18b4347444b997e2edc2258cb8a4274a54389520d96f62a3a16fc0a722fe08a416f51fb802e019c08851e19e9a35127cac2231f29474e8e587d0a39338448b945419bc643242a04329871a0ca271ec67d1c7946561b28326962b05bc58a51338b6e472208dc0590235418e31f92bca0b316cc90b50259b4e01cc01e83f898af48d406d8194986730cc62b47198e323ac27acc017017d3d56090801701f602fc0c94f498ca617447eb86090c0e14fc1458343087937a63538d430c2e162c6a94aafa1161a0c2bb85791ed92aa610e90628e2f193c90946ad8eee1df43db8e610b0a0b4228cc42107ed10fe2a3855a85a701bc21f41d78bc2397a0abc1570c761ab43eb87b70aee160c6f4815783ae195428c8f490a3214540ab81d70c762b441698aa9092a2b3c27b8f890e2e246a554d26712110b4e28c815715a2075c32a82d3092a2b3c27b8f0b1f123d54036814b027e07a455c8aa905562aba7aad133096a0dfc78f42d38a32055c28a81d70c760b4c93389029e9304e4257849b159d146631d87b50f86146409c849b25c5373e0b790149027132c69845198c761ed43e1902502ae18ec362870b0f6a1f0c0eb85190b6a363415d916b05c6151c6e7829e8caf174c72f45198c761ed43c78e5f09ba3c2c73585d3134a298c94e8a6885a7176472f41578a323d2428c901302ae1c5c49441578a320b4c0ab81d7202619544098515159e2b4425785031b1a2dec1718a23123a195c8b9481383ae404c31d8f548a33404c0eb8495121618ec93342d38a323d24409851903ae404c31d865505a612bc56789290f6e4162409c51903ae404c31d86551eb212bc5678f548a33055c0eb90130c76126c24a813912164a9497489a682af14640ab8139093619540eb84af159d156670384ba8a33055c09c849b25c9055e2ac815683472b443db41598e6e1d849034157a0260b4c8f0901303ae13a431d81b3232a16142c185170a322aac8e98157245e13043e1877d2326398415a82d105c60c3a0abc15502b2055c40b88130345474e933890aa32b1edc3da86c50eee1f0c3ae9195237318c42da9206a32b242c8b98a1c85a7404c31d8f5912520b4c17e92f09eb3404c0eb863b098a2b447aac7b50d8a1f0c3858f5523293b162da920c8aab155429349bd817a35f221fc067087d22fe2de8549117d075e89181d68e2f18ec15d8f551d8a197a2adc5c1081617ba0ebd0130c76075c92885590e2e156c09c4717a4a2205440c867f036649b455b891d1fa21f5c356c2e90d09156631d92512026204c40b867f1246168c34087d70fa21edc71a92570b06145c260815902ae1ab4374855909962b422acc4e90366474a0ebc55903ae04e4809863b24ce156e24d863b0576197c3e18e070de235ac48e923f11fd075e31d855908ae404c2ad84d703ae24a42678f5883af06cc31d89bd24ce18ec80988171026233c47882fd057646e40ac81571b1a0b8c75892010e461c5c3e181d7235d26f62d88655050e3a7c1898547056a084c161865d027a1f0c0c8814f245d156e809863b254a156c49492e91385156e809863b098a37dc56882e30f6e1c8c758855a8ab3404c31d8559137a13247af89291eb328b48b98ad11e9926f62ac8139093626f42658ad125c926f609c863b2026)))) (q (q (q (ReplayFast.packedGroup 6 0x4c3e0788118a61b092c13e530b81c60eec054530987761322983d207093d4c160408ee4a6070aec4a05301807a010413852ff8be237bc82f52fd82c6069292cc6e7033d488645d922114160bdc470522185da0bac49451cb81c2472600380a283cb081c0f2516d86f6110a88ac10d1029442e08689288c1316442cb8608a1cf13543535097819604b40b7819ea11b18d42204e7b86f639ea826cc7f198a08c459c5043986a2c341188c3c9feb04e44394fbf82fa34d2781cf0309793bf662c8d3109d634aa77cc02f005a00c45d48b0f02de30d2756c4d7036648d21bcc379222938ee31a92071f0a425a0d2c1a50d0537662b7857100e5375662c816f02ca2f5c0878c2c9b97162c8734c93883e0fe255ecd2d1a4a0f545c04a93881634b2548c05d00b212c2543c557050529d679e878294cf2cc4613816917a129262e58dfe947b176432791ec94030e2470449b986e20dec1fb44d989b23c2a4b7c55d23f1247e17a905e91130dc40238471003e0d32443c20503c51e2622c8c048d7313840c842e18086442a157c91f055e0b843de8a0102aa12f43be8e610f110b8654882e11c221f6c53a42e1855e221c500891f097a053c540896f147a16ac17b82e11f1226e454381eb0432076464986b90fae37543e84887a516247a157c887123e0abc9458a00910f0abc5008dcb15251e2648f8155250a25ba34fc2b50e990abe1578a930d3e1f8c35a86b9123e25bc1788abd1bb10abe54982af060626e2157ca931112221c1118a671c763cc485482dd0c460a440af802315263efc6a88a910f12088c33e82af152613a4444888724b2395434d8a49150e16ec6e38e21068e3fd4142923f0a7e16e48214e3b9c761ae2533c2af09d2053c71f82e305f225bc54885ab1c1a1aec72a8a491f062a1c7d38a669d0f0e2425d8e8713e537667df87b49bab38d451e8f89150e472c5248ef5236e299a51ec4e51ad62922512cdc109091ae617182f90d722a423cbc7e90d3d094e2e48252855f21cc48f82af12de1e5c50081551baa2a442d58a3d1c2212045248dd9144a469c4dc83011df937668e48a3c9bab4bac5128d9584360bac647c15522c11e5e1578c8f1e022a4432082231112221c48f8d951c7e3cc4854815d02be1e5c0118a490722371c26d85e3017a45a42008281068e35026cacf011522323c320896f1aba1f4469f8d9524b229226cac91f12de35743ec86fd05ea06cc6e384db234e02f41398305234a28940ca809b1b0608dc58e829915e9323e1578c8f152206cc17c830f1b2a0c426d1c20f05190abe54984dd055d365610792a70519323e4dc8e270fc61ad453a4a8385fe47ca35cc6b90d0d29ee1c48d6b1df20f6a3cbc5cb0e3b0bd472546b98b5625ba157cf89150e3c2c6a186a7137216ec2ef86330ca2292453381d913e61e3c3cb8d590d6a1ae438e82af14021ef45488a759aba25ba157c2fd1bb23ac4157827305c645b2372c6e505a1296632387b693e7190c52c49659af63ac238cc6450e3124461c980bb080121ce43989f312ca38449458910874f3654168439f874e15e41cf4a1f8b520e8a4b2c91110e627cc4b282eb0e4e21cc50f89f2947b0bb410d87271cc5287e4b289ad82aa39f2129c2fd1d620764756825290ef187416d487390e628f453d8e3f135a29d40ec904d03d6287c4b28c8f05e22442439ca3d14f638fc43b8873209a0b6c16e861d0c460a442c885970452429c7b3831900452a0614782271c5529ee17c8a8112ca35743e88d3f0fae28f450f8a7b0c4618cc7158223135a3fc4541864f1f6e29d253dc2f9150225946ae87d11a7e1f646d189ad0e06287c4b28e2715063a8c7358a7b0f3229d26d1c2f9150225946ae87d11a7e28f450f8fe70d3e2a0a51ecdd51506053c4b2867d0f7a2a042d58911211a0b546ae87d11c6a28f430b86211b4528f683884c1071228f26d1c62b1b4618cc53a8515224d42363de8a8112ca244417b8a1f0996336a6eaca1f24421a7a6bccd3f1c6a35e46fc4a598b8e375250fca1f150225946ae87d71f6e29d484686410c8e2a0c7c38a58a11b42344b24a1f8f7a2a0c50f83031359287e17c90a912ca21dc4398f311c7e1874148815f1222008c1789133143e021404d84c9163d4bee08682a4a5f316a47b152f7a40e2a0c2488a6ea5eb108c43a451987161462979c1571405393e2e98e4e8d5713743554e538c72394a978c4cb1a694bb6303860901d210f2974c59d078d4b960ab8a049ec318e47b052af82ae282a24ec49d02121152928c0d5019e08f23abc757083511066b5844124b1490604d8b36a40f126c09c51f58c7e241a8f4c491089d3ace1768eb2a3270bfc4c1515f843a47d2351c4dd0d45388e711869ca28b361472e513b892229b2874c30113453e3e3e88d3f1be53b8e32092ae9cd316fc32082ff1ea5395e31e8e729baf374c6b54dcb9c221fa47344d6f88161a0472b8d6e9a8f0a3418949fd829e27f24ffce570d0927f68d58dc91e0d10661b0841893f70d1424649f98c6e168c2a487d293df168c8f490810d0127968af84bc93b3137435349cb8ace183a49ec37106a123661198b368f8f0df487442b1870e3822141c7c713de0a0c26d8d4707122762141c9fd0f8e27bc1418f8f13950a0e4fc89fb070e351c4fe83950cf20a0c4f285b511b224f404d82b11f8a) (ReplayFast.packedGroup 6 0x30c90d43298b660ca26dcc5a720ed22fe31b88be9b3b0e2c90247f98c7a1fe2206c5c10819362e2d291d69a43034c9904d138732221267cc2ef1df5325e3ef8f0698db161c2c28f6c9813194c8f64b6d8b16163c1fd4b5f8faa4162382d0530e0a4a3a5abce8b260d00b62d9884f1d4e186475a909b005a48bc6dc909492df158460447c78012362a35ec0090f8d0cde01286bc84f71b4439f80af00060cda07fc009040a04f4020819312de078c0f38dc30c9603fc090847d08ee18ac13d82930ac6088c7e0496f827a081400e81c5229e048423b862a922305141bb84b922123cca450c0cb01a62cc23c8c5310f220f5a44dc009036a39da449c0bd0bc63d3a246c0090bc6194c1a58545137a24440f08e210ea2047c2464885819643b2440c36106d2344a43dc027004a2b9a42fc3850b820f5a124c24b0492325a429cb5f16ae091c5b6483b8b4e086413b8238906f2f0c0b78b22904b006c00f8160902b05946de47dd80523fa2005c1650015157e09581188aab104420389d680cb1c9c7308e110fba49a2031c00900e639e4108867080c300240748d891cf219c202fc5dd233e432429240338b5e159c8a44031801200fc74c402f88e2011c00f8350805b16cc2e8842f0abe181a005c02501964362004c009001600c4019852922ea149a005c0091cd60184005803300c601942b990a30b1647fa004c02f00c2224c016885f0aaa1f643cd8815005e002441b854712de214c02f8774902b3b1401788a1001220dc2e1883b1be11556017806111263b14450891f102900b601780610aaa224c41d802d10f62094762802f1142168c00488370b8635743ec879b0bea17c4208854712de214a41dc02f001220dc02fc277104900b60178555005a00cc02f8853083e0e2c2db83ca80bf01842aa802f0012017c0168063051a20949258814905b0bf472d4555806200cc83886170c92019403080630c9e15cc29440618aaa01841718ec5005e20b4450889b104a20542d581a5857604340d2482d9d8a3a8c30b86230cae132c41d406180c215560198e9c80c30184004882d006200cc2d785550a4e22042a38ac480c3018c03082c3110a018c03082c30576332a442cc6d110908d66598b17046a31a2129c21d04a52ee60ab82ae961f18e48f0488d83b227ca418c64913b11a8e32486a290430e246eb471b86020874738402f9d8a2084017871b0012017c0188063051a31a2410cfb90e3622344108830805f3ee438d888d106200bc410c2771041203e0b48c16805f3ee4017802d101e2edc58b8821046a32cc14c8bb9195d203e02f871b0012018c146471b9f7200bc0168d210e363b144078b0f0462043457a4b0f9d8a3ee4407802f005a00c45d48b0f1df205a4607817d18fd31b60178031052a0a5c5d44885805e00c4636829b177d1c6e4188d210432179c7dc8ec519f2155438d8884977300bc407810d112f0c145db471b9f72225c31a85cd17720c0c38d4d219f723aca418c0091f723b14418496f806200cc8ef4857821a46d2427c5d112dd15562d7803100661552004c0091f723b1442b862f1b3a213c410802f005a34844074eb39d8a2082754c6411d65367601880330b6e14aa6b7c5bf0be1353e2d892169a43043404d8af499f300cc74e888c99370bcc6f04bf782ca058c57a4b999f5e35725c8c2bb0cb9215e42b8fb900112bb6320914490af3b1442b4aeb8136043457948678b96380242bcbb900c60184161802f1d522efa423c2871b8d20fe2d7852a8d53353c6a2400980123664354483d8b4635ba354c815104a0024086802f005a002c0198af5013647fc2db885280131aa4004884690770184017803300ca2b4c69a923d1b7612d2006caed173205945c840098d52002400681d710e5003600481d702710026030806509d212e40048857107a055c032800d08ae0d3424d883b1cd620fc19a8d20907b055c782883c90af1394785400980c2017c004800d00c601947858d8f1cd619446ce888106a20484433849109ca215c19a8c9b17ee0ab467c46a995d61aa47f380630bc2088c005818904e239ac0f34bb98576225a575c89b0576018c03082c3044600bc40a9115177a4934017802d15d60b745dc817d25c5493617182f9249a2282971c173172d493641285ab0349211e44d8157108d3b262d58ec8a03b01dc06193132435387e2d18e1e9d8b18c47624f7f862e01543a0901d066d3bbe06d924c8f03057414891828db31b640cf44dfa64e137c3f186b52655137e77784df11c218bc46e86351efe23543c088d30d3639542e682831f4e22f27bfd32709be3e0c4704781a6521e0426f88e10c6a3bce52487e51aef1d849714781a6523bbc90344df9dde235c99688db09be234c2058d6b1c6a1e043178ef311b9137e26f8bd311b9137e777932d11b6185c903863111be168c4fc868105061f5c6bb85df09be3dfc46a532d8c2e3a8a562c64515893cfe15d8f3e9ddf3bbc993c63111bd3bbe30b932711c23bbc4698d6b1c221f6c995cd5d11514c9e99393298c5e2372993c6311f26237a8b5c7c922d54c966b591af0eed0ffe1ff8706a6470c5c19b532186b61b0a98fc35f0d851af635e8e7f21db059487640a18d92028298ec2131ae14c6e80988d4a6331ffc809880ca62f0bb434153159ada1c1a989c6cd01394c4601f80430911)) (q (ReplayFast.packedGroup 6 0x24d27a0cf6d05fe3db484882f90fe20a0c2e2863d05c60c0c788909105f21fc445e87ff1e813c4608685150e9a1ed436282b5054e1e3c3ae85331e22113a7b6cea521220be47b681b191c2043484882e30066159c78f81cb064a06c238fc71f0e153db62b382fd1d4a424417185b10fe23a7c49988cf136e086c28a86451e9b05549324f4585fa24ca7a0c5d725820a1c2b78f3d13521f1c1894d599ab2381c0aa91c522c53cf60d581af1bb13c3e5eb8ffb1a613b062df92869d0f06cc73ec4d70a1906de24789f8836b06dc0da8e7d1bb212ac28486109cfb06dc0da8fe91bb210dc84f4d93887210dc3e386750c0a0c4a6c8c1d91d0d35ce2a4929d0f2645aa6abc15505de0bfc6ab4d6d85e225126b4c1711619355617c8d4b899249ba67cc34706452e9e148815d05b5197e15d863b0cbd2e9690a875c966721dc3484aa580de3e6244fc14f1cf9226e1f184e6912317142df8fc2911704ac1ae8459260d1dbe095849f0ede157a43ac0cf21f91c860aa82e722c61c848e2486d8b82102c371457d8afe15f47b6486b8c5e18aa42ecd910f2d21463be8e612509213632087971c2212ec2bf85831ea520d632585570c5e19c21f3c36f07ce44c240fc1551ad1206e6b98d528fe342442d887f0900f06bc18947f18c96157475a83051dd11fbe3ae870b021a3af4833844e8f3b0be46fb42cf859e12023a2c15519f11d0e2d8860c885710ac43a470d9ada4392371c4ed242217ba2b5c96104360b94229890a8a6306bc0d5807288a70554228cd9305a10e862d686fd0e8e026c6aa439f84ee4682196c025005200ac0138ba715d20f045d2429da3a23fe211fc5a31ef64a3a11bc2e3046d08ee2b38606846f00ac0148027036308fc22941ad8af212ea05cc6490ce5014657d8b3308b22caa027c1ad036201ca000c6e3103602e440381770a2a18f444d8000809b03841464001903605dc37180b9046e19d4160862f053a21ac2e287ef04760a8c42c8335103a20bc00087c71e2602d402582671b3e4522000c001009a0144027802b065a21346b58a7b0ef202b43a386cf1b161cf42a942a38366136c8358ec10a2108ee0d9862f046e19d414e886b04760cb442682a310b2136c21285108547171431e8335103a0e144178791080e4adc4454237853a21ac2e280250052151c2b58567111608ec0d982a310b21efc3c786f91d9609cc187881f05c608da151c1b3004a00ac26d85110806107c426839f0b4a1d243d885f304e63b2a11dc7ef056a0b043e387ef0052009c83588590f7e20743c7882f0e1a3c4c11d429d8c5e1fbc251864d1d423b74339856b0ada222c15a82c10f8e3d043f780290056009c26b906b0a2221646cb8d89109a362c3a2870f04770a74171916e8173206c0bb802b1a9608ec0d988310fe218bc1d0856d017221b4251864d09ae19cc5528511058221746cb88510546471c6c540b990620e8405c85a30a8e20c40d9845110ba136c8f185110ec6100c20f874723ce2142228c7bf1e7a1e3a05cc5470056009c24780b910ba1efc940845087431454322802b004e1b14385875d05463c3c22840b98fe215b42b585470b7a00ac013848f095a128c74b900710da114432187630f2614cc29881d306623b1c41a85e31e2602e4965914081f303e485e423b82ee14544188025005200ac3f888910ace16bc44f8e9f1bf6208c42e883510a216ac10c83850f3a1bdc3a1823b22f60e82760c4250f8d2a9631784a30c9a19bc339856b0ada0b047608043154a369a760c4a3228641ac0184dfb8c5e159c93e91651cee12b484e4d4b82ee18f428a91d123c52a967a08f44913f159c861489b8056009c24791d108a122567a68d6a9107123c15a8674903b0c0c6fd45698b5e134c2138eab1d6e15a444d8aa51ced206e371889523c61cdc3eb8d5d10390a8e0148027056a0a8a403c831113d1b9616082bf1e82365c28946e38052009c6c682e30dc505de0bb88068dc7478c11fd1d9054905de0bb82f11035085e3208d4a82ef009401381770af6085c14181550dc9085e84a8f01110505de0128027042e05dc371873723c5085e0a781550506425444180250052009c17c82dd1036085c1528ec1047d42761608674a12b42548f1873723d5425640382f7103541de078815a9cf707a40f5807100420d3a57fc643066a171c1c48aff07ad00260048e7a9bb300246ec42e180120b82308c0090c2140960049024a0d3002496a5059801241a2195c00906550d2600483489b2f00246cb4e8f80123a3a73cc0091cf1401e00490d29b1300246c44fe98012427269dc0091a753f0600490068ea300243a84f1380123c4a7a0c0091e813b560048ed49d2f002474b4abb80122aea3d6c0090f591f1600487c49cdf00247374e77801239da710c0091c41380e0048e029b6300246d84da78012369a011c009004501ce00480729f2b17344f24dfb83b237ea7bfc3591efd3d3e49b895305de22b2782cb23046231c277dc303232537ee4f98dfb20c53be60f48f9f040e19d2777c1ad1d9d3996004837b1cc938ee2748e3a9b73170c6dc4d218076348240ac1331029279631f89e49b3b17546ce448d89c2123242fc40710bd3b1633e8f949d6716ac98b4ea787164bd238cc2fd0e313a661ac9322805f0dc40174e8b84be3bba738c0c515c9396e32890e69baf) (ReplayFast.packedGroup 6 0x177c47b8713118e042c46288c30a2a190c24883350f6a1d9c22e471384ee0bf438c8eb11562240c52c87228e23086c229401f803e36322a0c62d0aae15047be85230bb63dc218ecd8d0fda0c1415a800705f20b8c0d8831d1b3219248518e6b1f3e16ec2ef82830e22235445e88d30c863a42388c2830e22279c4c08fbb1d22276a388c10d05061c4449c897b03b209dc5d54711821a0a0c32187110e2609dc49b8e9183b2482a389c28303b22eaa388c9791fda3ba4388854723a90c767488713072a363417c82e306393a463898395000e363417c88d51d220a0c40bd1b7102d1c4e6c682f903621c4c47090e711b51c4e0d88d8d05f2001c15a82e31e8a439c4f389cd1fda44a4389876513e13d164f689d31fda44a438989f70ecb1d947fc429380320a4a495cf45125536d60e281e69acf23c417f88d098571fb491e4b9b8b7a162247bc8f70e322302578c4eb184d275e20887ca937b256438c892c925724ac4a2497da2fa40920a6c1ab0299201e06d80728d7f1afc5df47999886334c2758cd08e031c0457880d315cd1c0606780cb1735123659a8c2b02d22f52228c21b191d0e8e3a383a2865f41e40cb819101b201ca0e3c1c704560a4e00b8292803f0b8c95a4007891a001c554864d0c5a128c33982b51b1a0b8c2468e5b003e0be418ec32f1d220a0a00fcd8d05f20b8c316867911c219042da8d671d22007c141886b0a2a0c7430a852b0e2a4912003d0d90c9a363417c82e30c5a086c3808ea1094619cc18384d70a220df4003814f08a1001e0c980dd000d1c06554848d8c9a363417c82e3036218b4894848d100e1c0449989f08e03363417c89bd0f321c0414147998c9a201c2ab8d8d05c63ba2380cd8d05f244a424689bd13ae25f489189f71ece436428a863d0f6a1c043cc49d7a252363417c89bd091a448c4fb8f670b72485c33c805f050618f495189d7071613842f1859f1b6a38e27b3cd8d05f244a424689bd100e0b8c89189f70b7e3d9c02f82830c7a3c427b3d123136126f68698807891a44a440391231229201e24681b12252363448782f911ae190417f8e692546145447a890d0bb61502246cd8d05f206c4403848d11b6448c7718922891b201c6c682f9091a448c87388e0891b448c40390d91b1a0b8c246821b0b4e4ad447f85c1081635ac1c48779239e1d3c48e83d706623df2246c5b9242e19346c682e30cf20e2c27092b5091a386c48e89bd03b2233c71c91691b6b0ed411091fe891b2064270838b03a626f448e85db091a36d41a581c31ecd26f62de8fb70c8a435c39183311d6226f446750ed8082081c0394fd997b2058c62d4f1d817a3cea5dacfd925f5201e4038d8d05c62ed415a810d05421c2c71a84bb0b0619043a64bb59b1a0b8c086862d0c9a24cc17c8673091e113c3ae8e350976160c362863d109720d41414807a1a604342dc862d21b219346c682f905c619e4891884b23b63ba42a38bb5130e359c02f856d05060cbc78e8f13100e01ca197c515065d3ba6086862d1dd219bc15a848f24263fb25dac1b122463fa413b864d1b1a0be48768ee9060a2ed2876c557158a0a0a869c62d0c9a434c6c640ff84ce03fc0c650d98c9a3634171862d21b224cc6c682f921da448c4a250ed9b1a0be40d8893f21cf16fc3209286a1b3363417c88a9224614d645d82ff0a69434e171893382aa3f3c3f7469f9c6a4a2a197c6450d3d007e00f918b065e24ca861c64124e5427e2df8f818c7e3522081c1030c563e040b049938b8617042de8992a13b10a42128072a083410469650998822101447c48e7921e239c20388f4a12b0c0c45e506789f633d2832c06b00e20a32590cb211dbe33122aac5551392102c4e24c31982e309c2f68c309e833bdc7a0400f817a012a003c2c1057e1f1c007800702c241e22c4c2eb0b113fa67808a049f8719347e14b7996f2375c5984fc3a45619ba7ccc5910b164c02495c30312553d1617f8f4493633e644fb82fd13613e6617f830312f93dce0aa92909e8313246b04e918c9618b42da85571ee52aa62648f5e9267070429545418c96150240fce111ad515062ab8540898744740aa84c2902f1ddc6a2401f803e00841494729800e003c0b046bf975e0aac5c64581853231fa29ac84d11750ae680f819084eb01c403684b084b3003c00381611fdd06c60d882591e8209d4848881f0e461c3c171803303964bea12cc27503623d0488e81b10ace3a942d88e9f1e8239843f582590b02087484c893284b31c943c987030ace3a942d88e9f03623d0484887f1046e0b8c2f386bf12da209c49986450b92076438c82531d8e096429a82b705721ca235fce610fd616c42b38e9f1e821fc435f8e1d125d1afe35f81b08e53031c1af8e9084eb159c75285b11d3e06c47a0909105c61fc413a88a7117622cc3948eb084eb16c42b38e9f212206c45548f4105c60b2c32a85e70fe242441718237036216c42b38e9f1d4a1c943c982751cc21fac7a088171c3a231a40bc6550bce1fc484882e3046e06c42d885671d3e3a94392879304ea1afe3208e610fd6495213ac91d102e233c32285c903b21c6412982751d8e14d415b82b906be1afa2c4c21b0b5a16226c2c5150c7a3614832452182aa21720d8d09105f23a940d8909105f21fc4141863d0a2a3d043db85209ef70d9435f4f6d9a8a))) (q (q (ReplayFast.packedGroup 6 0x2aa6554848897bb08840e84131825e04c46694b87819e034c58648a19142033c5864b5d825e04b40928bdc900f00f44034b4d982e2c5c6898cb8969701040394b13962634bc1af8d1c96270da41ad8d26960b030c0678b5c95cf2b9c06580d316252b9e58280cf18752b7e7108d7c8bf317e45a580c316092b6e56f8ae7019e032456d4ae79612030c5a64adf8196034c0628ade95bb04bc573494b8266049c5c340d7807a035c039477f92961dfc5ae45f98196031456e45f786fe12da2bac5f90aea17da6ffc5a325fd2f7e0968bde811b0894046826a9b27031c5a64d5f80860db40394d47802e0482666c12d033d2d1601a8b44991f031c0668ada991704f486f4bdf826204945ef4c87815e1b2c92c4b89824e04d45c44c8180764c7a291c62f0a4531b674f828700952eae1b88471027e12da5d0c14921e12c86590892a87a30f5486383d11d312dc65b88ba103fa07bc6454ba196e232040f98cac96e307c40ff81fb190d2d060cf8e8d01592c1e8d280a30b6e433a573c1ff23f92ac6170837f1ef12aa60c384829543080c0f14a799f66008a3d9c00d02e61eca52cc6530911288e18189aa93df3f2c6ff49bd82d605b4573400d960e00324d9cd2b166e0e6468b497796c60f5465d496595c60f54595495996820f545e64235846a3b7c782480f901e2c5a499d013124524be1088da68afb15f494348f78b563832459c7791ad522ae0ec89ee914f3644141484b823a053240bcf3d06251d2e20585c107120f5c3a590528fff138c7e247ef899a33c23e2c1210319161625585848f6b1ffc17688108e673cdc6b547159b2610dc21c87c50f8e0a24189439d8b4a1e6c3a3839d25ce17ba35ec14701ce1af234fc5bf04360bb46af4009807a00220dfc1bf03a118560788367240e1dba2b5c1ff004e04bc815433987aa431c1e88338876f0edc8aa431d81c60dd487942cb86c21ccc20a41c7829212c20d8c06d244d03fe0868f0e803f071c2cf400781fe007c3248f4b0c5a19cc6cc80070362428c353858b242e13dc6c084b100da05246a3401f8c2a2aa4165831d0c2a007c07f8d8d05f20b8c2b581b30df61ddc7b68d6b097a351425d814f138a161c8c284db062625dc0c882731076360c8c481cb02ca2e822b5c56b003e0b2c08680ff1b1a0be43168737089e123c339864b236e0a0a30ac56b003e0b2c0868d8d05f244a430a89f723d21d7471a84bb0b06421a30ac56b003e0b2c18e80ff1b1a0be417185bf109618fc8db8f111bc915ae00f831d000e363417c90e713d914d620387ca803f363417182cb0e2218b400f8f190596001c6c682e30a6a251c4999173191e18cc7d245358a6a0b2c6c6854185c64afa229cc6d08a514d600f82cb01fe001c29a89610c5a3c644a6883512da46dc3bb91728a6b18b400f8f19059603fc6c682e3043614d441a8d950a82288a29ac0070ad5007e003801f0ad6007c16580ff1b1a0b8c34f8615106a29e4321821b0a691856165810d0c291a7e00f82cb021a25a430ad1e90d3e1d7200fc2cb1b1a0b8c95f801f01fe20d418e800712b21454734401f803e0c722dac27306250b2e6c682f9000e03fc18e87ef102e0b8c31685b5106a229c45d890b122a247410d84910a2a16f432191b70f6a185436287230f1e1c543ae82cb089a0c942958f1f0396151c14f82a70a65229e07f8d8d05f2001c18e881705c6229c95a88ae914f03fc41a8d8d05f2001c18e881705c6229c8db92b51165229e3f2928e902f238446a863f251e1f8c41a8fb505051fbe0038d8d05f21fbc47088d5102e0a0c28a863f0c5a3c648f088d0902f03fc41a47ef8c5a3c6407f80070fde22bc4558817106a22ca3f7c62d1e320c7407f80071b1a0b8c2d3821b0fde229c472863f106a23a48db87f90e461f941c482d124aa238c0a792cf0215229e00380ff063a18b478c85a704361fbc45383870ff220d448148a7800e03fc18e862d1e32169c10d87ef0c7e16fc17f8d488fdf23c448583870fde20d448e47ef8a2a16f48ee477b98e6333414c8bc48e4f178c91f47218436055416887271c221c822c2c4ad1e263b2a18ec0ff1b1a0be417181b10c5a0c747f488db0c82043441a82830a2a1b14385875d25f6072c2da91bd0a550c766c681b101fe001c171831d14d61fbc17f8e610fd620d470e8a5e863b06c46c682e301fe0c7449189710436150441a8a8a8a83191c29ac5151e990c7632381b11b1a0b8c07f82ff24021f8c41a8e1d05fe1dec48b40ff800e363417181b1056a3d7c346831d01fe14d42c28923116a086c57685150a82245a2c2cebd0e161c546bd87ef0c8e18542c28e628fdf256c8b38a6a8a6b36647358fbb0a6a245c4d98ebd16e23ac229ac5150e3223247d08ebc81ff0c746c68f5f0d1a1fb415a800705c618b407f85351b32192473589bd0c8e229c459892f12ca1fba453c5150e321b143f788a68a6b14d44b088af05fe19040868aa10e9914d632388f70e163af429a48f79af61b142c285151cba15044b6471f8b7e3dca07fc31d01fe086c6c682b505c61c7c75e47138bc63c7207fc31d1b1a3d7c3468307060a0b0400382e311ee150415a8713043618b433c92b51216206448e88cf0c8e14547db86c50e461c2c168829f029e072c07f8de30a5602d498e48f7863a363418282b5000e0b8c6cc90a31cd6) (ReplayFast.packedGroup 6 0xcba2f5c81521e217ac87e8395078a1b241bb91048bd7205487890fd102a398c81a90f1072a1b2425390470952123c0d7826d21da092473185471a56330c7bc883d0bd621b446250fd9a563de44734815a1e2437c40a503f8c9a15b6317856d0ce120562f39115207e10ec1ca86c98bf230b462c8bd719ae2cdc87e86c9102944561bd8fa981ce110a6f1cf1f1bc60ddc7d48f76a21306342368192a1e7185c914458197b2160466c50f19e2234d286fc4e11a692106270811d08e2210425c50d98292456c618470d966e2f5c5bf870d1805435e66b8c0305563292386c70d0e0d218e2fc8862a1a7488c41e4863a44631644318cc2a15b32dc5f582a9195d415629c8e7aa07f03748b64b719f9a19e40814afd96e22bf2239c46b08e606527e6c67d1f992eee666819f02662eea817c7070daa1b9c6664be785520a9c5f3502b99ae300c811c2a91a154076696902f198940566028cd90552343241ec83d16fd3fa66808cd105522fea77dc5e324e245026f6cefb1bda0bf45044ded9df627026f3d319103133ce6f38ded1add339e6c181908b17162c2c88268996332c467985ed19cd3f6e7c88e2a96db0e2c5b683c69f9744f44a54b49a0aa17d259ecba702212b8659e8ae102d22d227ddc01901453ed67c882dc9f67316459b8165185938561bf8e149edb18b46a94f5586f6142481c4f4d819203545b14c61836612ba582cc610d4d03360668b048aab3db42aa8f0b095e12d44bf81b3246a04fc7aa4837906e311a75ccf4d18d52c0e75c8bf716062e526a1c9d918c3350c3118fda95f72bec0b78b8c83e307dc0f88c60991f001c17d45f9991e17e257ac17302e22bd2431c86318053e96096812717193e860968133177d2bfe2f3843b15fd3de66168bd702d22cda7b6c5551f892d762f3843b16b93d9e1878881841e1eca2aac881214a1552748cb3b18ba05bc5ed488191023a427a6cebd02de3a32440c4dd11013cde0a584b0910322042f38d8117a645b2788c17d0625220678888810cda15540be8f1c9e23192435280071e22133479b4f4b82de2c5a7a2c15f051e008a79bc6490aaa05f427286a5206a2d7278ed13d062522062aa86490d4a22047888007227a30c2788c0071b7922062aa88811b02405a440c4e51102001c2638b5c971f314c598816f17a12d7662c8b371a562e3c5eb488182fa1552122c881035209145ae4d2f9cd634ba2aac4dd0aa93c3e0e181e28aab15542f38d8122da2f4c2574f0582c605c460f4d65871645022aac4af0c92360454885551b1e3c1472e80070d4a35943e383771e1d35962578007095e192435284cb1e222e848d1452f8a5e331a618c4cb1cc5214e6358c3110a6058c6b24f11895e1924352818d027e12c41bb8f4b1e1f132c8d14f05895e19242aa80070d4a36f62659034991f03446474d6382d205ac5914d278da60632581c16f16052fb6093813317d9301e6038beb0bda2fea297cc890a5e32ea3bfc77f1a4d309664c8c8d05522fa258acbf517d20a9c5f64aff898e398a41ed015166d155626e85e71b0211142578dbd091e2f4c2648d630aaa239c7358fe3184a339467f82c9162a2bfc469883d11a915562648d810aaa36f45858ff3014a005c187818d029604822aacdbd0bce13fc2578d81000e11145e984c71fc6342c6788c2d1a560b242aa4ee98cda398a768cc5919e2059c6164ebd962e2cec2f68b309d1b3a345db4dbd9b7a3a4626e84ae9d1b2f6c2f68bd090c7049c59b886316fd39a60fd8e509b7b3fec6de4e639a56330c2f68d36888b0dec2224dbd9b7a13745e984c90bce10ec5c988e71a5536f626e8007038e0dfc32486a50b2e0c1c338861d1b4b38ac17d406381b6018a6b2cbb70bda2f6a656cc5317a2058c6134c83990630f24dec9bd18b12e4e5eb8c5902c630b2429cc3118d6058c5e842498492214c5c98cb499072edc0b18c1698d7369461e4c679f220eca5c5c38f1ac92c2e5858b8b163e059460e4b8b82ce2e2a605cc0b0f652fe601b8bf898c7398c59e4a79a1522e9c53c4c158452008a5c9c25119052e3e0b788e6968b00dc5a24245910209140d44b7786ee0c6a596c071165912d6035806709692cb603684b495fb319c6358c6303f232b2579cb2d203a2dda4deced11726059457947b382960b0a006c7b3001a26f457e8b8e981701c481f4b9f8422201a5c5c17316012c2e6228b0b02da302a57ccaf902de2e2a050c0a11b792c5648982e911ad0926124885292972c544a58b9e962b30540b9817115e5252e58a8b0a8253252c09448e78bce239c84c840b11c50d4e1b883529cc705bc5704d7da1be0652687c01d03d50d7e0968e50848b0d941af8d0e845b08b4122901c9a3704fc86f4aff850627ac57f89de9a2b08245cbcf770c552c2678f837f1af92bbe013802b004a2bba573cae716112d7668d83591a292d1601d8b4482532d745c28129172d319e6358c6695cf03445734b0995ce03540668b0895d3009c014802515d1397627290489c3b16449744d9380fa321a6bec573041a483a440c0d303421bac37686c11a4222023bfc0d10efd34be2f08f3a9a4f349c3bf494b825a252a693c0d51b2531ae0fe81f503f62dc46354d1d83a200840de902290c701dc6de8b410dd209dc4314c6798ce2dc60f690ad16e1319e0fb81ff18cd30ee020820300e5)) (q (ReplayFast.packedGroup 6 0x1847fd84cb0952129c22b828505023c4c8e4880705c200fc5ed406180c203fc265864d060a0964978846308da11a413086670a7e366c86b4261861212a432684a71f9a018c884425981fe0c1441a85e480c3448c03080ff0952129c184828b1cee0a2412c4061800e03fc25484a700160b8c184806109c20a944478f1304c10a96254864d094e3c0c0a791090c5e018a130ca95077e292c40f879680c303fc18482610c5e4634254864d094e018c030862684c303fc25384a906124634789864d00160b8c62b8ad708e21f740a79109100e098485585a110fe14542a284ed0549151654a83bf0a8a280a3eec4bd1c221f6c3428a95077e2172305c5b30c1510ae215858f1d5d15ee1e4860c8a57382c34244ed89da3c9c5268ea912a113b62bd85ab15da25c207fd12301fd11562d584ec854b3c9c4ed40ff854a129c326845501fd13b610c91d2854b03fc2d98eb51d9a323c3268ffb0952129c171848f054a1f7430786091d3e100c21a886d0a5613b441982bf0f8e3e7c0048249105520ce338861d109914ae27688b10a5623d2152c0ff0b663ad464782a51ff61f7430786091d3e10d440b886d10661874335884d909a04345ea484d9e2238aa419c007095219342538671057e1f1c7cf8009049220ca40bc56d20e51f762b380fe8adb0c0c42642a58c9a03fc25382a508ab186431785af0fba42ec2b642a581fe193425382a50c1e10d4019862f0ce21f1c009838e854b0b8c07f800708aa272c766848f0cda0a9440b49cb9d9a22ec29588fe88ab3fec494897508aa13445168aeb22aa272a22ac929091e3b3469e8a52854b34f443040ff854a11547dc82a50016001c49084d1091e03fa22ac00700160b8c2478a95145216a434187d70e6e3f5422742a5854a3fec7dc80070016123c490810d09962f5469e84e114950a96003800b05c6123c54a8fd512e235743eb87370e1e115419282a5039616dc7ce47dd806618bc74e8f771f1515163cb8e111ad6254c6c28a448a5716ac79344ed93fe13b21dfca03060226ea130c807228e42ac2f2400b979a002c7af425b8fba2efa005c5e700162f340038bf90cf209843458dbb0d1a132412d8de2875f44f4693425b88d211ac2318e150a5617742a283af04b60efa295c2111c2a194c5cb852a97a317748e14b7197a2334414c8c7884c334d42648bcd000e2dc4005868d0cf2179c5fc825d04c23a2c34583af18463c7a5c4cb8918b5308e00585e71c2a3864329852b08ca34525b8cbcd0d16002c1848195221211cc2338b70980f04fc0ca46cda2221b346eb4063807a018a5fdd13d17252fe683281b109712f6e5bf8d231a560f543864bcd80160c14978846d1797132c8154bbba046335a5c4cbd902de2ce25c1c4cb17252596265922292b325640b7896480c31934254806096f3168c895905e96e718b425c4b6f8d1a4a225adcb6f048e092c5ad4b3b97a22de498a8bfa95a72fac40ac2a9196d002e005881502922b4c8ad433986b60ce257ecbc7164e05a4611480f901e2eda2c6c58d0b320f2a429c8ff11f6404c469481580162b4c8ad814b06251f760b78b1c8d873d2c5db4145989a0f446274025841a3dda005cad3004a002c1bd84b90296441c18940cd96763172012c81515a6002c22b901d004a301c01b90db028a3b847468027024a1c1c36d86d5019a441c183818306ae2bf43588f4d1fd103367468c6b10a61b9c01387dd01a2067a012d01d1d7a00940058c07006e2b4c22b8ffb1d1a049438386db16e6441c183818306ae2bf406686c296e7115c6038e8d0e0e1b543738ebd212e31aa5aec6d31dc2065a13dc70704f61b6a59dcb3b17b6373c5c14b29965205bc5e54b2b979a05bc59547dd997a331c06983690d621f740f98c692192322257fc127033d2b4e005886d800e132a431c0f1153d189e74483f8803f189c00f48418b6e46c240ac46d20391e460ae8f448eff13746a1442b8baa10aa1cfc5a7073d1b262d1855a8a3304b45c4438d871a49721f6c5d50a310e3e10581d080c30dec03043378b8e1e42097c0cb066d00d659c823118fd002e00587ed0016052c01a800b025e00f425387c7000e03743368c30865f4a9c770412f80160c1c097800b02960cbc0978ee9001504be097918f221108de0ca918d01f6008a097c00b02960dec25c866b0cca4424097819508ce3f345698102825f061c4314035a2b612e41bd8e6280173fec01a86d3001500d601a838f001643c42f3812f21b2179c878800b006a1dfc097c37b207212e40a486c8806b002c369884100160e3c06f84a9094e00d461890ed19ae342c1538ca4806b210400590f10952129c2f386591eaa0f4c2709079032e0fb423881ed046e00d45eb8cd719862dfc691812f1a2d1dfe5c9877f18b22eec37386cb008a34ac5eb8cd719863e8440a802703f61024728484180161b4c8789108902b30b48048b7e806b00ec01a8b72825f04bc0638f7e871f19e4005800721b60c4c0a484b906f60ddc7c880a31fee468c1c785b90b3d1b262708841031d05160a2913e8d0f00ec5fc400b9ff6002a2f5d2610d0d104e45b901311510cbe8ad8e628017437c40a90f11ebe0cbc0058aff22b605245ae400b878a0ddc25c8149027e3fd462c8d2b19ae330c59b8c2d1806104c0fd800a865f12a425385eb21e20c4c0c1817f207e) (ReplayFast.packedGroup 6 0x89c14781c88b33022c16681050b32052c332866b0cc6018c05e90648b33022c166810510ca022c16681050b32064c05e90650961219609f92630361213e1448e651505022e166808b060a001c4ff869f899633ba045c2cd020a001c2cc8191032604fc0908da901b6022c00b80fd1c5602fc14386d30d3e17de26589bc8b33346c80a42cd820a0b342c9c66d06250b3608282cd0296199433582bf0cc600242fb80b705c21fb44278191209e164c2cc83f6909f02dc30780070996398c7708c33121d198e0c98c8b032917de082848f0c1e17dc0c88117203a295c53f8a3b0c7e35ac79a845e8bef183c0a7901d14ae29fc51d863f097a4a8c3bb91870ed23dd453942cd820a0c4a0e3cc7f20be1f446bd82cd05a2086c5f94105895e04143368149035e0c2c15f82e10a52071c1df860f109e1f1c00485f70baa438a294c8651f89071e08282bf0616001c183866b0cda071c5488ba106f614a40be8b7d05ba0b6c53c859d0cc52df61bd82e518622152294cb7d215207442944b7d85ca32c442a4b6d8496094464240b39b8602ca541c5d501fe16544dc86108b2b163c2ca860684fb09f45be492f86fe071a438c6230ce1198e3148ed2820b12bc082800725e117de02082670cc50416438810487f72fd466782ab19310fce0258e44820b12bc2fb83f3061a06bc0be81830302052454182dd05b62cf42cb859d0c4618a4082892f07f52a0e0038b6d099a0b945414b6d800e071c5d084cb06e22db2541ccdb19920aa45f745f787e605f40a4848f150617dc27385551cd63f8c66991771c9e0b943f74a8390ca139a4d5ccdd10fb332c1548bf087e70fcc438c37b038d2196247855509ca3a947358cd290ab29fc52b8a7d150627c2415c15513ed041633881c715221874769810487e70fcc40ec86d095d0fce67083f309ce0c240c18efb06e2071a1f9cffb19c20fcc273466390e2219443e8855103a20aa1f9c17d07e63384184818319f233ac25786630c1e398c53f890f13560c0c3334ceb99d63dbc0e34cf98612176c675cceb04ea07a2675c2491ef223121f9cce109ce060c1f980df02923fdc1c583fb04ea0b821f9cce109ce060c1f98ff717422db2670c4e50aaa0c242478e6b19a63a941df903099a7295c51d8a730c860cd43994cd1893628d2443c887061d2ffe5ff8d070552334a5cec51917be2e72049c2290125324624d913a98f301bc033844295e32bc46064c6b961a13ac5984c45a082316a18dc3750635308603c807d15c52da603e930c9617175487048d999e22364661485d8bfe2172058c0b11a69222e09d851b19f120f648989151f062402058c83d01620fd60038ff4816320f4058888b1c7e139c1e98b690da6062c1fa8b0b122a0c0c4624b699da2244c63c8c209117222c3698b0b122a235c273818b017a33441fa488b85ca31146758135183a2da406281a70dce1b2c80483d309cd02c60c4883d030e222c85484e707a627fc6758c4517de2da466d8135018a0ab415481a71922332437382050d96078c12180b093ff31ac63c89129117061c1728ceb188a2fbc5b48cdb026a03140d386e70dd61b2c3b8888b19c226c412180b113fe0f4c8bf913d231e3dc470e91a304d931ae17a8c6a99af4a4c4d74c2199d6311409a8c4516d2031466b4bf392d20bfc49d43f587d60fd467f8c211a062fcc67d84590c29335e60e8b691b263112510c2b11441334618088c4991f14844fa4c87826a2ffa34fc913122a22c446b869f121d31fe4b3821b13ea2a1453e87bb8b7e1eea63cc2f3116131ae4b382f112250b9617282f31d290b964b382e513e9317e0718c5e97fb2ff40cf483d862220f4187813d041e36a4090801d03a231f46788c6385362f5a41ecd35107a063427383eb1df9317e8aa8f91205131767c1931a913734c460184591a452176301885c907b20f40c38d34907b407c69a84e703120f4c44d839518ba252c41e4c5da31e3bf244dcefd18ba139c1e98189113634c46018d2308b21c3262ecaed1df9308e22c827a97fb04d40938bfc8143032c0504c1586023742473c8df05ca22e22bdc8e70af51076211841d0f8d05c662c817117ad2fe696988da97c34b4c178893e97b74b941574bd585fe22a25e6c2ed115d2f162d185a711712eb649482f311752e5e0628c86969f055c5374af9892229c2576c0e3202d2bae111911e86470dd41b7832284d707841354ad7a55e2a5a4ffcb1f1bae2da2313c8df0c4e249232ec6351bbe19724e5c5bf252125466ec866e886b10d42178072926707e47bd488f818a364a42ec0e3235114fe29f89269067270c17e8a0a87fb1b4c0539155010e0ff22c6c833055d0f262c683c92385213657c8be0906724cc46d481f985e2ce40b48bd88fbb318c5a7479796222eb40b78c368ccf2f1461081691649189e80989288af7426447541f583fa07d40f78c5e8a8b16dc85343cf8b6616741148e1d079e10d40514105820a2a0460a8e2a8a7f055c47044ed8bae4aca238c35b06c234421dfc37f06f6183a12cc5b30af503fe01e804307f10186003806101fe12a42538258854b348c8288ca484c30f243034259860a0a2c73b8c3b007e132c86b4061800e448c07f806100160c247fd84cb04b21b4c91189231f72248212cc4e109960f4c25391090c4e44f481e839521a5018607f84a70276))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414c3ec879308ba075c4bd445d93d2279c26e878a881b20c4206845d03ae268222ec21d05fa1d12206c4dd03ae3e244c984dd1f12075c2d1855505de06cc2888403081a1a143ec87d10f3635ec2f78549133e05543d1440d9346094c530421f820a093426e821f1062075c7c48283081a075c26e8f8913263e24141845d066a168c28a85252592420482945259306208453d824f1a1911764ee88ab12f110364ed84099b22260210fc105049a0bbc72f89d90bc218cc10f84930811094e12992830e311026177899505fa361a10fc2ef0b46149434140ad866a171c3218515071247c43bc87770e9e1e4c3b483db07ae10343df845d08c217a4204854b2296457c90486cf043e02b2441d10b1fda220c22743b385d63d3a126c24d12c627b453882ef14d60ecc51c838902aa3eb24b1c963146e172c4f582ff0c821a743f18e0723e1258e4b189e714660bbc29549638b46213470689d490f3191c292487382ce316a126c24d10e6282c529815525dd21ce32384e50882277a2f5c2ef0c8e124a292c7d11c6a42243eb44e585fe1482249c1550d5a47c222aca4d14a2168c08684950bd50ec618192a285cb0bec187424d81160bd41268a4d257e276a126c5a320be1f4469f824d251e2782126c64702aa26320d1c64b0c5e3df42ab8525106a3dac1058d1c820b041494d807f020a23d417283b11d4a21cc12681a312190ec63de890f1226168c70688f485cb01fc47a810505ca0ec44868ea5034621ca1d8c24d02090b961fa807f121e244c2d188f505ca3c9a0d1c515264904e675186171c66174c33d8e9f24fe0a1c1be89a907be10f42cf83b50442151203fc3f5020a01fc1d881a314ee04e422a810514b628fc7198d91092626ba0d1c9ff034511562728e32834704140d183b100fe1a143e88e351c6606b422a849395d606247f343b1820a01fc126c64f1d4506b60d689e2811726746b5407f9fea0414324907100fe29f451d8d6b1c221f6c7f2896280ff04143249071142a022c52d8879147e29dc2e08d6b0712190c19a87790eee1ccc53d874f0f261da424983d7081a27cc3df84610bd207cc8a592090d9e01fc12680ac811728542d181050c92022c6cc83b10a8e2886317866e942b04142ecc5d921450ec64fa83b121023d8a4fac9e31c221f6c7b149e3897625a62c189ca874f1a0c3e88e3502aa12fc2c383a68a2f145c3db478b9f124a7414144818f1617ba09cc10505ca25a452d89f502aa04e443986470d5a2f4c240496985ca068e26586850fae25a44f18647034525a6172868502aa3f3c3e8410587ea041241ec5db23390416082883c838f1ab42604105838e3c040828a8512d216ac7b18a5d13e3191c84549cb8c8e449a4cece1124a5263617a8683224e48cc3e8496785f22cca4a4c56700660e3c33a4481890228fa134c5cd056104161fa89f1038e27fc4a485b312ce09a452d85ab1e4a14ac3e88a2f1a7e0e2c762899d0b9a1a6c8ac8105005a21ca134c1c713e2259c4c682230bae2bac1438dc704d21b4c27390c9209926360e389f112ce252431f89ff0cfa26340a792e10fa23c944d785cd1c1237e41c183890fca28fc3b484211d0208a44e589f7899648624e5c6d321ee063496f81171ff926366bc87d11e4a335a4b3c9671f06255a4a4c1c713e213344a4898d0446175c57582871b8e09a436984e72192330459a823118f526364c68a5b142a325c4ce498d93fe272c2e689af1dfe26324a4c9671dfe25224e5c63f139527c61fa89f114ae296c2df85a305ea37d24f8d0e71f0629f24e5ce4b144126c61b49196838f0fd40e34337866a0cda4a5c6ad09790ec64ce8ec714a9003e05e800f09d9071e0e389f713c63e0c4fa41c7838e0ec454241c79aae297417781c71fea47cc4d888d78bae0a1c871484f8a9237fa0e3c84f13ee2a1453f82ef038d213e42789f113c627d494787e310cb1ad448f484f909e355c53e484f8762213632085bf0d360bbc35d482b857e02f4389830b0cc5071e41581c687671f4482f43b185fe323a043c0a90146317c1d983b10b66021c1e34455a24a296c4ce895714aa11547f2408b811612ba3eecbf71d7514a60ba8d68811714a4003808b1079058e5e18c4702c6307a082c63f0c7a2952045c08b020a001c2658ffb172519de00c8dc304d9199633b8c3c8117022c3ee89151202213433288d70cfa139c7c189132122353c16b8e810991199642687dd122a240431f8805029e041433288c51b020a1c539484d8fba2404487886512291f760458189020a2a446c084e707a6213c8528187000e29cc2658fcb060a44f40948c490fba21344e58a2321c9213e0a7884f097a38443ed9237000e2a1242ac2ef20bd213e42a886d0116139c8528d81030e06240a78105000e3b844a58c490fba213442782431b8e0c1409489cb1bae288e06186cb0dce069c1548c3e93970aa458c484f909e288a42ac14f000e0b9442a884f9396213a539c313077e1f1a432c14f1395213e52d85a31c6d199692a8d5b1829022e7e2808a8b3313248d289bc87c33f64617416f965e2f3c0b78c50859b1b0c61e417182e233c2045c08b0ace1662147cd7d0325022e1668105231a001c0458599050e186495d884f027e052c0c88195061e0a3c301866513620b5c1f0466589a23422147c08b0b3217542d78606844f) (ReplayFast.packedGroup 6 0x13747c4828303ae27746b9897882b303fc0568105043a05644f08a0513da35ac3bc87770e6e0b3c42b8a08859f44a484889d305c63a74019832503960e844a2415981fe02b4003815913aa42344f44159820a02b407f821d000e49b44ed89dd02b21314086850882b316c44e28d450eee18c40ac421d81fe02b4082821d059e278450489ed1ad61ddc39b876123710b3e08280ad01fe08741d88ec0843b44a410e89e113a627b46b587790e8e1d3c6c5885f064a0e4210ec21d059d0e4619a8a871e3d08762df9129071238244e38d6b043a1de2167c5bf2252275415889c484a7169c13b8219047904261c485c1043a271a07fc0ad020a03fc08484dd000e38cc5dc41098aaa04244ec863302aa15048f8410989ba3e240eb81b313b214346f48633098a0b8c0aa81090d5a45ca084c98904a6283a07fc0ad020a001c07f8109059e001c1c884930b9605548f885290a830b9c35645298c6a09a495282ae87230424167800703660e442a08e128a13125493d8aa31ff62b321c8d013055d0b3e284800701ff2d3c167839105ce03fa284c0070a121c7c0aa91f11c2221443f4929712b91426003871f092734e451a439192e6055442891f084d3184c31a8a190b12257210ec40707390426084821d134e001c1c889c0843b001c10e8d6b02aa0b9c356863504d108760038d39132d0426084821d225237dc17182cf08c305548f8877d1cc21e8a167c2cf1471087610e82e702aa001c8b083da859f0e445284109859e44a46fb82e302aa34e408442cf85ce0b3c2e68301043a124c7c084608927473450642cf82aa0c0410e82ce872318e49334269934618fc4a541c782aa0e1c0e3917082130c0410e8f95059e28d207fc639092502b608280ad12fe042407f80ad020a09a48d389d109b606cc967894324c603ec42190451c4248ec3e54269821203fc08280ad1416261413489eb07220a0c28a89eb0b9a18fc1818f528723107c2e6863f09b6176c78a83310606195c5038e231ec109a64f58a0b130a09a44e840ff815a04144bf80fe84d7311c5918165183d03fe08480ad020a03fc0d9850915ae0e448d380bd09b6133c8aa82ff0a950886110826a8a1306cc8d384cf017a136c28684ad051d0e4e95c8529106d0e4605e84db1c720e441c981b3259e411411b44e583663b3c147445da2162f02206cb3719e205d45eb40ff81fe04242b28ad702aa11742e689e508190ace54b8a8f0a922a5207fc105015a042426d866301fe10a420f84cf0aca13942b1821d0c8a07641598ef919490ace28484ad0d060acc088801d002e07ac6088c3702ca029458842b39da226f41718ff322f20aca341d04515da043c0f587968acb0bfc41940ff820a02b408481b30cc603fc27245638a422a3a07fc4db0a1e133c28884ab01fe158c2f580b722fa00bc0c7456385fa136c28884ab01fe053c412878d127a1c9478a8c9322fa1c0c2dd80ab0f8e16d480243418bb60d042b191f883bb192c2b281dd21a1198e2ed864b23da136c0d986570852107c21287c7099e143427290070aca0c3c1718eb10e461cdc38788831d6239843f58e268caf136c0d985db0c9647b42878511099e12ac75385eb8f8e0b922a5c1951b523122272c4e51385042608280ad12fe02b40848105089f109c26d81b30d6608fc26742ef884e136c0d9851101fe3bbc6ec8a82847f0fb46208b7b0da62d7a084c23f0212019650282ef02aa0194168821b12e1042611f8105015a136c0d985eb0cae469c4c3854b083e0f4c1ca85a30d061f5c39b87d90f361bf42e18849108a1444247844d089e04244a2821904ee0e7c41d85f503f20d9492891968caf152c4e985a30d061f4471a8657259e053c8d546578b461a0c3ec86fd13a6261c8d989448bd70bbc2f588550fa235ec75889a7259e227c4b045eb90f221522f4c13d209d0ece2888675226a0c4a11fc0ad020a08fc6ab83b31302469c4e6893f05ee3ef21d9c9e70c8e06cc26d85cd06063e5434e8d490fca1f8c4e687371c0e1ad420f84bb0a2215e424792030d0508fe08280ad109a08fc6f5830312f6469c96789fd138d08fe0d985bf09b60ecc11f452b8bb6192c8f681b309b60c3c18882a3058219ac33184ab00c514962018b78876721cc94843b18c6a18fc4f440ad820a02b432b80ad020a0ec417d925a876314ac1d98a0b13d618fc4c283b113bd0ece29583b31386149452943b3876628dc4d283890e360bac4af43b38c7e0ecc8f88e110fd20bfc83143b393320ecc6a6452b820a02b429585e913c235ac70887db1fca25122f4cf8313aa23dc49c452b85de14ac0aa85e9134e28e42e78389038e3d1c2f58a1c838f184c0e345eb88622dec53285150d1216ac4b045e98bd621e475989548a570bbc2958f831322087418087448a970bdc4a244618c7e35344c4445da02626fa206d01314d90f6e0ab8a2a849b18d47f8421f9336404c4cb40ad820a093426e821f015a27ac4ef8a030b820e2420689850d563e2431986490506281c19a92c90f1e1e547038e670eda13041ed8461029e02ac08b8196881b13747c488a6815b02b452591f10efa39848ae81d7137502b60eb84dd10623e240568a6d134a103453140ad815a1174292c15523e239b43c6445d949e2914206c1551d0902b64cc882f015a26d210fc105049a087c20689e71062)) (q (ReplayFast.packedGroup 6 0x3eba0e6c105015a00b40e58fb108321f643eb8e110f3607348db8a8a839b041401684db036646340e684030852107c21287c701520c4c13985751ffe140c0ac41cd8caa0414056802d0396000426d81b3231a0f4c77785110a1e0a3c2558ffb099e02ec05b83950f8e01cc18981ed040608241398ee516e22c0c3ee8b87030a13040948c250afe00e44d88df08397136c0d981cb083e4554267821c8397176c26d918d1dde14442878115051e133c05d80b70da63c5474b8b03068e07740ae8022834b190c31c8a8c83472244320869d1c4e26844cf8f39134502661e98fb10fb21e4c04c8a6b134e29bc94e8a6481333ec43eb8099236e26da04ccfb10fae46dc54580991519054e2d182f50349054653783db1345041e26d81b3231a1e0405e8893230a07840af8237068e2b7a02fc5a3005a017c31c92aa8133168c34087d70ec218e45c885c30b461a043eb870f0fb21e6c38186fd0fa23e0c31c854f0a9a041c17b821904ee094c8d985f5013210543a986cb21ca095c12a82a7131a05a415041078e1e18e4413882305ea0aec4c692570a2e041c14f8153039d017e2d183d300be170c7c18899113a25cc17a891f0c8e086413b8b790fb21f5c3e89257131a145c6f886fd02a605441b491bb24a21abc81d405f9f062702016c02d020a075c08280ad005a13744188b0503461374582815f106206cc0e5805f0a21072e0d984dd1c6610cc89b9235051e06c409e8312834713740d9927700bf346c62b9235254e0c4a016c0ad020a00b40d1805f039a072c54a41cd94e2294c1c489750a6a28b415e89751ad607343bb405f815a068c082805f03974a94267878103662bac96686d31e6630cc0c489bc80bf00b40d181cb146e29a402f900d14d9017e6b587771f6e017c53141cb805a49b40e541cd8e1e1cdc17885b70c5e2ed47ef41cb8c7e3b0452541a3805a04140d18a711386072c5298d6b0ef20e244528975043207345168dfb057b0af454b41cd8b5a1f2c90484032419072e54a8a53138629c41c48d6b0ef21ddc387837912ea169c10c9209151e0af47f68a97056a20d20d1c02d020a068c51b89a5039a257c18181cb0b5a286c2188b7b1dae4a8a0e6ca69146e26944af85a70606072e1c48d6b25461de43098aa68347041401681a32542280431f92a11332072c25d8e110fd238920e5c63f0b060e1c50885b3086204340e5927b149d072e84d81ca834700b49508a01005a4a844cc8a4b12a60bac0d18a4b0c7e293c7048f85070e1bdc3ae87a7039a28420e5c4091489068e31f8e091f0a0e1c37b87a71422048e41d81cb073d00b601681050346048c6b58e110fb6106495283a19aba4be44a64123836628e409189551aba1f5c1d08a510c7225546ae87d70b560aec8d78455931a4bf455543a19f6e017c52341a3811600b41d0894f1aba1f5c38781a3243e28d20d1c94f1aba1f5c02f8fb7146100b6082802d0346115451c88f712c1115617a84551ad63ef43bb8e110e6e1f6c6ae894d105237ec42b897288ab25546ae87d70e6e115442b8a5088ab21840d987151f6e2dec52341a3834628e494a8a6a8347068c6b58e1108331f6c6ae8f630b4625c20d1ca4d05ea168c7b187d708aa3edc0d18a46881317341818fb71bc900b61d0808b0059093697c8d5d128d00b64c885cd081228cc4a78d5d0fa234fc20c8a0d005a28d4181824c805b00b476c8a30883335743ec8747043216ac04d87cf143e14542018b7b146110264c883db8fbe247a0e5c1cb23ed0e8631f82f5155d0e4621885b307990de6178897485d70bc44a942bda216125476141cd8b6e169c42c885b072a086441d839f04ee072c0e685470a9a17d42939251232e0c9424e41c7814e02a4369801700ce1f120b7c2f112bd048e52982f312a903ee2ee826c815b03fc94d81c701fe02b408282bd01f605bc4f640fb820a02b407f81c7057a048c49c89c705d616c42ea9249258a09cc213809b0b5a136c0d980fb0a2225ec7fd85cd0432043417891ad15320e1c83742eb93ce24e415e89c70136001c07d897b059e02a41c38a9d1b1a0b8c6dc42bd89b606cc796416f93a6251400380fb1412261c10c816f140a4b1408682f104e646d437f91ac82df001c50491bb021a1bec39b91b48247041405680ff024603ee2f180bd09b619e40d992cf24c60a3c68d80fb027a14345b7830e8247041405680ff038e136c1e981b3000e3cb417585e7084e16c42ea92c51d56144492482cf05120de41bf90fb091e3fec812812302de0e1c0868ec282df2bbc41c89cf021a2ef40b78bc90e020af420c42eb89b606cc7968007059e02a41758981139a24fc1c38d450b9a086404d85ad1536374a175c0a9000e0bac72089cf092a04345ec8ffb1a650bae2df82b11269071e07f929b01fe02b408284db03663cb41d084270b6249fc288848f038e0f6c4349172838f001c0ab839112ba268c50c82eb0b5a071a1d0c3a1000e2ee21d0c4db03663cb400383a102ae10221edc00707b510264b98d9514550e8626d81b31e5a16fc7b9800702ae25746ca8a188723055431f854109790b3e25a906a843b14340acd223214a3eca07fc10501fe056426e81d71f120a0c10e8e3313b610244f3421d89ba3e2414181d71062087416789e91ae625ea167c643066a35ac3998779092a1e4c4468982843b) (ReplayFast.packedGroup 6 0x16fc10e9296834b021427489611e0209544f6821b02aa0b44391873725ee35d20b7c1cb024601940d2816f03ba074c31a823f047639cc4f5423b810a0194091816f034a072c0ee81d30c6a211c7c989a50b9a1a6c10ec7e50fc61cdc703823a83a729b40e988470d76389c4d141dd92ba257c31a8d511c9605542e68939108e24b20e9ca6d13d216ac1d341cb810a019427481cb010a048c03281a503a618d47ee8e051921074e53682af038f190470241a5810a13a497b81ca83470b8c6c64123843a01940918f0104aa02140d1863908a6074a0d1ca090e2225ca091c08500ca068c091808500ca13a40d281dd152d048e95d85470246394c3e1875f1ff1048e54b89731aba048c3eb41a5892e072a0d1c065010a068c27484af1e02069412a84970c722b3c587845313a506965158a0912e6095422841a3810a13a403281cd038e095c24b84cd166e068c04d8a2d0d0a1f443ed8e350d6e069425e425794563ef454b425585ce35b2129c6351f0a3a0a11fc2f10e4107860f083b10c6a43a429041e18d361f943f187371c0e078411dc49b097a47bc82b41e193d240444d141d389d24bdc5048639021a3b0c2c1829c839712bc4094095892e197a032c09500ca10842ea81e080cb019411d800703963ee453441cb800e08ec032816f039639344af92b513d5072e04a8085000e0e2c27481d31d8a1e046e38f990396132c089830917f6488a0e9c0650476001c11f895f134a169c13b821903a509366558c6505322eca0e9c6410606371467981d303b2151c41e8a62847f019411d800702de393211dc065043b021431f8f850eba3fe20d2c16509e102560328085034a025400384e9099a05bc10e82fb19e108762ea8847038e08744c59241125908760b785cd043a251c50d86410965087677f895f0b5a026c6e6840303c316bc11d4095800e021403281a509d2133404a82fb039e33c204ac1c7108e3e0c27484cd1a162cdc04a809b0562173449841c7a2fe3fdc0e3416f85ea05ba0e7c2f105ce0bd44a141a5800e01940d281cf14d23bfc50b41cf810a073c4af89d71435073e7c7824c834b021403281a51f06289c6a281230eed0696042928f0fca048e39b8ff8812b0c0c4c74065810a13a400380650c3202547668e8105163e444fb4095812a29c44b08a1d074216ac1c3809b0fb21d1c09183a4812b073404a8975145a16b404d8d450ef21d1c7f08123864a3a7204ac3a10fa238d40d184bb0b5625a2032c007039a021427481a5012a0194538886f12c229ac6ae87d90fa21bf43cd8d7b0246269c0e589ad13d9072e2f1838b1c7e371c4498f311d8a0a0431487911a820d1c1a08727111647e2032c1cb000e07340f081cf00c90786505871112e9073e2d189f48397001c10e8007039a13a40e584cb255211720e5c1cf0b4e072a04ac38b000e073417d809514e225845358d5d0fb21bf43cd812303c2269a04ac007012a087654a89710b56072a04ac00705f60e2c04a81e18b6e3b1204ac085000e073c0e684e9099607744e18af91ff21d8c3ae87370dfa38d43c28253097a02540b284ef0b6e100c8d841dd8eca10620e7c00712ea168c0e5c4191c22278a0d2c007010a073c0e581cd09d2133455f81a5129a28a451685a71395072e04280070396073e538896114d628742d183a1013610441d187d8839b0bd41bc41cb85c602142748007099a06944a68a29145a169c56889ca834b068c6a289d71c22106454a41a392ea3ef44a64153884208fa0a8ce77061902ee05d82f90159041e05391fb0151021608280bb015a06cc00382f90f3a4aa404282cf072502ee082802d12fe000204cc5d50da631041fe405f8a2a17243e74001805a02b40828001089e06cc26d805f234e026493b405f80be136c3208107134a02ec4dd41078c821734181869d158e3d4205dd28f15aa3d4202fc44f00be2a5c0d984db057602ec3c08dc7234e178c083809924c628b41fe897505661444956809b21aa2c6a05dc9c300be2a5c15d844f152a29c431c837912ea09dc05d8ac115720c1455940bb85761d3202fc4db0cfa113c4ba8a950b4e017c05e8dc7234e4b3c083882b013213941398a2d029e2a3c33a8403235616f42a390b50be5017e538864712ea270c13b80bb151e145402f848f221649d202fc4db0366463402f40bb8c9614ac885862f106a476c44b40b780420d4202fc2a307650006082802d089e017c00080b71a0a0aba05bc105005a113c02f8001016e041405690530fa234fc3eb85bf0366136c17a80bb0346371c04c82730a4a144205dd0530fae1c3c08280ad020e487c0a840b7820a00b42278f8300bd02660d984db259e346c9314001820a02b4016844f039619047c1800114be171438e40018b46000443287a8800316fc082802d09b606cc8c68001080610a421285f50f8e16d2000c105015a00b40e586550002136c0d9918d07a63bbc288850f051e12ac7fd80bb016e133c3e38e97072a0c4c0f68203041209cc7728b711ade2c0c5c38369030a04a46128039232d017e0e6805f14d6054c537405f839a04140d982f51f621f4402f82af057618e490a857708a9017e0e6802d020a168c02f81a501324b3c0a7898c80bf00b40568105020e017a0e6c105005a136c0e682ef051610aa0e6c0ad020a00b40e581cd14ca29ac28a891f0c8a))) (q (q (ReplayFast.packedGroup 6 0xa24016818d023a10d41458073032611f46c1811f22120c3c17d8a811c0605bc83a809282df19f42d991990bfa0e041e08b9281ef019c135401d862600740c181410da6207a00ec3130bce00747fb80f70282070207bc01d062606cc264409799762d8c65c83d1182d007600e8f5f005a0c4c00e85b1012e4b042eb82ef09d9025e18981af003a16c407b816f12ce050486480410356179c1bc843503da207c01691230282060457e80ff101e025c495416f85e20eec1bc40f7803a3d7c189814101ee207c0168313003a03dc0cb8967061a1a2c33c845721ee0eec1e08293009234646928b81185e0f4469640978552025a07bc3130302050408686be81330acc1df8b72803b0c4c00e8183074234d2012cc73196a08c4592401d861a0c4c0d7802501320c4c0d58025003a0e842f381c0803b0c34088801d01ee16446d2401d822200743c0816e83830bdc60c409985e20bec7c8867d1502021c2e881ea803b044400e834703c500961d0802d004a13840cb8d8301323de2012c3a1004a08540cb8d83091900960168313061a0e840d981af0356179c10a9079032e047c17d867d15023f6c7fb8f9121ee380c04385b3004a01d40e085fb078e35c40f6824904fa33020e0c1c10c1d085618983a10302435a0e0c2150869009630e802503820c7430743a58366193403087b9091219d40218f3c87472d1c1548b66812f0e8c04b8231261a2d0a1d1cad916d22bda1d0c313072706cc26543798c1a183c2e8929e86a3360c581434792de07aa167d05b059d0d06015802918ed079629c81e4860730041558ca280cf0454089806722010b3e24382b30c5234ea08dc64d023508a616d862305ba08a471f9079032e0b3c05f42f78cce0f0c57081fb16d24c3403b8b0085eb411c1e68e6f1c550bc67c88e74810719f430f808285df194c93591ed0ac214c2175d22d14490b9e33e921c85bf3f341e4429d8a320a72165c31705950b468c1822304ce03ec6da42cfa1522e9c011875113f50af624280431f810ace30b861b090d0ac623d847502050a8e1b3835b1a3d0a867d587b2853b2f7c5ce812b170909a6369819484af3cc4146425583d607a400c8069017d094e19f8806847f0dec88341e185e20b9c98181e084770bc44954083810641147e0811f02c1087625484a700e5078617882e704aa38ec4a040938126008a0eec2e705e224ec5f0840b126d07060e0854483a7369c24441cb840a370a0d2c4eb0c29037e13380df21ee3e4433b41a3904a0d3c1b78dc1079105ce1578d0525e5048e15781231329046e08a81131ff6046a0b4c367093d054e1b7844282733eac170410f81c2319a083c4cb237e2c7c0b48c1c81ff2efc60d8169163903d660f8d63178502ee1b78536810b10443544065881629d4279402d805a03d4042807f017637dc03280ff0b62354c30e82df03660c44954828b0725021607a802d021e13a42d8808500ca001c3de8e6b1d4645dc30b82e3248e04e40838a3513d211844d141078f7a041c2748123a40e34f2087c085005a001c08781231e0227a2091c02d000e02140878a6f005a001c04282e700ca28d42e58f5b12b9043e016800700ca13a427384e9095e126c69940f5834a00b4003808500ca03d451a8d6b0eee043c7358fb714c1043e042802d000e019451a8a6f0213190422040f5805a001c042806501ea1ef473581070ee60422083c9d5146218dc93340f5805a001c0428065020e03d4084cfdd1a79041e6688a39021a094a07ac06509d2139c07a802d000e12bc2e08a9318f2045469a8d3307764bdc0d1881e81eb0214016806502a61ef473580f5142e28cc4f38a5f12b614542e3858881eb00b4032808502a639ac3de812309d210ec56580f5141a27545188b9b129d03d60328085024613a421d8d2d0212041c07a8b3119d205cc0b68c5302fa309a084c109195a3fdc533410982fa45fc5c740f589d2019421d802d010a048c695868d05c634b43de8679020e2cc407a8c2702ca13cc3c387831ab2042207ac17d01ea043c6d78313251217840d84153824613a427384e920fd048e0918a0d082228ca091c40b1fd502160d28153005a072c73587bd000e069403281230c7202141418ff90a2a2e92091c1231485072e03281a509d2139c0168007095e124469941a5815a3c04016409b8a92414c6f786c88117394c84787c30af21562016c065013600b40d2808b1cd6298c28a86451129022e04d8065005a022c0d2ca3705ea39ac5188645155d00b603281a502a600b20d2c09b00ca06940168e6b0c8e291428a829c835b151c1988717050506967d887d11c6a06b20d1c14f071227ba0b7c28702ab0bec1864153892234f2091c5150c860a7204dc065005a13a427384e925e10216173845280cb4a6c032812302de069404284e903460bc404d8421251a12bc0a981cb02aa07842e6897b134618d411f415589d212bc4f692f702aa30a4086925e83970be44b3817d0d41026e2d885d5010a13a49248d550396074c31a823f138e026c1c385ad153a07744bd927f08061f2a0eec5cd04321e7a0e9c2f1143a11444f641cb94de27a450c8387047e130c34c826883470214274895d0346072c49c82f9095e40cc67641cba02625820d2c085034a074c1788f0103ba18d411f81cb13cd077615792b513d1074e4ae895b0397) (ReplayFast.packedGroup 6 0x2c4a04cc1b3231a407c8918511109603a404c867d05aa0b5c0ae815f099e107c21683ab0772365c61d8f130b3e08240e485e50ca60d24855409983660b92049c1b3227a024604988368093019c0d9801d0016339c0244067803a002c0168067035606bc184809901be001c34984c91dee1874048817905b50266033814100160c240d781ab003a0054016912308ae02640bc817b01be001c0488ef71aa6358489e81c110fa08ec12182811f3214c405d84851b9608fc07f40bb805a115c05d833f01ff077459d40df80ce0504005830901be132c20640df801644f404cc00b00ce0c240a08d8d02890246159813921e5019e00e806701222e22049caf5161a05d45d1409180160074033913d07c1019e6c182b880932c0c9828192803b04c40b082f900160c24003802d09ae3fd4033801d030e3c748228ddd1c92012407f825a80930264621401d8cf200b422b810d160616643458ee50da64c241e08293031a4424656804901260072033c16100160c2401684e109ae00546c18ffb0122407c0338bff02ce037c625416798d6059457841619b1a04c20a9c167172904c601684d7001604c4184817d02820516265816e826300b426b84cb021a407c78e9222821b2e4c0338fb281ff0aa457d40df95e21e64635816505522f8a005c161000e0c4c0d9810d005a0c3400580df01fd043618980df021a05e480a410d805a0c4c0b080df021a04c40a2881e82630c3417c81af16ba1b4c87b829302624c2c7af41318cf20fe43188048821b043418981b3005a058418682f901be05140d780150262207c0bc9045090a054c71890b3203904c618981b301be051488d86d3008a34345ec8b81185e331466c8d33004e04c4063824b15ca07ec3658d3522ae4c24696410d81be058400380ff802a07c466c40df862605f40a281b301be13247fb8f7881bf0c4c0c0817d028a07ac06f8afd01fe04341548b8c83e30aec15740df82c20c34189818304ce16e40d9802d2246001c17c8ff509c219e40a28199002a037c87b902d040e433c2dd81f1021a3a320f8c2af20ae2f6a0f5c313005a448c0b08007061a0be40be814503d62bf407f82bb1bd907ae0b0863102c20c4c87b80190b721a3c1e0854482c30c4c0b0819783664bc20b7cbd7185a05ac6784161862606040d98bca812f025c65e414582820c4a081c5112616143204ccba3053230d2049c4eb24f230a2048cc790229007e7d081a6803b30340a28b50802b005400f8179061e00b400e8f1d06260a2401f811d1cee024c04c82f90b62360c08f816101220fd4081843507960ddc622409982f2360c4b240938512065a00fc01d005a024c04c82890516007c0d583090d220acc17090f2803f026414382890126007400a802d061e06548c68c5705f2407c0b7801f03d6109c82c401f8baa16c433c846f08ca0fc400f86310c5507ae049802d003a02641438c570b6243cc1f68f0882df12140a682528133005418680930b6200b4765801d062606ac04c868f000e0be40d78ee1099216c404c868f02f6310441281e105d605bc12c823f090907862d886790ca617448e1416f85d60d3c21782588127007400a802d01260784021837102de0a241438e7715761dac18781950baa0fc417d85af05cd078600e802d02de0a1c14581e103663ab435983ed099d078600e92f083832f1c593817519b9063e10f897882df024c0168313061a0e9476581ab077e12e20aacb5b196e32241288b628127007400a802d090a407c0a68093036605bc87c84d102aa0c242064155805a007400a901f029a1214049817b02de43d4159815515d6063c810883e831f005400e802d090a407c0a68093036605bc26890d682df00b400e8485002a407c0a68093035e010c2d9816f0512357c6d38435223609820b7c01d002a00b4242901f029a024c0bd8c410b6606cc021815515d6132c0b783791cf625bc21a416f86063352049c04306260a1c62b833f1ced007600a817d005a00740498f1d09ae040e2649222812700b400a818902fa05bc23984631e3a024c80f830f05f219e4081868b244505be00a8189030e00b40be8f1d06260a241458093203e05bc5a28129072a0c3c17c90451c92001c14384d70bce0534394835724d610bc6cd8ff50f322b6c5748b8f03e2105c4ac8f6882df16cc0218469029a357c6d3843504c1024e00a817d005a135c78e8965003b407c00ac02d003a0a2c00a86d301260c240c1817f045205046c681ea812700543698b03005a0074143828b002a360c08986b91eb1005600e828b050e00b404981ab02de007404981b3061200546a5801d002a469404981ab03660c240c78b3d099a10320c7c1b3039e1fba00ac02d2246007404981b3002a001c4b381c10612063c0c08cf4838307847fa418f805a448c7fa81e11355005600e8093035606cc1848289031e07040f58a8105ba0b6c724861d0996411c1e78605085e10d400a910e83d7073c07a41c1803a024c0d9830905163ed40e781c103021a7a0e0c01d01260c241458fb5039e06cc2658cc917ce336a0c7c14101270074144802d0126135c0c78197807e41a482c416f9b3649ac61d4093803a024c8d283510319024e00e8289005a064c7f7818d061e442408e8d8308ee11fc21a80930cf2001c4b38ff51dfa1a2c31582931dca2c0a049cfef003a)) (q (ReplayFast.packedGroup 6 0x168c2d488ea8337404c476419785fe42520c7c9211f0624120c2c90924da23f20bac5910b2e181a000c4e909ae00020b9c1532545059e17982e91151008e854802282c7414c7e887d682c30754299415989d220c4000415385fe2372054c5bd2531029e05491a500d2029a0a3c8dd0602232a059c63523e9029e7f980a70152099c00c80b2828b16fc2e588f88127049c0d340678126019a083c06f020d040e253810282731774110413187520c6a094c13516ad048e0628b40821f00a4499410d8c622c22083c0711561040e1598fc281ff03a41bd8e7881eb0bb4764406189460182008c01100b20442075c0e1021e02a2066c4af0161026668084eb1a0d0246144843480932c541548048803f058c00f81531745023e03882c281070dd421e402d877610ea00ec3bb0a7900366db834e80170034041800b000e065a005c00b01060c1c00e802d0d260262016c00b01060074183808f005a2e9c799840c805b002c04181cf003a0c1c678401d8122020c00581b3060e051c006802d05863eac04c801d099205e443b8ef6813300b4006808300160c1c1858147058601c410280990fda082c0479123046a24ac0e040998b16099c0bf80cc81230e4c041402394f2057c011408f811e003469a408f8106002c0a382c300e23fdc88383c100161fb40068f64810703ac0418159011e020c006800b01221b4c04c819281d7002c0068083011e03ac26280f51ff62e2207ac007026103ae04780830016024600382a0811f00b4006808f0236020c251806102e2023c01680830946132a047c083011e03ac0ac408f81d6020c00588810122140c04787ed09d2052c80d82c303da082c26783950272061475c8ae7059a3a445c7836908361d64384827f20863e943ab40eb8da6023e04180eb02b203ac047800b0106052c016800d0586082c440809109424a9c6d8901b0fda140c3078eb906220654744846702e6057c16b82d5099e07241c6823681d7002c197808e8183162c71e409181060a8400540838016003404180911b5e2e22048c1390107003408186d3005a0034005808f1dc244f48c7805701824a9c32a864d10da020c1348311204e024423c886a812300b4005845718b2489409680f4811f064c006c0eb005a023c006817d001636bc26b896505f20242075c00d011e00b433e818702fa002c6d784d708ae3b8489e918f01824a9c188865500c2409c716829d01d619a46d580f59dfa34c462c8d2b05461f32075c02d01bf1934510408f805a023c006817d001636bc26b800705f60c444368fca811f00b426b808f001600340be8daf21b63b8406f800b005a135c0068daf02fa023c0a584b921b63b841bb837b08d6118c18882fb24461a2c34682df0991037e1828090817707cc640408f81ea0bec33c800b060a00b4006817d03120cbc6d792230d161a3405d82b1011d02ee822826701be4062047c0f505f6002c0068daf005a138c26b84e102fa062419780bb24461a343458ff5060a0b346ee8679208a24ac6f6808f0c42470c2dd81cb0bca2d6c2a1818f0246151c20585a709361b8a047c02d0016138c26b84e1001a05f40c4832f1b5e02ec0c39045071e03d41828ddd1256410c57d82fb24461a347fa82cd008a4a9c33c8ae908ae296480c85e516b64a24047818f024603ac115840b04f203fc2cf8b8f06ae0f7a05dc02d001a05f40c384e309ae03d417d85b10bce002c2708189065e0c142fc86791b5e41141c78ae9053a01146ee9223059a1a2c26481e1203213b45ad892b031e410c08391c303462cac4ac8b8f076a17ec05d81f506b23cba083c02d09c613840c7800d02fa002c6d784d724461324822838f031211ec4ac8b8f076a20fa07ac00b001a05f41978daf0121003601684d7001603d43f6800d00c219ac7a08144801b0434016800b01ea1fb426b800d000e0c1c2fb400d805a002c07a81070fda1934086800d028e060416d82bf035e187431481d30cdd041e07a810d005a135c00582b5000e0bec0e7810681eb00b426b800b02c20c1c09480f505b60b7430e85911aa6051207ac1290016058401683070616060c0a3810d09c60b0c102826701ea08ec57e4161821a04e60948b02821b04e4005810d060e363209cc00b021a00b426b830702520512086c139000e043209cc00b021a04e495382f91f6904e60868129005a002c693811d08ee11fc95382c30146083c1498311172619e4345862a82634a9c054410d8252043401641298fda002a086c4d7170503fe0ce819b1e4100761598d530b22007206fc65317a1033634a8d53220e0aca05dcb29189902668c78f2b22fd024e32684a31fa5019e326862d1eda01843394049855a3232023c2231ce9007600e815f21520b6431182bc803b121402182ce802b44e4048400b8016007403381b3002a011c80f8093227a0be491184c50d161a3482288252315011e6738b03172613148d2401f9e0a05ac606401580ce06cc274801d001600540168049203e024c89e918d2446026425084a50a060bec7898b8f05aa0b5c0ae815f099e0e5445080bb030a43fc02384671f9a2af400f851d019a2cac1658b28819b313c1658c4c803f01144508b13019a10543aa875b0dde007c6218ba310f62b7205dc8a1231a04a40ca8c571d16201c5cf83d303da08246128ae9039200e48cb8023068a) (ReplayFast.packedGroup 6 0x32fa140ccc700060da41b28cbd19720c745858658805f00bc6574279824e04b41408bea805f09bc61e8b17041631a4014806900e201b46d88c890376084c0f68cb7005e2d8c13c8beb0527062c66242819b062eda13fcc1704fb06246624279996e01a4038806d1b62076e1568c88805f032c6448039198e01dc12890cb0d9e1bcc0ed82ad0a5a14bc5f5802f197e04d4968426f84c22fac034807100da36c464482ad1b4109ae3268f1a84d3082c31782c284c30604662409d86fa43b2001c003198500fe0ff8c808023032c062825b162d000e13c800317d600fc247826900f5000e6618003197a13e46624003813a000c1308cc3002201ea04ec26f1985000e1308c3d01a6330c09384e915662edc076826b162e1b0c0d086e70dd21b2c36a8e7f0e622a7c32386c50d8e1d7404e8b63007a01ec247844d06c20e648778003064d02768888dd721ca01dc1cb839b154e0272135ccc304d609e665f826f89ee3312135cbb704c230f40698cc3091e0d9c369807b16c6010c65d8977184509a627d8cc484c3331427d8cc284b73fcc5b1423b882622ea104c6d316c507462e1854909024a720c2c5db1c36167c70b8f0e81ab1814289404f894619340278ea10c364c4433a80d50c1e10dc21c87c681ab0614251804f0cea083c3268ea10c364c44160807b1d1e03520c2c4a3009e19d418584a3009e183c2808184809f135c0e8856f0ae21574251804f032a14441908e8e83a3128c26b823a830b08ec0da40138ace004a06bd1291daa3a5c0c2401381ae06d493e84310b2a004c1c8805900b601748e540d7a4fa10c42ca80130722144c25684ab01ae016c8e540d7a4fa10c400985130b2a0e442d980e11d2e08248a44013802610c406b4013886249f425684ab0c220a2400981d10065035e93e80d722520614009894881af0c2c78b40d58cea0c2c289406388ce1194223844908c61894253864d0952018c03084a308ae0f4c1fb858f0b3a0e2c6a98db3098e34ac6618d231a2e300c343847101aa3a64015873b0e8239fc06b81ed00aa049485e8bd681af12a403084a7007a035c10e88d9166e03646ea90b684b3367c0de8dc323f1094e1649076839f092c0914167839e059a124c4a30aa908fe03d850c847700fc76d423787123b0a118c4e3020908ae8918104845301ec2854221801623920eed0031d25057e73581dd02be001c10f41dd8442057e11487bd000e237414188db1152169c0af8ff5117e102c94d88d282bf1ef4141800711ba08a446d8549158a078426c8f0d02be0772114c229000e08ac735821e845708a43de8e6b050508a62e980070452397c7fa422989d214543de80070442137c46e92470c6e0aec90384c90de21edc3e187770cc235ac2a392bb11a5088628a81570c8a001c3db87771ad64a6c47d421f82ae24620f0c163119e3b8c45e4151894e0184254815082c7058c08588c52246230c5e988c10c8e087a0b1c1e11195042e08582211185042e0858229119e13747e28e331f12058c46542299f0641b2110d06d117a1ff426b9123119e06cc80988cb094602d4286421f8712230c7528649119215542059295119a18b4735866f118e151c19b421596b632da0fac0b3121618e4493416782ce239a0f8c37f0b2a26e20e4c4f700f5056687d8312816b01ec25180b50aaa071c33f8159039102d60fa81f100f6128c27b867f1f8a056405a8817124502d625684a3016a0a3a0fdc197119e0bf447040b58956161405a87c683eb01ec25684ab094613dc33f81f5051e036c2f541f58cfe0bec18841f180f612b425585031cee164c308419b83b2328209ecf27142501ee03d813d09ba38cc262912309ba14440eb929b05a60a3c04491371a8e06420afc8db11ba0a0c7ae88d2827b01ec262800b02be04f40f88007032a19040cd886710a507c647088f10a7e065447f87f1123a14542e38d6b0ef22ec445d4195884e3a6a09ec15f001601ec0ca813d098a16340f8819b833623420f8c5bf0c8238020cac15f001604f429f415f9e0201ea09ec00700f5005600a801e80f7061427c807b1c66061403d815f03ae13e47c484e91f8a448c4bf80ad032a037489b9235002e04f4090419589d202b427c828f032a04f6037806d027a15cc18781dd05c61f8446e88cb05fa07c2044c089226d057e0eb84f91f1220c4891877f13b24374719815f0c2e44dc147806f00da0b4c2b983b523c907c649291f311b907860ab88bc82c723344648163118d07760ee890683ab190c19b40a1860a0b6203dc00b030a13e4201807b1252133c20f8433085a10c40ea88fd12420e246b587791c221d3c3f483d7252e0cc449287c704de19d448483350aae246a03dc00b030a13e42678395077613a462d8d33167204d406580a100a62dd42d586e90d0239fc3e8809f1c6a01ec25f41c18b5616a44a64185838206120eec15711a907562e685bf119a4a9449041a3a54623ea0c2c1a30a22075449484db09ae06120eac5110346133c0ea81e109ae07720f5cd5d1175077695284db03ba35ac70887e9039219040cb92bc83c3078473984d70165078649184db0b4638340ee41d5899e37ec0d185111f72248c26d85a303aa23fa0eec8fb1f2623fa0eacbad1e4d074e70688fe8393242c3238bad155d068e0d181c189ba14420d3c3170675068e0008510833b)))) (q (q (q (ReplayFast.packedGroup 6 0x204201ec03d1032010440585bf0b46190464d87f6808300f440c80411cae2022020c03d103217446048f83100500f651e880900aa202c01e81e103b2174c752912f1cbe200c40680590082017440284b7092e328201ec5d3147a00f402d82871e75015602a880d147a20242de867f008200f402b87fd0bc2099c13887f704e6088c3da884e80af01544068a3d1012152402d85e700ba15cc02081d9195101562f38a3d1012015c020805d106220146cc81e103b2428c2ef88010886102c64f40438b824b72017c5b70a4500260218009258604fc7eb802f22b500267eb837f1c36081c32985db23da018c8ad80730cda119c312861b07a6115c02a84230012038c6e58067098e03e438640638c36176c03183f71f92163c03b40638c363f5c0318f8d0c0201de7848e2e80c7189430d8e1b0bb62a941c585b70802167c131818480ab186c03183f880873f5c1bf8e1b040e194c2ed91ed094a42744be402f86963df2015c6d115c900a627d81c8803b1e8445b40118132312a002c4e9062e00ac01d81f900aa1d0439591950822101408790eb0caa115c2574003803a2d8c13f801d16c600bc65e8005187a01dc58b80cb005239fc0088cbf00862fac093800301e20594442839507ce32ec36c8240805f01dc0148e7f002232fc0218beb003a2d8c0028c3d000600bc60b8b4d034a115c22c8cc5217232ea017c01d005d00a600e8b63005202043748011197e001461e804317d6049c66190af197a034c88640298dd2001461e801d16c62c5c065802904fa1992014c005187a010c57f8bea8023001461e8011197a010c5f58127012e1ba40698028812f3fec73f801d16c6001461e8011197a33140c48c17091e2edc03b8b1710ea344c7734077803a0822008c04317d600745b180110012052c40a8cae808700741498b62803b007460b8043000a30f48528bb70016031403b8457198a061c8178bea80ef010c6618003103901b636c87068087010c22b801d182e33140c38beb000a30f465f8135001603140cf86e7215a1b546d78707176d010e00e8c17000a30f46618043197a44e458b8077197e04d40058b97198a32dc00580ab0022000c1e984e71a5e058c735825103d23222021c005187a32fc00580c5000613ac1b3812908ae041200ec01d029e02ac0028d83031900765db8005187a04b40a78c83111e001461e8bb7029e320c0628ccd003a173c1e98bb7000a30f40a78c8300862fac077807d01562acc37386e90dbe39fc0ad819300da25dc65e90cd08960edc6b58b170ef222145d8900a80db000c23e84e71ee239ac1a9844a808700140a780ab022e063200ec005187a39c400e8beb024e1b2c37380c50053002c0cf401d9b06001461e8e710d961b9c0a780c5176e320c666400584c22fac65b800503b5006600581e0800b001422b826117d633140be8c1701e2060c5b180370022010400c8043004206e409c81bd0e2631a41aa80291976116465f801d0a61010e02080110a620064121800504c22fac662817d182e060c5b1803700220d5c0218cbf08b232ec1b7837306da32f46638cb91e9a00ac57286cf026e452c65781f9039631a45ee826c808733140c1801102fa305c5b1837b06ee0dc465e8cb919760c5c8818338803b01f41bd8377197a32e486383171e45006600c8cbf02920104662818316c605f460b801103d214b40d7853105c20dec1bb8cbb197a32e418b8338803333140be8c1703062d8c03e826117d632dc008801d0dc20aa465781e3003206bc1838cb3014601b4129401d800a115c1308beb08b232ec00e8cc7198a060c008809706de32f47a68042812f0104298401d86e6079429c80b6800b33140be8c1703062d8c03e826117d603c465b801d197e157c36d86d1000a32f47a690c721962b940578cbb1912090c1e99055198a05f460b826117d603c400e8cbf0abe1b6c368818316c6001465e8f4d196e01f48658c8915ca090c04b40f38016248a04bccc7008743048108c68800b09845f58cc502fa305c078801d197e157c36d873f03062d8c03e80370022010c1ab837d06ea0dbc65c8cbb00560c5c0d380050a5a14bc0dc81e68087039c1308beb196e00440d580f2803b09845f58cc502fa32dc0c18011029205b400e80e701e50076662817d030605b4008801d008614c200eccc5030632f47a6826117d605f465b8b6300062ad465d8097003a0d6c13d8bb705522444657416d86f60ddc1b8809681e72d2c0ed406d82da2c5a008c06d15a60042036c26100220ad47758c3c805f09f45b1401d92ee060c662401180da01a40388caf1b62082c1098c8918d2331c0dd826f187a00bc1408011197a007465d80f3072a330c1e08cb9062e0c9c39a872f0dea1ce482590c504860f4c824897681e732f41098281041631a4034807100da36c464481ed00d2405c60b827901a600a401c86b10d96431c12d401d995e084c0178281041631a4014806900e201b46d88c89007209bc61e8011197a034c0f6801d0016394200ec127026a04b45f58cbf01e62eda008c02f00e2000c008801d19850046657802f076e01c4001826f187a00442a88cc280230f4c105821319720a04634802900d201c40368db1191200e466381ed0006179c766901700223fcc60b8b6320121b3c396873d0d8243142a98127026a32ec32a8beb1756) (ReplayFast.packedGroup 6 0x36a208ac07d188e332c099888f0246073c1ea8251196633a408a8c948253007c11f40b7999607dc05b8c70805b00b46c18bc3004e311c11d811d03fd00b60e3846d19da11f4671835d188e04d422b823b003e2b0c0c3818b09c2135c60f8cdd16d604a4678807d0d420eec01681cf10ba32ca0e3cd8308da33b423e8ce306ba311c09a84570476007c0c3818b09ae307c66e8b6b184204a40e786a11966071c918423f99e201ec085423b818a062c5b541ff999611b4676847d19c60d7401d8c47026a115c00f84d7025239a43508cb3021e39440ff8cf6803f360c0c3801e845336a45e1421f9b1a13420bdc0d3018a33c467490b116d502de66581ff0a3e33da034c205192a01c405b800300d2025c0058cdd048e0784133817b03061b4c71f8f0b046a08ea100c20b0402015a0e9c6dd2225070e18c83e50a3642cc29c81c3063e167a0e3c20f06ea03a4018411584060612085c105038e22c46ae87d71fea3edc486810b0bb22452085c1c7116235743eb83f51f6e24343e88e3513fe042c4878641247235ac0cb8fa711e9042e0828ff50c9a042c76e4025a2460092060c115018208b4494821f0b4a3832060c21f03a635ac3bc83850b821d3c1ec879b0882184c06041d18366079a08ac22d072a133c0e983950bce08a40e8822d1dfe2494324821f03a609242e085a5072a179c69582d3022a48f4192912d0c5e1d2433787b120f9074610f865503a21dcc7fa41d1843e08b42d281d109aa155469884951c1a24220e8c1d3045a3c2c7c481e10b4a3bfc0e8891a845b087c1c285c103a60e744594229887634aa10fceff11fa087c32a822910a63bfc78088fc84533bfc0af88fc83a73e5c20381d31aba22b20e9c40711fa074c10fc00711f5074e20388fd03a61a5c32a8f0110a5074e203815f11fd071e1fa8912836f03ac1f4802c82e705cc2d588ba82e7125c34087d70c7235da0b2c8d502ca242c0b98909036e24140e988af0b56086c79287d925363a8c479864f038d074e0b98909179a23520dbc1b71202059448580258aaa00920dbc173121206dc48385a302ca242c94d88f30e96026c829833112061f6438b879b087d06de0b989090b46059446a81b7105a07820e3d209120506de6cc890a82cb059448488d51d5222ba0b9c15f02e5009626e81b3004a14320d1cba70045067e0e38909000e241c780931a82e7242c0b2d31b000e241a0abc50700f5054e02188fe82a313848c041138c6a15f2086c4d703cd042e0a88061094e12a4336809718de0592037cd831ff60454089848900de3d0a060c5a51b9a1dd411687ce80ef0694307851305160a2407140258366448c2aa807a803b13740f340098946123c00e810d001200940608927124624a42d189f9123a01dc0e940c189aa38a2012c009081e00940cf88fe804b002420784a3124e129425080a9004a2adc48e85151129009631b8ab712390026004850309fa34d2004c153004a055c25284a1015218d424781650a8e196c3e187c11c0e1ad469f8f0702160304269800882174a94713810a818335ac471400980123b3472a88e8804b055c25284a10152043400e84a31d961ecc45c901b040a082c0b292b10a0610c48aa80c1032e00920abc10d02a618d42478157124205cc26980091236152432d86f10f8505ce0a98635021a123c77988fc82af3e4c0a9c10d09463ee4492410d821a396400e410d803a128c2828228803b00743fd84a30a7e01dc084885280ef134c004401d894a1284251848f003a103c0548077021a14fc31d81530a063e4c7af862682a7175c307927f0e86151c2d087d30c4d043603b801d094a128420784a3021a0594213853f0c76065c9518852821b406c00e84a5094202a47654077803a128c48c84a3081e249c31e80770a2a129425080a90366043426786b302e623ea086d2c5112a23ea03bc4a3081e249c25284a101524a94766814703450076251807712320074975810c803b128c03b88dd055e2464476810d094624640af89270c7a16f428a8387003a1b1a086c4a3055e24940869123124d04360a98e1e80ef01dc0ab88da80ef128c0db8157091e137c46f82830c6e152478c88a911a2196c2d387c90f261e6c0868f5f23820e7c5bb84f711a607842f18076836f123c0db89f9050506de25181b7043d08a617c8f6706210876801865e80130d2c0044209851605b2103c13f030900f663e9021194900a601e802881af00f406b41c9807a07220f3c03d047d079601e822882a300f40a8407b807a01ea05ac03d0169008e01e802281ff00f407f4091807a02420eec03d0d79076e01e82f4839700f410e41bb807a14c20dcc03d083906d601e8950834f00f421a41a5807a06d20cfc03d0ad1064e01e86e4830b00f4732416d807a37620b2c03d0c21058e01e832a82b700f47474137807a39e2087c03d1b1103e601e875081e300f478940ef807a3b52071c03d1d2d02de01e87ac815f00f473740a9807a39da051c03d1c41026601e8e0280e700f40394097807a1f1a040cb370d9a2dfa03bc5bd0a9202a484185ee800313740004015802a05c2033c4ff0a0a34d201ec00b0079018e2df8b4880bb049c643405b97d2327422c8ca080b334cc3c48d2480af32541558cca80ab086402f4041a52e18d40ee403d807a2044020815f000e379a020c03d1e02)) (q (ReplayFast.packedGroup 6 0xc3400a830e809318ec5cc403381c22c1a018c031002a008c1874031809200c414480070066081c68d813f041204840ba80fd1b4900ce01190d7050e40840194049802a008c33a86051dfa0a2c144803f0062041201fc0e300f6035433a40238516025c2b7804902ea16541608305007e0b6416e861d0c4618a408081b51da6008a01fc305007d0126160830500620a24003801502b606140d384d1016100c6144828b000e19340e58031060a025c160856f036a445c30e804906de00140b38aa905b50126326828b0512072c01882c1036a187404b856f060a013c003801502ea0b6400581670d42042a018c2890516072c33a816d0062407c4254031802a0a2414581cb0cea18140b685fd22421ee4326804f0c32001c018804909c201bc4254049988a046c265848d021500fe003802c802b050400a403780920fea00ac03706120c2c00a8069007e01240bc805902d6304c1538c1a80b30c2c034803f009205e4184801500b201fc71f81971e022eb203fcf9b02fa3f8a02cc30900d200fc00a807f061207ec143802702ce01646a98ef70b22359c8b4822c807f01a41848015245e002c01f82d900fe07ec1848015001648bc01f82d900fe01a40d9810b03320a1c013816700b23bdc0428d6680b3137c17f8056807f0c240348037001603940d58c3b06ae48bc10180150366188c0e28db5154214b4083803f174e008c16e8315067a05e40be8d2500b20ffc602403f8c3a059c01f8d6080ff057c0b3407983023432034c037061200541858297199d00de01b8bc706160a9c5df4037806e2eba02bc53f000e488201fc0d3099618b40af8f010a7e0bfc26f4037a1920c2400a830b177e0a545d440319f22021a016c1670009009e5f08bf8803f19340308672800b001400a80cb188d00560028ac302522dac06480c3018e33a45918cb319ea140467880eb0bfe06da002c027199600540028ced092200c467a86a1005a2dac00f8bf101ee2f0c076830b000605f42af8c1f19ba1b6c03e824b2485009e07b8005246200546768491006233a41b3801f17e22f0c0768125004e00dc15a80b70d621b542af4031802a13a400280f7246233c41da821e805b33d400a8005005a03741f584e9000a03dc6789231076a020a016c1830d41005607b8015005a115c67a803100fe00a40b7911b081900c607b8171039201fa00ac02d002a0014676801f17e203dc5e180ed19e21dbc01f9206802b001467680f706ce0d8c1b5835d19d2337c67b8ce3002a0774665801f17e22b0c15581c3192900b6678802d20ce042a016c23f000b007c5f880f717860494560800509d200b462380bb0062015c0d086e70daa1c1c22b82b7210e332c38590fb053e07e467b4057800a00b407b8171007f00a467a4031800a00b462380bb09d2007c5f880f7178604940138037007e005467480310d821bac049403f800a00b462380bb09d2007c5f880f7178604940138037035200c408a8ce8806300140168c47017613a400f8bf101ee2f0c092835b06d20d846718cf719be0c6401881a10dce1b54383845700ad00c601680f7106e42840b8402d805a00160188ce9091e007c5f880f7178601a4038835706ee0dc41bf8ce3007e1c1c22b845b095e01e400281991582041427887b70f0900160188c47001633dc6718cdf19d2007c5f880f7178604940138037013e325412c8c7103f20014122409f804e00dc0f9835e807f33dc674801f17e203dc5e18125004e1b6c36a86e700f2320401f81fd199632cc1858c470016333203cc0cf01922c8c3698b6a80d333c406984cb16e6052c099403186f600c462381490972046466e403180d200c40658c1f003e2fc4678930b164601e407b8bc3024a04b422b8d81095e36fc04f839509a24244222411986f6039c04b801f10f900c660f80f7178600c40b7406982320dec073814900e6007c5f880f7040201a475f411982f6115c00f8bf101ee2f0c076812502321b543738c47038e425c59141c7a27233c20bdc37b1e6e04ce00f89aa8253060c67a40f7828233d407b802919e103de0948c1f01ee3fec6768cf5188e007c5f88cf102161a849858b23025a115c22c8ce307c60dbc8cd834c825b218c36b8e7f110a0e5426441299b5e0c3a07bd01f01ed034e40d84ca80af007c5f890fb1b5a015a05dc0d3017633a2065c0cb02f62c8a08ac50319e102ee06580c501762c8c5b5841f1fe502ee56180d1019603146598b2316d63fcc82483ad077a097200fc01f19e900c69858d62805b1414678401f8302311c00f802d0176045467686a1061e061c60f8cdd031604d45b5807d039e32cc10780e90062048c1218251229a325208ac18b030e307c623801f16d601f40948ce302662f0c096811519ba073c65980ff19d20f5444741158252338c0c38c1f16d604fc00f811519b904a609f80bb09d200b41b884b0817700b4623823b003e02ec6718187183e04a40c58b6b038e04b411441c783421b9c365900907a6222205dc0bb199604a40c38c1f02662f0c623812d004e04fc01d823b003e068475f86e70dd61b2c2b590cd19ee33a41bf820d06b6431c0398e6916d6036c65940bb8252061c60f81331786311c0968027027e00b411d801f03421b9c37686cb219a43ec6748cf7218e348405d81fd16d607b464a8cb3100e097c8a64133805a) (ReplayFast.packedGroup 6 0x13a472d84dd0d4e00740568e331cd625fc01281b303ce005c281835303c2245c0ec88f9157a0954653401783ce143c00b8c07051d005e04491370322005c87f401d80c201240eb804912fe193c324865109ba00740d98d1b246a4a9c01b40618efe012632480491fe900de01b8312809304cc03080790091022e83281b1096e04ec77e407985c618cc55740379b3600da024c6230092193c324865105b6061c02c807f1816012c77e915111350186324864f00924a6c0058113020601e4080405380162412024c00b0ca222bc324800b00a6193c32889071206145402440538ca2002c083400f804602f4007855d18d9011602289d30c8239cc0674045819e0184110929b138a011426e89c900fa273c0298ea5139901f66b587770ed2022c80790930359018627180459c66033c02289cc80a7033c022d053252a271477a89f104410036030800d1a6100f607c8173124d00d61bf814b00e500b62f3828c801b0034274802b00163bf469a84e10256045c22b8c5901be0fbc00180d117fa01b43738bd70daa4c3c80f8c2c801b300c08f811d006a3a1c015800b1a62316409a800d1dfa34d40c384e1031611f46168d0b008a2dfc691807d06ba073c0918003048609440878023194a34dc21d902102220cb401e400d805631646988135006a195422b802d0dd61dc424f816906d60d741b18d2b1a6e348c68b851b026209ac87a83190372155c0064035980600d40158e7d1fe900d601a8d3109d2047477e8d3518b2061c270818b08fa04d46168d0b008a2dfc691807d06ba002c62c81cf00060fbc69b80530246090c128813b194a0dd48108341007b03140918e51048609440fc803c80a7316400581cf0246000c121825105120fbc0488603194a3d240f4402d8016014a003c007005904ce00392f08077001c01d412d800e189a094c00702cd00060038000824b001c0c74087800e021a08dc007178904660038dbc822b001c4514113800e2492084c0071171041e0038908820b001c46f4103800e246a080c00711f903f600388ee81f7001c49040f9800e24a207bc00714b503b60038a7081d7001c54740e5800e294a070c00714590356003897481a7001c54440cf800e2742063c0070999020e0038082818708143d9409d800e133a047c50d030a143a046c8e3018223e202ac5ad00a901e631c85151eae424a03ac4b5012501c62d186810fb61adc3ec879b0816010c2ad92c709e607f41b5849925ad00760d9801c80d713a4025c4cb000f001c089804a800f01ac0038f01001614fa035c00b02bd012e005806b000e3c040af88dd0096249c3208fc724aa391c0f0928d055d01ae03580071e02002c46e406b800e3d7c264806b00e2002c47640718436001c7af8d8d05c60b141c385ad1b2a057c493806922c21fe40a7891916f606cc157807b045a00249678165028e427a035c007001622da025c00711f6057c0848926808315ec085402b80820164005807900d6010400280150006448c01a81ab035e033c0388db1045e012c0be808d21ee01d48648c7517ca2d5460782530496031c01586e0811b432476f404b800608cc0678b5d15c63b7c593824b037a0784025901880f301ac02091230356023c0c181af001606ac039820b006a00545ae823500e322ec06988b680d7010401a81af00d6060c02c8103012d01ae0208005036600540d581af00b20afc00581cb019e030c4368c7d0282318a020c307008218bc00f404183660c1c01a804117950196685824b16fd010602081bb00f2060c27081b30016042c8918307002a06ac0d7819905f2000c067807100ca07840f4926b028202340708277060222a2032c10b0006033c038806b0b1a042c04e806511f502760858635252e1f943b0809d240e13d204ec5ed1d2501c649388ff117601c40358773124501c60f08277124649ac0f4404180f2060c0058041035e06ac00a806b03c20c1c01a80030282038412583a28083005400581b32246000c03c84e100e23ea40858307006a06640468fe9081617b447d804111fd023615788f920c2248a03cc307006a4052035c267013a31b201ac17f002a00d413380790302035400c4035830202341838d83006a367c2c04035802a05fc0c0817900f2023418381ab01ca360c0758003001606bc0ef80fb05a206fc7c8803500d503ae005902101d60782072cf0b1f12421407240eb81d6092c12640eb96ca2cfc14c8b52813b02741f9408d830203ac04680eb00f205e40c08015035e03b40f1820500b103b68108fbb15022c82046cf891f3e0162025c0fb0b36012a035cbd51175012e02585dd0272194c1a1808d00d603e424140eb80b205fc0bc8015035638fc1338205005a001c16140e1999e2f1c14c8c752192099c07040e59a1e0482070c21503c103565b68b59048e2d82069c1b3056a38ec08540cf84ce05540f040cb8016042a064c1fd03de32a2046c225011a099413640c384d2367c29d8f7c817716cc1e540b780460c4a03bc1a5009e0b0415f807702b643ec04940778582056c03b409f800e004c267409380f6144a01fc4a303a100ee47780c1124100b617d802c80473a940114039807600e464e40318c3a21c2011c01505160a24011803f10da00c2043c1cd175902163228160810700a4265406f89ba08c2035c06b020d01a6281815680b3))) (q (q (ReplayFast.packedGroup 6 0xbc01980c7019a181430185ff00420c3c69a84e1009a30aa019c00b00ce00c40178287002a00cc1878091000a050c0438007215239240cb907a8067002c0118067006200bc14381e100860114027811d01520ca40d18013006614fa027c0450b6600c40178053079a411c00380af05b10116018804a808700c401780670046005402580cc80630054003867d008a00c402886b3009e136c04e819105ae3a02018c0450086002c00a80ad000e0a2409f8d4701523b941bb837f02ea165405d809d006238ac148812080a3002c0338015000e01140218ffb050e008c144828b246a00a43d9805300a200e43bd90c921ad014e00a83ae80a316cc1e283cd03b62e2c2ca815d16f6058c28f81e9044d011602182870512005421384fd040e315a021c00b002a019c143809300f606542188d0b0073065c07c8087007100f611090c3121500e60e08fbd027900c609f8187011d008600a80ff061d004675287ff002200842aa805280433a943ff801100a6192400887ff1b1e0084001800b249e0782010c64900221ffc6c78ea5002e00bc00a800500b20afc14680e9002e008407b82f312ad00860258efc802300840088045008619246c78e6b1df212440cd4021802e1ffc01880210c9239ac6c782bf03d219b435285df06a601fc008402180b200bc18940118ffe004432486a50bbe39ac75285551482034c47b896a8023008402187ff0c92363c7e28e6b0cf6004401c80031df205540c183130cd201442f482470079014633485e91df2016a01cc649008a1a942ef801707de005403040118cea192433780211cd605dc02280430d4a363c7e28ea505820afc77c803900fa000c0aa80c900a201cc06c80dd0022091c6508c9f09d630e2028ce5d0cea0d5c005806b03163154028805d25b101f630e85df0b2e39ac00b80a10506419400a813b05fa0042010c04500861ffc32486a50bbe363c7e28e6b22a242fc1aa9037004219d48c88155002a020c77e4045802e08aa021c6491b1e006201ecf2919f900de191813a80670c0420980f5025900be017801f050e008c005813305c63fd40f085cd0c821a6c3f287e30ec2381c35a8685022600cc04a8106806713846b58100805f007c011800b006e04cc0178ff5117600f448584e111ee23fa017c00b006e03e200fc037001600cc07c80330086002c00f80cb05c6417c3ec879b006e00bc1398152803f04cc270801f0066002c01b80451215012616280068087002c01b89228067007c005803301f604cc157804309c218d400582e3116a0514259404380160492019c133003e002c01b827305c616fc0858043000e07d408d867d0d36018c3f184030816104435a905f0092040407e85db009600cc42040438b7e138402185a322b2383447d404382261dcc080401f803e01f42df82e30086168c6fa407f80960a92021c133060a09cc005810b1be619043f387e50f361da408d80431ade04042a384e10cea067c025848f010901f600f8037060a0b8c03c800b116a16ac3208de10b8a20d443f4079801603ea00fc0cb060a20d401b80f3006e007c017c5a30b4e035200fc02f006e0b8c00f857f0b7a25b47928dc90975007e182862f003e00bc03c876700fa09cc2fa85f125b6100c2a386750ce218cc2478133006e139c18282751b020a3405e807f04421324042cbbb08bd01fe8008d64805f09cc03e8043006e04cc18280eb01ca16f427085f50be24b6c201854701c219d4017838b04ea36043ea8727051901f601b87ab0f521ec43b48ddb1c0e1be435b807901d616f46a28037022a0c1413982e30c5e007c076864301aa35fc7d184910666045c25e84bb09e2161c5f6823d047204bc0fc808480f31ad42d1905c806f00dc033c025000d0136303837525d900de891830500ce366483281b1006e0844735862f009a4a6c09d90a30232031c3248d990cf6366c82790d680cf448c94d8015000e00740658d8f0096022a01bc4b10ce900c60058c6100ce01e403e803100963efc0038015006e460c0c181e100ca000a03ec067125d01e60d9814900f2039c1bd8073057e01e41bd910480f300ac257806b002a06bc04b800b060e0efc00383770346006c03e80c7014a26cc03c407d8036012c88c407991d6088407e870511e101ae183807f000d01860358efc809f0a2c2ea801509b607940f8813700b1012607d80490225011601e810a802701f4085801300f22384351801300f2238403e810b009e041403080b50112137c46d80c10aaa011405c8093085a064a027c10500fa042c009808911a6013c94a88da80c301f40d9810a802701f4085810511ba004c46885a900c2238431a809b018a109c46d85bf02523782062c07d021606cc04d84db00c2238408288dd03ca002462e40ad8012043204dc01311a2041470788d280c301f4030401380fa004c03088e0802701f4085809b11a6469c26d841f03c2004c46d88a904ee06cc0f28009165a12d41468002802701f4009810a8137041403e810b252a004c46d407d80fa022603c929b11c101f603c88e100fa237404481050b463a9446d408991a63834082407d91a601e4470810500fa05943288ea300f2238408288db1f0e026c14140799f720412009c01311ba18d4739810480c3005c0854049820615242df82bb0cb900de0d98132804b0074751401783ae) (ReplayFast.packedGroup 5 0x24493863b000a021c55740098c823814002d12321ce03e2001c0090035000600080290a260024002818909b6000c89e8021018212d400c8b2d005900661218080800b00a40008273000a144c139800902b10016731801c800300a40c48001000a136c00c80c1231e01940404019800e06240028273008e00640148064800b00040c4802909d201bc26d84d7000e00140a7840300c600d40108053007232d2031c1f50236018c47f83890b82122c26040058006061c274806f000213f400283050cea043c80f814c802b179c00a401182a20042035c1950021003e007801080cf01dc0084061816e004202ec09f0021016e0e9801080b3235c00840579c860042010c0210021011e023801080a72bac008405188560042027c60b002101369588010808b182400840439c7a0042020cd9d002100fe55b8010806700cc008403d9d6e004201dc567002100de2d78010806b10c400840258842004200fc427002100763078010802f009400ac01d1b1e006400e9071002e0074353800b0022448c03780350006007c00a403584ee1fd445781090fe601c4456403380423b2a018c4d7007d00be1098034804f07ac07c4011804e00bc00882af1e7e01e2017c0f31f7201e2013c0cb001606cc00b80791246190455782e300470054188401b8366043200ac005002e012c0038ba7034642a401080052536005c00a8099003603a481680370c52095a00dc00721522e9c00a81a30036058a00ac007000a005c010929b007610ec0208ce51a5200541218e3f014e06241798af2802b00840468017087601045648cff007606740f085cf1042093c77640058042005402c820f004602b4002802f0096342c01392a91e622f5c7bb829b18f9009e0028013004e015c16482c70f7500be00a8023015a012c0f080231a1607ec68580152152068c443801b194a09445bf80db21be02fa011c059000e008c5d390a9041e008400a802f019a02c469a82c11e6e36040c282e109ce41940518726805f001c0d1802100b2083c0118ba72152005401782c1011e04841c784db0062078414680db01d20634049814f091e19ac899803b011a12f401e82370f5e3c9c3bb86470f6e0a6c55640318582083c00a82851e6203c407780e30c3a188c1be866e805f001c0d1801b1dca01641078023004200548a984db005e368c1218e3f03120b0c3d9809305a60e54040402f802a03a403a4023802a012c03d814b00d2072404e820f051e036c06b87b2804300c401980c71a6a0084005806700460054018802f0066031c06691a51fea115c77e8d2b18b211b45c38c031ff6049c0368bd68043019c01180150062)) (q (ReplayFast.packedGroup 4 0xc2868001150238ac1c7861d00b5000e002800f0042005400e8403008a00240088101071200340d9801301f2000c059803309fa052c061828f00ae02ac0cb83dc802b003c002800d00664a9c2a38009001e004408083890366001400181070066008401780930806075401f81028023001400780330366008426d801f00d60144017801c801f002400980f9000a00440898015001e15b40f04015800a00240088113002603e432081010b96005434e8059032d0056004801301f219047e340118012004c07c86410022110408040118012004c07c8015020e012c00280210022371c07e8197042d00560858497043a00140108009002603e45248df9020217346e381e08027012400b8012801b06cc030805d00cd00267dc8007002e0014004800d123900260028021006e009c3e88e35001200f46b588fe8013009c3e88e350fb2021c0038005006e14b4010800903c2010c111838300ae1e946fe8e2a801300240258793117616ac4938637000a00842e480551e4e23c447f804f1de20102004c005002a247401d8008802b0014006c021007d0026002800900b20782004c0050042007400288bb004e16ac10c87d92412017c47f802511e100168738005000e005407c890b13e2414a002c005005600c4085804b001a008a002c007002a) (ReplayFast.packedGroup 0 0xb000e001433e8021001e00340d98033002a011400e804d00d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27848 : (runProg 6 (evenMask 217) (s27848,get4 s27848 0) p27848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h42 h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h106 h109 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27848 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4008 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z999 68),Z5581,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2029,(R (R Z7287 u46 46) u47 47),Z2029,Z2029⟩,Z2897⟩,⟨⟨(R u65 Z202 65),Z4698,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),Z5850,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2235,Z7567,Z2235,Z2235⟩,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4869 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1568,(R Z6775 u46 46),Z1568,Z1568⟩,⟨Z2489,(R (R (R Z7786 u64 64) u95 95) u128 128),Z2489,Z2489⟩,Z3538⟩,⟨⟨(R u79 Z738 79),Z5231,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1865,(R (R (R Z7035 u47 47) u64 64) u128 128),Z1865,Z1865⟩,(R u53 Z2729 53),Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z5691,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2059,(R (R Z7366 u46 46) u95 95),Z2059,Z2059⟩,(R u121 Z2937 121)⟩,⟨⟨Z254,Z4730,Z254,Z254⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u58 58),(R Z6133 u95 95),(R (R u26 (R Z1311 u25 25) 26) u58 58),(R (R u26 (R Z1311 u25 25) 26) u58 58)⟩,⟨Z2273,(R (R Z7626 u64 64) u128 128),Z2273,Z2273⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨(R Z543 u91 91),(R Z4899 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1700 65),(R Z6845 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2606 114),(R (R Z7826 u64 64) u128 128),(R u114 Z2606 114),(R u114 Z2606 114)⟩,Z3591⟩,⟨⟨(R Z780 u15 15),Z5281,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1947,(R Z7079 u47 47),Z1947,Z1947⟩,Z2753,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4404,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,Z5743,Z1102,Z1102⟩,⟨Z2080,(R Z7441 u47 47),Z2080,Z2080⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z334,(R Z4773 u78 78),Z334,Z334⟩,⟨(R u96 Z1439 96),(R (R Z6565 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R Z7682 u46 46) u47 47),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u68 Z583 68),(R Z5112 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1797,(R (R Z6900 u64 64) u128 128),Z1797,Z1797⟩,(R Z2661 u113 113),Z3651⟩,⟨⟨(R u65 Z845 65),Z5311,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R Z7133 u46 46),Z1968,Z1968⟩,(R u53 Z2809 53),Z3858⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4552,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1165,Z5808,Z1165,Z1165⟩,⟨(R (R Z2215 u41 41) u47 47),(R (R Z7500 u64 64) u128 128),(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,(R Z3076 u58 58)⟩,⟨⟨(R u68 Z372 68),(R Z4825 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1499 u95 95),(R Z6727 u46 46),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2445 79),(R Z7750 u46 46),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3446⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5164 u86 86),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1831 4),(R Z6979 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2699,Z3710⟩,⟨⟨Z956,Z5541,Z956,Z956⟩,⟨Z2007,(R Z7198 u46 46),Z2007,Z2007⟩,(R u117 Z2847 117),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z5585,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2036,Z7297,Z2036,Z2036⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z212 65),Z4712,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),Z5864,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,(R (R Z7577 u64 64) u128 128),Z2239,Z2239⟩,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u42 Z453 42),(R Z4874 u78 78),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R u96 Z1646 96),Z6787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2498,(R (R (R Z7791 u46 46) u47 47) u95 95),Z2498,Z2498⟩,Z3550⟩,⟨⟨(R u79 Z746 79),Z5247,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z7048,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R (R u53 Z2736 53) u61 61),Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4188 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z5704,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2065,(R (R Z7391 u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4754 u78 78) u86 86),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u27 Z1347 27),(R (R Z6229 u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2278,(R (R Z7632 u64 64) u128 128),Z2278,Z2278⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u4 Z554 4),(R Z4903 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1739,(R (R Z6862 u64 64) u128 128),Z1739,Z1739⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z7837 u46 46) u47 47),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3596⟩,⟨⟨(R Z784 u32 32),Z5293,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1951,(R (R Z7094 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2761 53),Z3827⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4419,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1135,Z5747,Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R (R Z7457 u46 46) u95 95),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z341 4),(R Z4780 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1450,(R Z6657 u46 46),Z1450,Z1450⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7693 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3373⟩,⟨⟨(R u68 Z590 68),(R Z5131 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1805,(R Z6928 u46 46),Z1805,Z1805⟩,Z2671,Z3677⟩,⟨⟨(R Z859 u113 113),Z5525,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1972,(R Z7149 u47 47),Z1972,Z1972⟩,(R u53 Z2819 53),Z3862⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4611,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1177 u95 95),Z5812,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2220,(R (R Z7511 u64 64) u128 128),Z2220,Z2220⟩,Z3093⟩,⟨⟨(R u68 Z379 68),(R Z4844 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u26 Z1507 26),Z6734,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2454,(R (R Z7758 u64 64) u128 128),Z2454,Z2454⟩,Z3470⟩,⟨⟨Z657,(R Z5177 u86 86),Z657,Z657⟩,⟨(R u4 Z1837 4),(R Z6997 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u114 Z2704 114),Z3719⟩,⟨⟨(R Z968 u91 91),Z5556,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2011,(R (R Z7226 u64 64) u128 128),Z2011,Z2011⟩,Z2871,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5661,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,(R Z7328 u46 46),Z2044,Z2044⟩,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z219 65),Z4717,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),Z5869,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2243 42),(R Z7593 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4886 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z6814 u46 46),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2505 u128 128),(R Z7799 u46 46),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3568⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z5259,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u117 Z1909 117),Z7058,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2741 117),Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4246,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,Z5720,Z1088,Z1088⟩,⟨Z2070,(R (R Z7397 u64 64) u128 128),Z2070,Z2070⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z306 u15 15),(R (R Z4761 u78 78) u86 86),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u27 (R Z1364 u25 25) 27),(R Z6457 u95 95),(R u27 (R Z1364 u25 25) 27),(R u27 (R Z1364 u25 25) 27)⟩,⟨(R Z2290 u106 106),(R Z7649 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3323⟩,⟨⟨(R u4 Z561 4),(R Z5071 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1765,(R (R Z6873 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2634,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2634,Z2634⟩,Z3633⟩,⟨⟨(R u79 Z793 79),Z5297,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1957,(R Z7114 u46 46),Z1957,Z1957⟩,(R u117 Z2781 117),Z3831⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4509,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1146,Z5751,Z1146,Z1146⟩,⟨(R (R u42 (R Z2160 u41 41) 42) u58 58),(R Z7476 u47 47),(R (R u42 (R Z2160 u41 41) 42) u58 58),(R (R u42 (R Z2160 u41 41) 42) u58 58)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z351 4),(R Z4814 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1472 u25 25) u61 61),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7722 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3386⟩,⟨⟨(R u45 Z606 45),(R Z5144 u86 86),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1815,(R (R Z6945 u64 64) u128 128),Z1815,Z1815⟩,(R Z2690 u50 50),Z3686⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z5530,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1976,(R (R Z7162 u64 64) u128 128),Z1976,Z1976⟩,(R u117 Z2833 117),Z3873⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4656,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1181 u95 95),Z5816,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,(R (R Z7530 u64 64) u128 128),Z2224,Z2224⟩,(R Z3100 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4848 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u26 Z1517 26),Z6742,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3495⟩,⟨⟨Z664,(R Z5189 u86 86),Z664,Z664⟩,⟨(R u68 Z1853 68),(R (R Z7015 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2710,Z3727⟩,⟨⟨(R u4 Z978 4),Z5568,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2016,(R (R Z7256 u64 64) u128 128),Z2016,Z2016⟩,(R Z2881 u64 64),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4048 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z5677,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2055,(R Z7349 u46 46),Z2055,Z2055⟩,(R u121 Z2931 121)⟩,⟨⟨Z242,Z4725,Z242,Z242⟩,⟨(R u26 Z1302 26),Z5957,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2249,(R (R (R Z7604 u64 64) u95 95) u128 128),Z2249,Z2249⟩,Z3229⟩,⟨⟨(R Z515 u15 15),(R Z4895 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),(R Z6835 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3575⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨Z1937,Z7072,Z1937,Z1937⟩,(R u117 Z2749 117),Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4375,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,Z5724,Z1098,Z1098⟩,⟨Z2076,(R (R Z7422 u64 64) u128 128),Z2076,Z2076⟩,(R u57 Z3002 57)⟩,⟨⟨Z317,(R (R Z4766 u78 78) u86 86),Z317,Z317⟩,⟨(R u27 (R u26 Z1397 26) 27),(R (R Z6529 u64 64) u128 128),(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,⟨(R Z2294 u106 106),(R (R Z7666 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3339⟩,⟨⟨(R u68 Z574 68),(R Z5106 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1788,(R (R (R Z6882 u47 47) u64 64) u128 128),Z1788,Z1788⟩,⟨Z2649,(R (R (R Z7852 u47 47) u64 64) u128 128),Z2649,Z2649⟩,Z3642⟩,⟨⟨Z811,Z5307,Z811,Z811⟩,⟨Z1964,Z7118,Z1964,Z1964⟩,(R u117 Z2787 117),Z3839⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4545,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1155,Z5799,Z1155,Z1155⟩,⟨Z2198,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2198,Z2198⟩,Z3072⟩,⟨⟨(R u68 Z365 68),(R Z4821 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1495 u95 95),Z6714,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2435,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2435,Z2435⟩,Z3425⟩,⟨⟨(R u45 Z619 45),(R Z5160 u86 86),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨(R u4 Z1822 4),(R Z6968 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u114 Z2695 114),Z3694⟩,⟨⟨(R u27 Z935 27),Z5537,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z2001 u47 47),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2843 117),Z3877⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4665,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1195,Z5846,Z1195,Z1195⟩,⟨Z2230,(R (R Z7556 u64 64) u128 128),Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z422 65),(R Z4855 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1530 96),(R Z6760 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2482,(R Z7777 u95 95),Z2482,Z2482⟩,Z3528⟩,⟨⟨(R u79 Z732 79),Z5224,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u68 Z1860 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2724 53),Z3738⟩,⟨⟨(R u4 Z986 4),Z5577,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2025,(R Z7274 u46 46),Z2025,Z2025⟩,(R Z2885 u64 64),(R Z3981 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4016 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z5582,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2030,Z2030⟩,Z2901⟩,⟨⟨(R u65 Z206 65),Z4701,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1215,Z5851,Z1215,Z1215⟩,⟨Z2236,(R Z7574 u46 46),Z2236,Z2236⟩,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4871 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1571 27),(R (R Z6778 u64 64) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2491,(R (R Z7787 u46 46) u95 95),Z2491,Z2491⟩,Z3540⟩,⟨⟨(R u79 Z740 79),Z5232,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1871,(R (R Z7036 u64 64) u128 128),Z1871,Z1871⟩,(R u53 Z2731 53),Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4185 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z5701,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2060,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2060,Z2060⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4731,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u58 58),(R Z6153 u46 46),(R (R u26 (R Z1312 u25 25) 26) u58 58),(R (R u26 (R Z1312 u25 25) 26) u58 58)⟩,⟨Z2274,(R (R Z7627 u46 46) u47 47),Z2274,Z2274⟩,(R Z3258 u128 128)⟩,⟨⟨Z546,(R Z4900 u78 78),Z546,Z546⟩,⟨(R Z1706 u113 113),(R (R Z6847 u64 64) u128 128),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3593⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z5282,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R Z1948 u46 46),(R (R Z7081 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2755 53),Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4416,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,Z5744,Z1129,Z1129⟩,⟨Z2081,(R (R Z7443 u64 64) u128 128),Z2081,Z2081⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z335 4),(R Z4775 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z6568 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61)⟩,Z3355⟩,⟨⟨(R u68 Z586 68),(R Z5113 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1799,Z6903,Z1799,Z1799⟩,(R Z2663 u113 113),Z3671⟩,⟨⟨(R u65 Z849 65),Z5312,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,(R (R Z7136 u64 64) u128 128),Z1969,Z1969⟩,(R u53 Z2810 53),Z3859⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4595,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,Z5809,Z1167,Z1167⟩,⟨Z2216,Z7501,Z2216,Z2216⟩,Z3086⟩,⟨⟨(R u68 Z373 68),(R Z4838 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1500,(R (R Z6730 u64 64) u128 128),Z1500,Z1500⟩,⟨(R u79 Z2446 79),(R (R Z7753 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3454⟩,⟨⟨Z653,(R Z5174 u86 86),Z653,Z653⟩,⟨(R u4 Z1833 4),(R (R Z6981 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2700,Z3712⟩,⟨⟨(R Z964 u91 91),Z5552,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2008,(R (R Z7201 u64 64) u128 128),Z2008,Z2008⟩,(R u117 Z2848 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4036 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z5586,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2038,(R Z7303 u46 46),Z2038,Z2038⟩,Z2908⟩,⟨⟨(R u65 Z213 65),Z4713,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),Z5865,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,Z7586,Z2240,Z2240⟩,Z3203⟩,⟨⟨(R u42 (R u26 Z456 26) 42),(R Z4875 u78 78),(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u96 Z1649 96),(R Z6789 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2502,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z2502,Z2502⟩,Z3563⟩,⟨⟨(R u79 Z749 79),Z5249,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u117 Z1900 117),(R Z7049 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2737 117),Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4228,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1070 u86 86),Z5706,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2066,(R (R Z7392 u46 46) u47 47),Z2066,Z2066⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨Z281,(R (R Z4756 u78 78) u86 86),Z281,Z281⟩,⟨(R u27 Z1349 27),(R (R Z6345 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2285,(R Z7640 u47 47),Z2285,Z2285⟩,(R Z3263 u95 95)⟩,⟨⟨(R u4 Z555 4),(R Z5059 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u114 Z1744 114),(R (R Z6868 u64 64) u128 128),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3613⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5294,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1952,Z7095,Z1952,Z1952⟩,(R u53 Z2762 53),Z3828⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4420,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1137,Z5748,Z1137,Z1137⟩,⟨(R u42 Z2151 42),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z345 4),(R Z4781 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1469 u25 25) u61 61),(R (R Z6669 u64 64) u128 128),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z7696 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3382⟩,⟨⟨(R u68 Z592 68),(R Z5134 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1808,Z6934,Z1808,Z1808⟩,Z2673,Z3680⟩,⟨⟨Z864,Z5527,Z864,Z864⟩,⟨Z1973,(R (R Z7151 u64 64) u128 128),Z1973,Z1973⟩,(R u53 Z2820 53),Z3863⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4613,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z5813,Z1178,Z1178⟩,⟨Z2221,Z7520,Z2221,Z2221⟩,Z3094⟩,⟨⟨Z387,(R Z4845 u78 78),Z387,Z387⟩,⟨Z1508,Z6737,Z1508,Z1508⟩,⟨Z2472,(R Z7759 u46 46),Z2472,Z2472⟩,Z3471⟩,⟨⟨Z658,(R Z5183 u86 86),Z658,Z658⟩,⟨(R u4 Z1838 4),(R (R Z7000 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u114 Z2706 114),Z3721⟩,⟨⟨(R Z969 u91 91),Z5557,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2012,(R (R Z7237 u64 64) u128 128),Z2012,Z2012⟩,Z2875,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4045 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5662,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2047,(R (R Z7331 u64 64) u128 128),Z2047,Z2047⟩,(R u57 Z2920 57)⟩,⟨⟨Z225,Z4718,Z225,Z225⟩,⟨(R (R Z1282 u90 90) u91 91),Z5870,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u42 Z2244 42),(R Z7594 u47 47),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4887 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6823,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R Z2506 u128 128),Z7801,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3569⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z5263,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u117 Z1913 117),(R Z7064 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2743 117),Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4248,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,Z5721,Z1090,Z1090⟩,⟨Z2071,(R Z7408 u47 47),Z2071,Z2071⟩,Z2999⟩,⟨⟨Z310,(R (R Z4763 u78 78) u86 86),Z310,Z310⟩,⟨(R u27 (R Z1367 u25 25) 27),(R (R Z6489 u64 64) u128 128),(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,⟨(R Z2291 u106 106),(R (R Z7651 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3325⟩,⟨⟨(R u4 Z563 4),(R Z5072 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1773,(R (R Z6877 u64 64) u128 128),Z1773,Z1773⟩,⟨Z2635,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2635,Z2635⟩,Z3635⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5303,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1959,(R Z7115 u47 47),Z1959,Z1959⟩,(R u117 Z2782 117),Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4510,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z5752,Z1151,Z1151⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R Z7478 u64 64) u128 128),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z352 4),(R Z4815 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1473 u25 25) u61 61),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2432,(R (R Z7726 u64 64) u128 128),Z2432,Z2432⟩,Z3390⟩,⟨⟨(R u45 Z608 45),(R Z5146 u86 86),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨Z1816,(R Z6956 u47 47),Z1816,Z1816⟩,(R Z2692 u50 50),Z3689⟩,⟨⟨Z917,Z5531,Z917,Z917⟩,⟨Z1977,(R (R Z7166 u64 64) u128 128),Z1977,Z1977⟩,(R u117 Z2834 117),Z3874⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4662,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z5843,Z1182,Z1182⟩,⟨Z2225,(R (R Z7535 u46 46) u95 95),Z2225,Z2225⟩,(R Z3101 u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4850 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u26 Z1518 26),(R Z6744 u46 46),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7766 u47 47),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3501⟩,⟨⟨Z666,(R Z5191 u86 86),Z666,Z666⟩,⟨(R u68 Z1854 68),(R Z7018 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2717,Z3733⟩,⟨⟨(R u4 Z980 4),Z5569,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2020,(R (R Z7261 u46 46) u95 95),Z2020,Z2020⟩,Z2882,(R (R Z3977 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4169 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),Z5678,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2056,(R (R Z7352 u64 64) u128 128),Z2056,Z2056⟩,(R u121 Z2933 121)⟩,⟨⟨Z248,Z4726,Z248,Z248⟩,⟨(R u26 Z1305 26),(R Z6017 u47 47),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u42 Z2254 42),Z7613,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z523,(R Z4896 u78 78),Z523,Z523⟩,⟨(R u65 Z1692 65),Z6837,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2598 114),Z7821,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3577⟩,⟨⟨Z771,Z5267,Z771,Z771⟩,⟨Z1940,Z7076,Z1940,Z1940⟩,(R u117 Z2750 117),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4378,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z5734,Z1099,Z1099⟩,⟨Z2077,Z7428,Z2077,Z2077⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u79 Z322 79),(R (R Z4767 u78 78) u86 86),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u27 (R u26 Z1398 26) 27),(R (R Z6532 u64 64) u128 128),(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,⟨(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z7672 u64 64) u128 128),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61)⟩,Z3341⟩,⟨⟨(R u68 Z577 68),(R Z5108 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,(R (R Z6883 u64 64) u128 128),Z1789,Z1789⟩,Z2658,Z3644⟩,⟨⟨(R u1 Z814 1),Z5308,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,(R Z7124 u46 46),Z1965,Z1965⟩,Z2806,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4547,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1156,Z5800,Z1156,Z1156⟩,⟨Z2209,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2209,Z2209⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4822 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1496 u95 95),Z6716,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2436 79),(R (R Z7737 u46 46) u95 95),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3427⟩,⟨⟨(R Z620 u15 15),(R Z5161 u86 86),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u4 Z1825 4),(R (R Z6970 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u114 Z2696 114),Z3696⟩,⟨⟨Z940,Z5538,Z940,Z940⟩,⟨(R Z2003 u47 47),(R (R Z7172 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2844 117),Z3878⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4670,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1198,Z5847,Z1198,Z1198⟩,⟨Z2232,(R (R Z7561 u46 46) u47 47),Z2232,Z2232⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z424 65),(R Z4856 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z6763 u64 64) u128 128),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2484,(R (R Z7778 u46 46) u95 95),Z2484,Z2484⟩,Z3530⟩,⟨⟨(R u79 Z733 79),Z5226,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u68 Z1862 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2725 53),Z3739⟩,⟨⟨(R u4 Z987 4),Z5578,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2026,(R (R Z7282 u64 64) u128 128),Z2026,Z2026⟩,Z2891,(R Z3983 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),Z5583,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2032,Z2032⟩,Z2904⟩,⟨⟨(R u65 Z207 65),Z4702,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),Z5852,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2237,(R Z7575 u47 47),Z2237,Z2237⟩,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z436,(R Z4872 u78 78),Z436,Z436⟩,⟨(R u96 Z1643 96),Z6781,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2493,(R (R Z7788 u47 47) u95 95),Z2493,Z2493⟩,Z3543⟩,⟨⟨(R u79 Z742 79),Z5233,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u53 Z1874 53),Z7038,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2732 53),Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4186 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z5702,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2061,(R Z7384 u46 46),Z2061,Z2061⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z277 u86 86),Z4732,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R Z6165 u64 64) u128 128),(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R u26 (R Z1313 u25 25) 26) u58 58)⟩,⟨Z2275,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z4901 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1712,(R (R Z6852 u46 46) u95 95),Z1712,Z1712⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3594⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z5283,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1949 u46 46),Z7087,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2756 53),Z3823⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4417,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1132,Z5745,Z1132,Z1132⟩,⟨Z2082,(R Z7449 u46 46),Z2082,Z2082⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u4 Z339 4),(R Z4777 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1447,(R Z6581 u95 95),Z1447,Z1447⟩,⟨Z2388,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2388,Z2388⟩,Z3357⟩,⟨⟨(R u68 Z587 68),(R Z5114 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1802,Z6910,Z1802,Z1802⟩,(R Z2665 u113 113),Z3674⟩,⟨⟨(R u65 Z851 65),Z5521,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1970,(R (R Z7141 u46 46) u95 95),Z1970,Z1970⟩,(R u53 Z2817 53),Z3860⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4596,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1174,Z5810,Z1174,Z1174⟩,⟨Z2217,(R Z7509 u47 47),Z2217,Z2217⟩,Z3088⟩,⟨⟨(R u68 Z377 68),(R Z4840 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1505 26),Z6732,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u79 Z2447 79),(R Z7755 u46 46),(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3456⟩,⟨⟨Z654,(R Z5175 u86 86),Z654,Z654⟩,⟨(R u4 Z1834 4),(R Z6989 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2701,Z3713⟩,⟨⟨Z966,Z5554,Z966,Z966⟩,⟨Z2009,(R (R Z7214 u64 64) u128 128),Z2009,Z2009⟩,Z2857,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5654,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R (R Z7306 u64 64) u128 128),Z2040,Z2040⟩,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z214 65),Z4714,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u86 86),Z5867,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2241,(R (R Z7587 u64 64) u128 128),Z2241,Z2241⟩,Z3204⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R Z4884 u78 78),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z6792 u64 64) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R Z2503 u128 128),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3564⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z5251,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u117 Z1903 117),(R (R Z7052 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2739 117),Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4242,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1079,Z5707,Z1079,Z1079⟩,⟨Z2067,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z302 u15 15),(R (R Z4757 u78 78) u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u27 Z1358 27),(R Z6385 u46 46),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2287,Z7641,Z2287,Z2287⟩,Z3319⟩,⟨⟨(R u4 Z557 4),(R Z5064 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u114 Z1750 114),(R Z6870 u46 46),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2613,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2613,Z2613⟩,Z3620⟩,⟨⟨(R u79 Z791 79),Z5295,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1954,(R Z7103 u46 46),Z1954,Z1954⟩,(R u53 Z2763 53),Z3829⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4505,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1141,Z5749,Z1141,Z1141⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R Z7467 u64 64) u128 128),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z346 4),(R Z4782 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1470 u25 25) u61 61),(R Z6673 u46 46),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7701 u46 46) u95 95),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3384⟩,⟨⟨Z595,(R Z5137 u86 86),Z595,Z595⟩,⟨Z1813,Z6940,Z1813,Z1813⟩,Z2683,Z3683⟩,⟨⟨(R u26 Z875 26),Z5528,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1974,(R (R Z7157 u64 64) u128 128),Z1974,Z1974⟩,(R u53 Z2821 53),Z3866⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4617,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1179 u95 95),Z5814,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2222,(R (R Z7521 u64 64) u128 128),Z2222,Z2222⟩,Z3098⟩,⟨⟨(R u1 Z389 1),(R Z4846 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1509,Z6738,Z1509,Z1509⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7762 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3472⟩,⟨⟨Z660,(R Z5186 u86 86),Z660,Z660⟩,⟨(R u68 Z1848 68),(R (R Z7005 u46 46) u95 95),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u114 Z2707 114),Z3722⟩,⟨⟨Z970,Z5558,Z970,Z970⟩,⟨Z2013,(R (R Z7247 u64 64) u128 128),Z2013,Z2013⟩,Z2878,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4046 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5673,Z1018,Z1018⟩,⟨Z2052,(R Z7339 u46 46),Z2052,Z2052⟩,(R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u61 61)⟩,⟨⟨Z228,Z4721,Z228,Z228⟩,⟨(R u26 Z1299 26),Z5871,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u42 Z2245 42),(R (R Z7596 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4888 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1659,(R Z6825 u46 46),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7806,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z5264,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1924,(R (R Z7067 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2744 117),Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4249,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,Z5722,Z1093,Z1093⟩,⟨Z2072,(R (R Z7410 u64 64) u128 128),Z2072,Z2072⟩,(R u57 Z3000 57)⟩,⟨⟨(R u79 Z315 79),(R (R Z4764 u78 78) u86 86),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1394,(R (R Z6492 u64 64) u128 128),Z1394,Z1394⟩,⟨(R Z2292 u106 106),(R (R Z7656 u46 46) u95 95),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3331⟩,⟨⟨(R u4 Z564 4),(R Z5103 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1782,(R (R Z6878 u46 46) u47 47),Z1782,Z1782⟩,⟨Z2639,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2639,Z2639⟩,Z3639⟩,⟨⟨(R u96 Z803 96),Z5305,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1961,Z7116,Z1961,Z1961⟩,(R u117 (R u114 Z2784 114) 117),Z3835⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4528,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1152,Z5797,Z1152,Z1152⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z7482 u64 64) u128 128),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,Z3052⟩,⟨⟨(R u4 Z353 4),(R Z4817 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1479,(R (R (R Z6705 u47 47) u64 64) u128 128),Z1479,Z1479⟩,⟨Z2433,(R (R Z7727 u46 46) u47 47),Z2433,Z2433⟩,Z3422⟩,⟨⟨(R u45 Z609 45),(R Z5147 u86 86),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1817,(R (R Z6958 u64 64) u128 128),Z1817,Z1817⟩,(R u114 Z2693 114),Z3691⟩,⟨⟨(R u27 Z926 27),Z5533,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1984,(R (R Z7167 u46 46) u47 47),Z1984,Z1984⟩,(R u117 Z2835 117),Z3875⟩⟩,⟨⟨⟨Z175,Z4663,Z175,Z175⟩,⟨Z1185,Z5844,Z1185,Z1185⟩,⟨Z2226,(R (R (R Z7538 u64 64) u95 95) u128 128),Z2226,Z2226⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4852 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u26 Z1519 26),(R (R Z6747 u64 64) u128 128),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3505⟩,⟨⟨Z669,(R Z5192 u86 86),Z669,Z669⟩,⟨(R u68 Z1857 68),(R (R Z7021 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2721 53),Z3735⟩,⟨⟨(R u4 Z982 4),Z5570,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2021,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2021,Z2021⟩,(R Z2883 u64 64),(R (R Z3979 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4177 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5679,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2057,(R Z7358 u46 46),Z2057,Z2057⟩,(R u121 Z2934 121)⟩,⟨⟨Z249,Z4727,Z249,Z249⟩,⟨(R u26 (R Z1309 u25 25) 26),(R (R Z6025 u64 64) u128 128),(R u26 (R Z1309 u25 25) 26),(R u26 (R Z1309 u25 25) 26)⟩,⟨(R u42 Z2258 42),(R (R Z7617 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u79 Z526 79),(R Z4897 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u65 Z1694 65),(R (R Z6838 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2600 114),(R (R Z7822 u64 64) u128 128),(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3579⟩,⟨⟨Z773,Z5278,Z773,Z773⟩,⟨(R Z1945 u46 46),Z7077,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2751 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4386,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,Z5735,Z1100,Z1100⟩,⟨Z2078,(R (R Z7433 u64 64) u128 128),Z2078,Z2078⟩,(R u57 Z3010 57)⟩,⟨⟨(R u79 Z327 79),(R Z4770 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u26 Z1409 26),(R Z6533 u95 95),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z7677 u64 64) u128 128),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61)⟩,Z3351⟩,⟨⟨(R u68 Z580 68),(R Z5110 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1794,(R Z6897 u46 46),Z1794,Z1794⟩,Z2659,Z3645⟩,⟨⟨(R u65 Z840 65),Z5309,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R Z7125 u47 47),Z1966,Z1966⟩,(R u53 Z2807 53),Z3841⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4549,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,Z5801,Z1158,Z1158⟩,⟨(R (R Z2210 u41 41) u47 47),(R (R Z7488 u64 64) u128 128),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4823 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1497 u95 95),Z6719,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2437 79),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3430⟩,⟨⟨(R u79 Z637 79),(R Z5162 u86 86),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1827 4),Z6976,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2697,Z3707⟩,⟨⟨Z947,Z5539,Z947,Z947⟩,⟨Z2004,Z7191,Z2004,Z2004⟩,(R u117 Z2845 117),Z3879⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4672,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1207 u32 32),Z5848,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2233,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2233,Z2233⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z427 65),(R Z4857 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1564 27),Z6764,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2485,(R (R (R Z7781 u64 64) u95 95) u128 128),Z2485,Z2485⟩,Z3531⟩,⟨⟨(R u79 Z735 79),Z5228,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u68 Z1863 68),(R (R Z7031 u46 46) u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2726 53),Z3741⟩,⟨⟨(R u4 Z989 4),Z5579,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2027,(R Z7283 u46 46),Z2027,Z2027⟩,Z2892,(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4029 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z5584,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,(R (R Z7292 u64 64) u128 128),Z2033,Z2033⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z208 65),Z4710,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1217 96),Z5863,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2238,Z7576,Z2238,Z2238⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u26 Z446 26),(R Z4873 u78 78),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u96 Z1644 96),Z6783,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2495,(R (R (R Z7790 u64 64) u95 95) u128 128),Z2495,Z2495⟩,Z3545⟩,⟨⟨(R u79 Z744 79),Z5234,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z7042,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u53 Z2735 53),Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4187 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z5703,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2064,(R (R Z7387 u64 64) u128 128),Z2064,Z2064⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4751 u78 78) u86 86),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u27 Z1346 27),(R (R Z6168 u64 64) u128 128),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2276,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2276,Z2276⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u4 Z551 4),(R Z4902 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1735 u50 50),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7832 u64 64) u128 128),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3595⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5284,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1950 u46 46),(R Z7091 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2757 53),Z3826⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4418,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1134,Z5746,Z1134,Z1134⟩,⟨(R u121 Z2123 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u4 Z340 4),(R Z4779 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1449,(R (R Z6589 u47 47) u95 95),Z1449,Z1449⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z7687 u64 64) u128 128),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3359⟩,⟨⟨(R u68 Z589 68),(R Z5129 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1803,(R (R Z6916 u64 64) u128 128),Z1803,Z1803⟩,Z2666,Z3675⟩,⟨⟨(R u65 Z854 65),Z5523,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,(R (R (R Z7144 u64 64) u95 95) u128 128),Z1971,Z1971⟩,(R u53 Z2818 53),Z3861⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4610,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1176 u95 95),Z5811,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2219,Z7510,Z2219,Z2219⟩,Z3092⟩,⟨⟨(R u68 Z378 68),(R Z4842 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u26 Z1506 26),Z6733,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2448 u109 109),(R Z7756 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3469⟩,⟨⟨Z655,(R Z5176 u86 86),Z655,Z655⟩,⟨(R u4 Z1836 4),(R (R Z6991 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u114 Z2703 114),Z3718⟩,⟨⟨(R Z967 u91 91),Z5555,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2010,(R Z7223 u46 46),Z2010,Z2010⟩,Z2859,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4042 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5658,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2042,(R (R Z7319 u64 64) u128 128),Z2042,Z2042⟩,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z218 65),Z4716,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),Z5868,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z7588 u95 95),Z2242,Z2242⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4885 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z6805 u64 64) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z7797,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3566⟩,⟨⟨(R u79 Z753 79),Z5256,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u117 Z1907 117),Z7053,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2740 117),Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4245,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,Z5718,Z1087,Z1087⟩,⟨Z2068,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2068,Z2068⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R Z303 u15 15),(R (R Z4759 u78 78) u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u27 (R Z1363 u25 25) 27),(R (R Z6445 u64 64) u128 128),(R u27 (R Z1363 u25 25) 27),(R u27 (R Z1363 u25 25) 27)⟩,⟨(R Z2289 u106 106),(R (R Z7642 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3321⟩,⟨⟨(R u4 Z560 4),(R Z5068 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1760 u106 106),(R Z6871 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R (R Z7842 u64 64) u128 128),Z2623,Z2623⟩,Z3632⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5296,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1955,(R (R Z7106 u64 64) u128 128),Z1955,Z1955⟩,(R u117 (R u114 Z2780 114) 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4506,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1143,Z5750,Z1143,Z1143⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R Z7473 u64 64) u128 128),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z347 4),(R Z4783 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1471 u61 61),(R (R Z6685 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z7704 u64 64) u95 95) u128 128),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3385⟩,⟨⟨Z599,(R Z5139 u86 86),Z599,Z599⟩,⟨Z1814,(R Z6942 u46 46),Z1814,Z1814⟩,Z2684,Z3684⟩,⟨⟨(R Z887 u50 50),Z5529,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1975,(R Z7160 u47 47),Z1975,Z1975⟩,(R u53 Z2822 53),Z3868⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4620,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1180 u95 95),Z5815,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2223,(R Z7528 u47 47),Z2223,Z2223⟩,(R Z3099 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4847 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1510,Z6740,Z1510,Z1510⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z7763 u46 46) u47 47),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3475⟩,⟨⟨Z663,(R Z5187 u86 86),Z663,Z663⟩,⟨(R u68 Z1851 68),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2709,Z3725⟩,⟨⟨(R u4 Z976 4),Z5567,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2014,(R Z7253 u46 46),Z2014,Z2014⟩,(R Z2880 u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4047 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5676,Z1023,Z1023⟩,⟨Z2053,(R (R Z7342 u64 64) u128 128),Z2053,Z2053⟩,(R u121 Z2930 121)⟩,⟨⟨Z236,Z4722,Z236,Z236⟩,⟨(R u26 Z1300 26),Z5872,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2248,(R (R Z7601 u46 46) u95 95),Z2248,Z2248⟩,Z3211⟩,⟨⟨Z493,(R Z4894 u78 78),Z493,Z493⟩,⟨(R u1 Z1663 1),(R (R Z6828 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3574⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5265,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1928,Z7071,Z1928,Z1928⟩,(R u117 Z2745 117),Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4250,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,Z5723,Z1097,Z1097⟩,⟨Z2073,(R Z7419 u46 46),Z2073,Z2073⟩,(R u57 Z3001 57)⟩,⟨⟨(R u79 Z316 79),(R (R Z4765 u78 78) u86 86),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u27 (R u26 Z1396 26) 27),(R Z6517 u46 46),(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,⟨Z2293,(R (R (R Z7659 u64 64) u95 95) u128 128),Z2293,Z2293⟩,Z3337⟩,⟨⟨(R u4 Z566 4),(R Z5104 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1787,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1787,Z1787⟩,⟨Z2645,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2645,Z2645⟩,Z3641⟩,⟨⟨(R u96 Z804 96),Z5306,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1963,(R (R Z7117 u64 64) u128 128),Z1963,Z1963⟩,(R u117 (R u114 Z2785 114) 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4542,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1153,Z5798,Z1153,Z1153⟩,⟨Z2189,(R (R Z7483 u46 46) u47 47),Z2189,Z2189⟩,Z3062⟩,⟨⟨(R u68 Z361 68),(R Z4819 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1481,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1481,Z1481⟩,⟨(R u79 Z2434 79),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3424⟩,⟨⟨(R u45 Z618 45),(R Z5158 u86 86),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1818,(R Z6967 u46 46),Z1818,Z1818⟩,(R u114 Z2694 114),Z3692⟩,⟨⟨(R u27 Z928 27),Z5535,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R Z1998 u47 47),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2836 117),Z3876⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4664,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,Z5845,Z1186,Z1186⟩,⟨Z2228,(R Z7542 u46 46),Z2228,Z2228⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4854 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1520,Z6748,Z1520,Z1520⟩,⟨Z2481,(R (R Z7768 u64 64) u128 128),Z2481,Z2481⟩,Z3527⟩,⟨⟨(R Z677 u46 46),Z5223,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1859 68),(R Z7023 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2722 53),Z3737⟩,⟨⟨(R u4 Z984 4),Z5571,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2024,Z7273,Z2024,Z2024⟩,(R Z2884 u64 64),(R (R Z3980 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4181 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1043 53),Z5690,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2058,(R (R Z7361 u64 64) u128 128),Z2058,Z2058⟩,(R u121 Z2935 121)⟩,⟨⟨Z250,Z4729,Z250,Z250⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R Z6100 u64 64) u128 128),(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R u26 (R Z1310 u25 25) 26) u58 58)⟩,⟨Z2267,(R (R Z7622 u64 64) u128 128),Z2267,Z2267⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u79 Z532 79),(R Z4898 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1698 65),(R Z6844 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2602 114),(R Z7823 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3589⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z5280,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R Z1946 u46 46),(R Z7078 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u117 (R Z2752 u113 113) 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4402,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,Z5736,Z1101,Z1101⟩,⟨Z2079,(R Z7440 u46 46),Z2079,Z2079⟩,(R u57 Z3011 57)⟩,⟨⟨Z330,(R Z4772 u78 78),Z330,Z330⟩,⟨(R u96 Z1438 96),(R Z6553 u46 46),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z7681 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3352⟩,⟨⟨(R u68 Z581 68),(R Z5111 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1796,(R Z6898 u47 47),Z1796,Z1796⟩,(R Z2660 u113 113),Z3647⟩,⟨⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1967,(R (R Z7127 u64 64) u128 128),Z1967,Z1967⟩,(R u53 Z2808 53),Z3854⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4550,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z5807,Z1161,Z1161⟩,⟨(R (R Z2212 u41 41) u47 47),Z7499,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z4824 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1498,Z6725,Z1498,Z1498⟩,⟨Z2444,(R (R Z7747 u64 64) u128 128),Z2444,Z2444⟩,Z3441⟩,⟨⟨(R u79 Z639 79),(R Z5163 u86 86),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1828 4),(R Z6978 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2698,Z3708⟩,⟨⟨Z950,Z5540,Z950,Z950⟩,⟨Z2005,Z7197,Z2005,Z2005⟩,(R u117 Z2846 117),Z3880⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4696,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1208 u32 32),Z5849,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2234,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2234,Z2234⟩,Z3158⟩,⟨⟨(R u65 Z428 65),(R Z4858 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1566 27),Z6769,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2487,(R (R Z7783 u46 46) u95 95),Z2487,Z2487⟩,Z3533⟩,⟨⟨(R u79 Z736 79),Z5230,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u68 Z1864 68),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2728 53),Z3756⟩,⟨⟨(R u4 Z990 4),Z5580,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2028,(R (R Z7286 u64 64) u128 128),Z2028,Z2028⟩,Z2895,(R Z3996 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27848 ok27848)
