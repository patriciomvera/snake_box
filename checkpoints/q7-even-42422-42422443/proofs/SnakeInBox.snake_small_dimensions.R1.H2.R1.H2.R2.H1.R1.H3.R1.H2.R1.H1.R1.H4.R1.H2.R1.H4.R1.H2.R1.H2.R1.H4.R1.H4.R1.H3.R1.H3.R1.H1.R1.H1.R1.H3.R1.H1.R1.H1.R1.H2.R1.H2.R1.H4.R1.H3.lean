import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s38789 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375437) (lf 7969840201240773361690) (lf 90117)) (node (lf 99517145063587) (lf 138546786959388) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151028807) (lf 7896125296833490157620) (lf 56630151028807) (lf 56630151028807)) (node (lf 860261) (lf 855780694478536752) (lf 860261) (lf 860261))) (node (node (lf 1646745) (lf 3424627) (lf 1044936280431722544) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 1144039658134208540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432139) (lf 927853679464792140) (lf 14027432139) (lf 14027432139)) (node (lf 16040714415) (lf 5903597691702104670220) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715085) (lf 117658348462166) (lf 7674737355146901635140) (lf 10805715085)) (node (lf 134702859493557) (lf 1026938373388664918) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610133) (lf 9371972927815693402198) (lf 64327403610133) (lf 64327403610133)) (node (lf 1711436586065756268) (lf 6936642382528994508814) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1135019265209892940) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1035945568885194796) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913170636) (lf 140752723279892) (lf 16913170636) (lf 16913170636)) (node (lf 3162395) (lf 846777894948012052) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3424597) (lf 7231916398394055458848) (lf 1335431)) (node (lf 1035923583082487942) (lf 954862082686615580) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 124809066774616) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3416479) (lf 7969876242132420296752) (lf 11476885643)) (node (lf 131404458762415) (lf 810743601041932334) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 1135019264605634636) (lf 44535523106831) (lf 44535523106831)) (node (lf 13651140117477859147826) (lf 6493947545257412608012) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10403111059) (lf 98964972404780) (lf 1153040265822011472) (lf 10403111059)) (node (lf 170428463464470) (lf 918829986595848236) (lf 170428463464470) (lf 170428463464470)) (node (lf 16443416725) (lf 1022398488668962828) (lf 16443416725) (lf 16443416725)) (node (lf 14093884496544365527102) (lf 6936768483318561112078) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143888236557) (lf 1035944469373550597) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341871) (lf 9297969756748374245422) (lf 8523341871) (lf 8523341871)) (node (lf 17248690337) (lf 1022420479841370138) (lf 17248690337) (lf 17248690337)) (node (lf 3211559) (lf 936830092662407188) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3162463) (lf 1153024869437767712) (lf 1613957)) (node (lf 12416589993) (lf 927853678659469340) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9298077849736501100602) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 1044938474623098940) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 95666437472284) (lf 972880885953790012) (lf 1171471)) (node (lf 401453) (lf 1144013272002838580) (lf 401453) (lf 401453)) (node (lf 1071971074416656526) (lf 9298122896727891165262) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958565) (lf 1153009474932572172) (lf 958565) (lf 958565))) (node (node (lf 810731505810817156) (lf 927837189810274350) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559987) (lf 918836583665713196) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804250415255) (lf 1022431474018287628) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 1153030365788028942) (lf 3293443) (lf 3293443))) (node (node (lf 105014166282391) (lf 1035953267547095140) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926021586976) (lf 7822347324439237607470) (lf 175926021586976) (lf 175926021586976)) (node (lf 130307766132933) (lf 1022421579755667488) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 140749837615126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 335897) (lf 3506535) (lf 140749837729828) (lf 335897)) (node (lf 12550758539) (lf 116554273030172) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8412679170193105797178) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 1022435875957178438) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 125353386082332) (lf 7969876248729490063420) (lf 7600842271574514024582)) (node (lf 12148170899) (lf 1135019266887614540) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1026937269984641108) (lf 6107603027) (lf 6107603027)) (node (lf 17114783959) (lf 140749837533196) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 1135006071070359604) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 1144026463994478636) (lf 4094124061) (lf 4094124061)) (node (lf 14564384981) (lf 124804099981326) (lf 14564384981) (lf 14564384981)) (node (lf 3162383) (lf 6493974571253223391252) (lf 3162383) (lf 3162383))) (node (node (lf 10805829785) (lf 117658348077084) (lf 10805829785) (lf 10805829785)) (node (lf 97926090784102505085681668) (lf 9298122879135705120814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 124806919143462) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408193) (lf 7674566195271317061658) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3490125) (lf 7674728324857902694426) (lf 548871)) (node (lf 1026913085091496068) (lf 918829986595848220) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217785703672605851654) (lf 7822347327737772490804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 140749300326448) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1006739467) (lf 3252619) (lf 7305757426680649449520) (lf 1006739467)) (node (lf 34637904994343) (lf 95668115193900) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980237) (lf 9371873843126332932172) (lf 13758980237) (lf 13758980237)) (node (lf 7047094321) (lf 6493920523659648335884) (lf 7047094321) (lf 7047094321))) (node (node (lf 14027071633) (lf 126454441230341) (lf 8560226106682844512324) (lf 14027071633)) (node (lf 103915996881045) (lf 125354929586266) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368595) (lf 1135032458745249882) (lf 14564368595) (lf 14564368595)) (node (lf 14020088513050675347516) (lf 675618015739559950) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 50031738724379) (lf 963883575726948357) (lf 50031738724379) (lf 50031738724379)) (node (lf 16912982202) (lf 126450683035692) (lf 16912982202) (lf 16912982202)) (node (lf 69825364418639) (lf 846759199962005526) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473693) (lf 140749837598740) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3424599) (lf 855785095008075808) (lf 1597579)) (node (lf 3288670247) (lf 1035926877187244060) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1144013269855060020) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 17181728952) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 15944059559947) (lf 3539325) (lf 8560181059691454447664) (lf 15944059559947)) (node (lf 105015105872015) (lf 954858789118050350) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364581849158054887438) (lf 9298194953222417596492) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 7969687071156861091852) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 117656804573228) (lf 140753058463838) (lf 14161240211)) (node (lf 101716906541208) (lf 95663551791148) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232775721031) (lf 1022407284762116108) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 8560081961807954444302) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33537051025421) (lf 1026938371845161046) (lf 33537051025421) (lf 33537051025421)) (node (lf 140200551768223) (lf 7822257252446690033710) (lf 140200551768223) (lf 140200551768223)) (node (lf 843875) (lf 1022435873004388378) (lf 843875) (lf 843875)) (node (lf 3326247) (lf 7305604289999667413014) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3342687) (lf 1153029267484344352) (lf 581639)) (node (lf 1400875) (lf 1026932871938015260) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 927843783860142138) (lf 15638012101) (lf 15638012101)) (node (lf 893005) (lf 140750105829436) (lf 893005) (lf 893005))) (node (node (lf 81605370723237347941498886) (lf 102263641554972) (lf 882809992917844030) (lf 81605370723237347941498886)) (node (lf 97318457376912) (lf 963872585442574394) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436465229) (lf 1135020364117262414) (lf 5436465229) (lf 5436465229)) (node (lf 8389566549) (lf 6936723446222775697420) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813060) (lf 963865986829303854) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103916399583387) (lf 102260621656108) (lf 103916399583387) (lf 103916399583387)) (node (lf 972895731106496662) (lf 140752723214348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031887) (lf 1135033558256893957) (lf 105014032031887) (lf 105014032031887)) (node (lf 97322144410151951708749891) (lf 8486430111093989425198) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307497435301) (lf 1022435873407041568) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 1153024868766679062) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187975) (lf 3457387) (lf 7010555472807673069606) (lf 1187975)) (node (lf 24741897609229) (lf 1144030862041055260) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 1026922976333479994) (lf 13893197963) (lf 13893197963)) (node (lf 909359) (lf 1022435876628267088) (lf 909359) (lf 909359))) (node (node (lf 3288473615) (lf 138547525812252) (lf 891816086621175868) (lf 3288473615)) (node (lf 33538661834773) (lf 113260301598798) (lf 33538661834773) (lf 33538661834773)) (node (lf 6107586579) (lf 8486529211176512684116) (lf 6107586579) (lf 6107586579)) (node (lf 206715971502168) (lf 846753702068322316) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 2214797333) (lf 1135009369605242938) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 1026933971449659436) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 1022405086275698708) (lf 14564368537) (lf 14564368537)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 138549069316124) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1135002771931217966) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 1153009475872096282) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3490127) (lf 1153040262198132762) (lf 548899)) (node (lf 3154452519) (lf 95663551791132) (lf 3154452519) (lf 3154452519)) (node (lf 118211393167559) (lf 9371873829932193398836) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541313192) (lf 103366441852988) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5033287691) (lf 3449251) (lf 8560136023695180660784) (lf 5033287691)) (node (lf 91277957943850287122169894) (lf 113260301500460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432077) (lf 8486457149184428113996) (lf 14027432077) (lf 14027432077)) (node (lf 1657385143260282928) (lf 7674512144379207122956) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675923) (lf 138549069389948) (lf 7969930297422576746566) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1035953269224816740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368581) (lf 1144052852273938522) (lf 14564368581) (lf 14564368581)) (node (lf 16980549821) (lf 6493974567954688507918) (lf 16980549821) (lf 16980549821))) (node (node (lf 102815008776331) (lf 1035941170838618117) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 1135032458745249836) (lf 4228341807) (lf 4228341807)) (node (lf 1777873) (lf 1022435872735952918) (lf 1777873) (lf 1777873)) (node (lf 3244321) (lf 846758100114833428) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7158066364012550996100) (lf 3227993) (lf 1044936279357980704) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 927843783054671900) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 9371981916323250487348) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1022424880169648188) (lf 1941675) (lf 1941675))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 1153035865627951152) (lf 80999653353768227677749252)) (node (lf 8781442908838841073806) (lf 1035923582410866734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 954876376740692046) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056419) (lf 6493974566855176880140) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 126450682658821) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416516248) (lf 1144009971319816236) (lf 12416516248) (lf 12416516248)) (node (lf 52232641372183) (lf 101164465807372) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061709118554302) (lf 936849887092932622) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 33537050976269) (lf 1135024762163740677) (lf 33537050976269) (lf 33537050976269)) (node (lf 139650795946142) (lf 8486340039101441851438) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892579) (lf 1022407286104293408) (lf 1892579) (lf 1892579)) (node (lf 3457325) (lf 1153009475603660822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1630343) (lf 3424613) (lf 140748226543648) (lf 1630343)) (node (lf 3959808043) (lf 954876376337989660) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 9371873833230728282170) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693613) (lf 140752723623998) (lf 7315693613) (lf 7315693613))) (node (node (lf 96217938911371) (lf 116553869918215) (lf 140750240546878) (lf 96217938911371)) (node (lf 1466419) (lf 1135009371282964538) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 9371972923417646891086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 7231916387398939181068) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 1035923580733145134) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227824150620029098) (lf 1144016568389681196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1108003719927611542) (lf 1022405085873045518) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 6493947549655459119124) (lf 3211529) (lf 3211529))) (node (node (lf 855771900802187414) (lf 1144052852877934716) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624729795) (lf 954858784554647598) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1022408385884373028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 936831192174034966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3408241) (lf 1153024869840420902) (lf 1187973)) (node (lf 33538393350157) (lf 1135024762163740700) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 8486529196882861523002) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 140754334384208) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 102265185673274) (lf 1153035866433257532) (lf 5435957261)) (node (lf 11363716799950764785684) (lf 1144027565653999694) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14430134467) (lf 9371981933915436531796) (lf 14430134467) (lf 14430134467)) (node (lf 1024123) (lf 7674728317161321299980) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 927853678659469319) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 963886874261880876) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844703002650) (lf 846758100450377748) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277077) (lf 1153009475469443092) (lf 3277077) (lf 3277077))) (node (node (lf 12013854883) (lf 102258474057756) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 9371972905825460846638) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 101166881726512) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1153018271965249562) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 6936723457217891975200) (lf 1335429)) (node (lf 127005338427555) (lf 1144009971319816220) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 8486457135990288580660) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 124807724597316) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3187075) (lf 7969849220534656024624) (lf 13624254603)) (node (lf 97318524510351) (lf 125354929586220) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 8486466156383682871372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 1153002877862707212) (lf 958515) (lf 958515))) (node (node (lf 10134659219) (lf 95660598984709) (lf 972886377472131142) (lf 10134659219)) (node (lf 4228276247) (lf 1144040759793533030) (lf 4228276247) (lf 4228276247)) (node (lf 119311307415701) (lf 9372081023002843512934) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 6494001589552452780046) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 102265185853578) (lf 1135020364855738446) (lf 102265185853578) (lf 102265185853578)) (node (lf 8523341871) (lf 1144052852273938476) (lf 8523341871) (lf 8523341871)) (node (lf 1712289) (lf 1022413882771505178) (lf 1712289) (lf 1712289)) (node (lf 3227941) (lf 1153025968144105492) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3440987) (lf 7674692299359418548256) (lf 565253)) (node (lf 15637749927) (lf 1026922976333217820) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 7896125300132025040954) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 972880880249536572) (lf 1859787) (lf 1859787))) (node (node (lf 79174300680324) (lf 126452897726469) (lf 1153049059767681072) (lf 79174300680324)) (node (lf 1450033) (lf 954862087652933684) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9371900865823608832078) (lf 131405532684431) (lf 131405532684431)) (node (lf 1728691) (lf 7674566187574735667212) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840614172431630340) (lf 810743599364210734) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 98962086723628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748167) (lf 855760901658624012) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 7305793436785970806798) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615255) (lf 126450683035653) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094042145) (lf 7896125293534955274286) (lf 4094042145) (lf 4094042145)) (node (lf 57731139018789) (lf 101165807984672) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 7010555464011580047382) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204805) (lf 3359079) (lf 7010555471708161441828) (lf 204805)) (node (lf 11745452195) (lf 1035941170838618140) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 8486457139288823463994) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 124807723860036) (lf 16980484325) (lf 16980484325))) (node (node (lf 6420178585566483398790) (lf 117653515763719) (lf 140751985377368) (lf 6420178585566483398790)) (node (lf 417827) (lf 963882481047224396) (lf 417827) (lf 417827)) (node (lf 14027432137) (lf 8412679184486756958292) (lf 14027432137) (lf 14027432137)) (node (lf 16443547861) (lf 846777894411141132) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 1144009971790233646) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 112156226453548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973401625) (lf 1022420479036063758) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 7969687075554907602964) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 102265185058844) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 13208364209916567371846) (lf 1022424878559035428) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3506491) (lf 1153049058022850582) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3506545) (lf 882806693846089776) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 138546787336220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 9371981919621785370682) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911055) (lf 140752723837016) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 113260301951054) (lf 1153049060572987452) (lf 9731956877)) (node (lf 103915996995733) (lf 1035944473131794516) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972369477) (lf 1135024762163773526) (lf 48933972369477) (lf 48933972369477)) (node (lf 2072827) (lf 1153040261258608652) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 1026932874152804428) (lf 12416393365) (lf 12416393365)) (node (lf 33538661785629) (lf 1135023662652096556) (lf 33538661785629) (lf 33538661785629)) (node (lf 1745101) (lf 1022431474555158548) (lf 1745101) (lf 1745101)) (node (lf 3211543) (lf 828759098391920660) (lf 3211543) (lf 3211543))) (node (node (lf 55528894341157) (lf 117653515894812) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 7822257255745224917044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274569) (lf 846773495223779376) (lf 7047274569) (lf 7047274569)) (node (lf 3211591) (lf 936849887898239002) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 1153024869035114522) (lf 155653)) (node (lf 125906229436579) (lf 139646432804892) (lf 125906229436579) (lf 125906229436579)) (node (lf 47834057990211) (lf 918833286070501428) (lf 47834057990211) (lf 47834057990211)) (node (lf 7047258153) (lf 1022424879364341808) (lf 7047258153) (lf 7047258153))) (node (node (lf 1646761) (lf 3473779) (lf 140749837828144) (lf 1646761)) (node (lf 1433647) (lf 1135033558256893980) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 8412643151291691417676) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449944145) (lf 7674485122781442850828) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879456909) (lf 117658348478550) (lf 891820484667686980) (lf 11879456909)) (node (lf 101716973625493) (lf 1035945572643422294) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623812) (lf 9298194958719975735382) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14020088513050675347516) (lf 666610816484802574) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7969822190145161576596) (lf 1135019264605519879) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685099188) (lf 1135024762163740716) (lf 12685099188) (lf 12685099188)) (node (lf 52232909938767) (lf 1022405086409916438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3473749) (lf 7674638256163890004000) (lf 1597575)) (node (lf 1035923583015338118) (lf 963869282075574300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489772093574) (lf 9371909858729212428340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 118759604838488) (lf 811083) (lf 811083))) (node (node (lf 13624369291) (lf 3441021) (lf 8560172052492199690288) (lf 13624369291)) (node (lf 131403519221903) (lf 837765198806204462) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784527) (lf 1144026463994593356) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023669) (lf 828747003226963980) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 102263507337260) (lf 140751447769168) (lf 12013723795)) (node (lf 170427658059798) (lf 927837185984806956) (lf 170427658059798) (lf 170427658059798)) (node (lf 9002984002601856041108) (lf 1022399588180606988) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544365527102) (lf 7010555459613533536270) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 33537319477275) (lf 1135023663256404052) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911243935) (lf 9371756733043346669614) (lf 105015911243935) (lf 105015911243935)) (node (lf 140751985574048) (lf 1022424877887946778) (lf 140751985574048) (lf 140751985574048)) (node (lf 3227943) (lf 1153035863748902932) (lf 3227943) (lf 3227943)))) (node (node (node (lf 122887) (lf 3244383) (lf 7674701306558673305632) (lf 122887)) (node (lf 15637815465) (lf 954875276826345500) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 9371864826031473524794) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1044959920737026108) (lf 1941613) (lf 1941613))) (node (node (lf 43433863553039) (lf 95666571690012) (lf 103366441812028) (lf 43433863553039)) (node (lf 401425) (lf 918836589168787514) (lf 401425) (lf 401425)) (node (lf 1071971074416623758) (lf 9371909873022863589454) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958549) (lf 828752500785184780) (lf 958549) (lf 958549))) (node (node (lf 954846693886673028) (lf 954858784151683077) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105016045559979) (lf 927843783054671916) (lf 105016045559979) (lf 105016045559979)) (node (lf 118211661586583) (lf 1022435872064864268) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 1153035863346249742) (lf 3326211) (lf 3326211))) (node (node (lf 105014166282383) (lf 1135032459349426276) (lf 105014166282383) (lf 105014166282383)) (node (lf 175925887369248) (lf 7896134300734210031662) (lf 175925887369248) (lf 175925887369248)) (node (lf 134705812644037) (lf 1022424878290599968) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473717) (lf 7305757412386998288406) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598041) (lf 3539303) (lf 1153024869706203172) (lf 598041)) (node (lf 26941055131685) (lf 1026937269984591900) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 8486466146488078221370) (lf 13758980291) (lf 13758980291)) (node (lf 909415) (lf 124807858077766) (lf 909415) (lf 909415))) (node (node (lf 1187857) (lf 126450682527749) (lf 8560172059089269456956) (lf 1187857)) (node (lf 12550824099) (lf 1144026466142371916) (lf 12550824099) (lf 12550824099)) (node (lf 6107619411) (lf 1035944469373599828) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7010609501709550452748) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 1677910037) (lf 1677910037)) (node (lf 8389107771) (lf 954876376337989676) (lf 8389107771) (lf 8389107771)) (node (lf 14564384969) (lf 1044959917650018318) (lf 14564384969) (lf 14564384969)) (node (lf 3211535) (lf 828750302298767380) (lf 3211535) (lf 3211535))) (node (node (lf 10805829777) (lf 10603937820) (lf 10805829777) (lf 10805829777)) (node (lf 97926681079912863791333380) (lf 9371909855430677545006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 846767996055027750) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440961) (lf 7969714100451206758426) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3539277) (lf 8560172040397571784730) (lf 155659)) (node (lf 8412526037914533249156) (lf 927837185984806940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 7896134304032744914996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 140752723509296) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1812045835) (lf 3375481) (lf 7674692308155511570480) (lf 1812045835)) (node (lf 26941189316623) (lf 98966650126380) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432133) (lf 7896161338824648720460) (lf 14027432133) (lf 14027432133)) (node (lf 1657385143260479568) (lf 828743704692031500) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14027202705) (lf 126454441484390) (lf 8560262135479863541828) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 126454441230426) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 1144039658134208602) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249050869) (lf 1153003977508569102) (lf 17249050869) (lf 17249050869))) (node (node (lf 10404224881745549475850) (lf 963883579015348302) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16912982196) (lf 138546787336236) (lf 16912982196) (lf 16912982196)) (node (lf 1576312102422495310) (lf 1022424877619511318) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3490077) (lf 7010609506107596963860) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490135) (lf 936849888300892192) (lf 1335443)) (node (lf 7046766631) (lf 1135006070465789980) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 8486529193584326639668) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 17181376635) (lf 1958125) (lf 1958125))) (node (node (lf 42333143932939) (lf 3359103) (lf 1153030368069730352) (lf 42333143932939)) (node (lf 131404458745999) (lf 963865988372807726) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 9371981929517390020684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 693631314737446924) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 8926216236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 1026916379263352876) (lf 12416614568) (lf 12416614568)) (node (lf 52232775720983) (lf 1022408384273760268) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118619886) (lf 1153018271159943182) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 18143888187405) (lf 1035945568885194757) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844126878) (lf 7896044228741662457902) (lf 105015844126878) (lf 105015844126878)) (node (lf 811075) (lf 124804905287706) (lf 811075) (lf 811075)) (node (lf 3375405) (lf 1153006177068728342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171591) (lf 3514795) (lf 1153030366995988512) (lf 1171591)) (node (lf 3154485291) (lf 1035940071326973980) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 8412643141396086767674) (lf 14564335817) (lf 14564335817)) (node (lf 892973) (lf 140754334220348) (lf 892973) (lf 892973))) (node (node (lf 9961593105863934074886) (lf 112159112134684) (lf 936853188446388286) (lf 9961593105863934074886)) (node (lf 11879694480) (lf 102265185321018) (lf 11879694480) (lf 11879694480)) (node (lf 5436465225) (lf 1144027563506221134) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 828759097855049740) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 95666437832750) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 1026922976333217836) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270019068054) (lf 1022398488803180558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 105014031999119) (lf 1135033558861054054) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 9298086850338686091310) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 124805307940896) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 1153025968278323222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3539307) (lf 1153018272770555942) (lf 1253511)) (node (lf 33538124898317) (lf 117653784674332) (lf 33538124898317) (lf 33538124898317)) (node (lf 927853687049044106) (lf 1035930175722438714) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735143) (lf 124808529166416) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 139647037456412) (lf 1153030368875036732) (lf 5435957263)) (node (lf 29140480991253) (lf 1026933975342153806) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 9298185950421209350228) (lf 14430150867) (lf 14430150867)) (node (lf 25233883240) (lf 8560136003903971360780) (lf 25233883240) (lf 25233883240))) (node (node (lf 5972893717) (lf 1144016568860000314) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860061) (lf 1035941170838618156) (lf 68723570860061) (lf 68723570860061)) (node (lf 977398781112287384) (lf 1022413882368851988) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 11208532131) (lf 139648580960284) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1144009971320176686) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 1022431475763118118) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424579) (lf 828759098794573850) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 140747823890458) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 1026916379263352860) (lf 6912548903) (lf 6912548903)) (node (lf 127007486189767) (lf 7896161325630509187124) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108407095464) (lf 124807187726396) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 9597722763) (lf 3473785) (lf 1153024870511509552) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 116558836432940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 9298113888429124780108) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385142991847472) (lf 7969660049559096819724) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1812111379) (lf 138549069406332) (lf 936857580453101638) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 1135032461027147876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449557) (lf 9298194966416557129828) (lf 16443449557) (lf 16443449557)) (node (lf 16980484285) (lf 6936696425724523053070) (lf 16980484285) (lf 16980484285))) (node (node (lf 837756402512576650) (lf 1035941170838618119) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 1144039658134208556) (lf 8523341883) (lf 8523341883)) (node (lf 2105561) (lf 124804636852246) (lf 2105561) (lf 2105561)) (node (lf 3277089) (lf 8560136008302017871892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 106501) (lf 3277145) (lf 140749837697056) (lf 106501)) (node (lf 11342766245) (lf 954865381221548060) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9372080995515052818484) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 891816086956720188) (lf 1958115) (lf 1958115))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 1153040263674527792) (lf 81000833945388945089052676)) (node (lf 8781505959783715651726) (lf 1135002774213197870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 8412670173988967317582) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056371) (lf 828750301761896460) (lf 2056371) (lf 2056371))) (node (node (lf 46732801187861) (lf 138547391594540) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 837768490630152236) (lf 101716906541208) (lf 101716906541208)) (node (lf 12617996333166656897094) (lf 124806918930444) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1148555360443678910) (lf 140749837549582) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10478020867438799962132) (lf 1135024762768031830) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4228358193) (lf 9297996778346138517550) (lf 4228358193) (lf 4228358193)) (node (lf 1859779) (lf 1022408385615937568) (lf 1859779) (lf 1859779)) (node (lf 3522861) (lf 7305658333195195957270) (lf 3522861) (lf 3522861)))) (node (node (node (lf 139271) (lf 3457381) (lf 1153049058693939232) (lf 139271)) (node (lf 3154468875) (lf 963883575726948380) (lf 3154468875) (lf 3154468875)) (node (lf 1663051) (lf 7896161328929044070458) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1022425980218163268) (lf 8389501005) (lf 8389501005))) (node (node (lf 113810124955787) (lf 116557292929052) (lf 140750643200068) (lf 113810124955787)) (node (lf 434227) (lf 1144016570537721914) (lf 434227) (lf 434227)) (node (lf 14027448525) (lf 9298194954321929224270) (lf 14027448525) (lf 14027448525)) (node (lf 16980549861) (lf 7674638245168773726220) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171548823) (lf 1035923578652311559) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227824150620029082) (lf 927853678659469356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 828747003763834900) (lf 3227913) (lf 3227913))) (node (node (lf 855771900802187406) (lf 10603560988) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14161600707) (lf 8412670156396781273134) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 124806919127076) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 1153035863883120662) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3441009) (lf 1153025969352065062) (lf 1253509)) (node (lf 33538124849165) (lf 1144031961552699420) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 9298185936127558189114) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 124809066037336) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 112160789856261) (lf 972880879913992252) (lf 3288604689)) (node (lf 101716973740197) (lf 963886879093735508) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9372081013107238862932) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 8560172032700990390284) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 954875280114745420) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 116554273030188) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844702937114) (lf 1022420479438716948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293461) (lf 828752501322055700) (lf 3293461) (lf 3293461))) (node (node (lf 8338730055520019054755) (lf 112155286667292) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 9298194936729743179822) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274597) (lf 124806919225392) (lf 7047274597) (lf 7047274597)) (node (lf 3260741) (lf 846777895350665242) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 828759099197227040) (lf 1597573)) (node (lf 783718705347707014) (lf 837768490630152220) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023109831) (lf 9298113875234985246772) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 124807858815046) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3219847) (lf 855780692532379696) (lf 10403045515)) (node (lf 105015240155303) (lf 126454441230380) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 9298122895628379537484) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 6936651388628737638412) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 95666437472300) (lf 140750776680518) (lf 10403094675)) (node (lf 3422871575) (lf 1144052854421438588) (lf 3422871575) (lf 3422871575)) (node (lf 134704738771093) (lf 138001326563388) (lf 134704738771093) (lf 134704738771093)) (node (lf 1720444884832075870) (lf 7305658328797149446158) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 102264984453258) (lf 1144027563506122757) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341807) (lf 7822230230848925761582) (lf 4228341807) (lf 4228341807)) (node (lf 2105505) (lf 101165405331482) (lf 2105505) (lf 2105505)) (node (lf 3309861) (lf 8560172037099036901396) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3473755) (lf 7969840204539308245024) (lf 1155205)) (node (lf 11879653541) (lf 1035930175722176540) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 918836584605384762) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1022435875286089788) (lf 1859755) (lf 1859755))) (node (node (lf 918813498284261508) (lf 10604290076) (lf 855787295641944124) (lf 918813498284261508)) (node (lf 3288719405) (lf 98966650437684) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074416656582) (lf 963883575995449422) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9224480056518695862450) (lf 7969714092754625363980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83418980840616371656237060) (lf 837765197128482862) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550600218) (lf 1026919677798285356) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441748119) (lf 1022421578413490188) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139))) (node (node (lf 88521357615247) (lf 138547391594586) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926021685296) (lf 918829987535618094) (lf 175926021685296) (lf 175926021685296)) (node (lf 107598678076773038304280644) (lf 124806919094304) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 1153018271696814102) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3408231) (lf 1153018272636338212) (lf 204817)) (node (lf 12550791339) (lf 1135020364117164060) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 9298113878533520130106) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 1044959921273897028) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600770206283894702214) (lf 117656804573212) (lf 17181376606) (lf 7600770206283894702214)) (node (lf 417811) (lf 112160789971020) (lf 417811) (lf 417811)) (node (lf 941365585509941392) (lf 8486466160781729382484) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 855785093665898508) (lf 16443547829) (lf 16443547829))) (node (node (lf 963853893275631750) (lf 1144009971319816199) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 1026932871938015276) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1022424877082640398) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 693635712783958036) (lf 3195149) (lf 3195149))) (node (node (lf 2214830105) (lf 112160789856284) (lf 2214830105) (lf 2214830105)) (node (lf 55530505150531) (lf 963865983809404974) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208364209916567371814) (lf 124805576376356) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3522875) (lf 6493974574551758274586) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3539313) (lf 936849889374634032) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 139646433181724) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386380) (lf 9372080998813587701818) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 127558583386206) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715087) (lf 113260301967438) (lf 1153030369009254462) (lf 10805715087)) (node (lf 99517816152213) (lf 1135023664934125652) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 1144031961552732246) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089211) (lf 140746884366348) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 1035940071326973957) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 1144030862041055276) (lf 68723570810925) (lf 68723570810925)) (node (lf 2072789) (lf 1022435872601735188) (lf 2072789) (lf 2072789)) (node (lf 3227927) (lf 6936768486617095995412) (lf 3227927) (lf 3227927))) (node (node (lf 88253503491431971867082756) (lf 6040158236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 9297996781644673400884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274537) (lf 1130506872374657072) (lf 7047274537) (lf 7047274537)) (node (lf 3227975) (lf 140749837647898) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 548869) (lf 3440973) (lf 7674701303260138422298) (lf 548869)) (node (lf 125906229469349) (lf 810743593928343580) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 8486421107193269551156) (lf 56630687948871) (lf 56630687948871)) (node (lf 860233) (lf 1022425978875985968) (lf 860233) (lf 860233))) (node (node (lf 7379454317793767374980) (lf 3506547) (lf 7010609521500759752752) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 1144040757645852700) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980293) (lf 8486430127586663841868) (lf 13758980293) (lf 13758980293)) (node (lf 7449747505) (lf 5682263784414951669772) (lf 7449747505) (lf 7449747505))) (node (node (lf 14026940557) (lf 10604290138) (lf 8560181070686570725444) (lf 14026940557)) (node (lf 134702591025317) (lf 1135024764445753430) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308436063486623764) (lf 9372081014206750490710) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1711436586065756220) (lf 6124994650483552600078) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1269787) (lf 1144026464464650316) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 1144031961552699436) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451415) (lf 1022408384944848918) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 936849887495585812) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3490133) (lf 1153018272367902752) (lf 1204363)) (node (lf 1384489) (lf 98962086723612) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 1035926877187555380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 127558584041576) (lf 811051) (lf 811051))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 1153029268558086192) (lf 7453250302387237781643)) (node (lf 105015105904807) (lf 918829992099020846) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232104501263) (lf 8486529206778466173004) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 6936669403027247153164) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 112159246352428) (lf 1153049061915164752) (lf 14161207443)) (node (lf 170428463366166) (lf 954858784151683116) (lf 170428463366166) (lf 170428463366166)) (node (lf 1761367) (lf 1022401787203895308) (lf 1761367) (lf 1761367)) (node (lf 141304358953199) (lf 7674638246268285353998) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15944730714125) (lf 1144030862511161428) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 7527109347266800336942) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 1022425977399590938) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 140747421237268) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3277151) (lf 1153025968949411872) (lf 188423)) (node (lf 15637881001) (lf 963882476215304220) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 7822347331036307374138) (lf 14027399365) (lf 14027399365)) (node (lf 893029) (lf 140750105632828) (lf 893029) (lf 893029))) (node (node (lf 9961448974183116652550) (lf 98964972404764) (lf 1044938479991849020) (lf 9961448974183116652550)) (node (lf 97318457376912) (lf 927843788423544890) (lf 97318457376912) (lf 97318457376912)) (node (lf 1071970524325265550) (lf 1026933971449757774) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958517) (lf 7231862344203410636812) (lf 958517) (lf 958517))) (node (node (lf 7822230218758660702340) (lf 954858787440328750) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 954865381221548076) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804116066455) (lf 124803965763596) (lf 135804116066455) (lf 135804116066455)) (node (lf 3416479) (lf 972855591146553358) (lf 3416479) (lf 3416479))) (node (node (lf 87421577519247) (lf 1144039658604183652) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 927837186790375470) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 1022425977802244128) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522869) (lf 7969840199041750106134) (lf 3522869) (lf 3522869)))) (node (node (node (lf 598057) (lf 3359083) (lf 828759099599880230) (lf 598057)) (node (lf 26941055131661) (lf 1035944469373550620) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 9298122885732774887482) (lf 13758980235) (lf 13758980235)) (node (lf 1040495) (lf 1044959921408114758) (lf 1040495) (lf 1040495))) (node (node (lf 1140973581) (lf 126452897726492) (lf 1153029269363392572) (lf 1140973581)) (node (lf 12550824083) (lf 954876381304094798) (lf 12550824083) (lf 12550824083)) (node (lf 5839151171) (lf 1135023662652145748) (lf 5839151171) (lf 5839151171)) (node (lf 139654554501334) (lf 7674692288364302270476) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 2214797335) (lf 954865384510095418) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 963883575726948396) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384921) (lf 140752723230734) (lf 14564384921) (lf 14564384921)) (node (lf 3244303) (lf 6936696429023057936404) (lf 3244303) (lf 3244303))) (node (node (lf 88521290481808) (lf 125354929586204) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926681115941660810297348) (lf 1026916379263713326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805189808295) (lf 1022420480646676518) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473729) (lf 720660609083113498) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3440975) (lf 891797394923503642) (lf 548875)) (node (lf 1026919682161262724) (lf 954858784151683100) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848774) (lf 927840485325258804) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 140749300523056) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033271307) (lf 3408249) (lf 7969840213335401267248) (lf 5033271307)) (node (lf 34637904994319) (lf 102265185058860) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 954875277229064268) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385143260479536) (lf 6936642381429482881036) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 7674638256168252850316) (lf 126454441500774) (lf 140750642462788) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 138549069316186) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 1135033558256894042) (lf 14295916741) (lf 14295916741)) (node (lf 17249050861) (lf 6936669404126758780942) (lf 17249050861) (lf 17249050861))) (node (node (lf 10404368996933625331722) (lf 1026933971449659397) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 139646433181740) (lf 1564735) (lf 1564735)) (node (lf 1576329145188302926) (lf 1022425977131155478) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3178785) (lf 7674692292762348781588) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597587) (lf 3178841) (lf 972878685319921696) (lf 1597587)) (node (lf 3288670245) (lf 1144013269854748700) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 9371972909123995729972) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 855787289937690684) (lf 1941731) (lf 1941731))) (node (node (lf 24740957921293) (lf 3383707) (lf 936845485825196080) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 95668115554350) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 9372081008709192351820) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023635) (lf 8559982881516640485388) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 125353251864620) (lf 1220629) (lf 1220629)) (node (lf 12416614552) (lf 1035923578652311596) (lf 12416614552) (lf 12416614552)) (node (lf 48934106488855) (lf 792710506875322380) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099734106302) (lf 846777894545358862) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33537319477269) (lf 1035945568885194759) (lf 33537319477269) (lf 33537319477269)) (node (lf 139650796044462) (lf 837765194242801710) (lf 139650796044462) (lf 139650796044462)) (node (lf 811043) (lf 1044959918455324698) (lf 811043) (lf 811043)) (node (lf 3391789) (lf 6125039690877872898070) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1153035864554209312) (lf 1237127)) (node (lf 3959791659) (lf 1135019264605519900) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 8486430117691059191866) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 1022424880303865918) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124972175) (lf 112159246352412) (lf 972881985465417790) (lf 113810124972175)) (node (lf 97318457376912) (lf 1026922980225876026) (lf 97318457376912) (lf 97318457376912)) (node (lf 5436465169) (lf 8486529207877977800782) (lf 5436465169) (lf 5436465169)) (node (lf 7852564565) (lf 6936768482219049484300) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256777027746147745798) (lf 1026916381478387758) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 1035930175722176556) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076770979996205891734) (lf 1022399588314824718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 1153003977911222292) (lf 3383707) (lf 3383707))) (node (node (lf 7010483411371519295630) (lf 1144040757645852677) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624713411) (lf 9371873826633658515502) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 1044959918857977888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473719) (lf 7674737329858134196246) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3285391) (lf 1044936279760633894) (lf 1384583)) (node (lf 33538393350181) (lf 1026938369496236060) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 1135009369000984634) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1044959922079203408) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 95668115193861) (lf 7969930291925018607676) (lf 2214731789)) (node (lf 33538661720085) (lf 1035941174596911182) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916739) (lf 9371972926716181774420) (lf 14295916739) (lf 14295916739)) (node (lf 25233883224) (lf 1153024868095590412) (lf 25233883224) (lf 25233883224))) (node (node (lf 5972959257) (lf 927853678659469317) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 1135020364117164076) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 101165002678292) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 720657310548230164) (lf 3195157) (lf 3195157))) (node (node (lf 11476967587) (lf 95660598984732) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 8486529190285791756334) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 1044959919260631078) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178821) (lf 6936768489915630878746) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1153049058291286042) (lf 1138821)) (node (lf 6912598055) (lf 1035923578652311580) (lf 6912598055) (lf 6912598055)) (node (lf 118211393151171) (lf 954862083089530932) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 103366442049596) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3506553) (lf 7305766433879904206896) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 117658348077100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758931085) (lf 9371900864724097204300) (lf 13758931085) (lf 13758931085)) (node (lf 958563) (lf 666609716973174796) (lf 958563) (lf 958563))) (node (node (lf 3422724115) (lf 139648581017726) (lf 8560226107782356140102) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 1144039660281905252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368533) (lf 9371981942711529554020) (lf 14564368533) (lf 14564368533)) (node (lf 9445872513900345131196) (lf 7231844330904412749838) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86871821664394) (lf 1035941173053407310) (lf 86871821664394) (lf 86871821664394)) (node (lf 516143) (lf 1135033558256893996) (lf 516143) (lf 516143)) (node (lf 1777825) (lf 1044959918186889238) (lf 1777825) (lf 1777825)) (node (lf 3326241) (lf 1153024868632461332) (lf 3326241) (lf 3326241)))) (node (node (node (lf 172037) (lf 3359067) (lf 7010609512704666730528) (lf 172037)) (node (lf 11879653543) (lf 963872580610506780) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 7600977394952135344186) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 936852083230507068) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 1044931877553291312) (lf 81000834017446539126980612)) (node (lf 8781505959783715618958) (lf 1144009973467955246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 8486457150283939741774) (lf 131405666967695) (lf 131405666967695)) (node (lf 1859795) (lf 6936696424625011425292) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 139646903238700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 918833285130780716) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656897046) (lf 846753702403866636) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17249067261) (lf 1153024868229808142) (lf 17249067261) (lf 17249067261))) (node (node (lf 10478020867438799962124) (lf 1135024762163740679) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228358177) (lf 9371783754641110941742) (lf 4228358177) (lf 4228358177)) (node (lf 1859747) (lf 792721501991600160) (lf 1859747) (lf 1859747)) (node (lf 3359023) (lf 828759098526138390) (lf 3359023) (lf 3359023)))) (node (node (node (lf 204807) (lf 3506533) (lf 828759099465662500) (lf 204807)) (node (lf 3959775267) (lf 113255738097692) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 954865381624414266) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 1022431477776384068) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697611) (lf 117653515763717) (lf 936857586492899398) (lf 113811198697611)) (node (lf 3959857203) (lf 927853684028194892) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 9372081009808703979598) (lf 14027448521) (lf 14027448521)) (node (lf 16980549845) (lf 8560081960708442816524) (lf 16980549845) (lf 16980549845))) (node (node (lf 118208171532435) (lf 1135002772535476270) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150619963546) (lf 954875276826345516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401685) (lf 1022413881966198798) (lf 5973401685) (lf 5973401685)) (node (lf 3260681) (lf 6936669407425293664276) (lf 3260681) (lf 3260681))) (node (node (lf 855771900802154638) (lf 95668115193884) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14161633475) (lf 8486457132691753697326) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 846766896543399972) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1153040261929697302) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3457393) (lf 846777896827060272) (lf 1384581)) (node (lf 59926403915789) (lf 125351037190172) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 9371972912422530613306) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 1044959922616074328) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 112160790323276) (lf 1153040264479834172) (lf 5436088337)) (node (lf 101716973740181) (lf 116558836482132) (lf 101716973740181) (lf 101716973740181)) (node (lf 963886882651390098) (lf 1026938369496268886) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 1007707) (lf 1153030365653811212) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 963882479369502796) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 1026937269984591916) (lf 8389107757) (lf 8389107757)) (node (lf 12765696388194831515674) (lf 1022424877485293588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326229) (lf 6936714443421567451156) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 113254932512796) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 9371981913024715604014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274597) (lf 846773493613166640) (lf 7047274597) (lf 7047274597)) (node (lf 3342661) (lf 855785094605422618) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 6936768493214165762080) (lf 1138823)) (node (lf 8486285992611741450374) (lf 918833285130780700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 9371900851529957670964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 124808529903696) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3375485) (lf 1153025970023153712) (lf 11476787339)) (node (lf 97318524477583) (lf 138549069316140) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139599) (lf 9371909871923351961676) (lf 44535523139599) (lf 44535523139599)) (node (lf 811059) (lf 1153003977374351372) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 95660598984711) (lf 1153049061244076102) (lf 12013707411)) (node (lf 4228177943) (lf 810743593928343596) (lf 4228177943) (lf 4228177943)) (node (lf 16443416773) (lf 127558583541864) (lf 16443416773) (lf 16443416773)) (node (lf 1720444884832075838) (lf 7969741115451901263886) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 837756402512576650) (lf 1144027563506122759) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 7896017207143898185774) (lf 8523341883) (lf 8523341883)) (node (lf 14564335777) (lf 124806919045146) (lf 14564335777) (lf 14564335777)) (node (lf 3326245) (lf 891794096388620308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3490139) (lf 846764697184600096) (lf 1220741)) (node (lf 12416524453) (lf 1135009369000722460) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 8412634134196832010298) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 103360737558588) (lf 2056395) (lf 2056395))) (node (node (lf 112159649513604) (lf 10604306460) (lf 882808893406216252) (lf 112159649513604)) (node (lf 3288719405) (lf 1035926880945750068) (lf 3288719405) (lf 3288719405)) (node (lf 936862535504150670) (lf 8412679181188222074958) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007157) (lf 720652912501719052) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 918829990421299246) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178115550791936065562) (lf 1135006070465789996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804250415303) (lf 1022424876948422668) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 882783598598979598) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282395) (lf 138547525812314) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926021685280) (lf 8486421103894734667822) (lf 175926021685280) (lf 175926021685280)) (node (lf 107598678076773038304280612) (lf 846764697520144416) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 936849887629803542) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335889) (lf 3424615) (lf 855785095276511268) (lf 335889)) (node (lf 11745452171) (lf 1144027563506122780) (lf 11745452171) (lf 11745452171)) (node (lf 6107521091) (lf 9371900854828492554298) (lf 6107521091) (lf 6107521091)) (node (lf 16980484301) (lf 140752723673156) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600842263877932630150) (lf 9060433948) (lf 140753059119208) (lf 7600842263877932630150)) (node (lf 12550840499) (lf 1026932875830526028) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 9298122900026426048596) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 882806691430170636) (lf 16443416757) (lf 16443416757))) (node (node (lf 963857191877664902) (lf 1026919680013271092) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124085) (lf 1035940071326973996) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 1022431474152505358) (lf 5973385241) (lf 5973385241)) (node (lf 3244301) (lf 8559982885914686996500) (lf 3244301) (lf 3244301))) (node (node (lf 2214830097) (lf 113260301500444) (lf 2214830097) (lf 2214830097)) (node (lf 46734412161093) (lf 8412679163596036030510) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208364209366475784230) (lf 1044959919126413348) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3350935) (lf 828750302701420570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3359091) (lf 972878686393663536) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1035953265466703900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 7822347340931912024140) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718415) (lf 17181728862) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456911) (lf 116558836834388) (lf 1153040264614051902) (lf 11879456911)) (node (lf 103916265447589) (lf 1144030864188883028) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 8486529212276024311894) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056379) (lf 1153049057351761932) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 1035940073407561804) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810909) (lf 117653784674348) (lf 68723570810909) (lf 68723570810909)) (node (lf 2072781) (lf 124804502634516) (lf 2072781) (lf 2072781)) (node (lf 3277079) (lf 7010555462912068419604) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 125351036813340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 7600977391653600460852) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047274569) (lf 855780692867924016) (lf 7047274569) (lf 7047274569)) (node (lf 3260743) (lf 7010609509406131847194) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 1153025968546758682) (lf 90119)) (node (lf 810740302977712260) (lf 837765192095219740) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98530627489893313900199942) (lf 9371864822732938641460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860201) (lf 1022431476434206768) (lf 860201) (lf 860201))) (node (node (lf 1138699) (lf 3539315) (lf 7231970450385677025328) (lf 1138699)) (node (lf 34637904994347) (lf 1144052852273938460) (lf 34637904994347) (lf 34637904994347)) (node (lf 112713566560397) (lf 9298086866831360507980) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315726417) (lf 5903624713299868942348) (lf 7315726417) (lf 7315726417))) (node (node (lf 11879587985) (lf 10604306522) (lf 936856480941473860) (lf 11879587985)) (node (lf 134702591025301) (lf 1144031963700510806) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 1035953265466703962) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711436586065690684) (lf 7305586271203111387150) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 32437539397651) (lf 954876379626373198) (lf 32437539397651) (lf 32437539397651)) (node (lf 138551150198964) (lf 125351037190188) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 124806919012374) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 1044936278552674324) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3359063) (lf 846777895753318432) (lf 1335435)) (node (lf 2751782949) (lf 1026919677798285340) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 1135006070466101300) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 17181376611) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 3506557) (lf 891809489551409200) (lf 1155085)) (node (lf 105015105904783) (lf 927837191353778222) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 9298185946023162839116) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 7674539165976971395084) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 113258757996588) (lf 140751984640088) (lf 12013756563)) (node (lf 1396149972701069334) (lf 963865983540641836) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 48934106587159) (lf 1022405085738827788) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358953151) (lf 792711606051405838) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 33537051025429) (lf 1026938371710943318) (lf 33537051025429) (lf 33537051025429)) (node (lf 140200551866527) (lf 7600896323561772761134) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 1022431474957811738) (lf 827491) (lf 827491)) (node (lf 3309863) (lf 1153049057888632852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3318163) (lf 8560172043696106668064) (lf 319495)) (node (lf 8560118009301034123428) (lf 112156226453532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 7896134307331279798330) (lf 14564270277) (lf 14564270277)) (node (lf 1024109) (lf 140752723607612) (lf 1024109) (lf 1024109))) (node (node (lf 9961593089371192508422) (lf 98965106622492) (lf 140750106329148) (lf 9961593089371192508422)) (node (lf 11879694504) (lf 954865386187817018) (lf 11879694504) (lf 11879694504)) (node (lf 1712209) (lf 1035941170838716494) (lf 1712209) (lf 1712209)) (node (lf 8389566565) (lf 1153011673955860492) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087049461892) (lf 963865986695086126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399648923) (lf 963872580610506796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1108004270019068102) (lf 1044959917515800588) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3449251) (lf 140747018584078) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031895) (lf 1144039658738401380) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 8412643134799017001006) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022431475360464928) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 846759199626461206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014184452) (lf 3391851) (lf 6936768496512700645414) (lf 79791760605869320014184452)) (node (lf 33538124898341) (lf 1135023662652096540) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893198019) (lf 9371909862027747311674) (lf 13893198019) (lf 13893198019)) (node (lf 909391) (lf 140752723689542) (lf 909391) (lf 909391))) (node (node (lf 2214731791) (lf 138547391594524) (lf 7969885255928744820796) (lf 2214731791)) (node (lf 1482805) (lf 963883580558852174) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1144030862041104468) (lf 6107586627) (lf 6107586627)) (node (lf 7852597337) (lf 7969840193544191967244) (lf 7852597337) (lf 7852597337))) (node (node (lf 5972893719) (lf 1026922978548154426) (lf 5972893719) (lf 5972893719)) (node (lf 33539064438813) (lf 113255738097708) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564368585) (lf 1022401787740766228) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 7010483405318030360596) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 126454441230364) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 1035923578652672046) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 8560009910810986151962) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3457359) (lf 1153035864151556122) (lf 548883)) (node (lf 1368103) (lf 963865983540641820) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 9298086853637220974644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 140754334122032) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 3424633) (lf 846773493277622320) (lf 1812062219)) (node (lf 34637770711055) (lf 112160789856300) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906513101) (lf 8412670172889455689804) (lf 15906513101) (lf 15906513101)) (node (lf 13577299093589848621104) (lf 7010429357724455305228) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1204243) (lf 138549069316101) (lf 1153049061109858372) (lf 1204243)) (node (lf 9002857885867424759956) (lf 139648580960346) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916693) (lf 1144040757645852762) (lf 14295916693) (lf 14295916693)) (node (lf 17249050813) (lf 6051252710184853962766) (lf 17249050813) (lf 17249050813))) (node (node (lf 102815008776339) (lf 1026933973664432206) (lf 102815008776339) (lf 102815008776339)) (node (lf 516155) (lf 1035953265466703916) (lf 516155) (lf 516155)) (node (lf 1576329145188270158) (lf 1022431474689376278) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3211553) (lf 7969840197942238478356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597603) (lf 3211609) (lf 101165807943712) (lf 1597603)) (node (lf 7046766629) (lf 918836583665713180) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 9298194940028278063156) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 882808887701962812) (lf 1941707) (lf 1941707))) (node (node (lf 42334217805837) (lf 3408255) (lf 8560226095687728234544) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 1026916383156109358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 7896161339924160348238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023603) (lf 1153006176397639692) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 125353386082348) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716906541208) (lf 1135002771930857516) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232641470487) (lf 1022413881831981068) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153061709118619838) (lf 891813890819145742) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 33537319477261) (lf 1035945571099918422) (lf 33537319477261) (lf 33537319477261)) (node (lf 139650796044446) (lf 8412553062806469427246) (lf 139650796044446) (lf 139650796044446)) (node (lf 1876195) (lf 140752723329050) (lf 1876195) (lf 1876195)) (node (lf 3440941) (lf 7305631311597431685142) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1153040262600785952) (lf 1368199)) (node (lf 3154468899) (lf 1144026463994478620) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 9298086856935755857978) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 1022431477373730878) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198713999) (lf 113258757996572) (lf 1044939579503476798) (lf 113811198713999)) (node (lf 11879645328) (lf 1035930179480633402) (lf 11879645328) (lf 11879645328)) (node (lf 5436448841) (lf 9298185947122674466894) (lf 5436448841) (lf 5436448841)) (node (lf 7852564533) (lf 7010555458514021908492) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421443301523) (lf 1035923578652311557) (lf 87421443301523) (lf 87421443301523)) (node (lf 102816351084699) (lf 1135009369000722476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108004270018969750) (lf 1022401787338113038) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3178761) (lf 5903651739295679725588) (lf 3178761) (lf 3178761))) (node (node (lf 720663361889681550) (lf 1144052852743716988) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14161584323) (lf 7896161322331974303790) (lf 14161584323) (lf 14161584323)) (node (lf 8707908163813707907236) (lf 140752723378208) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522871) (lf 891795195900248086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646727) (lf 3375473) (lf 140749837746214) (lf 1646727)) (node (lf 26941055082509) (lf 1035945568885194780) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1144016568389943354) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 140752723771472) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 98966650789940) (lf 8560226102284798001212) (lf 3288473613)) (node (lf 11363716799950764785700) (lf 1135020366399242318) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14295916691) (lf 9298194957620464107604) (lf 14295916691) (lf 14295916691)) (node (lf 25233784920) (lf 1153025967607234572) (lf 25233784920) (lf 25233784920))) (node (node (lf 10268893333) (lf 927853682350473292) (lf 10268893333) (lf 10268893333)) (node (lf 4094074909) (lf 1144027563506122796) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844703002698) (lf 124806918995988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227925) (lf 8560009907512451268628) (lf 3227925) (lf 3227925))) (node (node (lf 11476983971) (lf 98959536521244) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 9298185929530488422446) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 140752723427366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 7010555466210603302938) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 828752502127362080) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1135002771930857500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 8412670159695316156468) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 104465953480766) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3539321) (lf 7674701315354766327856) (lf 11476770955)) (node (lf 105015240155307) (lf 10603937836) (lf 105015240155307) (lf 105015240155307)) (node (lf 15906480269) (lf 963882476483821644) (lf 15906480269) (lf 15906480269)) (node (lf 958547) (lf 8559955859918876213260) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 139648581034110) (lf 1153035867104346182) (lf 1812127763)) (node (lf 4228276263) (lf 1135033560538775654) (lf 4228276263) (lf 4228276263)) (node (lf 134704738771141) (lf 9372081021903331885156) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089087) (lf 7674566188674247294990) (lf 2089087) (lf 2089087))) (node (node (lf 102265185853586) (lf 1135020364721520718) (lf 102265185853586) (lf 102265185853586)) (node (lf 1040447) (lf 1144040757645852716) (lf 1040447) (lf 1040447)) (node (lf 2105553) (lf 1022405086678351898) (lf 2105553) (lf 2105553)) (node (lf 3195173) (lf 7674701299961603538964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3391835) (lf 7231970441589584003104) (lf 303109)) (node (lf 12416524455) (lf 102260621656092) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 7822338323837052616762) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1022431477239513148) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017453136398098436) (lf 3539327) (lf 140749300285488) (lf 81000834017453136398098436)) (node (lf 8781505959233624260750) (lf 918833290633904180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 9298113889528636407886) (lf 113813078204559) (lf 113813078204559)) (node (lf 1859763) (lf 7010483400919983849484) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 139647037456428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 927840484519739436) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12617996332616565440534) (lf 1022420478901846028) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249059068) (lf 1153025967741452302) (lf 17249059068) (lf 17249059068))) (node (node (lf 10478020865789331144716) (lf 125353251864666) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228259873) (lf 7822338317239982850094) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 1022413883174158368) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 6936768487716607623190) (lf 3408175) (lf 3408175)))) (node (node (node (lf 139269) (lf 3539301) (lf 6936768495413189017636) (lf 139269)) (node (lf 3959775243) (lf 1026933971449659420) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 8412670162993851039802) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 1022435875822960708) (lf 7315497005) (lf 7315497005))) (node (node (lf 113811198828687) (lf 117656670355484) (lf 140751448506448) (lf 113811198828687)) (node (lf 483379) (lf 954875281792467020) (lf 483379) (lf 483379)) (node (lf 14027448465) (lf 963886874530332756) (lf 14027448465) (lf 14027448465)) (node (lf 16980549813) (lf 1153018271025725452) (lf 16980549813) (lf 16980549813))) (node (node (lf 711652314142883974) (lf 1144009971319816197) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9224218816401005428890) (lf 963882476215304236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973401673) (lf 846754801915494414) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 7674539170375017906196) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 98966650126364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8338874188302428700867) (lf 9298113871936450363438) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1022420480512458788) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 140747555454998) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3482023) (lf 855785096081817648) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 126450683035676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386436) (lf 9298194943326812946490) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 140751984681048) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 112160790339660) (lf 140750105591868) (lf 5436219409)) (node (lf 103915996995749) (lf 1026937273877037140) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 1035945568885227606) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 1153035863212032012) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 112159112249420) (lf 10805780629) (lf 10805780629)) (node (lf 8389107741) (lf 1035944469373550636) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825607806998102042) (lf 1022425976996937748) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162391) (lf 6936723450620822208532) (lf 3162391) (lf 3162391))) (node (node (lf 55528357437477) (lf 116553870049308) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412634141899923931268) (lf 9372080992216517935150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 860263) (lf 1022420481317765168) (lf 860263) (lf 860263)) (node (lf 3162439) (lf 891813891624452122) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 7010555469509138186272) (lf 1204359)) (node (lf 1035920284480454790) (lf 927840484519739420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 8486466143189543338036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 118759604641880) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3391869) (lf 7674728336952530599984) (lf 13624270987)) (node (lf 105015240155279) (lf 139648580960300) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784583) (lf 1035940071327088716) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 5903651734897633214476) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 95666571690028) (lf 972891875030270032) (lf 14161191059)) (node (lf 170428463464486) (lf 837765192095219756) (lf 170428463464486) (lf 170428463464486)) (node (lf 14295802005) (lf 1022395190134030348) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884831944766) (lf 1153012773601722382) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 18143888236565) (lf 1026937272199315540) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705583) (lf 810743596478529582) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248755873) (lf 846761398985261082) (lf 17248755873) (lf 17248755873)) (node (lf 3162407) (lf 1153030366190682132) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3539291) (lf 8560136014899087638560) (lf 1351813)) (node (lf 15637749925) (lf 1144016568389681180) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 8486421110491804434490) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 124807186989116) (lf 1663147) (lf 1663147))) (node (node (lf 112159850864772) (lf 9060057116) (lf 936852088934760508) (lf 112159850864772)) (node (lf 401455) (lf 1135006072748081204) (lf 401455) (lf 401455)) (node (lf 8781587041621250719886) (lf 8486466157483194499150) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1024117) (lf 8560009903114404757516) (lf 1024117) (lf 1024117))) (node (node (lf 117110136283283) (lf 927837189676056622) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124557991190806554) (lf 1144013269854748716) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 7969885230639977381902) (lf 3260675) (lf 3260675))) (node (node (lf 88521357582479) (lf 1035953265466703877) (lf 88521357582479) (lf 88521357582479)) (node (lf 1441185969645944864) (lf 9298077843139431333934) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076771388835266596) (lf 1022420480244023328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 1044936278686892054) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598033) (lf 3457383) (lf 1044936279626416164) (lf 598033)) (node (lf 12550758563) (lf 963886874261880860) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 963872580879171642) (lf 6107521035) (lf 6107521035)) (node (lf 138554371768524) (lf 1022431477910601798) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 7600842271574581174406) (lf 125353251864604) (lf 1153025970828460092) (lf 7600842271574581174406)) (node (lf 12148170915) (lf 1035940075085283404) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 9371909876321398472788) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 936849886958714892) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 1035926877187244037) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124077) (lf 1135019264605519916) (lf 4094124077) (lf 4094124077)) (node (lf 12691760790363645214744) (lf 1022435872199081998) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260685) (lf 1153006176934510612) (lf 3260685) (lf 3260685))) (node (node (lf 1297054836503805968) (lf 116558836432924) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55531042086981) (lf 8486466139891008454702) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 140752723410980) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 6936696432321592819738) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384601) (lf 3391859) (lf 101166881685552) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1135032458745249820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531337228) (lf 7896134317226884448332) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718383) (lf 140753059471464) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940559) (lf 116558836850772) (lf 140750239809598) (lf 14026940559)) (node (lf 103916265447573) (lf 117658348109910) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 9298185951520720978006) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072701) (lf 5903624714399380570126) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 1135019264605519877) (lf 14563942553) (lf 14563942553)) (node (lf 68723570745373) (lf 1026938369496236076) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980287693) (lf 1044959918052671508) (lf 16980287693) (lf 16980287693)) (node (lf 3326231) (lf 1153018271562596372) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414891845003001860) (lf 126450682658844) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7822338320538517733428) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 1022421580829409328) (lf 7047274537) (lf 7047274537)) (node (lf 3342663) (lf 7674692296060883664922) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p38789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22443d752858f7a0bba941c2d3063d4a063dd87d69bdb089c6f6526da4da019a93fc299053e0d6293ec06724da02da42ed1630fbd214e42e889110191d8643b8852818f010c44c8761018d49ee02180c6a4f319ac2ec475391121d4c03347959036077c3ee8794a48f019c92381faa4ef214444888a2a4eb0a6c10e5273905a1dde44c8776a4e3217c41d524d82fa493243fc8a110fe1a8292bc1df24ae1dea937c82f0edb226c3b6526da4a21d42935c1110299467e0ba81568eb7467c3ad526988421312933c3211162499644887caa4c70dbc1b98b3ca4c31b3c440c89111021a823dfc8a10f7d497e3b28831911220c292ec78d24b722643b052599062495e4448790a47f495c91f8cf8a4af16142c48cc8a4ab217c3eb5253902a494644d875aa49f05fc926c1070109492e0848084a4931d6c44d8778a48f1e5c3a8475580ce1d5441952459062222440b524380960ada3ccc8890f31271e4e289c70109490607f8084907b44bc1dd4723830202120ccc58509c615c441e884b0fb222d419d86210e45065e0cc8025032d48fe2c38cc0a47b44cc36486190e0148ee32a83750e0d48e617282e308c547f637d867f23f91f6e3ed87e9107d48de37d86df0cee1cb238fc6f7073a1c7a414c891105120464258810a3ef19942c291f6a46b042c042516f8dee06248b752338fd21f6a918c7cd10bf21dc42f51b78dee0e748db522f85760a4a916c39723a922ae45591d2a457458c44e52298dee0e3c8db52278dfa1c543548350a37b16a48de5209880a17628add20922b5489622480848f0322643c052238f2648863aa8066a43f08fc308453589c614d2908c5612421487637e83a50e61486e2f1860e8e9b1d343d54837906e1c6a90cc1a104f921a64348628913f1b8439547458e8a227a8dcc4c90d2120de37a88ab115e1d343a2889d106e46e430c8706a42f096c32052158dfa096c1d2867f0e661abc1ac521381ae1302908c4eb0a95483e37e825b074a19fc1a886af0e6520d64568834a2b71bd48ad520d8c3e1c6a390c6f30e41482e44f88a10fc1482637888ab115e1d343a2889d106e15cc2b886190d2e1c020afc12102bd13be332871a89db13b4277803085971bf41d38732858f0b2c03d82c68a9f0ae434845498a9e1ab42a4471d8ce61bcc1d0871ca40f11a42338030a40b1bcc3809203a3864806379866b0e3917762d485dca3ff16c433c841b0dc617ba8fec3a50e5947ee11c82330b9947e62d885b5043947de433871a90cb1d3443286288e931d2441e51f58ca647ce2c386f323e21c0444e874d1156454a8f8c58708b619c437986970e3645842b751ef914220da231c46508c600c28f6c71b22c3458441b51eb805a06521eac0a307aa04a401851e985821a328f3c5f30bb547968e088b0a3c716cc2da8030a3c3162438d480790ee201a8efc64b09921154057847aa3bb131c26051db8d1a476644f88a110e1475e896886e8f6b192c8df868d0f6a22b443751d58cca474e379871ca3a30b0434851cf8cb619028e6c5af0da619642e651cb8de60e5c38e51c9a08a3e640d58eeea38f035c12d83a30565471612d82b2a38746a445551c1912221728dfc24b057a0a42196c32d0c5146f620285dca37718a441d887710d146e637a856f0d2e1c128dbc2d7066d46d612882d7067d46c6319862b23611c6e379871aa367131c34551b18da617328d6c56f08f646b441a51af915646b64568800a35720d48d4c8ad11391eee43b87baa34f1eec43b88b2a34b086c33d821e8eab21b43aa51a38796107a18ac03f046607ac105430b86161aa418a51a18eda467e44d878ea33b047c08e86baa3370b741a851998d5e1ae42a35197807a05e404251958db60c3a8c9c1eb04114646187830b0db608fc307518f861e1b742e183f8a31b01441e884610839462e0c0844f2311460e0279182a313013c11b8084a30f046c0a05185875619fc1d75183843e00bc210518182fa07928bfc051088602128bed0530d1241328bdc5b10df61b7c35d517982360c0c0a05177868a064a8bac10103c902e601d80b88f2f226c3cb5171809e45c28b9c233009e07ac10f5171843e00640424001801a001c0008067080e1d3c3fbc8990fed1c2637887d10fb21d343a4889d107a15c42b986970c321c228b7c33d0d3e15d21bcc1f906f21d1a8b6c6f90cb21b4c38a516ba2d61c2444e874d0fa221f419b86250d4145ae30b861b0d420cdc44088910fa945a608c81468e8f0f7c36680af0b4e16fc428874722cf1ebc40291470c4e11f28b2c6810989458e45687d0a2c31d14457515f88aa11ea8aec0af1ddd456e38d861f0ae5451e32b9146a287169c36786512285456616e8312a2af074414f81ce8b9716bc2e551558ef622243b251538de619c438d4f7582663dd23f3c8b7077e1d2e3a587e6a2a30fac018514f8b5e0fcc2e9514d8d9619541bd8702a2971bcc38f5149915e1f4e45087d2a28f02bc13f514585aa0cda8a1c1f90b7d45062248610a27f1bcc41a88370e9a1d1444e88af0e02185438d513d8ec22264409513b8de619cc12591398e3a219e31488af065b2284433432b865a01fc19551378d7e194c38151358d8a1bb2899c6f509c215ba898c2bb0ce60e641dd871d225f1f7c896c8ad115544ae1b980af1d69182e03c807f059d182630480830c15) (ReplayFast.packedGroup 6 0x4c1604d80d8a6071d144465301824205cc0ab52ff89ae168a97ed27d005a107a306c2450c194bee36085f50dd54be61228610a5ef1bb44238838a267138c2aa913325eb14cc4148838a5e705e40a052f184b60d42070c09b01c14bbe8ce8140a5db17d493cc64f24f14bae45791ef23694ba68d58702a5cf19543815145a3de1d148a252e58e761d8a971c6d90b954b8636985caa5bf026c06d52dd89a6118425d52db8cfe227a96cc67f0e614b5e4128854a5ab194c38052d38cb61b641f985caa5a31afc967c653258a4b368d58700a597203c41d52c98cba1c52963c67d113d4b1627192c388b215ba95ac57f07f14ac622d856ea523208441c527f8242055a93ec5490a8e13cc0ab527987be16ea93ac2430c2149ae33e872a901b20344148532a4d3092c43444bd8c6a12f2926c3cb084148f6288856aa477027c3a151f78aaa1ba28dac459226546b6019927ca3531bcc8fb518f8dea46b28bcc041231d0276025809ca2ef0074934516f88b245ba0ccc6f703314516378923c8f6b0af43da51318de644c23a3c6570e8d22b62c39152914316a495a489b8dfa49fa44cc1ad2521224637b9144911f011493548898b5249e2443c04f24e92216120924c91071bcc8d4487d8de248ea43bc173065121d633491be90db0e6c8da486b82f245e242cc09522ed213e08182ce86771bdc19d45bb8b4e16ea09ac035026917662d485d883fb00dc0fe41ff806e07fa0fdc03703f50f8e01c83e287c300e41f043e580720f9205ac033016902c601980b0816700cc05940b7806602da0a6c045029904e601a8138818b010c06240c980860322065c0430195085e0238216827700d409d43e780720f9a09bc035026d102602484088817012420544078092101a207c049081d1036024840c8bb716a42ed47ad91421eb2401c8a11005207e450881e909722844274751915a1d42413c8ad10b1206645688268f8f22b43e3473f90da1cfa3f9c86d0fe51e9643687a48ebf21b43af476790da1d9a3fec86d10311fee43687fc8e7b222439e47f191121fc23d1c8890f451dee444877a8edf22243b747e991121fea3e7c7e90f9d1f163f487c48f671fa43d9482b909620aa412c84b1049202642588088f17212c3c5486990ee21a2424c87710e90f2644883c8908f224444747c191221f02410c89110411f763ee88488feb1f743fa481b8fba206a3ffc7dd0ffd1e9e42387a68f37211c3cd473b91361cea3f7c89b0fdd1e0e44d8782813f226404f4841913221023cfc8990f3d1a8644386a08fd72214350475791061a823a8c87d0d4118a6435862887931fac1e440678eae019a3a7c75100cd1d0e3a7806680271d0c009473f8e7e004a3a0c74100251cf639e80128e771cec00951e78cc616a48f343378dee0cda19fc6f7067d0ce637b8338867b1bdc19e47018de21c02383c6f10e0d44de37891368ae71bd42b945778dea15da2b7c6f50add15c637a85708aeb1bd42ba45bd8b4e16f22dfc5a70b7d0de632b8378a33f01348cf521d8cfe487244fc6fb113d469602791a4a55b040c05c51fb8b5e47ea8d1c0512345471e34091c682bf01340af51e18ce247828cdc6fd2335464e1199192a30f00f48c351f9812a02e210dc04f04350876027821c843f013c10f4223809e088a210c051084110960288424883f014420f441d80a21072211c05108451cbe37d872e8e5b1bec39647318df61cc2395c6fb0e551cce37d87328443013c1104209807e08221acc6fd06b102f601d80bc83e716d40f943d78b660f5a0a3c03d028d050e01e8142828300f40a040dd80960372070c04b01c117be2d885eea2d300f48b44159809a05620adc04d02b50576026815c81bf012c06f40d98096036206dc04b01b502ee01d80ba817f00ec05f4145807a05120abc04d02ad052601e81488b9b16bc2e645d18b5e17422f6c5b10bd917ae2d885ea8bd316c42f445e78b62179a103c03f040d082e01f820a841b00fc10643f780820fda1fac04107e90fee02083fa87f301041fc43fd80820ff21a8c6fd06a10d4e37e835286ab1bf41aa43578dfa0d5a8a6c6f12299173e2d785ce8ba716bc2e947158df21c52763c6f125611ce637892ac84e3013c8fc426d84e209b4763409f8e72004a04ec0d9013a027c32052c180ce04d43b68750a57f0afc1608b2e87a710842d983d30d754af635d812b256d4aee31d826104be1aec95cc4f109e600c295bc63b0c7202948f152b58cd6176a959c04b009e0ac2958c6f50dee31b2957c65103f209e2956c6f50de63442839c0510a913cde79b828b20e54aae7f881a11dad4aa67c4819f1ff549a6014846924d14a9e27585229f4306041944f9d88c21302781cfa11e0612847ce52a5803a007c0ca52a3a25a2132455c5a90cde08542ed47d18de222aa3a6c74d0fa14a86363864d0e071bc438147cb91221f2c19047b190ee1ec294fc45b22654a760d28d96a5373f6c7b081a51d6144be89783bca533094491447058de21c128a2c25122894a5e7b881a51d814a567b88ec1034a3fa28d4c4e30b0a15c2455c703235222aa407c877101d4a4e2c2871a9fbf4a4475a81a51fbd4a460cf81ab1d494a3e454928d8e960eea901c6f124061c0a945c5390d7521460fc8850a51348c49415287849a0d7c91448518d9e169c32882bb04960db42de827910a2)) (q (ReplayFast.packedGroup 6 0x19941c99138a9d71b0c2bd8a0ca9d322cc40784a6a9cf0f6423b54e5871e4a1c42ec85d077521e64048878a9c70b041dd54e18be20ae434654df8e9222d427754dd82e6091419854db8cca1804a6191d2a9b30e348e954c5a98a22caa6bc2dd22b20c340bc8142a9ab191c9b154d38b8e148a425c84b10e15346a1688b0a72b191c9ca54cf8c0216f4a66d4c90dd5532e30085baa993212c4465331a662224aa63c7b310f55316424868ca74f1bf49d354c3a3ae1a2aa60c6c90e01502e015802502a2502aa5fd19d29414f8e210841d231a4f8aa5ec15b2977049409186baa973024c07c80b8801f003c00584a124f652de20394b58ffe1da2a59c0eb01661d743f484a1080d52c633d82aea95f03ec0dd81e4a95b1454a5054ab89fe52a60888138a94f18ac31a8498a94b125c24486408f2b03d43ca84d0a9470b8c12f8356a8fb10a41e3813728fa0f82a50c1770285527e3c881dea93b03b4019816902761dc43af9221000e02ca3d4c5d7042e10343ff87a8a93700cc0788742a933177c29e8420a92f00ac013819aa92b05f407d9224a92706ac09b54918226067c09b548f86060512a46c6db0ba5522e3ff877e898713fc1e383e0897b12f426154898cee1ccaa43d48115fd4f2e03f93caa90b09043058330a907110c2114f9d8cfa3e72a40c67f07521cc2a3fc5f7225151f63fa8774a8f71f7c1de5479889e1842a3bc181066151d63bb888e818f023c06354738242467a8edc64723b551c62178752a8df020c166546d8c8e51ae36583710e05124e1e1868d10921f92241c48309261902a32c163022204dca32927aa8d3049c04a83470335519e170832ea8cb1dbc3b254638b8e0fe2a30c1270d75517e0888136a8bb135c20e545b8b8a082aa2cc2330435515e09a800b0161515629f815aa8a7177c30754518236050aa27c113034a04daa26c0950175512e2e18612a893022493d80b3288f49443b15445826a4f940a640c981120322a21c5150285145e2e1851707f1510604980f901b550fe89691d2a2731bdc89c943d8d3a50ee8e99439a2920cdaa1bc1050175476e8ed8700a86b481c9f15433847a0822a18c2d305dd1dee0b2941d022e1d943bd814ca44b01049124b3d86be2cf2a17c3ad01ae0eba40fc503103e2232a16c8470dd544fe2c2913ea85713d435d542989c6137c67254278dba13b429154258c2a474aa11c751111549de93b85baa84303a40739022a83f05e417f8332a83b023c93d4f1181ea03ac78850a1886e10c4850541b886e39b2a0cc1790625505e6c7852b1cd5505604080830661501603d9404a82701ec03c8332a823138c26f8ce6a81f05cc198540d8d861b1460e540ba572152aa04d20123ca2222a03c6af0d72152aa02c0790661500e1288292a8030204198524d887a49329ffc847116107ee0f481faa7fb0d741b6836f13e10fbe2e583ef24994fee14f80fd05894fe61ba836306e22cca9fbc4df10fd4d3e1ab934f06a54fd61bf93f38caa1c1a9f8c17b02914fbe8e18706a7db0b941ab53eb820202fa9f4c17102b94f9e07d80dea7cb1db43bc53e38cf219029f0c09b03294f7e07c80bea7b30dbc9ec53dd8f820bc29edc6d707020b7438a863106ad4f663e093d78da24f5616993d382660bc29e8c22f24414f3e1d2825b23fa1abc1ac53cd8d7e1c12973c37f0d924b9a9d4c64f27514f2e03c82cca793096c1ac53c788b211f29e2c12102b14eee34093baa78718dc1ac53c18dba1aea9dfc07902854ef633c93bb8dc6106c2f353b9889e184a9dbc1f90d9e16f29dac2d311014ece3398720a7631b2438253af8dae1c529d6c61b0e054eae33f83a50e654ea61ef85bea74f0b7495d919aa74b1a6419053a38e02470c8a553a1a5760d5a9b5c72f0e621abc9b5539f89a611849a0c67926814e7632d939b8db6172a9ccc6230add4e5e0498030833306240cc53958d7e1c02989c6cb26254e4e2aa8502a72319541bf8278a71f194c974538d82de055a9c5c21505214e268f288aaa70f08544559231a4620c7a9c2c5a911014e0e16e8352a7030b8c10d52698cea49a29bfc26106a94df62f885e8a6f70df43658704a6f3211c37653778ea222729bac7530ec94dce35f92d4a6e30b5c19c536f82ea0572350c7c50d414db611b8220a6d718dc1a8536980fa0fda9b3c2bb07754d960be8330a6c70ddc383536185ba0c3a9afc345032d4d763708732a6b705c40ab530f89be4c3a9acc6190e014d5e1af824d06754d563408640a6a7211c3ea535185ba1aea9a7c25b07614d36457934b8e8a1c029a4c64d0d8e1c029a3c25f04c213b29a2c09701714d0e2709144a683106c25d533f879e0fd299ec6df0cee1caa99dc18506b144fe35f913ea67319541ba8702a27f44fc2b786190c3e4cde38091c30e3548363688880a28b1b248a2913f0ade22bc90653358fd2205a999d12d241a15ba998c7610b754cbe2f385ed0c5619ec994d1fb2652086a996c5f12657154c374532983d61732993c3cb08394c963819323a4560ce2990c80710454c7e41c856ea63b19dc36f85ef0bce08e4309531b8472086a98cc17906514c5e8f7856ea62b07942d1531386fa1c0a988c3e10fea019a987c5550a654c3636085baa61748243749309904e222a7d8d04f209614b47d843ef8cb60fbc2e5530784b60ada970c65925c1) (q (ReplayFast.packedGroup 6 0x67c6d355a5ab4639faad0c0812b41536e32294daab4716bc2d89592ab43020c199559f893e14a4657559d82e2566e0e081e4ab3305dc0a4559782ce14ac939c14d24e6157a99ac5292669565608d8146ab2717dc3008a7cab230684ac8555f82de557aac8c0ed011602c43adc75b03bd563e215874eaadb16bc2da956cab1b009405d558b8b72370aac4c1650299561e02480451b1956162d785b119b617d466c55838d561ad42a555818b6216d410f557f8b5e16c4304557d8b5e16d411f820aaaf7397427f8e78aaf3370c27f8dc8a51316bc2d9851107f123161ca88ab042a4a22461c8c5118e0212460c8c111860212abbc48b088a0fdaab3c03d2acd55d60bc8148aae716bc2d88a650be6298aab8c8af0fa60ce2ab7c79f0e8555b611e820a9b27398c739852d1b2555ae0e484c4aad309141945567823602548f155538a2a4fc290dc44324353c2e02295531e151d563aa855ea66b10dc24f8407266a1342ab2c62b0c620acaab1c7fb106551560ba9454aac300b40ad555f82320502aaec1750a7e556290dc2392435556e1e583f8aab311042b555578bca087aaaac15b0a87150c2a286baaaa7011c78f9553281e3ccaaa9c2371e6555463c7876d0269553e11b821eaa9b04640b7815aaa9707ac1035549846a090c2f655478d5e1aa42e583cb265d5516171825f06a1550e0bb8140a63717bc98d85e6aa83174c11f85caa9971b04a65553f81f64c12a9ec35106b61c12a9dc17d066545162708587228954e6015820aaa6f16c437193c0aa6b125429153af87024eba9e0c4eb278153de2bb8749116a47829c7d38f25894826271952ca26716a49044317942253dc89986b909ba0c5c50c94eb0c6e19f4505845b13aa0e9c1328359142e061432387012a6746ac2ba552d8e0246ac958552b8cfa0b2aa86c84923d153de89986ad062e53dc50c5133a266285418b8a190cee1b7ca7b5203a67247648f45133aa5a099450b950d141e284418b8a19240654aca758583080a4b3c8998a090af22832901c2652406285aa96c265142e54b4901c6a30d5e1aac90189ecaa631c04a97d3030dd154b618b8a191422116ca95ca0b0cfa53daa93d09b076a423aa86d527142a17dc33194eb2a19549e18b8a190dc219dca7bc2cb13a9536620d93bd266e15442f7919f047200ac10d530b8cce16a42fb930aa6834c0c3764a05904e2272450c8a510921a2a18bca1104ca285c32394eb0e022294451889d10be44b4a7b84dd11420c5c50a48a18dfa19941328a17113a44b49498a0f29ee1ab446188c111421ae495d84dd140a229441a88490c8e4ef42f8868b098e4d042298575030a53641ac54f78cca22748969293141e281445086fd29ee28542d8841b277a19e437185ef0d764e0611c9380a9ef53dc50684e1113a44b4452885f11460c5e90085f7062d53de5028665113a44b49498a0f0ac24cdc9958a14a66f106c3718546a6570e5c9004a0584ca285c3238a0b2a4e19945024a13a69a4782502c265142e53ac99b48a1940a1a9c35188a1141a1b6450986012656549c5058a110b0a283c2b0854707fe106ca7b55278b0e2842995c85f1126549a450ca050d4e1a8c1328a170c8e1994a758701114a228c44e885f108e44b48e98a110b0a13848f98a0f141654ac18b8a1508364cac2a343178de653ac2d488a1062e2202a95c5f1277a17dc50a4a0584ca285c323866529d61c6c4578745140a1c0aa94c6010dd1549ea7586d91426549630086ea940b0dc450286dd14224d0c5065523a46622dc8e9514f8db2453aa90c5f30cc647a2901c3750caa53aca908a19072e4ce4901889d142a44b48b1914b250e281c37e86bb0dc6283c2c28a10aa430dd432a94eb22f62854a8fc7032a3b228ca8dc8472a3317dc375551784ca285aa8ac6e926121762a89c67d09755446018950f882e12eaa86c6eb112621248f489ec84cb09943698a130daa28342be8a0907be193c2d386d7140a53ac50886f509c254342df94ef109954360fc89ecaa17474c3108336aa131f04423888105e213ec376426584ca2842a83d1e92a0b1baca81c84710e55406313861929f30b0413c426584ca1cd450c839704ca27b4160864b29f217dc50a85f10e6a286433291d3116622bc42491ef0d221cd450c857b0afa283450491b50992161450593bd141d53f637185e6a9f3099439a8a190cca53ac1cb94d123a547a632591e8901307842b285a284cb15f450494eb0c9209948b68715142618ac317857b0c02283450883df09c211642dd884d10aa209c404882508ee140c26384c90aaa282c50784bb258e4d041ff8a1929ef222450a42658e260d6c2be8a1104ca53f43008a130b9a07d44f694f929ee281aa7cc9ed0bee2854a7c8a0908b21bd4324824d13da0b1c16082791c1253fe43287aaa9fb09944f682c7058242e2a76c8690ead099613288930be253ac37542658afa282450884590dea099450a94ed13d953ee9ff91d2a9db11641ad864929ee53b450354f98cca53e2a76c24d29da53e699e8a18a9ef0e0416382c10d1f0cac84142659092201c2f886490baa16a433188690d1e11f44f682650d191a3e30488490f6217c41ec85d303ea19241ad89ed05820a04239868ea5ff078c97f54f5a8620b4c35054f38ec220eaa78c80910a953be1698750a9d71afca758a16a9db) (ReplayFast.packedGroup 6 0x5a5c042569dad2e5a6e1989074ad2f060483a566f885a10a48469179210d555e298908ea8cf522c2055179889e00ac01694630b8e082c170946722f1534e0b180450bca009422684492116421ca4d96191d9917962f29074a4df05fc25a45e5a4de42441179057005608941038225005649bc848822b20ce087c1179057003e005c012955709da13dc030810f1bee37ec173813f060a3dec2f2813921121daca6985692119534e3bb966f1f6e01840879616a4df007c00b802b004a555c2768225005a37dc6fd96971ef649bc84484430bc6419c11390572d361b7418285df2932534c307569b9f42082ca2d94d2ad2f04fc98c526fa4de5a56173832aa4df04b4aab84f72cde3edc0308225021e04e43b5877724de421ca3396172119519e224802d1bf60604b4285171f42519c18995372c77171c307526f821e0184aab84f702721dc43f9966f1f6e01941128dfb078e49bc1f2908d0b6e0604b42844f1f42183ca339536aaaf59bc7db8225005a555c844832b05ce0b84b4b963b1ef65a6c18994632d295a6eb1d8f7b2d2e0cac1739557211259bc7db8225005a1b6cb449695a10e49bcb4a563bad2e0cac1708225005637dc6fd811f060e58ec35d9699a0ce178410f526f8a5a019403094ab09fe49bab4bc60721215a56a3b908cad1f009405c561b8816586c1f2568d892a3b322f1c5e3043d555e030805d044a043c0158df71bf65a34846968f2aae3dec9b2832b203a0b9c17083132d2a42441159067043e179435d81291fda067caa8d55103bd5a56b378fb700c2043c0169463210e52ac3b587772b1259bc7db96938a56423aaabc225005637dc6fd8179233a0cbcb1d955720cd5a3eb47832aad23086c833568f8d4e1a8c6fb8dfb060a1b6c82b8227045e419c90d9090ad1b0894a3b568b834a5982b44c44907f15a1e2218420ad0b15a4b3c5683834a5a06766967f820259f624a80baacf759d476656798302113c2b55677803e005c222924aaceb11b4b39c101017559c6294908eacdf41d40b98225066159b605d8eccacd7049401594bb060a516ab34c21f20cd599e27b84ff07ea421ab32c3cb087a0fd2b31c0f108e602cab30c08b0165597e370956aac7b205c40a87e924a258f4b2ec42b080d596e0b29257029959661228084acab039423984a328914f160dc93c4ac8b0224b20c0e524f515a62b4908ea47b52e47904569ac8a590480e85670ac215a427b85930a2a164491e85791ef6422c84380f52ca23b34b2a8fb72cae3fb40cf81132c0d595e090815aacab40740889607033e3fb4a26965380f60cc48635651886211cc0d58a470f2a160c522564f838a5872b26c49b096642241e3964b8a62101ab24c23f22fd591e268881710261fc492d83e1001a49eab22d641203a15842b4816902ca3dec7db811902b5245e8aa941c922b245c48a8084ac8719f439856418b3e424ab1fc43109a158f600680b2ac77089c83a830320ad58e608d9442a8e30124a385637802e007c0425635802a00740425633a33a050a182c30505e61aeab18c42b093e1342a2bd25128ad58be24a962d8a220fd2b15c049078e4c420a2c14505ea0c1c35d56298cf217a2a48c1692921025e04b80990c81589e2e383f6ac4b128c93d54638892518aaa5c28f018908ce119954aac47128493d55dd806a5772b10c03502d610dcaee561f878e175c204530583924c12b0ec175278912d601d8101010912c625884b50c81586e3f787f8aad719f4399489186ba0e44448543f872650fa25cc397107a474a25bc67d2ad61cc2151c4b70972190214cc29905461902b0cc42700fa1fb4261846d0175585e296814c850309bc05a427784ee186c140525983be49642af43158b8a0c52b0ac02f04154f4601b8167008a10ec9e85613826e49be937855eac23108c212807d00520372a21c17b2885583e11381e903fd5836122823d0b99582e03c807d0ad558263fd9221000a101ab03c1df234204dab02c03908664882b01c4450916580628f83f4abff023c06255fd860e1484aba4e8591323a140d18e8cabb357640d781a31a4957ee2968d94abf3090443b55f787460652afac09b23c51dee073877aabe7390c0d18dacabe30adc16655ef871e2b4aaf6cdd31c260bb46b755eb81ce3572af4c6891b8d579e35a86a507b213fc2919572abcb1454ae655e39ad205ac6e455e18bee33a205bc47301e202daae2c849107537b6ae28e5b086239b26e8cdd11bda3772aefc16d02d235eaaeed2210ee204daaedc0f901260362aeccda1034234daaebd4750e85575670981af1a65574e04580b0aba3384c1dc8df2ab9f03dc0748d5ca56b4ad41fb55cd82de04640a155cb87521ccaa00c5b10b5e0914a00860ea66b0f1c99a55c981fe024cae3c49101755066195941906613746117822b1ba1571621c84351ca9491e0f49246ab87570c0d681a31acd570e6b9819f1b4157069ff9200ab7f03b407a8d40a8af1db4a2b55bd8a3e12541fd558589fe5612ad8d5b11a6e06ac6b955b1835a56c2addc01d00d202eaacfc6ab0d6a151c3198639097635a46e38dc51b9255e4acf8dcaaadb0c0cab655b982f256de1208330ab6b56340a14d53808e010c6a955b381260372ad8c1af1a4156be189832aab5b1df40a64d6b9afe35e43448d6aab57067c6d555a99b86067c6d155a79b8e)))) (q (q (ReplayFast.packedGroup 6 0xf1ca5942759ef637dc6fd827502c605ac7db908d20ea5274a5d42759d9a02340988f7b021e007c00b802d026e09d407180ed01e2039480e908b1e4211348ca8085211a05c422b908909660bac1ee4457ad463eda1eec01f002e00b425983c9a816107213acecd011a04c40878f7b026e1dc43af876b0eee514c1ee9057006a1794012801f002e00ac0168df51bee37ecaee84270b8611b46fc9621086610b4845908721120fd4276917929761aec7db81271fda178c0459067016207a413a873f08ae11dc40283c909ca05328bccdf71bf61abc2ef8421083e150c24d84b31f6e3c8404494649bf33dec0988ecd011a170c2369453021e1794aee8427026e1dac3bb802d211a37e4b1690869bf3109c087802d1bee37ec21484312112422ca4c9195297640747db90752b121494b4245c3a8a6043c2f295dd084e04dc3b8875f003e005c0168df71bf602cc04580891fda3c840908129024e3edc35d85c3211a5264844842b211603fcb4f45c3821e1794aee8427026e00b4b1096a32116422425982eb8bbe107a046d45302620f7482b8f7b006a1794087802d1bf237d427b85c3211a05ac27f850109f6421c22483f508da122c84580f1086e48843a78753235a1dc4928881704ea09a409a80b305d60234a76866709a1170e27b81311ef6113c0168df71bf6170c7db81750ad61654aae85410b22407484494bb211e422c0b48517093e10ac84384730f29170e0b1810f0b8604d417390750b8b0604ab445c3889e043c3b587772d2e165480e96530ad504c61ee90571ef6171409881332d4250dc76681a51fda048409481271f6e51f48bc804509ee00d42f2802b005a37dc6fd84ff2cce421c24583f9211616dc2e180f1086e1aec3a787972c1e5a62a1bc025003e040405d926f211a13fca1b526f889e49bab50c13109ee00d42f2810f004a00b480e819f03563fb476681212cd63edc02291792a764234b1790872c4e422c21892210efa562429296790b26431ab13c105017154ee27f9667286f125484345c59ef600942e291911f6e54ec80e819f03563fb47669627211a59acb5084370866422c843848b286d5a860b18045006a179408792210ee204e4173966f865641d2b35c0e301ea5134248908aaca71494ac45627ad2e58dc2c99652aa773dec2e291911f6e534cb1b947d0212422c0718163008a00d42f2810f086e48843b881392a6b0b9ca9d9074a9a705f483a5191803e04847f6819f034a407476681710969171603e84270886113422784492112422c846908702d645e42e28fb6a2f3113c846816b08864224213810f2d42534a2e2c0350bca00940908fed034a3b34a5c80bb1e4211b4b3543dd9ef600d42f28025003e0f747db81211fda17148bc901d02e254d4b139191034a3b3425a8101297202ec248968308863c84236908b210e4224b35c0eb2c55589e01684f728c6421c27f947d8b2a42328c8cf7b07ba3edca9a945322f240740b885c50bca043c012801f002e4644aee908701c602148bf844d2112422ca3e80f108da59b2a9acdf71bf605ac84690752cd652762a09684a8a700acb52519187ba3edc8bc901d02e217147bd85e5021e007c6fb8dfb28a6489484480e3009257728bcc5c507ba3edc0908fed024a3dec2f2802b005a067c8c890870892518c2e3962722f213dc105846d05ce1b74a4e95351d9946467bd83dd1f6e04847f6819f02d217142f2810f003e005c015966f2322422c226808502ea423427f96a52bba03b4073923da47a3b32b52c049008e42242f19066a3230f747db81211fda3dec07a945b211a05d42279190a8b703d40cf8169021e516ab37cf7b07ba3edc0908fed033e05a42e2810f00fa01e4071966f21164644846945b89fe581a8c8cf7b02d215a41ee8fb71bee37ec2e281231ef600d42f2802b2aba15ac84485250a820124a5d966b211e1d0ca2d9191093e1fdc2ea840cacdf038c0908fed033e05a42f2810f01fe3c8402195dd28bb13fc2c8908c8b8b0f747db802d1bee37ec213966f2112514c84384330862423484581750a7e5174b1b43dd9ef6043c00b8df71bf65a94844844328a6421c2e28433086242348459195203a5aac218908b00be058c07f81051e423b340d5808907ba1e3c0ef43dd8356017c928876d01660f74a49519582fe0424b1b45c5ad4a4224221802b005a1714a4c96ad00f25abc103820905c24652b57c025003e005c0158df71bf65a1495c8305065d5ab600b96abad2e45fa2e2c02b211a171410356a980f212d40848ecd08e6422a2e2d6a90b8a16dc7bd8dfb1bee5a948449453210e13fc0b18045006a1794012801705ce0b84a55830f0ee21fcc91083e701c611b48bf80bb02fa3b34076901cad5337ec6fb96a52112514c8438f7b02c6011401a85e50056082c17394ab0ee2488483a801701c645fc015820b088600b46fb8dfb02fa407430780f501ce177c8458f21060a12cc279841ca84f009400f80170056509aa29c443004a007c00b802b005a518c2e384ed04160b8436e94530d755a967bd8163008a00d42f2810f004a007c00b802b005a59bcb4e908d2d4a421c22494630b8e589c27b84ed04160b9c36e81392a6a1dc42458ecd24425a9e078908aad4b058c087802b078e13fcb5194ab05ce082c2db83e52d421fb2b51c10f0ed65a863bb9616ad3f) (q (ReplayFast.packedGroup 6 0x13fc84388770092010c8448f21087a03ecb1b48779ef6043c01280c902423fb40a7969d211a0f2427f90872d0604c40469091087617943b5803524421dc409a82e710ee41d21e4c14f0ed603240908fed011a4244b4e908d087604c47bd80350bca043c012802b079246440d2807d1d9a59cca5c967d08da3c84843804324421d3c3b887ef286e04e21e4c0c9029e05c43b5808d21225a74846843b02623dec2f2810f004a007c00b95dd026e0124021800700121dc48448f210ebe1fcc07d8085087a421cb31967b07c1053e3b580c902423fb404690912d3a42340988f7b203a053c84583c928b6421a1e4c1211fda067c087960702423fb40cf80350bca0f2421e90890eb751c4a4f43c982423fb40cf802d2cce54ec2368ecd011605463ad80b2829f3dec06481211fda40740cf876b011a4244b4e908d087604c401a85e5021e00b40a78ecd01160f2422281510e9e577492891952ccd054600f8017005a012402190891e4212cc07f841d02a202121e4c76b0192049404690912d3a423421d81311ef61794087801f002e00b484384ff2bba012402188d121123c84291843f096603fc35183c90109053e7bd80c902423fb480e819f0ed60234848969d211a10ec09885e5021e009400f8017020a46b484384ff2bba012402190891e4210fc2598085029e036a8d6c10526e91dae064969d211a3dec016876b09fe421c8d6901d01ea03b48458ecd088a54ea8d6c0e3004a05c4b3b967d25811dae07180c9003e005ca3a923d235a422406481211fda0234848969d211a10ec0988f7b004a00ac2229087078e1dac76696190fee571c92b840aab8f5a7484691ad29a759c4844476b81c603b4072944f203a3c843b581bf01b61fdc24d9671080d48f6845921b81e203ac91e51ad81c60324b4e908d1ef6009401694b3243605440aa9637087e104484580db235952ce27b84ff210e10f4b32953b09164b06b538ecca43703240908fed02623dec08792c1026e513c8c88ecd297210fc90d52c181c6032400f80172582421c21e9475810a05cc83a52c1819204847f6969d211a3dec01692c1203a516c073908b1e4210fc259841ca5831dc43f980c901c60234848969d211a10ec01281712c6e10fc84580f11d9a59d430083e681935a7484681311ef6043c7db80c92582421c27f969328e94b060648fb7011a4244b4e908d02623dec087969325824074a599475826e51d43b554b38876571cb49804529a652caae3c045006a17940878445211603d49108771026a0b9ca9ad5a120e9534e21d80350bca00b4b33953b08da122c766908b01da526ca3887f70eba02cc00685f7081552ce21d8045006a1794087802d211210f4a9d8ecd01da488483a877129575a5409a549d88da1342960c02525825a029bac02528a54b060648fb7008a0234848969d211a10ec0988f7b006a1794087907529a659dc194908b05ce03c496052578baa175cb34519588da02ca064cfb7008a0234848969d211a10ec0988f7b006a17940159195211214b492b901d293a421c9ba80e3020203ec08494710e863b34790908b0eca1fdc25080c9081a0a0c2eb9690a93b5a7484681311ef65a8ca9a94aaa6eb4dd4a32c5992115514e24680baa6eb0234848969d211a04c49ba8f7aa89759f47665375808a10ec2f280252cfa3b34a3a949aa4af4244846843b004a06ac1ee92571d9a114403e967ca32b3edc04690912d3a423421d81311ef6465421e908709fe5a4c9ba543787ce0b9c2db85b90416415a9bac55f28ea20b28cacfb7008a0234848969d211a10ec0988f7b006a179400f8017232a149492b901d26ea1df491080e329a602129bac131111e3dea92bc0350bca00b40cf81ab1fda3b34b35953b0ea946567db9195005a1074022808d21225a74846843b02623dec01a85e5004a007c00b877d2442038c0429257211612cc79080e524df571c766525781ea534c80e521ba11646b60758f20a32b3edcb4e908d0262043c8bcd693029937e607a80450b874884261c79303bd115e252908e87bb06acb138ecc84eb067c0ef41319ef605a40b5947d203902367bd801f011a04c40b4816b203a49bc8464131811a514c0988f7b006a179400f801704ea4234227926f203a5a5c042856901c603e408285251e42422c92b888f1f6e048429f8fed2112023c21593752c450bae3c681de84eb0234a2981311ef617940878017005a09d409b876b0ee21e7c3f982eb07ba11b424a90870866581426183e707c242242db8011088645fc90d860f20ce175410b828329a6407407380f51e42422c25995b287bb3dec0989453011a00b413a958d05d7179408780e3020a5884845427589ee13fc8438449092a0fd2046cf7b0262514c766808d04ea0bac846816b22f2043c09b87710d4617946fc85c32c6e42340b580ed01e2039480e908b1e4205c41ee8457211145e62f2810f084e1134b5395dc9bf3043c0b581370ee2514c2f280e30b875814a25908685d7514c2f2810f003e005c016844f0a2e421c1758fb702c604dc3b587772d2e02142b480e30a4a5774218908b232a562480e45698ad215aa175c44f28a61794087801f002e05d404280e305d65774214908909cb15a4aae42eb82423fb40458017089e007c0ba808500c605a480e9075232a5aa407d968521163c84292853f2112) (ReplayFast.packedGroup 6 0x179401685692966599c23684951d9a5a2c3ae8753008e1ea22b4c125210e15a428b908d00224224272914f011a3edc08c8f7b021e584a2b4c08d1f6e04647bd81211fda001403d8025034a512a092c125000a151611e9074824b001422b85f1000a091c82b85b9002242240468fb7024a15146fd81231bee055428b908d02323dec27f83d90ad24f0419545698be22bdc2e7862b0bd217dc57c41258a2e42340468fb702323dec27f83d90be200448448125000a020c016856911a21a8c2919075047a415c2e885b919b115a622b80048a2f004428b908889cb02347db8127212210ec272908c824f049c0024517811a13947db4011811a3edc002807f010600b46fb8dfb002210b4214842f211a421c84885170ad21504a5d4011800a00443d4d06708af08dc83a4011a0ea00447908025000a01ec024845701b20a0c06d849b0bca08f41229057212207a43d44457a29e02347db81191ef600d40908fed0bca06fc80e819f0b864074002807b004a03d4076926f2115004622b808d1f6e01248a781191ef600d42f291910022101c3fb874301ce03aca32901ca32300148c8840d0bae0a9a8c8c08d1f6e04847f6808f0092453c08c8f7b006a001403d85e5021e00943fc87f70e761d0c1e380eb01ca421c84594531d99453e0468fb702323dec0908fed000a01fc03d80830bca0094031805b02d6423483a823709ca08f412290672112415c84885d703d215a42928155211e082c790808f094a49eca5a840c8417036c06c849b05061ea2046c08d000a020c292807f041637e62b4908c91a31074b148420825304a4a30420bad2602320a7c6a32b5d0476044814e811b0474046820b2039120e30483c98cb6453a105c5a12125053e07280b2823b023480e908b029e047208fc65b0b990476022800500f617940878025005a082c7bd811d023e0f24241814d0efa1ddc098949b2896421a241c00500f6009407880b91d990f761e3965c8557127cb2e420b806a011400285e50416486c9108439054f4244093c24520e9032603f807b03c9023602285e5005a05940468fed0252049c08d8f7b006a032484580f50792575a105c77d111d03260468fed02363dec0b2810f004a0f74ac487790eda04dc27b945d210e0014041802d09160fd2046c10f030a56243bc877d0eda1fec0468f210416422c064805f054e37e44689086854f03b476681d90296001403d8df71bf6009406e80db03a20aac1538483017537e6b26908e819301140b2810f2b121df4064965a91a30014041802d0916580c1fa8f7b09ee5242105c04502ca043cac4877d019203d4b2d4131807210c491040c9800a01ec2f28025005a067c0d08f7b1d9a047408f967d0176421c2488039211603d4064408d821e56243be8165008a001403d85e5004a00b4073808d033e06847bd8ecd023a047cb3e80bb210e124401c908b01930f24910408d821e082a002c0c9203a023408d8fed000a422c098908d1bf2041476681a102f646444688f2102323edc087820b0a4a15a2105c0e72cb504c68c880c9203a234479080e7000a422c04681191f6e059408d8fed008a1794087802d04164224b019087007210ccb0287430efa496c098420b819240744688f2101ce023408c8fb702ca01142f2810f2c2e1df4b02820b210d4646064901d11a23c8407380052116023408c8fb702ca01142f2810f087e112c2229089211a421cb0b96050ef92346002908b01fe2344ae48ecc91a3023408c8fb7019240740b2811b1fda03b40d088d103bd37e600f801702f6112c04248d18416421c01c808d02323edc064901d02ca01142f287910f261d4cb028427211a05ecb1b420b800a422c046802d2c050016064901d011a04647db811b1fda047c08e85e5004a00b41e4876b1d9a234401c9087000a03e4b3e400591a200141059091005a023408e811f0792032480e80f502363fb40158f211bf2422443b84a10eca1fa492b84089bf3234401c9087011a00b421e960111a200e484385e5011a046c7f681191f6e032480e802d023a047c1e4876b2d192346016808d023a047c1e480c9203a03d408c8fb702ca046c7f680450bca043c3a1925b0eee053429288d1211237e4790941d09361074040969a9bf3023408c8fb7019240740b28045005a047408f83c901ea17943a188d12112046c7f6876b1d9a007c00b80f91bf242340bd9179888202126fcc10f0bca023408c8fb701924074016811d023e0f240b2804501ea1d0c3bb917891a3023408c8fb7021e032480e81650eee555c0a64877811e588a105c02d011a047408f83c90192407407a81191f6e059402285e5021e082c3a1877710ee053484485252c2e42340bd844f0ad1082e046802b005a00e401b908720ae518c2e3813f041521de221810f0bca023408d8fed02323edc064901d005a047408f83c90ed63b3407a8165003e496c3bb814d0a4a107483a849b232e507407c8f208793109c21c842b21220f24844476b834200cc0b28df8879337dc6fd8431086e421c846851729321aea0a7c16728f904c6a0e814d0936149420e40c98b36424a046c5e5021e009400f80171ef600d4046909102625a74846843b019204847f6876b029e05c41e4908b021259dc0429087087e13fc84480492c56577423681a52cd90f26064814f02e25a748468f7b0792))) (q (ReplayFast.packedGroup 6 0x207a1a7d6af00821bf4357834f233250d4a15531baa8a0d541a986370d5e4c6ab6dc10b059d50ae2d786fd09ee5b64a0885552db600bc01582e328555b6eb5783d9264e4cbc40fc5f1103e1ba2349d1e90d262d842648b6eadb30e545f156d784962192349d1e90d262ad615f8b3088af1cd432c86d30b5e0e3437e84f70e1e15f42c98ab525e2096cb4b86af0d720b941aa940d032a00a405186410d0219ecb6a808102ae152c5838b1908ae2bc2a4fc2330bc217328d8c6d30cb25b4493a949f236148e6020825b0dfa19041e683f52472490e0279242956b0e5455a56d587ea5b4eaa086110b955b46b5780830892081c2e656c7ad8e5b161c687372912483cb6256cf872a2acab66c6630bee176c98486eaad8f5b1c39b838d0d862a74a4496b3162d5b2e325827cad931bd4270887ead8f1cdc1c5838d29120b74b6396ad2d895b1e1c69489030a063c1a483f92d8b4afcb60d6c10cc60e54597864b0d8617dcb2656c1872a2fca1fcc2dd0db652242d784f70cfe55549d586e12d6a5af4b5f83f925ef343468186c309c2116c2aa92f70ae90fe633383f92d6e33e21fcc4f709c2116c1fc56bf855e0adc30580fd02860b3c120831087f31b6c10796bf043e00bcb60914107f202040a196c386620c42b60c6db0ba217c42ed92710ae95afe03f823702860c42b5ec20522e60abcb5dc2b72d7303f416756b78d86115ab5acb6d19a61b0cb59c6630bee541ab58c0d703a545461019150aaab5ab40c7825b0dfa471c06b95230c1608d4167810b020e0754aaa84bcad5f174caa08206a4271a0490956ad84b60e8c1ac462988b218a44349233107645bab55d29309c6161498b88aead53596cb5056a79dda400cb52c095017921968f4886510dd5a8616e96a0ad471b5caa282dd06a65a86b4f811b22b250cc187569f85ba535c104807f047a050c187569d863e0a443dd87ccad370e3c1cb8c5ca9c319ec15794e10bd15a662f8868cad2f096c8cd5693857e5312b48c0cd0979056608c8158ad1b1b1cb429503aa065492b42c60120cd5a0e0d083bea84b1afc3f087df0e8a44b4a128702a0cf19a48335681807e01d401e807306620c2ab3dd65b294559de3009675a9a24752b38d5a1048a184aa62c6650c8a475430094c4acdb19941b682c1097159ae1b7836d13ed59a61c790ba8c430d8c381889d22c60e4c91486210fa1599e3679524acb7009c0158194aca70af412594ff04f95936a82868cac7b194436786010dd653249db563ba7fe4752b17c37b04960af48a692af0f6622a2af0c6012bc1579e2a995e6a86b16c4a1a53a18dfa4e82433c6f310cd4d36323934cac5b191c3e8560782d2581a092c0f1024905160bc8144ac130124b0455ef872e57ba95dc6fd25750f4e02883d2a31f11648c7544b886e512a88fc647223d419e3239066a8f3045cb2d427582ca09d2007c0eb001d502e039940aa71b04649c6543d848a51e21f7c65b07dd187630e943c8f6b19a43da55c785ae571aab1c6772ac546b602691ac90ef03ac43b428181de0a02b11c0eb2c4558960759624ac3f10d4b0f561782ce585aa4ac1652b21524e0b49492a8930394a245461848a5252a13c23f28c104fe09f94268bc708e42f1562b888e58bab0cc6e1275507ee11381faa9971914a65548f82f2523a899c66d226552662279498ac2708ec104542181d65082788c0f71e21223e0b1888e910f08d4443486d8dee21b2435c03d10d55806120884e940f0c5c50355d782ee5142785c0431e15556e21e955aab6703e4ad95289888e4a22a44c6df29114c9e21e9326a34710f48d15193807e464aa91c68101ae0ada8dbc39d2a4646daae3c24d073a0cdaab1c6df2635219e2d48867240122461ae82bf1121555e1b882bf251e51b29a6d34d23a5495e1709256aa7706ac7c054e582d6584a448c39110ba2242a69c5870ae552ce8b08720a877185430d943a8e470904391549f8476081aa3ec87f0f920c7a183c17902920c1cb1943f987ea047c1fc5475820a02faa32c6d90ba1518e225856aa8c31124b1d545f8a52517cab1855ea8bf14a424f84068bdb1b8c2f6545d808a059c3a9539b840e4e6c104545b8946032aa2cc62f0981514e12093cb0661512e25184d0a86f00e43f8875300120f829bbc10323f144f607280890946589489e84d0a6eb18dc31f84c4a6a30414248944ca63b4c74304530b81fe0372960c0a301421902937c48b0a2259928fdd1fb043d495e16f8030a497090c309523d83d6516290dc65308b211da8d6c1712495465637e9350a3230d7ca72518d85be0b84903514f88aa11da88fc2c1267244668ec8690a0cf0afc3464f45a6260b4c9bb4dfb887e107a6fccb0715e2160c58748d18df619fc39586ab0c810ad607387650732032a156c2b50c6e0ab23d4c6690525179633e867f0cee2f222b4c8af0fa64dc22a2c5b30b5e0fe228bc0fb25bd139608091f888af155498542a79e8a447c2509118848f44b48f0414f88620f1c24f964a824f058ca2f4125ac62127cb1e408d897a4934b32918d0cf21302008c3f52cca0f3425d4005800a020c03f80110a4a37e400894d3000a1514093800508ae0014041802d002214940468fb70232048c123814f11a1004600282a7024a421c28b908d00224224272914f011a3edc08c8f7b006a04847f680050106) (q (ReplayFast.packedGroup 6 0x421ea7985bea0af11849095021aa1a20ea2b6c56d0342594a6f8c35903a618c431f94b90931115e08180be87630ec41a786fd09ee1c3c22b82c704b6164c2be870b0e1a37c416e91b12d520d5a6f8c60b2b6e0b1c27b81492042415c85d8e1321823e0415084ff0c8242f41e683fa88af1c3c22b81850b2615f4385859b0b2e548419a84f70c960b0484396a1004e00acb3d80bd29ae46c46f88a81149e29ec50385a70c021bd422c86692dad421e27b959520ae3dec84684ff210e54d41fe552197262e345b0940d8d9a191430084e107be1164a0685baa86b54941dd874b112d5036a798574a0af5034a1a502197262cfc5018601026650347c996711f01115e38794a3066a13dc2be870b0b36115c16e969f06ae00b4012824904b60fec05e8ab5000a40841b98a81149e29ec50385a70c8a180422c86f50cd22192810cb9314062d841ef9021035e3b4222bc20d2a4213dc22b82c1000a40747f69057028e3dec0cf8a8103f228b2a90d521281b0dcc1b78b3ea2a319a43464855911a1efc178445789ee50345c98b3f14062d84322860102660f7c2dd885510ae20943e285070d3e0bc21d8c34f08ae0ec439b507d8cb6172c8a885cc9e93080c0184899815e3b321eacf4920390ec644c85970b361b4c2be865909ee0f541d882c1153d0f56b3d85af0dfa0b1c12d907d254a47aca4a96812d2e0a8414f864101460f542359195097a50acb3285df0b955256b5796d107e947ae01491eaa0fb096c2d786fd06ae0d5416e82a12d5e5b443208bf5879a0fd21d8d67b0b5e1bf427b907d05ba5a049a78185292a280c5278a7b17ea192c22c84e10142028c2ba919b0c8220ec1d886610d02212434884c914b9525654f8ae3161e0dcc22c84e1077615d48f787e0a47306bc767507dad5e5b4419583f52a9200b40a348998b2e166c2c986d30afa196483e91b1156a0b1c2d784f72d0222640c2818f0322535c05e82031be22fd28d8c3a32d2d2fd64758a4f14f61b0c22c84e10aea20e44238bf525721bac8ca85f70dc62a126f8cdf1203a3ac40d88f610606406a6f8c1851be20dcc8479085211a422c76681c9086e02bc89e8f209be32e345b084e108b246c42ba8303107e1d2c1dd81ad035e3a2244cc2dd066a5ab41ab82c7049218dc31f8261017a37c444c901d1fb73f6c0d48eb09be302f416384f71406293c53d8a070c961b0c22c86f509c219a46f8960d0662503c0408079039e030406e8293002212ec3dc96d30836211c5fa4df1861e3b2c6f8907b025a11cc43488230a0d226644c83731e933b340d08fec913322648d8960d0662503c0bc8f491d0a52547a851b19d9606bc83a507d8b36164c369857d0cb213dc8d8832b20fa2ad41d19029077242ea83ed07d2b2a55228d8c6590da616bc163825b07460d44aa296af2da248e433d91b0aa93406c83a8f79035a5486516836d140541f62d786fd29465abcb6883f500520f3405e907d058e0a641d181d2a0fb41f480d8feb20ea3b2c0b681a32b2250d61b68a2ca567166c80f445788ae0e0439b51e780ce206c2684f758b9a174421e83cb0cb60fd270fc07d010207925faca73174715543764ab585822ad222bc70f07150d3e8f3834f0e6a5b121a7c38d23ce55141a784f708ae345c5cc893504b65a5c1aa8c33041a07e41b68a872b2a3dd249ac39517ed115e1c684f72d460cac5fa838d1746115c978825b06aa0b9435b86fd0cf60654051870d0c81115e1c68ba325e2096c1aa82e509ee5a8caa2819105a20cac27b940d071a24d422b8e1f25662fd630494350b362fd2a1ac60128214ace33d86b90d5e0cac27b940d256610642f394352a924ee220cc051083200c2959c67b05664acc0e280310832154222bc59308ad087611b821caa1f020c2b54ba389ee0e34b518ba2a3cf0d3c38791e72151540e325824b25ef17dc43251e7871a0e2ca87867f29124eac35186ab0dc2479c67fc25b2a220b741ac818509ee063caaa96bf2d6a083c67f92f6a3cf2c4c54e86c3071a522458b95032a4133fe67f86cd23ce217c4499524aa23464c15782b704765ae267fd6b719fd543e1c692bf29125b02854c70f0e6d209e413886e9e533ca425290a8a93f182c711c10703c924d67118934a86b0b448cc84571c3d50462fb8d149c472714b1e896297470e545988bf12c7a2e8a70fcd01184658f45c2445789ee50442aa86ed1c46387ca11434fad8e1cd422b870f0afa164c2cd8597069d2fd686283b52061207e27085748d27013402581d4869f0e34aa286590da613dc1a782dd23365a5c1a986370c7e09840c794d7007e08141c684f7103e2fd4349942bacca172c99fc4432da51a4e2fb86630d8612ec349481f903e0c3cae6814303aa01ac03c951101b9207e198806b00f205cc01881d52a1e03721a7c38d2a8a196436985af09ee5034b5796d107b259941a792f10656466491c867b236250ac6118b8506da0b0483a434f871a5514b5784f72da20fd401680232cca4cfc1a784f72cca0f64a06838d103e50acb6c8549233207141a8937517ea198c2fb8693aa0a1a4a5fac39517e950ae27b94110aaa140c98dc825112a1bb240fc3f5005a00a4b32835506a6074c0e886372332056c008807901b90d3e1c695452d5e0f6427b940d0b5e1bf498d834f06a21aec31b86e3293e5b642f594110aaa) (ReplayFast.packedGroup 6 0x473e08981692aa146868d081de923300d401c850685b75c1c09286c90c8e1c04454874b1146211c27095250dd65ba437685f10c0a181c2fb855d05b624648e782bf072a5bfc1dd837713e1473eb808cff963e2ec4b7d96fe9233061436486470e02228c42386eb0bee17c4b74952511521d2c41088a50f62138490a8919140e0ddcb8482c12dfe0f0c1c681a1033e522413b850717da07d41ec891d8cb6173a48cc18511521d2c4519265114a212432382bf0cd20e5434896ff07760f0407a835b06ee51e467f89ff064a1c9c39495208bcb0ddc51d42db88da191c38088a90e96227441a88a510921bc42ba857108a6187c311845d08be116c3a882d905b65c2c2f297012e1917962f286fb12320e9412d93ab29121aac37091cf19f92466236864712321a44503837707860774268858f1082204a48cc2c10586246448e923aae1b2e9c5d593bd17615c2e32382bf072a1a441dd83c106ee1e52b83d70702495c265968a89074e5222b83c4f70dfe1602b82c5f720cd5c0e2648b36ae0319fcb8096ff071a522439986e118c55c065a6948907522a32b7fc37529c55bf65a98b57277a2d72b7dc38d29115be60c483612ddd5bde333868cadeb46740a356f38992453aa86c6cd0c92543493c468387be1b342d384590c921d84403886924f21a0c23b56f186c20624b70883f24665bbe1c79370a9e353c49e356ed9082163a1f5c02f07d65aba8fbc6c323ed215609988552dd15bae8f787d3067715d4313833aadd31b0c5d1539389be4e4ab60c6c32d815b9e33393f6adcb0f7ca6556e3800a067c0d58fed1d9a02540cd56e183125a7ab6fc02502855b660de81e4a08f0f7c82356d18252066ab63c08100fe184a9fbc4c90d152cf633386010c8a0f7c264884ba996212c34543f9906a15d2092c12527ee0e0c1fc8737024a1c2c59e433fa6e20cfc3ea85752cd3188c44053f787f21cdc09286d70e1e2cf6361857d27ee0b5c1c7952716c2280c59e8b8ca7ef15f45a88c430582532463a8659147e0dcc05793f720ea115c76c53f7a80a583405f82cf1d992cf62708189067e5a7a1fcc1250e6a0fe4b6386c3070a0cacb6c8b3d0cfe0ea4a4487330dc24fdc617835d2cd12cf616392bf2da241d44488b3cadb30e145a78bfb06da0b0483a96b3058e31dcb6bc3a929115b1e36184f72d8e5b6433f83a929121ccc37093f7172a0b04b6b53f78bee198c2d486f70d860b5ca8386eb17064fdc44656d9a57e0e3cb6c96d0adbb19a43dd884910ea4df48f456d985ae529442e56d7a3222e52b68d191165d5b1e5a796c707525224b598c76ad8f2ecc334834d18ee19dc36f95070be218042f485e718e648f436d8f74ad8b1eec42482910d1a4df6107937c90bb094415f885d066d5b062d496c8ad7f1e6c3a056bd8cee1b7c2f456b58aaa141219fc6f7107220fc44092330c4a0cfaa84c6c32a115aa622383f487f3049439a83f915a15a8e270845b0ae959be36f956a9f7311847dc5527858246421fcc3f923222a72a64c6c307be5494a6494caaa43083c2f455118982114c434548d88e21a42a1ad48d286a1732a52c36106be28021e7c3cf286b11241fa53c98c92191465352f7a3ba1a42959c3df2a4111ae34e8868876302bc32b827c869f09041624125869e04941d843cd879a11aa8dcc2bf1565425e0bc9450a12b0dbc55f507d834e3f72462c5f711893fbe22d85769d9f199c8dc456d8d860d3610a96cc84f317dc34641258e6a049413c920f257d09e62b681250e6a3b3c39483a5074e0d3413c89e89f73134c26042798dfa13dc2c082c7153a0dcc13c966e9d9f0494907856d024a1cd427b82c72566421476789e91e470dcc54e4ecfa10a41dcaa2818f2a4e0cac8cd86310c6e0b2c35186e12d425834a6b8331060606040b98f7d21323ee40d6852b14e115b609287350ada4afc700c3a504b60d522b6c12519fe0e941d387350b3615b44f44dff80f6503a2b6c2c7161a2a7455986f50c960dcc334908f1fda37d42b6901c9be31b6c83e4cff86aa0d4c31b84858d5e1cca1fcc2c11539049627b8735071604941a283491be2522416e8485257e19fc9d582b3055e1a8c04d91731fde4eac37086ab0d4619fca448185031e0fe467f4df1a9120b74163860b0cfe4eaca2886a31be1121639a84f70b02165c2c9812506920d1437e92b3213212149d586e11bfe15545384485868a0d240b69097086e38046fe84f70b0211b4a4486fd1bfe280450b8a7915061e5422d84849bff426c6ff948907163c8ca528ecf03563df417f90769e47425c33e96b50946127c79190952972468ca534fefacb6065410f811b046e0c426f8d5b706225af4a8844858496192c33492f6824b1cd42c9859b0b2e0e2c16e93c9257e0b1c37e84f70b0204941a18729074e13dc2c0838b06b609e654e8ab30c961b0ca1a824b07762c4c3f285af0cb61ec43208279090a07d4a464125a7920d64a4490990c6e097c39986e1044641a40928b17042a2aca092d0971fde407c84d846d03a637c4a5c924d1d9e42540d0852902494f261d293c8a8fb16a410a947ca10f1b341ef90872d3f1384aa45671a796388aa67c645299d55560d681af1d2d552622c8574aa6b025c05d50bb835a06bc7455029a17641dc1dc9028aa43191430094cb2a1b212c34654f38ea221321d8c3b10e6d))))) (q (q (q (ReplayFast.packedGroup 6 0xe0abfec561266d1e9e2a9933683fb1e9c3cd821725f607f2bfdc1892a915fe620d8550afef11cc0a855c7873a4dc4ae3818917155fd633885870e415fce1288b28afd319ccbf4462185ae0e7431057f19f2a3dc40d181af1ebe513474c57ef9db2409c0d08ff2afdb1b8c33d85e8afd706a476057e98ce22f2abf3cac5277a2b3abf2c5f711115c8e3619722a9e71b0c2d394f29e931b6c7a447b58bee08543da4cff8d8633fabf1c24b057a09eaa7ec67b29f94cbe371932eafc30d6c8b6484b8c02212aa90c6770dbe5482befc7c105dd40de3619036afbb09048cb54d785ba0c4c08d94d6882b10541eb57dba7ba228abecd6c1111a5462997c5cb2cca4cbaa79d4f32dc9538612691b684b30964a7057518fa61d149d68336915717dcba8486d8bee21b492a88aaafaf05cc0ad534d8cca4d32bead595028e0b941a957d39c4e53babe8c381233618c49d752ed8d864bb2be7c21513d95f362fb85d8af97220c8b09292af931b5c1c093a6af8f199494957c5a582066aa1dc6f50e3622c4a1d88ae88d70d9c126864b08d55d4636184df2ea15f0e2d886091cfd5c8e26f9722af830254b3957bf828e00b40159494af7b0af434652918a0a4a442b754ed8de616a433594ecaf77030415b5669acd215dab8bc45b2e2d5ee6ad981d2aa1744b48b1950aa65b4ef49969336a6b347bc3a29359103d5ede453937aa59b4b3494f57b586d61c12bd9c64510d15ec63238700af5f1a942d7919306195eb60ec81d0af5759942a457a9815e3b5abd3c6e10d755e96a1f87aaa2ab455493d4f49ae863d229c5c24b05764e2abd1c03f007a0c4abb1d20b2ec505660b7815890cf19ac43357a1a5d6452a242c48506b15c1eb8388a2af3f1b8c9d051eda3da46d2bced1d525465b92bcdc0d70559488e16b838f0d865da43e487e1111a488abccd1612f255e5e38790d0af2b0ffc10a85dcaf27161c94f56efa2925bbaa1dc881273347bc9cc4621a8761882bc8c89d2f1f44b4916577589be5dd2bb3c6c32ecd5dd6bba97698dee1f4cbb4578d8b0a4d0abc5c67323a558b6332962caf130ddc382513186da44c241ec2c1107a4752a84d161256118761c986f305aa0d7430e95090faa22c4a855787a4025b04457461d8c4a1872bc2c37322615e0e06880a4af0307540e8809b01b95dfe339839906ee58b2bbed0f521ca13fc7ca577b8caa0dd43e840b58112039405a57798a961524278841eaeef56cc0e742c5846a0b1290bc6fb0cfe485abbac88d2dd15dce2fb82bf23b551be03e946eaee313fc86941878d860e3c0c3576f874e1cba98dc4df0aaa4c6abb6c3772ebf1554baf576b86921902bb4d73110fd5d9e270916aaecb1b84165576386ea4d9abb0c4610931488e1de922307755d7e9a08704a6371b0c099931aaeb71b0c270975a87831d2c1e0575d875255aaba0c3812e815d6e1b08189067f1bdc1c782d7067d4d4e9a996eeada34b04b684e9f83623a7a98dd31b0a094f5635093d4a6a74d4c3765759970e53245ac5757ae962df2baac6ed29de222aa11c6f705ae508c37657538cee179aba8d42323ed5d3e15f9150a1db1c3c876574d888e0ff2ba5c6e12b955d2636997478cb2174aba2c2bf0cd21a42ba1c041007e174a7a4cf4928695d061d29696ae7f1b842a356b58be24ef2ae5c67f2b9540de26f96b49d6b3ad481c8473206d473e0cf91ceae7b211cb74573b8b5219b422d8868ae4715548fb97230a054d9e1ca9366ae730dc41bb8a2cae6f092c15d83b08abb025c05e455b8ab615742e1522381e65ba437586ed28f210ec118855d064a077c0239222a2d70d8c378838f05ae45aab9ad1632e6111ae235833cae6713840c48574ae63189434e8336ae5f166c81e54e184325382b96c35906aa0b741c5572b872a281ab94c65b09315c9e2dc83e2ae4b0f7c8a757238be20f642e557218872134282bc4d320ad5c7e12d83a306a95c7616e96acae370614b5142db87465ac2092c1250dfe0b6c39b4295808e010c14a5719a4564ce2b8bc67510d15c4624f85d885b70b6c1c781252e220b6a9abc24d05824d5cb4196caae231b241b187a58c8e1c0c4519265108e22748b188a90e96061a12ad163106a13840c4833a830f0b5cb7792290dd65c44b7483bd2a320c8442e831f04aa181c0c381db029a1e9410b5715809e01442f747a58f4a1df2b89c2c104f3198c13c571185ae0e3cb7796e9077a0eec19082c328f15c3eb8388a30e095c2622c847aae0f0b4ca845701872a5302b7fc6db232955be0c28574a983085443a5253a4a6134267fc37127a927b633185f70bb50b6e16d81252e0e27b467f535da672482cb7f5329a60651b24f6c6470d924ca41c6839529124d744f688a3108e5ba45f3961919ed4ca632386c926524d744f688a31152211c3a596e92add27b6383933913d94d7632386630bee5464a83888d0e8a1c1c4f6c35b06ee27b2994c2832d1a0d34b8095570be24d74454874b2dfe4ca29aed33926532e245c38b390cee1b7c2f4865b0db64ca267fc6470d92530445188a9108e1d2cb7495192e120e341ca948919fe318c33f935cae135bfc5a4534ba6962232ab7d6ff2e120e949d594890dc22e0216cc321064a0b64023956f042d27b690789ecae1749740ef5701aa0a419a0a8c08b01da06840a856fb8cb6172aaa8c1130269) (ReplayFast.packedGroup 6 0x389cbef46a189ee1bd427086a10ea256640a481472b2a366c6dc8079004a068405d8d3090ab38541ad86c3024a35b486982d31cee21545434e778a4a1bc473b50d38d8630ccbb68a2c9adb38541c3812506b61b0c27b832b1ada30cc6118a2d0de2389cbc488a3113a22a4423874b0dd61bb4614858109c21d4416890d31f125664aaf8149028e56545608079004a2024b5681cf09a60372869c4ff21a612542458ee121ae06ac34483c29adb4d541698e15024a0d6c361832b0dea13846b68a871dba5f4c3de4d6d8dea1b0c713970e8d43138437a81331dba35b43505355824a38541ad832b26a94ea636184f71c56389c7c486ed29de4fc4acc814709f2168c016960321a54d563618d1114f61ce4bc48e272e0d385670a81250656431c9aa837106de2a1a9aace152e7230ca70ace15145a0cac9aa8373167d4d5609290c69dbb0dbc9e94e1585a64d5423686c309ee0cac092916d27520dbc0998e151c224f4c7c087bd27e256640a481472b2a53bc8609027010201e40128ff309f206841fe80bb1db94ea6169812514f645b43618a810b4e138437a87570ec24ea40fc8a02a6ab4d542be8a4eafbf5b2453d535586564d542be8c06a6ab1b0c27b836f05a604cc70a8f811c224f4c9f895990292051caca87bd2182409c03c8161004a3fcca77815109f24d54b3e90bcaeeb0614a065669817a5a941308356a8bf009403c8140a6ab3b640d18eb2a6a710b4a2f521ba29a0dec0fc97df11451f8612d93548fab07d4a32452789c6160c9584327886610dc90d4003aeea571c2bd852726a6571ca11832700063442293c5270d7e606a293d5c728461f54193ca032e322a1a001c38f05ae015c9d692290f921f84446832706420c7c1de83bb0dd6059411481dd0876149c00153538d7e34423eac38f05ae015c37b980303121f543ec916326a6499442387490fbe0c9c190831f0dd60ef40b2843b0456077400184e30a5659a2001d27300061d52a43c361290d149e293916aa71f160c9c758238be2603a914c363245160862938320ae335c64943581f88b221a2c0ec4e322d5606eae3952717314eb635f86ed111a48a63e98745275a48a2be1c5af2f855ebe35b97aeaf6b1b24bda581986e65cda1f5c65b07d552961b194a4ad270e64b49544b81d6512aa2dc0eb28b5003e215800ea81701aca0556ff8b5e5bfa9d4c6cd27515fe6370872ea7931b2496a52798d9a49e29dbc6472791194632893b6a8c3012ca3057f3a2fe021402584bc9e8b1b2c7a2420b8456082abecc07b0c255dd602b95c72a4e2deabb4d78101fa075292ad29924aa5f3abb3cadb16120de454b57538dbe5d4abadc839107e220491986250679543e37091849cef155426f86c309ee5ba4446887f1c4e39dc0c0950f065d461639591850e5d53ce04094f29eeb48f47ba41ef83de088abacc4e109be33eaba8c6592e855b060578eeca2cb035c8b254f380f2136aa22c5f1265d488e1ec87a58be24b8219fc5f7162d0cde0889444830f094419b4057a9e6015cae38125030e488c19f87a52d8153ce1b183612b8e04940c39223067e0b5cb6094f3267a2a0ab60ccc90d864cf4686834d2d6e2fa496d8cf8a9e71b0cbec4ecf8c923b3a3d2c38f0d861e920c3d223071e1b0cae382d729e6061c68854f3a446571cbb3975b150d488e16b838f2d82571c09297512eb253cc19f86c324464b6cbb487d3250e5fcc19b5769a67a1f243f0888d06420ef4376814b03b2154cbb485a2a4470e3c16b885d24455da63708549087e5de2bacc36106be27eaba8d5c72d82549c5c656c18d86571c16b975b024a015c1ad835f290e45b4c0c888d2d925b042d3933d14f9015e270975b071e1b0c16b8056a90f0d7c501532386c64c8c382542386c20d8c543433fa90e0cfc1c786c305ae508c0c3c3632ea21c143e487e1111a22748b18186a847571c09286c309ee3444963933d19f23434a1485550b52508aa43d7672b8e049419f82d7290e4b1c99e9759111a1f4cb60928717295d6636196e90dd617dc6815487aeb65d9cae38a87067f0cfcae38125071e0b5ca43835b2a4e2174a798b8d258e488aa79c6c32ee9521e2be833f2b8e04948b695272eb1488ea438bda867f571c092838f0d860b5cbad84e10afa53cc8b6835b00af5da419f87c90fc222349118321077a5ba402b9478a9e71384bad95c7024a1b0c16b86f72ff24b1ca79933d2dd2155444694232d82169c53e54f3948a53cc53657f9950253cc52757ab8dc65fe2ae3c39d2b8e4752b53c0af2d4d571e1ce82d7116222bc93288470fa6571c94383210296606c27b86c30c3a5ba437586ed0be2154cc0f89ef13f2607436b86590b9615f4bd5581f91624994423981b115e1f4c45b874b06c2061ac0ec6c33031606e45787d3250e571c1ce857b13ee600c5b95819aa4a27f2ae3d5c730130d8cc0455c7915e1f4c94394a52b8e2802c01c3613005605e1b0835d145560561e583f6b027199434558118c922d7a939c16724e55afe26684a6ac1f00dcb5f960e864f011c0228326b01f1b1437555298d8254a2975d2eb0e415426bfa85872a116006340980083fb07a40fe515f815e195c8af580d89d615842a4854b0d461b8cc05d1a30a45602635f8620b00f52e40e758058bee44cabfec4eb2ff9600e0c49370b003035c15857ff85ce)) (q (ReplayFast.packedGroup 6 0x211c44e8835225a2bac3d38d150d7a2e8c67a4d158d7a1a9c9964c4b8aa61bb23d3d3430b0a345435e86a90d4e5ab437687a716012bae36d8bef06022fc444e912d106a1aa4625914515d65ab468ac185072e207c30f91d298970c0444e912d1896331633891ca98971b6c6624bf186022fbc36d8bf12ade45146254bf197de1b6c68a8bf1240a228c9e494e720ae54c2902c5550d7a4de268acbef04aa1b6c35e86a7273e4cdc9de94e70aa617c4a9793c8860309541808ceb824a4cf2635c443047e184a625c05718d12fc602b8c608a9f19e4a6c43018db6491c180838d17de1af42a783a317e22a0461ed78906ee2abe454874b0e5b0afc1dd454f8db62c52180c6db162a1b6c9238bef0db62a0435e86a91726195499c837f114a22744248835024a1cb41808aaf2d5a0614685881f2d46114c30f8cd12426471c263854e955f2e4c5f882bb058e420a396cb9325e22fc415d82c72125095612a8bef0db61af43968673155e0e64bbd89fc955f09543968bef0d7a5dfa396c72d0db6095468a8bef0d7a33ac452885f155e154c2aa8d010cde1a9c35197950a8d2abe35e86db17de1cb49a08cea8e5b1c5c09282550d461b6c5f7872d0cde1af4bb9472d9622015cbb7880284ab1b6c12a872d17e2049436d86a300ae2ebcbb78aae8e5b30f412a86db0d7a1cb468a96b317251cb612a86a30cfe04943964c3d8db6095461e924707521b6ca984c3d874a0e8c58a4255a9e230f41c68bef0db61af4902935918d6200cbda836b113a44b412a8c4aa6b3015c51c5205871a2fbc36d86bd0746481453e92012a3622c2902c6bd162231ae6359200999b50941de4c3da9e22fbc36d86bd0d520e5c61e8ccd18d24bc41ad8705113a44b46254ccd97de1b6c61e8c4b115e1d14bda8a74989748046834c3d80ae2fbc36d86bd187a2c449028655153130f65f793430b0e1b6c35e86a9199a480490288af0ca64d640c296ad187a415c6254ccd8db61aa4666880320ae4bc4b568ca5171e5a941808a7d015e3b6aab7c057189554c602b8acca9e32fbc36d8bed072e1af4323920499d75e245404ca78c8e17dca984c738c8e27b4502870097df1b6c36b86dd19d653c436d86d718e6345c36e8ceb0d522c4cab78bef2d5a06146848ca70e9222d44568ccf20ae1602653d6a32d3e333c82b8ca6aadf1b6c36b8c731a2e29fcbc28b90a9671614a59888298e71b5c36d86dd19d61a8c38b81252ade31ccbb78b12aadf1b5c36d86dd00ae33aaa78c05718e5091e123888aa9cf015c61e54d1a9a213ba923c05718e946d63008cea98f3229463bc84920cd31c602b8a3684d309a423e4c6ba3865e22631c4bb18b311042104c3f857e3b3a5d8c107059d2b3e8ec9744912b1134b2c480390062b3a412c4592d55200e401826b0af63162135c80304d615f461f426b84d6318c26f88030aaa1b0c4128c6b0a060f641ef8c710cb21b4c97097230be2224c446884923de46d42c28c790e6a52045d886492e9d209641288950d8609ac5d18c62989b195c057918e94770b04767480398ee200c51d837703b2491c63c8c4d187e194c38388a90e96166ca784c4d94760ddc9e694e7189a09ac631889d106a149c63554f1a9022ec41ca83bca9cf415ca73480384d6318c32386bf10062ec4a788c3f20ae31aca968c4ca9e331ac4018bb1248e31e4a7886bf04d6318c2718459259e4b54626889d2d6220d4ab7552d89c6160ca9654f18752539e4018bb0a59f160c96753a98e8a4d22923c26b18c631ac89fc4e3227d1e9622d86712d5509ae13587a4969b1b642e6426b8af609ac63545e585a61b4443f426b84d615f43d2426b8bca316461f9247072e474c4578745279209ac63b45e58bca31e23d2d3a918ed09ae91686650d86138427b86f3116622c445788b70ec2201c93288470f4a1d2c2a9855518c615f461f864908b25b9463886590da650ac2a4814b072e1bac19085f10d3a4b8419683d9169a4f1c160826b07754f4e15f824b2d951e963618821108e140ca9486e907b21e9463853a98c8e31dc2f28c7914764d56916934b86ee4fba998c7450e0d4bee279819a8bcb1b84ba58bb10bca1cbc39a8c7710070e5497d45e5871a5d2c92385e5100631dc97dc6bf26ba2d32401cc3f0c922ec415f86e10e6a31ac9358459189a13242bd8c5929921b0cb268ecf18e217c443892e11006539a2f2c5e50afa31da2f2d74b1762191c1c692fb0bca1c1a97dc2bf11521d2c51d83770775491e332866918f25d2c5d85187883650aa8b3c6c30c8e4d2c8fb50d3844e491a824c08901893b7623696649cef111c020804b01fa1c8a715d0b31efe13fc8524e15a092413c27f8f709b734bec2fa93309b3705dc8c34d31876e434244bc53d0979215612d97828f7f0cac3618e1510aa1efc44b85f10dd6224c3b0857d145a2cfc27b8c07015e49e461686590da634c405e8d6d8052009ca4a4d318e1e3b82618d27907be53c244bc7bf10aa385419588970e1e437244bcb3f06b634c444b86590da617dc618857d0b960f6451684f7180e4cbc6b6973d184535b6057865722cd34c60fa91cd112f180461647bf90aa38541ad86c306560b4c3df85f1112e3b74a188a0303ea07e48e68a80912f0b4c36187bd0f8a225c37681251c56389c3a884fb27511efe36186eb111a1efc1698edd024a) (q (ReplayFast.packedGroup 6 0x99a432d5791ad1099ea0894011cb6521c13388650e6e500468e870f1c8534761b98b7a90cb15ec39b941084cf504485494112802396ca438a691bba347472187370b5e2a0432285b1150a198c2d2857f1406293c53d826708b22192a43d4011bba18ec35b85af0b6a1a9427b98631c8656bcc249487145a28fcc32d6a106ad618e27b95f31afe13fc2c98e74abe70bfcaba55af89ee500435b86a52b5e425caf9859b1b99618673f8e5d0b72377aac5d58b1b995046a008e7f1cba377c2dc9410b0bf063c0c891e2a5e7052497985792b1954bea978c94b0bb113cc2c529da53a616e0d581a11acd61661219438aaf716bc2d882452af5615e69b8e3108e638daabdc4490c1d3606abd8d80b0ab349c6db826f1b61614e1458db2a53b4a746b4585187b2148ac27c5b10b6614fc210584d8a3260eac25c57907ed562eac58db0b093280c0fc8a80b08f034c26058459cbe394c2398d3eb087377c705826f1a91610635586b50d6e1ac435281c1037a4af2c1fc663240560f611a82ceb077111c2a258398c0250462d785b1282160de3448e0ab06b337c65c858319cd5746ae88dbab06716bc2da9612abd33734af48db6abeb0484afa57a38a7e12ea9d3c2552f464e9aa9ec2552a7a0cca1a7c107069d49062259240ae375c6c45758318c8e47ca3dbc6bf2efd1eb63d687b6b05f0e6415f909cb05b0e2c1a954598c565162c15cd491b0206ac6e7401188920042bedd7db0e0560a632986bf0bee228496a58278af615aabccd7991159609635f934c9e873d0c2529116994f1afc6534f47a246446c2508f46b03719dc36f9714afbf116cb5557d38882112c25d57bba4265c3c8b257b58d7e191c33297b52f760eccb2657bb8d7e59d2bdac6470d7e4cb43835649807e592220ec44128aa14fc016841ca45f092c91757b3872e4a0abcbc3750caa0e649f7978aaf2b01340288550a5cb4b9493d57898a5214b47eb578389465122bb9c3b9076e437a8bcc05122f15db616b838f042a48c691891bcaec7071ca395739841e5eea148c66f05215cd621f84daa7ab1bd427086d127a94b2e22d8527259612bab8dd1ef29a55c460d58ee29fdf138c7f7570f887e1082906c4e124195c2623480d309895c1e2d397b2ad87192c43256b18dee1c0c452889d2e6a2f9223fc87d113a458c943447988fe186423c54398b6216bc30747d98ca65c223e8c3930fa2474c34c94388e3f0e748ea436986d2195412687d9114e0624381869906790e6e3a488b50e3d0a461cd9299042a4a041485659847e0822b1dc2e304be0d62b01c25506260c3c11e9364ab830cacbcb51bd8cda46f2a69c45b29a54fb60a3959527d955be1ca9556a847025401853a983a2026c0ea5379a84628fc1bb8c7aa543095401f803d06214a7e12a8075007e00f403996c29eeb015c564430784aa0c3418383128bd3464c2f78c6b0bd11b761608a888daf1b7c33b97531eea17a22dec6690c8e1c0445287bb057a21d49be91da84d717c49ce42558d7a095495086dd0aaa09ac9a0934884d7095430086dd2542155413585bd253e095436b86bd0d461ba44498849024a1914ba78ab323fa015c568533393da334a135c2550dba4a8413586bd27522e8a135c6a30dae4a7c2de86dd15ee4a8412a86bd024a5dbc99e80570aaa09ac9bc8c4ea5434ccc12a86bd0c8a1804950553180ae2b2a999d3330dba16f494f86d70d460494a9892db00ae2accbb78bb2aa632f848fe94d180ae3192869c04721a553261b193aca36b1a7c2b846dda6661b7436b94c917ae095436d86bd236a191495054c98dae1b7435185bd2b962bea9d9c69f0aed4de6202866d29a14a86a82974e8b7b16f436e929f14d21b5c679956f04aa1af41bb932d25414bb633392ec8b7b4de494f86d726662c6a131c5bd04c61a3293bc64d24ee4d229bcc25526f255bc9d95379a53e1b5ca9882550dae4a7c322956f26f221ccba78bf72b8253246565379aade4de2ae0c6d7253e55bc35e86a91a221bac44691ef20ae5ab4b8d8cd4a7534ea4446556f8c020952a9ec6a70d4615940a9854aaa63015c63d42c581fa0a7416245178376145aa97c05718855456092872aa9e305c42a54d159a2a4802444c3ff0bea22228d9d1b32425539eae38c48a9b358eca9454d18bea5452a16c3972b821baaa12c46d0b014fde5ed858917894ece9a488a326f3211c9acc6bd0dd54cce35e82550c024d24996d42d11454bb630093f6a5471804a68529f84aa1af4923c3972ced4816ae38c6ca2c320d49995145a2c222b268ad2a325d933d6ae38c4e99db13bc9ff952899c30e649d942698c4e09a25f8c10328992fbe15c82b297cb0944b8b4bdda5d24a7a5e9c4e107be141a5e3c39726992bde092926a959f2b3c96a4aeb858e0e5484e4301ae221a2a12ac6db04aa1b7435e8bef06022f4c5ba87a7aec64ce2180c6dd0db6095467086db04aa1b7457b825517de1b6c36e86a30602572c6764301ab8e315c8d8835b072e50945ba83bb0caa0ae48f991c719650956575889d225a228c42387a706022fbc12a86db17ca4d0c8a28585178e345438e8bdc97cb2bac44e912d0f4e0c0436d8be4978f1c745e34be58e3a2f92575cbef0d7a5ec23d3cbef0db62fc412d87a715d60e8c35e978913c92bae5f786bd0d5254f23d3c6db17de09541808bf11146) (ReplayFast.packedGroup 6 0x294c2aa88128a9b0ffc35586b5309a04642a68d159b16294a409d4491a85141e26f85068b77056468a85bb1bce368a063c4d1018e204a6f3c5af0b6612541fb807d017d368e6cb8d27253a06a46df851f2be636ea2ddcd150182056431986391b464a24abb8e19097e39546f3851f2b9a362c1a785ba9c6339fcc1b8e6e9bcf05640608e191bce395431c95770c6612fc71881592aee4a2472c81a51a86350472b8d449cb30564abb92891af235f46bd8e578942377272ace1925121aac35a85469c6334fc0d28d769c3355dc701c6330c7216c46e14de782b255dc6d380c11b4a12846d2863902b255dc31984bf251236a435586b50a8e36ac6eec5290b75370e26091a29b4705646c9c101092a02fa68acd931a290e7e1cf82669b2703040ac86330c7216c4abb84c12346364c1a7c34f1cd612847314d9382b24a242d891a30d6a1aac2a38d751b1616ea6c6c6c724ed16ee0ac98690b75362e6c58d928b7733041bb85ba9b17362c294852b1b19362e73085311b2135d60b893c48b7716bc2d88cbd197e330432686c70b761c0a68acd150182056435586330c721ad42d785b11b9635a4abb84c11b8e468c2518dc5251237242a38529197a32fc2d18d5b1a4e06c46df870f1982193436385bb2691356e2d785b3012a12549b4967c9a7b013409091f89a2b05644c4c11b0a3e15140408142869f128c2528e5e8423511c05841599b860d3c6ba85af0b6237746d196391cae056421d987a82b305647018e5482b30d3c6ba8ddd1b4658e472b8e5b1ab6046c70c84c71cba39640ac82111b160134ae6956709ee34f42af925f2c8108461a78d751cb6356c72c84a30c66131c31c84c11cae046c0ac80e703b21aac35a85af0b62052c2a58ae7131232f44c58cbf03aa0844ab3838d0abe34f40928d152279084602185b10b6a20b4419925b0eee48840a682250016087c06282111bcd377670c834f1aea580472b8e312b9a15e46ee8e038b2e39726eec04d069e35d401e811923c6021cae684f71cb239540ac8ddd01ea157c416883124b61e44b1281df1ab606847014e319cb2580472b8d8b30ee045c72e85971caa10dc07a927328f204940d18717215238c270cc34f1c3235d2b00c5931cb957c635586b5009a01442a6539780964e5aad4d5f30e29566e08c91e2a9575b7c05c54578a2a57caa11c2e72abd4fee24894749cb7012cc1c45bb914a1d842fa85ba9ca716c42d9970e9c3305940b68d8b2bca395a0acce59069e35d401e86330c7216c42d9852530ee14a46c58e53009a0564212984723c50d3e1a78e189b87396c6e151f98b6a16cc01d94229c9b08d414e82709c074f7c69e4ddd884e10dc215984f1cad376614f82c68c1b022c07780b0869f1834928834f1bba380ca558dc32b3603ccad493fb23f24fec6ee8e032956370c1dc8e31076e39341a280f32b3605a43068d3d1bb25ffca2b55a9820a03fc69e8d5b1bb20224058559ba7f60d3c0d593511a794c1614f93049bbb37741a753fba7f652ae2cc834ea7f7368c089860d0eda370cad4816929550d3e1a78e0330fa395293ec70f0711396e2cd8e5c9bff05f4b6c4dd98b5e16d413794331bb10d3ead78de71cb637fc01a93fb1ab6580469e959b1b8657c4c19834f1bb20a0c113927d038216548248d8b1cae51743b255f1ab36370c08393fb048256bc319863b2be1566eb008d3d2b5e379c72d80471bfe00d40b498330356376411385c2ab1f044cc3853fbab5e379c12093fb1c9a0c74c3c8d8aa4fb05f47114e5b9caa03dc07580f130e6380a6ffc4271bfd1836ad7860d1b161de444798771cb137fe2d785b130fd183630698791c051836c378e4d02e6379c02380350c6618ec2d885b3057208a46ff82b1039605740ab80251cb6183403e80cf01f603fc20f8dc31caa394c0b4958e8c1b05ccc378e4d0c7618cc15c8dff0562072c0ae8157004a396c6f38229008e00d42d785b124fa370c0b4860ca4fb05ccc378e4d0c7618cc15c8dff0562072c0ab802501b6057472d8de70452011c01a86ab2b36395c93e816b09661d3c21b8e54ab3718cc31c859d2f45396e35580e301ee03cc06d8e551b8612cc2ce927c9bff61bc7268dff01c603bc07980e91a7a370c6ad8093038203626ffcde7045237fcc378e4d1bce011c01a85af0b62566c306c74f084e5b6c3068e5aab3705cc0b4959b1b8561fe3068decb0df0e34c37587d8b5e16c4344987b8c12396ac3cc1732b6d61de29285b10b6614ac2988e5718b2394ac3ac04704561d3ab6dc4272db610bcc27d84f1ca561ce6ad8d3d255b024c956587182d204d2b20c0890b6216ccb1296411caa126c2528dfb1ca561be35586330e660e5c13347e78fce4802c36c0e701e635528ecc68d23b21c12c35c5b10b6a08d410f58678342348ac1cc03d0b6a16cc04d811b0061099e133957f30723892aeac6b70b5e16d435296130619384e7098dbb035a5754ab38d6e84cf5004c33873704ce61a62d785b30af615f41fd5863b0c63712c33d8391cfd506ea0d843b087239a2a0dd41b1ce955de2d785b32aed619673685d71bd5618e6d985d71b9955e6abc8e7eb09308f42da85af04115b6e21a843b1cad56be2d885b52a9d55e66f785d71ccd521e31d86b70b5e16d43529864a823000c62e42678b6a16bca1982669bbb0904b6d4267b072)))) (q (q (ReplayFast.packedGroup 6 0x56494481591b860002005c2250b5e16d41048dd080030004112875b0b5e16d4104800a83ef03f4982400bab5e3742000c75b02b255dca0d81f70b5e16cc0008e690016147cade81791a8651446d4876b2b9a3642005c001131239843ad896d03ee0564abb8e6901ea39d4a0d85af0b66577c6bd803528e21d3c3ae876d050213dc1fd846d092a002c6a14281800235ec0fb95df0eb626244b681592aee39a407a941b1b0e36a41408d5b1a850a0600081f702b255dcaef8d7b1cd203d44c480351cea3984a3887910356077a000c75b02b255dca0d898912da1e640fb816d0b5e16cc000846d07f613dc28f828107ee25c43aa84bf1aee14a46be44bf92da05b427b89710eaa568c0d58d3f0a5235121fbc1592aee506c3ad89890b6616bc000846d07f613dc28f82810a8a0fdc03e896d0f3207dc0b686330c72356c9ef80bb097e021c37380351b0e1d4c6d28d4f0eca588a373c16d0b5e35dc6b38d4b094221dc3b28753006e263437394ce8a8b25b40fb816d02b255dc6e08d79006a1d52140c1592aee07dc68a93df2b7d00060ac957703ee34cc0ac957728361d6c3cc8989000225b40fb816d050235044b888330e9e49446b785451aee369428f90968a8b55dc6f3851f02f2151473b945100fa020c34482cf1b31379e6bc849f1af920ce4b681f702da25c4033881b106535060ac95770b5e16ccade84951af235dc25093df1a950a060ac957728361d6c3cc898912da07dc0b680350e9e019c928876d1036002c41984950bee0a02419c1592aee350469f96311a89002e3ad81f702b206ac059800b292604d427b82e72b421512000c96d03ee05b40ac9577008216bc2d9883309ee15141fd806f01021254adf89710e9e019c928881b09a2397c6a08d6f1cee369c0d580b3023a00046ae852d2bea363a6b7c1a12cc125c601a803700663974690496dab5e379a419c1f702b255dc4198d6f1b82134440d816d0c6618e42d785b1097625b42bc95e092db25b44b880669b830564abb8e5f0a5239aa6c3c19f23f135be0ac957703ee34ce0718d152b7e024cb3e483382da157c41687f7106603d40798d151cbe381c2068e4d30c920ce2af88331caa582472f49899cce05623ccc1f702da0564abb85af0b6216cc73680f50f32468c21e924d2ab6126c1fb852509ee11b472a479983ee0564abb8e6d01ea05b4a0d8e6500921e646a380331312170a3ccce65009207dc0ac95771cda03d40b6941b0b5e16ccade84951afe0fec01a84f70eaa1d3c3cc876d1a7a52446d6475b82b242a43ad81f71b8255dca0d85af0b66478c27b851f1c4238746998d6f01ea125401a83f7087a386c02487550e9e14b43b68d87292234f46ce51f9822657728f1c15921521d6c2d785b307f6125469950a98b5e16d41128e25045e08246e9475b8eb638924c4c1f702b206ac0d08d7f131236b23adc1f702b21d6c0d581a11ade26246ce475b82b207dc07680331b82399c3ad8e1a9cef35e4a288da69ccf16bc2d9843d3096556a731c24524493976694956d1a65396652f8a65080a294272bc04d2b35395621b84d1248a157a70cc06d287134be07980ed1a5d37a60b681651b21379e02480471bd136e63608db89b8305b47104271844a09c46e84d1581ea57aa3ccce752bf63992140c5af0b62180465241fb822e49ca0fbcd150b3607dc0ac8d5103f655ec6dd41fbaaee37346f38db1045e00dc02580410b6216d46e384391b8261346e48e191b6e36ec07b82810f3251746c1811923c6024cc2a954f1b66508c0fd42819cb6365c3ae85af0b66147cade83fb1a4e11b404582809c333704adc8dba9b8337346e384391ad2380c69380f12bd237040b58dbb1cee37226e0cde71b6239346d980471b9a08bc01b80410b5e16cc3a792510eda37046cb968b1c32513a6e0ce4d1b6603f402595f51b060c749828dc09c3313dc23683fa9c0b37047268db3063a360a701c49527bd379ec248dba9bbb09148cb4ddb861255f268ac1590b76345494486ab0c6618e435a85af1bba556c6ed4ddd8c66056435586390d6a16bc2d9857907ee10f46edc5470976399c7378e791cfa127c6ee4dc38b5e16cc224984b2d11368e2da85b30096024c01886b50d6e06fc0dd812a8b7755fcad241f78b76368c0fb484b8c8a212a6d1c1591a2a16c424d91a30b5e1824ad18d939cda12847324d8dab8e232268ad57702b1282e1ce8266866f058c19b460faaf226ba0fbc5bb03ee183a409c6330c721302307c1592aee03040ac86330c7216c46e186390c66030425f85af02b2204c22485b10c1e0304319863b048608e47028de905620a2c5054813818218cc31c8e03097e39942d785b1102507de2dd80c102b218cc31c85af0b620ffc0fb957f2aee12fc736881394b217d452b41f787fe16ec06086330c72131c25f81f702b216bc2d98a57102617c422492b51b1a296a409c5b114b216bc52b85f51b9907de0ac8d9302b216ec31c83ff0c66030426384bf03ee4a2435586b50a8e35d468a454d8a3e575a0fbc15907fe18e431980c1098e12fc4678041256e153440986ab0d6a043c0758043251207dc2a38e7314aa294c2c289dd04ce610439941f782b24a2427b89f50b5e295c1ff86ab0d6a16d42a38a530a5235f4b10822503ee08246ed48138d561ad42d785b307f660ec528846d0a8e) (q (ReplayFast.packedGroup 6 0x24ac41987370c2607f446b85358a6a47d489f890491af00f401d804112023bf47d385910b3244a429190530b0a13ac0d588d683fb01d403b801b0af620cc18c892b0c261c5c39b8255121614d40fe490b8d7a006c8fa92d5227e228c4239359120b18044c789a70bee5ff44e04833807e0104a3285f12f6a24ca40cc8332f6a26ea29ac60113850c6600d803f008201d403b83190af225e43c29465130218443238977227e47cc4ba97fd12dd0c662bc86c10b4e006c44485530ac20c644459528863325d400d86f3225a20644bb87a109c614d48a583190ea12226360803d008215ec4bb8981227e1934380897523e62294275896f10be148cbfe86a312fa22242a349018076010447ccefd221e11cc89248f585ba4a7a36ac2550daa2582478d4c309dd22ee1cb83ba906718044db41fd80e601d419790dc803707f400d8833130a15fc01f83c9138a1b044e788bb265a5ec2419c1fd003601d403b88f10f0a184c45d883305ce01cc01e803f00ea0cbc82f8f8721ba0bb438790c4906707f400d883291e307f400d89cf0d7e22ec477d32d25a922ee0398071007e010403a80770be21804a3289c6906720cc4b1419d8b4e498200dc01b00e600f401d8017002a010403a898d141606740ab833111e223d435186af0d5a4a84291857b11de0e1c2ca88bb12220dc47ef8f8091eb241493592110e6a240448886bf3039006e4c688f91416006c03980170af215ec45d890511ea24441bb86bf271e24040ab9210803701cc00b8015003601d403b86df0dc2242c21089010662101445d8195120a259c7fb498d807a0104a40898d2b95347e1c496809a2b3dac75d81a51fc530562c9872a97db405c176902696030d8cc0b4a0b807a010490e93ab131b1a8c35689898b26148a4b5c6c90c8e4b324b3c18911e107f64c481fd12d525967468f6503423d5247ec0d726ea548a0fec98903fa005c00a819a83fb26240fe8965290223f24b2d48100ae23c20fec989024a07f23b9c057044f259c3c2896883fb07f41d488fc83fb25941418073007a00ec01f807505ae0e3c1988edb20ba3e0c7fa898d13460d8c9d686bf245205acb8c87c9111a513c18f8773044e07f24c6c07500ee1e144cf86130c02433a4c4c9710cfe0e9412d807300e201d403b948922e20abc0388075059d25c64d288330f7d25ae4d2805712d525b604480e504224122419d29f00060b744b547a192ea16144bb479987be450a3adc3930eb51e1636997508eb70d8c8e991c3276118d6027804b0c7e18d415b473f9206162447d46e7887a60522ebc18f05ca5ab228dc2550655142e0758130873f4fc412a96328187142c28d86ba80bf4ef4401405380a6441c250910280a7129425191008027004c02f80531b1e03aca5c8d4c80a703440098d8300be12449f5401380be4fec009805f01c6030c1cf817d00a600ec6d1918080a756dc029439f8186004c00083d90d6a1a941cf85950a450e7e009805f27d6030c009800107b21aac31986b50d6e16bc2da86a5073e584c188857d0b2a166c2a5872b04ce0e2caf68d81182a304c89f8c1a897f00041ec8d80873f017ca5c80528187004c02f80e32d1e0a7ca5080530af2115a029d5cf1aaa03ac703401380be0344071839f01a2175c6cb8117097e03446cb805f0076038c2d785b5053e3544074808f1b6e584c2268db130d6004c0288e53087e560c3918dba802700040688dc5078e3734029805d007236ccc3181e900261cec3ff87a12c3e030c10b45d781a2017c2eb93511b8d175e06880e301d603dc6a88db7260a381225fc05f004a589a1cfcdc701d6354404980b8853f00ec2da85b3272d017e1cf805f0b2203c40688dc70b3e39ba02fc6ab0d6a152c068805f0b32165c6e7405f897e0e7c07780e501e2034400083d90c6618e431684991b8e363c6ae8e071cd2393414f8e6b0976017a14fcdeb03861e6202fc05f01c60a7c96f8da6897f0e7c07780e501e2017c00083d90d5618e435a86b70d6218b42d885b30d4a394cb43842507a612646c78d5d1c0e39a47368e6b0a5612fc14f8da71cb6148cac28d78897f18e42d885b32f7651ba1cfc0d11a4e166c6a4429f8a5600042d7811724e62c041ef8ad881a3017c00080ed01ce12fc3ad95bf1a3e11347268d471a561b9c69f83c70bae0344691829f1a4a045c1cf840b291656221cfc6e71a7e14c46a2429f80021b9c69f83c71cb634846a28531031b519c44740d181da1d6c25f95bf089a351c0738d1f1c9a34ac3738d3f0bae063402595f501a1063600085af0b6200fc4e085b91a5103460c6803d1cae1d6c07684bf01ce347c7268d2b2b7e11346a386e71a7e175c00085af0b6260cc69485b901a2072c58840d18d5618cc31d86b70b5e16c469d835910062c440688733073e2fb20c6c0ed0eb6349425f80e71a3e393469595bf089a351c3738d3f0bae038c35586330c761adc2d89833031a0a7c69d835910061ccc505418d8eb603b425f80e71a3e39346958d2903d20004adf844d1a8e3484089819f0dce34fc2eb83c700a6017c01c808700261cfc3ff87852c3e102c0c685831a891e6618e8e4e8eb74fec25f92ad1a291b9e25985b10b6637ea14fc1cb053e0362226c44d30b115161e38406897f03cc07a986d1a5e572470343f78226581a140c42b2441056621792208003) (ReplayFast.packedGroup 6 0x1e862c48afe8dab03b46b7468d886210e488245cf8b1233b218fc84724ca603c18f85f12a410f2622a8667094d0dee7ca81ab1dd90cce014802d03350c666989032859310cc1f04287838e4c0212ec25505c20c4a113c1670299086e12e80d5014901d61c0915880e7600c3ed954880e30f44b43404181d61284065403f8a7e51540168420807b1b24974881e802f00e423984312621005600b8015044e347a01dd33110e100663d888a50e0d005e47a8015844e005400c8075043600ec01e85f1002e260414389c30be60b244e54017807a17c401d821b002e00fc020807100e625e4a3285d10b9e25cc351862b2a2901ce300803c80e300f42f8828700e218044964071807a17c4143801500e218044a64071807a17c414387a106f60af4125962f0af21b544cf403d807a00540388075059a00ec3d08227002e01cc01f82bf00ee2604499885113860f2419989a3024a420a03bcc7928d900f600a803d0f42089c4aa893f0d96199c901891a807700ec01e8015103224fc3348227132e194c3d08017007e0104a3682bf114a212434685f1024a261cb429465131d00ee00a80710076010403a883300ee0b3418c4077807a20cc038807708da136c10d80750d12240499e8610906700f440c8015127e0afc038801500ea0b3401e807100ee11b426d90b09033086c419801510321324333822712aa194c3d0801900ea20f445288490d1617c4164483d8ca651aa419c015103213243338951044e0054c148954903301c403b803d08da136c264801500e201d440c82cd057e41ea40cc07300ea0cca194c63f093100f601e821b802e089c4e7801512b21e84a3688a51092419c2f8803f0082086c4e2946512e1086e00b801512b2089c4e7946d114a2124b42403d8f421b1401e8227002a006403a82bf12aa51b445188472a32254410d98232d7900f63d08227002a01cc0388075059a00f44aa881906520e5483b83a7112225a240cc227122200f63d083710d960054a3688a31152211c3a5803d2a320eec4a8838d2cdd00f63d0946d11521d2c45288490c8e01d4039833306e2005403882cd093600f401d804120ce5d1421c8f7920f23b2c1e181ab08e605a43ca47a1844e00544b08939072a1afc9ae89208f0b138c2ba46d5a29a229445187b10f824abc67f88de84e7424c76b827320b511be0d5819f1d410b2610d96bc85230944148405380a63cec79e849f1e71089e3c2846f002e01d4039807100ee271c46f857d12f2184c00a894d00760b244968227057a02bc4e085f71da911be3c2801500e601c403a807708de230430986d50afa24f236ac01512961b542bd89448dab1804322803d0082503461883df034a3e6a237c01500e201d416682bf08dd18a637a8628844f089c99e446f844e1e1403a80770c26180485c4227802e1cd4092857b1349005e36a878508de005cb498819044e24b489887a112b9206623796930732206445b874b115e1f4c45987b10daa1e14448895d2d0224b41ad935711bd206638e846e8f430e04b4046d588de0afc36a4773834a3fc236ac0171266005c23786732d2644c438e89c312c222cc12a8849007e0104ba185d10c865a6229ac25522b111be2378535002a005c4aa866512361dcc1c086d48ee70054237891b0cca14d412a803d007e456436ad4e1127514d612a8015007a00fc1ad91592b8e24ea237c0151272005400b8955123600543c2963d12990a1e01f80411239005e143801708de1af436486c70a6a267a237c46f050e199400a894512361b241cb977a802f188400a893d050e005c4a246218d7e11bebd8889d225a1c72143c46f10320a1c3328579119625dc3d08377106d11be14386d90af2144c4448978850f4dcc44e912d050e1b6423742878c422274896828708df206438e8665002a251c412894a850f227489688a510921d8432386650de6005412a893912ba1804a6591d50d1a1a2c23782872e0d188631086d9113a44b44518847002a1c74b33894c8c43227489680151032188438e894a8c4322748968665002a209438e8946833b0b4c0ce461d872e20f229ac03f0082196c2e944fd86c618821c2c6650d190c6685284731dad07f633291e880371afcbc89338802b005435f8bc70035005ebc893c8802b005400b831912421e1449686c503f90c6600b801500365a041c095c71245005e49980158036005c00a89a3063225a430e8d1f12c10c6600b831911ea258218cc017002a268c039807505ce0db4199838b0d86006c379803d0082384485e8f8109fe13f4baa40178632005a197c6c1248d0c6636081fda48e006a00bc785002a267c00b895d2d020e043b940178f0a00544cf807300ea0b9c199878500e200f401d803f00ea237c0998e8b1ee609bc1678f78802b07f429a80150daa1b642bd89c303f2095418c88e7015e01cc01d803f00ea0cbc7614015802a14d412a83190af601cc03a8333070a4fe401d8041218e42f476c859708e642fa00ac53504aa1aa42bd838b04b6005c00a92f12bee0d5a29ac3190a6a20cc35f88ee906720642bd8319003626ec4d9858509c620cc4b4839b2ff6239a419c01b0af626ec40c89b30b0a14d447a839712c2452c9ff980e8a6b15ec18c85350035206601e804109d615842914535808200fc2f894650a6a20620fec57b0632006c38b807500ee))) (q (ReplayFast.packedGroup 6 0x2f745a54d3b86b634ec5c8873512be2a6269dc37713f92f761b089fc8f8f4a6459545a59726169439a8b910d7e0d345c786df2a562a622d2c67d0e6215a61d38a9889eb15a438f430789ee09543e38b4b0702521c16e86f90b4a1aec1838bdd041200bc01584f497bb0c1c12a807f047a58cc18747c789c20e4c1b081892dd622bc8ea45a589c216941ad838116760e5c16993d72a124f543de8b690b521f1c5c797b3041e47fa2d2c6f917ba2cec1b7813309ee0b4c9ea85a51ae23844afe96f497bb13dc497825519da0b745ee8185128e59ec1d1857d16562d6cb4f8749116a1c724e6c1ad1d812726172818f06a526fe76f81af205526e67b381af1d1d26ae0d88eb29263199412682c107260d7ca1f8931227221bca4647d186ea09343e849a1847e091418849918cae47424bdc2fd040d123624683f4906f0e5c89784ee8c2b1c1c30a883692bf0e9c9b5494f83a250bc0e743398d3e0ce2498c24d0cca0b04bd296ca91c70e44471491988b254cc96a490984a20d8c33482bf0c8e5b143eb88a5030e1a6438248e386c65ac245cc39110bb0d8c40545e18bc245ca405c647057e4a3c38347e1857a45423d9c6f5303d1e1e05e80bf004a4efa13fc65304fd041608284da8d8f13244cf45bf8722217223ec1e103c602121aad13323ca478213fc03300724f1a00cc9b911c600641b98930803300643258930803309fc00c86c31341006613f8697006600e41aa897b08b211f4400880b106a1ecc2ba97fb030a200c00c86c512bd006600c89c9006e0e0416e893106ae09248a34355803215fc4e4427f803227240198039006a09fc0db87890f0e201c41093c712f60d542bf89a086ab138448c427f803227240c281891212200c1aa89910b7e2734a9583a704fe1abc4a78353072a0e04ae045bf803227240198039245a16fc459435586aa273400c89c9006600e41cb95092fea138445989a1100e4f1c2bf897a86ab06244018909030a00644e488b9074e09fc4a786c70a4e26ac370976519da18dc1aa83952b811b1e00c89c9006600e441d85bf900e4f1c2be897a84ff00644e48e010e1e4f3a00cc033006e00644c889310caa238c1bf86bf0e0622943d8827f0496253c4dc952d23e626ac4e6974b121109ee38391ab0a4d006600c897b04f626e200cc5bf0032200a2dfc9310b7e22943638d3b0e091b1e23086470072000436389bf0cb61f84498894f1a7e531c6a045bf88c200e400088490b7e1b1c4df865b1a7e1f844a745bf8f621d8423086470072000401b85bf137e196c3f0894f1262350601980372fc534fe33486470d92268496985f12f7a24c213dc0191006191c01980370072116423e88011016201c41a87b3114a1c1c96a835b0d2e1b2c2ba895f030a0b741ab89310492096c13d82bd129d006600c836b11c500663238033006e24c4126801904fd34ee1bf88e28c1b03bc114926d0c192036202866d0b06116c271880d094d005600a8e569a6700549204d31802a57d2697c01530bd34ae00a98409a5300546d14d23802a45e268fc0152fe533fe00a979e99db0054be44419802a1062675c0151be131e600a91ac98e700548c64c31802a495a391c0150e452f9600a934697bb00549d04bd3802a4ae2567c0152575282e00a92bc939f005495b4885802a22124e5c015240d118e00a846289db005427649c7802a46224e2c0152315270e00a917e806300540184085802a02124e0c6fd032d26ee33994b2936f422c84484a11e4126ce776826f20c5269ec07892b1115269637d97a6934700542259234933f194c5674997835a5b8a4a2c66912890a060248280931f1bd4906439f82f60e7a4c6c2dd274d261e2c192ca930b00dc86949818c9e5c9230dc64525d909a630d826892fb1c5ca8a49798dea2f924bbc6cb243525d636492cc92e71b245ee41e9808e07a249ec93d00010f2626483c88fc31bf43f0450b8086142a4b8c6c3272525be38b8cea90ab064442a49698d9a2f4a4b3c64f1861258e35f8c7292c3193c843401782c6005a259c0ff09651516214854492bb067cac7421b88d2086a03ac25500e900fe220803e882b13c420a495981ca41224aac25526c1254612a9194861b0954186431384aa0c4a187c255061d25360dd953e929705a4b28446b8dee11aa4a3c2552d4125163259652927f1bc47a2420b885e082a0f4c1e92c1d24f609695e68a9f1b8c2a7493b8cce5afa49cc25529ad24ce37a9716925b192ca7c492b8d8a53ba491c6bf22d5248636293b48d071bd434146db8db650d248ec6c12ced246e360952492231924b79490b802a113c121924e920b5c2cb12490183724e3200bc1110269001e23994370eba02cc003800d002d0c5612a8314850303d414048f588e61b52477c163022214c420395ac91230ddc44848e79f9e12847e8431184aa0c4246fc2550a4245a246bc0011a7611cc72748cb812659ca44ac015112923062989478818705ec061839e91230dc41ba89ee880f1d9c3fd927b001a101a444c5b909fe305a43ac3c708520f9242cc23d060654e4a4744b38966036a429c46d078a0fd2428c24b057a21d43d683b0907b04840e3885890671bf416e9536903f01f403d86109033199c20285f70bb2214c25347db81ae1a041d193068aa3005434086e3083617bc8b297090432481c95c81550aa1) (q (ReplayFast.packedGroup 6 0x3dae21a842f22013d9e86583b5217d3ca679490b497db2fb47b14f6582ea595a7aac6470c9660427a2c5f70c02344a78dc049008e010c78d4f4184765aec1634f3b889e487a741ce831e753c4688a842922113b7e1db90ce8dab08941108dc289873b7c26144cf9d6e10c426584cf1da21b547884edf82ca3ed43448fbe9da33b7c7684f3d808e01147d64e8381e63a0a79dce8301ee03bc75c434b86961aea79cc4bd08821a32792d58b30aa13e278bc09b09812c4630085f71621130e0b28fbc826303d402281650262130a703c0f90126381ca204ed5808a3b52782cf05217d3c46805868920113c161dc907a8dbb0afc36e41f183e200c2779c6110c1208fcba3468d8cfa130425e846708410a0607a81df0f221e4c3a982810d193b6e0228eda9de3129486a4e6b81e639aa14cc299058d393e7278e6a9dd31bec39383410d75393e07b8e4e9dbf3bcc3448ef09d6f3adc218843921453b6e02480471f653b5602380431e093b4e70d82050dcd3b1604496249d87060411b83308d0b012c3424ebb9fe23b5c47a90a49d6f42bc21a909e9d1f3a3c892842f222d3a3e21c842b22393a1e795887721553a0e74180ed01ea3b4a741ceb101e2408a740ce831d0e03c40758e809d0f3ae40728f169d0703b407a80e71d053a161d481d49cef012c07c80849cd750847888f249ccf08ec12083109ccb191c35f91d89cc30b0415f8b289cbf18acb694b2385820afc5914e5d84aa26848bd86109caf0afc5904e53a18e0ee48194e4f81d23c5a70ec61130360212183c2c1060d386e028843d0109385e08b959684230844b22413b82d2468409d4e07ab9603726c3c1732cad247e16082bf123d056602481588ee305a4a488d870ee200243f983e09c0b223c9f281269c03000c6374df18c5a18e424c4545894221dca5a85449bd7072c9c64de79d7606a47f14dc58a3257326e1cdc3046208a48364dc3a0ca08ac8404dc1ab8e28f26d9c52d2c2e522c2064db1a6fe00c26d3c6d30cb24cfc9704da592ca06bc7424da3899234ca6bdd3fd14360d7c4f749b3834e06a474349659fbe2592477c1a1033e3a623b9c4a511dd1d36215849f11dd09ce7a384a3093e3d02003c431000d09b6139826d136517a63b98ed685ef09341af92870e9a24b216fc6b30d5e1adc35c830505be0bdc31586590bd259646bd959321b90bde17b86a90e2a35ee43d8735000521ee16e8d7b147a35543578da3147e15f439a8a2f24d627c4518866709922644160887310f6211c3a5891b07765f8451c4da385ba35ec51e8d550d5247544588847123628e432c857b14661b0cb7486eb2a3228d42f888030afa4cba6ccc35b0c390fa61f480309af70b746aa86bf26ba27c26bbc847123535be35f87a713e135561c78d552e55258e10a89629aab0b741c78d550d5e0e5cae58a3e9acf182422191a32da5356e1e59198839b056c0e64d55871e0b744ec4d4189c64bd42934d3f85822c92699c8b31a3f1924424880708ee488c345489582fa042444a4ceda7121c72626c04b1a6530b6215964a83db07b41034bdd82d605b47b14b93894221dca5a84088143026c05082b2972310ec0b68754971f1254a264b8782da496236ac0ed02a21b5403192528c2b0ddc8b0889d0c2921361ef84f885232dc45e7829119b520062648c4c88f334041bc8c9c84d30f7c42687ab100249e423c82690d125b2a5bfc1f10bdd0a4615e829096eb5a4468f468581fa0212235c0af0c96093422c96e1031220ec41f88070f6248cc23d83b10d0a11aa5b4c2d328752d6e7d2819f20a12d2e33486670cc62f2259dc1b1035e3db2595c4d709aa021254cc62f0c56012c02884c493fb1b343688c2c937316142c38a528bdb17b475b903503623d9a2f6c5ed035a26e21d0c3a1140d24be7748f91035640f2441c3a116391f1e7f8900f0d1240522b4c3670ad11bce318862b248500de01c803700663b12350d6352c6e066a2b4c24d0cae18a227cc4f90f8e2e4227ccb8709f20e342b48b930de62d2c3508b3b060e475445791ef030a15f45ad969f16ea5524441869716fe2a6441983a3171e0d3459546a18d4227f2183c9fd170e24bc5ba84e10ad22e4c3e38b910de62d2c27c838d2a122da42be8b5b08b21a8459d82dd07024f6c1838357269e165c35682490c6e18fcbd084c10c92219c2c281cb171e5eac5bf46a18f8e2e442be8b87125e2dd417386d106de0b4c9eb87bd06561a82497c7c70af62e4243fc36f09711f1e54c856917261bcc5a584f907462cac38e88af0e8a53544fe46f38ad2571c5c945edae223e2a2d2c2df041113e627c85691726571c5a585a5072e4754457874517221cdca36962d21a22cec1ad948505ba4bc4c178b2a89f315a45c9839723aa22c442395c71696169437585f10dda1f1c5c79265115e1bcc497857b16ea5ba45bf86e319da2cec19597b305a6385c107887f0bda13e4aad90c88b4b1afc2d247c78ad22e4c8ea88b1108e17dca8c97b50b4b1b0c5c8857b16e915a62d285691a7e2e3a2b4d4890b4a1cd45c886bf0c8e1c9c5ee8703113a458c2b48b4b1532572c3e345a58b4a2d2c1c782d7267a2e3c2fb93871656520454c45a5a43a2cac38b8d410b4a2da26a0d33d15325dbc3708b8716fe160c5c7860928fd34fe39a8b910d7e191c5ee951e9a775bbc9164bdd9a76) (ReplayFast.packedGroup 6 0x4cf404e823f0b2215e47418ec320ca3ae47a681df28ee08843c8826d1ca503862ca8593267a027411f80d881bf0e244b240d98b223c4204ec593013a0364b21933d0b22376479c40d981b2027406dceb92c160b3a06cc593267a02742b392750af6144c28885950276154c06d819701b217441c481f512ca0bda06dc593013a487416340d99a4a203204ec59102764dbc2ca8593267a036c93586af0d5a02742278f4f287a39742bd838b1ca502762c9813b0b2a142406d933d01be3ae4b05809d18b200a401680d9243a3b0c82e81691e224194741933d03261f1c1fb91cf2b22279c36896b2813b51dc761905d02d241940198f1124d61aac33e96431d061bec25d862f17ea02741548ea281bf164c2ca80db24d61aac09d964309ee0fdc0cb935f243a318c72940db827616542848593267a036c7a7881f287a15ec06f921d0712394a06dc593267a3ecc09d85950a123a0c761906520ba3c44019816901c23ae4b0580db01be00a496c82a92d5251dc751cdc31d45038627b83f7032e487407043f79e220fda284c593267a165409d8f3b089e3d3c3088609047215ec28485110a26550431586310e561cc47c386af071a0eac72e905f07163da27bccaef194e2bb279dc5930b2a3c4499e8f390276154c4064e8f81de03c4858494ba02e1cba09dc94b0b26520409d8eb91b4a51dc2ca8e52929716442c9933d290204ec75c82211e9e3694a3b8dc30b2a582c832905d1d063b0c788803302d212dc7b2894b2c86072479c494b9f665e0476d83a705020cccb5444b7a09a1f1cbff91ce84db164c761905d02d200cc99e826d1eca3a3c7d98c592c8600b485e426da09a5ffc869413b8b22164c7bc894b0a2614444af9481267a04ec22792751e761824a1e830b2da60ccc315862f18b21cc425b81c904d904ee2c99481058e04ea1bdc37b208104ee2c885931296165427b8e831d8641747888e532d2a04ea7bcc94b0b2a164c99e8f79129616544b284f70b2652042c882c707ef3a0c761905d07ee1f1a7bcc44f24ea50f4729426d84da435c59a8fad1ef13bf619582c71ca5397e2c88f389297252c2c99643074e3bf24a5c57b1f4e164c2ca85111eca16442898e5f07124cf43049481074e5da44a58f119e223b0a72fd481267a4154bc0873100fa397a7d3c593209a3bf62bd838892971824ac9910f224a414c77e8fa7129644a27e9d29511de3f4c7af504d874e5dbc80bc7310d5e4f0a775d0e308e63baa7f0c6470c922932616c49f18593eb61398b229f47191c88c87049ed31b747444f57835e06b474c4f4d82d205947a64ea39db60a02745cea30342067c7454e919d223d5c82d8fe09d233da482d81a11d213da67d68f689f434a04a014f6b84823e82788d06503564172747ce8f202d3bde0d58ed685c7064417180308907413477b81ab1f450a0614085c31ed63c4211fc44f1e9e184411f8482a1ab277c02b89d8a1a71f1c76191cf20b9427ea5289f106ea28f281ec19f035a400a237c46f25353dee76187c71ef6067c84f4f79a07a3de2867c6630cd22ac2865d8531aa143260d281a71dd93f4e0d58eae9cd73f647dd86891fa5393e7358e4e96674ff41b98b32a18b29342648a5a9ca7394c84150659dae3bf43448ef69a4b4a545888d2520ca3d7a82ecf7f1f4e1a247d1480d93ba41744f189e1101a279a84fcf7f0d123e9a6bcd5a71af1403e8268fa3033e403a7bdc7c71d86067c7d14f61ae5a0e2278bcf7f033e3fc2761d17d20490fa60f983e89d6306544e58f1698c719f437d94051d865af479c809d01b218bc0148c6285ef276417b89d29d133ac484f8e89035e3dea758d01d1d6206c47b050bd8cfa07241d384c108d2066a7ced4b90cfa13047ce8469017942a62618edb1b86170a851c9e713c2277cb5b89dca13f06ac0d68ecca0f7071cb0e43298c620ca27c8d02b1f2241ea844c2c1151d421e16e9668a103268430850798cc6199c52c506d86c20ddc1b98b4e9f274ea40cd81d09ebb0914a3b4ebf9f263afa7a8cd2520ca3d72237cf5108de0684744506583563ab282fc38b241e3fda82ec9dd0992276a82dc19f03563a9a81fc26101b916962d2830e9f7f2244500836d145536c67df903e87d3118c1f48f72939355144e48db08b4b16941855055868a0e22824c2c71e093f7e37d81291fbe5b4281ed07505da4152811c17b28a13dae1408f6b0b852fd62238bf49d73020c75c50179b863b6c3a94ed1807200cc7684f4f889e184475cc07f0ad53a7e09289de9b4b51bc9e5856a9b27364c6b149b39ed206c475c49659b4a25944d98e9f1e9d3d462378f509d473a8c0d58f52a02b0d841bb8ad09f27555477581ab1f25402e0d681af1d213a5e1b88a3c9a4b067c0d08e969a434a74693985b1a42067c6924f9b81860be47cd50099ef20ee47c04ff7862e27a4aab89d69e0b3c148154ff59d7206a47f04fe782520d14be24fe3a18a0ee48404fdf874e06527e8c11b03353f3ea02830a9f7f407434490389f7b0214b1b92a50596066a7b7c3a703a93afe81f8f6f03623afa652c6010bee32927dacf6f1d7e06947f34fb38882108a7d6c1a51d713e6e0bd92ee9f230edc865403b80761a427c5d65703a92cd6b818b349f0f19fc1584b1d85820afc58e4f83872a41da615c5f70c0230aa7b9c03109da0f5a7b3cf672055)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fba887c4e32ff544268a496f8a20f083c8de5105857e3a562fb8e649d173a2c74a510389c601ca41fc83f24665be20a0c5d70281440674483b30bd9246635f84e3123123be4779296939b06c44e64329a49a0ca2877c2d71101438eae18dbea1bb3e54820819f2005434e169947ca19b1c3c4b25009a012067c83650c1a556409243fc2bf10fd40be1c995710e413f763a488a727992d6e5ad90129d7b41fc8174e959ec63acc0d28fdc925f1c3c74a892e87670edc1d94e9596763af40d68e94a17b410481e85151f293b0e3e38ec3034241927c5cf8b03a52f9635c8be49dd73bac87750a9a34a4712851c64727dd369682e8da520c941fe83f90c29f5f14ac2948faea13f1a9435a9851000137c600083d91be12f965f28358a0bf2b1ca938a929d1b00d40198e8ca05b417c816507f877241fa09ac16b02690ece1d99026a0f75dcc84983b521393b2e76583b91db141b67f583b91fe5417e86083b5219908460448210a0b704449395053a4ba50721fdc3fd07f6020cb0a502988b653da0f6c23303da548a80bc07d2fb13f962fb88029eeb3dd45794fd9ab8e31027d9c6bf27453eb631882b09f4f19948f64f9f93ee59b45104f9b8e3a2eb27c3c6652f951f4632a87d08a0f4c842834f85a0da427a1d9d0290766406a7bdc5a70c8a46a27bccad300ae2bf27b6d4b9017a51d404c84c09ed33e9477d81ab20a13d6e8098efb034a3e927a7d5c718753aae1cc912f0e39225e44b8f6d1d7a06947f24897912e3d6c0d08e94912f06ac0cf8eaa8987225c2614f4d94d2015c51f4f47a40a34427a1c00318f53cee00f801d032a348445e4f378096014425e4f1f89c24a4278dc9cb09813bde1d397f89deb07541a281ce830f0e440c34e5fa3e21c1444e912d115937b612694ec8ed700041ec8ded1b9a39b46a38dad0ed63652314c2510c51119672f8f888543119406e4297852e0a84320403b8c8e00ea76dcf3705120a3478f418d885606325c9c42b172517a62f48f7e9d732974ae38a309d47023c4824e81878e10a42054e5f83563b8272ecef71efd37660cf8f849b4b06943e34d8d9f3e06ac77a46038c060f8a698c1172b11118623095129a5727acae389d887ef0fdc0614d258d7e476a003c0f1000d241607a890498c7070c6954bf582f24bca1fbc6a907ed0b8e0c782e295ef1bd4b9d419b8e2e2bda051c0a303351f8632587e09263192449847a18b0e1e824dcc36f27ad25f6370897c92f7058ca54422182020882246c4450919234611e897a903f012c698441588ce1052406c6692d891ace07381de8ba31b2cbed45678cc660a2289c1d50d2604840184509ab8e27c2267c63709810c6618c9082898712f4409928a896f15040ea44898dfa0d1c69786ba816b223c3bc877d24a21d9c05a82bd12b10fde35986b71f350fbe6c688ea870b000c5a8430b861626e452a858914d50c2e5398a7b0b06297217bd1d523ae0e1216fd55f03a10aa63158631055d0a0615f82c1164d09b602681cf1179087e18582df061d07c61da8f2c81b30144b14841703e102ee322864b09f1027606c867d0b2602740bd80bb0ad65f4c317955925ba111c2139463267a3d3cb058eb924d61aac351954d0df658e42ca826d0e2a050ca9a9457059e00ac3e390651da23b0c741821f034242a2136c0d9017602740bd867d2ab24b742c040db9fa2073a06cc0bb01b6036211fceb9059d03662c9933d1f6602740bd85530176518c11f80d928a216542be95cd04da5104154426da9025dda11fc0bb2c1602740bd95b501b10886ac694a081b302740bd80bb0ad6111ca318593267a3d3c75c8fb320ca3b442ca8ec31d0658e43e381a121463b0c99e94810442553476d83310986370c14040bb8a2a02762c9933d01b20274b21936f0396397a04ec59301b20bdc0ba809d02b6009411f810307de02ea11fc593013a036499e817502b6009411f8593013a03642ca826d0b220bdcad98e4f20f61f1c82e8ec307ee5a548e743f78b26036417b809d2b664cf47d981750b2a056c01582231e3612242c88e4f005a58ac82e83f71d85122606c81750b2602742ca826d02b6009483d8591267a08fc7bd43f79b8600d40b4828085ef52049b7426da5b24dbc7b297b881b302742c980d905ee125c244826d07df15e46d242f7813a115c06c426da5b20a5c468423f847e207c05d40d9813a164c99e80d92972397a06cc09d0b220364a208593267a3ecc2a9826d0afa0aa2136c09d0b220364a208593267a3ecc2a9826d289a582c2bd82a981c23de2136c09d017e164413680d90b264cf42a9881f1ef62032139cf17204909b604e810102fe03640f240e184e63d0c7a340d98b26520406c82c701c103660c080d9066215e475c40e18b261654729809d01b2164c2ca80e10afa0e22070d481074e03847b7419381d603dc79540d9813a4f7c06c809d02775a940e740e1ac8656ca06cd3eb013b03649b780d902ea164c99e809d047e52047b2813b1d72582ca31856b088e529c2ca872b0e621a8ca0781cb059a5bec7408f7b1d864174ac984b71fc5036606c813b01b503662ca80e10b264cf404e823f02763ae406c85911d864194851926b0cfa118496e86a32fa631648c1924d07de51dc8f58dc32b26435c3e38fd9099e1daa09dc579013903862c99481058e03842ca85932902) (ReplayFast.packedGroup 6 0x143e2c291ec88d3415c6208c6518da138c2c292c30e9222d463297c718d9034e502807118f62ecc234807104f6281463280d30a1e200c23683990ce6126c15f871d11661eec4248c6d13765aac313861905265d3cba285f9018d143e1cc8c5b0ce619e496e83ff18da161439088b110524c3a234cbb318f60e6463280d318b619cc6208c6d0827161497540d398ca31b42c284e319c222bc8f792c30af23102038ca0504f6440c38b80712902415c0519115024a50a46728c93019b062487440a3a902165cae586a30752522406b94811e72166c0514071a206281403883612212015c8994071940a09ec88180cd06c2034c2cc81e30af201c40e180d98b36590a038c67d0df61304a2c84bd0d1a204c0389535249a51bc9718f4507123bac84882c116bd034e502827b220615e4066809d06c2034c2d192ff2c86135406c93df03920e2406dd0411dda068480140d98cfa45dc1c49627139a553406d40d38b2e440c502827b0af20e3c04e80cd06c213dc06c80d327be0e2420981c90396259428f92bf058e422c8468fb7211e3fb48508e16882740d477185ed03423f447fe40d986c219f42609459097a1a34038924d0102020ca3792e306623d141c48fe31b61033699e859b267a165c2bc867d2912606c36f85b106c21bec23480d3019a4f7c0e4838912ca1484287919d22f603645bf956281b3259420980d91bba5fba234c67d098211a4a2c94890712265c0e7954d1fbf3e744b249978dbe16c47ef82550a420cac8138f81257e0b1c4cb513397ae49546775115a9a23372884c96f06762f5a4e6d7f1139a0dea883d5cd1fa5440e5029102a20b17dc5f9403f897a00fc0e75103ab8e3d0a31ed54d297a1ab429140a381ae484c40984bd0c7a493435685232a9a073c08d80a2a1d30e3c039463d8d02035c90994590c7a5b4431e868120ae035c0e7954d297a01e41c4953512c93f7615f86491019281613d8a051fb93fbe3968ba8940b3fbc87483a92912200c1bb8861140a4f32874cfef06ee1afc38288a31152211c3a59519100652241c683bb26ba0afc58f4fef9fde0dac38b90e9290224ec9e68125113a462c66b4fef86d615e487483a9291224ec35f9103226e229444e885f22c621847f75103992e0b5c1c78189264543a61b5893b0d7e1c1444e916306765be45ed502f871e062488146e98d7e1ba27eecf9b00064de413d93cd11521d2c7ee90570d02310c39b8b5107123db4b604fdd976a1cb61ca872c9f37191c9aa46158b0a138c30a4987930e1c745d54987a5263e6a49fc5a90c51218633185f713da176410783ff11f90ade20285a909c64ac44c3912510760304124885f220e0ada1cdc36107364ecc817469d8d361a7488a8574907f0ddc72f482b80ae3252408d0a322a51f3e02b8cb88a6f1f5c0c3427ba21209ec3e78c65189e31b433384e30b06116c41f8bb30752522440181d7880a601442d886123de20444158577095e14dc0c280c10296075a431c85b23de149a41fc83f1006452c8a3483f872a0afc41f8f85077520fe36f8677072a1f94b6e8b4e8f9f3f741d494890f9e549c5c147cfa1d20d8441f980510b6218c3e987cf0e960b5c1c7893e907f20fc68650e9aa4e2db2873c18910d93f767ee85bf17c13f762df8be9107e2f2a49fd37106420ef40c2814b2f5909ee884827b1fba311c35f97b1114a228c42f8849108e24fc5d583a9228524fe873933d127d439e38b8125057e419cb428c531d9e17c463092d318713f76323836b1fba0ea4a4486bf0e0e228c44e884722c654647f7d6f919ed3f761b58fdd15ee3fbc12b8bde9fdf191c38388a510921afc1c882bf2d6209e467b4fdd8c8e19dc36f890917b65be49159362987b546465f4af796962f0c8828cbe84f7442449d827a955f149c1bb8fdc84f70ddc13d83a92912095c401427b8c8e0ddc57b827b175a1c1c1ca8aae95ef2e9c4bcc6bf072a30f249dc6bf245253248b582d7071e1f24c104687aa32331a299c5f7194e14a42ec44cb96962f048828cb484af1afca8e8704818b101433685a909c6160c22d8fef107620e4407885f105212bc253893b226614cc29b8687099617eca2e897915ee1d9412b80c49f8743a4873852b1f8544268c1910918ce33ec682836b22d2462e8b196f8a213462c67c923f198219c4632839d22121c828c5c6472b8e317c8f98c46a307460c8c58cd518f6344441fc83f1fdd462e9bc800318a2191c13d8c6ea307460cae38c4f0b1213bc45791ef0a4e31b28c1d1830c8e19949a59189a5264784624518387260dac8bfd0a323a93fbe2c18feea2fb4754457874529a945e62f8860125a6342a8b9d1df171945c64239666a2d322749e64909872224223dac3950f69459636296b2a2b3116c2d49502a2a34e1c8a5c699069945262c1845b0aee49c4c0245bf86c20cee16b85be86730ce419d431f85a60c7a311c4e30b06188c95843f38cb60fca8a3c215072a48c28a1d48922735464401493faf9e200a191c20f0645202e1c8880a8c471d24bdb43f98d960df4381893f113a188c1fc512f85ba0e048d89669058e3b32894ca3b10f2477a892c45b2376149a1f9c3f30db25aba063c0eb018d263e45888af2732263a328c6010ca144763648bc6a2335e449e65117a1ea3f2429590f68f5b60643d6938aa22b1bdcbad4fef8312)) (q (ReplayFast.packedGroup 6 0x477c64e411fa5e20b4437a84e307f2149c3a488a7093a047a1fcc4e318222dbc32a83f8823f4fcc59f40d386aa20fc30a8c0b2f224dea03bc3550e6e01dc30b80d3023e2f8c5c282bb0496195443e88a512660b1c704411f955e034e5b7887d179a2dbc12582bb04aa22943d888492722034c0fa90672d0a17c408f8cd08c2f185441f8bc32f2e2d9203bc3550c2e188c6118cc317c651b445187c1114a212436586c7193a01dc2f889b919be4b4cb428d008c47188c5578c108c47188cab78bcc8c2f0d5430a883f18162f0c365977e893b229c36593130c2e1faa1aac73700e220dc6648cf906aa0b7424e85d707465ab40c88b8b0cda34444de91e1116621240fe85f119d61804684466d9716344465080bd015e19b224ecd11247e33245f48ce1116634445f483990ce21ce45f482bf10921eec5c582c7049648bc3258e0910d21274ba24945858e42721aacd11247e33e466489450746096c613836f1a220e5c1aa4945984e3444664867110ff2fa443f8d10906f20dc4a28b8d12e2339c97388a3108e1b245d18cfa92e32e3443e88a3108e1afc8bc86ea928b0ddc6658ca3171a4f34452880723bd12be202880f10be12bcb9c91bc906f20dc1bb90a3198920de00d8b668cdb0e5c77742b78b061bd433682b68c335c6c91f84ee89735ab40c28cc109c648fca6f8570895b0dcc27197e917964a4c1cc824b057622cc45788b70f6247bc3a583bf0ade186413e81a12f9506de05793c7036e0f64096898885e30ddc72f861516ca21f444e81b5a25a472a097c45b05a613bc41b88b1115e1f048f7856f0d2e0bc40cf94d281df15d434f980f226a0bbc178843b045e04bc3aa81dd036a03bc1e14355a3c222c493288b3101e19c425c92830572083ca5882ad1a1a03041aa84050d1212b23d6c1251929173e0928cb88adb17c467541cd817a02fca5c802500f20732287c583103109de64080af16cd01cea2680791f1501c6038827b00e608fc33e857d1eda1cd4a4082c70cfa15f499e88030e620e342bd85a90cc609dc37a850f08b2173c2b682c12f5115b62b68b1e8b9f2d145d48373015e2512287cc370ada2e9213bcb49175a1eb461d423f80e609ec03889710afa09dc11f8c6684ef01cc13b8980847f15ec5a88c43015e0dcc6378c4308b2317437a8b510582143c3408f6d0b9e155476b823f1df1143e5a882c1176a0b1c4a285a91a5a200c33c8f6c84ef09ec038897100e615f42bd898701ae1a044cb8f6d0df219942878373015e3bb477d83830b0a1c4c62a8d4905823b5c91688b3225a0e5c3d88eef04ee0a5c0fa826908ce1b6c634499798762d0427185850cca0b0432591612d5621bc22992f6930f0b1c4cb86650a1e261c16088b3216e1ec42c298191759265e1638c3b16820b042c290b692e301cc4b88c671303218c5a3497180e201cc4b881250af631724b8c07100e615f44b8450f9692143c5a2497192e21614271922d115e47bc9618b4106e621424b8cb4910c70dcc30e47ab88e64432209c5851f4d0a46332841280e709ec03880030e6a520499e807306c2015c2bd829080e71cd433e857d0e620e34a4087ab0312138c1b080732a4e0cec59047ab80ae1cd4a40933d06c215ec5e8925519c50ec612683b10f5620d48b1916e8ad311642b4836701451a361bc8d0a8b9f582c97f427b80e21a3413d8735267a200ca40857b0b9e218c4b889810ada2eaa4c0c4050b0615546a049718e6a4cf440194810ada2e9a431cc53188a20a643198048b9f4cf44018c4918be5adc62a427b90521a34038827b18a2319c62e84df18de160c95888391042211c4b883d90aaa47dca9485f125c231d213dc68d105209ec2e78c472f32314a436d4df2f25173e27185850cca4a4c45791ef2562199494988b1108e5ba4622427b8d1a01c4414886d18be312432e91e1116220844238c550aaa173c13d8c6890db01c434688290cca31244368c531872115459e8c61069a22cc916486d8cca478445988b10ec2211c436845518aa5b941a68c6890db5ba461b482980e21a34414886d08b6199c4c0899718ce160c27189bb16a247a498b8870937717c430092d318e9265e333868d0b0e1c6c45988490f4a265c0fe8b46932f17c430092d318c1098e32586c10c02098c7bd498188b6199c4c08c4318ce1324293883b1092347c30d8c749303116c33385870e3622ccb55884908b6199c61c84c90c36347c630486d9052199c6378c5f231222cc436857f1875250e30e8b4890db212451d8b4890a318745a0482998a2311c3328c492312161427188af23de4b0c2bf8c348d1b01c4001857b0d191a76a7f98188d1b1cd499e94810d1a015c34e81891052549c5bb482990da2f3c4a180c48d3b2f4466b976d19c51a3639a933d2902015c5e08cb121ce32d22fcd83519ce337c5bd8c9509c620021cdc6710735141e1ef8507130111ae1b3846a8a434c24a8c439b8312116c2c3839a869b132468f419986c20e4c0cc427b8da65c8a069cb6f30323222051c6950d3901c613d8a0500e2034c38b834d2902028c0928c5a869b2ecc2908c5b0d8625bc1a688028a4331942bc8c6d18822ecc2348fe50be22ecc1ca96bd169e3e14107885088d3192415f866909c60e54ba7964d10e621c434c9265108e47bc19086ef0a564b0a069ca0500e209ec63d846901a5) (q (ReplayFast.packedGroup 6 0x1f0442388350f161d2c13f95490ae61e1434b869b09ce13a42c7884301de19bc3d98253049e1cf402480470bb903be3c280ee87d70ddc9e688a3108e0fac35f951887d755bc612432989a611847ce832887d3092c057865708b2606469c94fe877f195c2d4824b0cde1a72180c3992f16469c8df403b80e200f4109803b0e6e0bc495f8301128a0e5c49a43018e6e0bc495f82c7216e0c041df8863165d0efe38e88b70e960fa42c283bf17050fa65c583bf86e622ea180d2bf058e1cdc5fb8b9906e64d9c84190930fca0bfc1a287b10bd2029c9e9403b9f361cdc01e807105e20ddc24d8ab5058e00ec5f1895712b62cc45f5887d015a22a4180874b078500ee1bb93cd11521d2c4528849058e2ad403886470cd25d3c01d85f1098e2bac849838d068a0efc3e38301830a076478b81a12a9a601c76b42f18746035c8e387db0c1608d45d88f8a8427084c038830106561cdc1788c210d8a0dbc1698397218e43441a283a31ff62f8438e8eab1162067c9ee42f18656436c2c28c270cca0bc443f43018426075e619836f06561cdc0eb42f1872e0e8c86842138e6e0ddc19581d78716431a097c3950775034e10a839505a65a7201ec071007a0e9ca4480d3025e075ca40894b0e620614330821319f233046818b8317c21bd48ac421384260bc4271914906a9084e6868cd317e6160c1ca90fe83af0e9ca44871703ae26d44d88cc11a062e0c33385f7024a0dcc160864b23d221cc8e0884713da1764109840109261bbc0ee81db0ea9075e1d3948905e2138c16e87170602198c1f5867f04b6175c90a81850322075c2fb866313322db409291e9196e21cc43891c123de4ccc2ec9549041e0ffc64382af1e820fa21f5c5f7074e522417882c7257e0d542c18405216a520c85343558bee2f2c5b687e110e64704be7430185e2138c38b8cd3172a160c092880119de15e465442f19a1a33245c586630bee601441391e8825f00f403882f1025d075e22d8583095e20ec2bb412f81a600f403883a7291204bc0eb83550656436c2c1830083af34345f488c5184d04be069803d00e20e9ca44812f03ae0d565f08d03118a30820ebc4e3074e522438b8b4b024a0c0422d858303ae116c5f98c2f19de0afc98f884722e2603c68985f125a632a476795c525850c066078bcb118a334a097cd0d199233e461385f7300a4c24c0740d3807a01c41d39489025e5204907921506b606140698301279a22a43a5889d106a228c42388a51092217c35f8647187a116c33396a30ae60b8c00c89ad17020b04901911f0dda181c2668b9107850b8e33382e28603138c9e6889d106a1e1430f85710a4e229442f8533132600640568b6a81a752240698cf7033a2df2069d48906b61c5c35f8705114a228c42f8849108e04943438667300a2e2467192031476246c2f880d300ed0bc61c5920e85c717dc18040ef983e00644d680ee825f00f403883a7291204bc1788731058e19841aa86f10c8e1afcbd882e3114a116c42482811c1209e44348bdf04962e021aac6470d7e5ec4a9688a510922c8c13c8945072a2f22178c3a729121c5c1aa8b4b05c60ddc09282811cca00ec2f886010bee132467e82f119b50d561d394890c8e1afcbd8952d114a2124591827917921e9c5b542f1a5a63262171c37715ed04be1d39489025e2f6c4b18cf6833b1afc2fb983e825f0e9ca44812f1296063c163819c84fb1afc3d3419d813a398485990b70a5614a47dd90ab02b60204211412f874e0ddc09794890e2e199c730819d1cca17c430085f71a0e4b4c0928ce2833b398433383770d7e1c1473288a50bee1ec464f8b892e6e2f9a097c3a729122f144b18cc6823f3d94b05978081a74b4c6834077b00a327a01ec07106aa00f403b80d3025e0b74b5681851a0a138c66a858308b615dc41c8847107621245cc8667100232b448d91e92dd2047c68b412f9866341466a858308b6138c4e883a304b61bd40978cad07165cb497881850d520b8c2bb83eb1072067468b412f8cce160c22d84e305061bd496184c90c9220ec41c918f100e203c3e08911079212ac214840312b21d943f8819d13720f92069c07100ee00f41aa80d305ba5ab40c2812f0c323302097c07700e20d5401e80d305ba5ab40c2923f09c640a416e84b881a700f41aa923f025e33040698c20825f0d5401e923f00e201dc3d284e3181e1994be397cb2d56061422c96ad190e0b444c78579196d01de01e83550e6e01da08fc5f125a633ca03bc07719aa2fdc33a8d050dea0afc5cc82c70c96092c704912480ef5fa491f807719822f841cc82bf0e4222cc457884923de3b3cbc98c9b0af2337203bd7e92fbe01da069c36f025d01de2568b6c807b0d5439b807100ee034c08f827d05ba5ab48d8835b19862e140c2845b0caa00f466f8667058200ec2648579193909f616e96ad030a46c41ad827d0a4e1d2445391b106b64f3213ec99b133a2dbc056c65509c60b049f988a5113a22a43d88849106a1d2c3c295490c4e187c496827d23d21a4411780ad0872479c0ed83c2823f01c430a883f05ba5ab40c291b106b60e8c5b2865527e6227441a915b05e2187c38c803d195e15e4b52915d18fd034e03880770746096c1aa80d32e5a0e2c448818525e25514168811f1846330c5c2845b0caa453401e88a512ee337c4038d0107e6) (ReplayFast.packedGroup 6 0x18a20e6d6a527d6073213bc5290a623f12131c27708b619c42c388ad116622bc3b0884923de09fc60b8263182509fe2b784e30ca2336213bcc092c7a32ca08ac2770229091e59c8b6716e6091c5be408d865202346688c1119122dbc1bc8cb884ef161c33887a504ed079e1958ee0822b2d4c5b18b3716ca116436285550266161478f4005807a15ec2be8071005e001410081e708b6045433885872d5609dc4369129191509de5ab91ed16e104562fc808d2eb209dc13f8115193909fe293973d107109de22d8b8516c2149c333834d1075079e038803d000a00bc2be857b04021c44389827703ce5664aca813d028205240a3808100fe01e4016802b09b652543098ec284ef3044661931b197108061008277052609fc8948c03192e091e2aa824722690a4e8948ca284ef2e34149827684032d9c6588cbb04020b042aa9553027a42ca0f3c2950cca0b7c0f38c7f17fa16140998fa483cf0b0420980af181604cc0f342df995e209463e429596a62d8c2098b64852719c45ac8b7d08aa368c8f0427f99ae32348ef91af23c109de59c8b5909f22dcc5be84c90da204cc2834201981a2d9c13b8cb102660b040f3cf7f08ae3a6208ad1df100220142c187c11372308a046c5f92eb2023408a85270b0620e440087c11372301a08ac479184502364fe8b3f170a2d8427c81330992141a017c071007a001408a802f0afa15ec2cb859b2d4a5654195825306de0dcc59a89be805f166cb8f82c70656023475e832b005e0afc83a901b03463faa046c1250afa15ec0464141817a517c05f413d858e182c0a041158e1e00f2046c5f90b9d00be9fb85850b0e2f0a002c03d00e200fc1c082dd0afa46c4b3482c7000a5f449ed93af0af607240de94591272135c729886b13990016038803d007e04541c091b1000a15ec038803d0b3606441c091b1058e0b742be9669127248f413f83431d12553484b902328a21c342cb8f0500d63a0c149802f03920802017c16100d601fc040849b1daa12f4046813d214200bc0f382030842184c2ea8dc31da21d4c3a187650f3e032c10b8f188527064416e867307321c7445987b10f760a5416f80c103920a4c124919a85bf0584035807f0102126c25e808d027a428410186131b863b448f3981905235a4c27c427f9d7a21ac4974201a336551431b863f027a12ea002c2c705ba0e042be966929460d5c1a9857b0e1a165c2cd86370c7e09841c68f370976433409e81430402001413ecfdb034606bc750420185820afc730828116420a44592413d84aa01fc0bc813d061a00c41048417285504561c091b1156a0b1c16e857d2cd20454be893db275e15ec8b681c9127206f44a38a9928b2080474484d709aa465c72941158af604941c091b1156a15f43d68b7b015e0dcc897403f807a01c408a827f007e45b41788efd07f20bc413e82de807f15f408a857b05e200fc55a82c707d60fcc1fcc1bb031e06f4aa285991e6e51644e584cf244d0fce2bd803f07e60fae72995751d110d0e730858505010ca65c68c2919461a34673427f86b601c401e811505e20fac13f81d906563aac19490da85bf0764178857d007e0b7c2bd959885bf3d6c755832884ff01c401e857d007e09fc1a4834305be3f4a13fc071007a0bc4163827f0dfa15f401f8fd32abe3bd41958e292aa6168c38984b0807f3db433c803e87d701c41f5803c87e756642f443eb822a0bc455a82c70d1d09fe1a2832b0631094e76c953b204d06de0e8955f2199045613f857d0dfa1b943878115297251d4b5280bf2cd24fac40981cf00f21aa4a5e41158e1e0bc4195857d042a199408a8253049218dc31f83ea822b0b1c08a81b70652209483f8b2106e65cba194c1150b0a06da13fc67906560bc41638329049218fc387821504fe0fae38e88b30f760e6433985970982030415f829286530bc4163832b0cf215f47b6870f042a094c13fc115036e16142cd8ebc84fb0dbc1b9888304ad094e163825284af0dcc48e84f884a715ec2cd93ed057e3a2210ac2c706562ad409290750af634720dbcb272cda2e7208acb292cda2e7a056c12519cd00fe9f594b928ea5a9401f85a2807b01c401e803b0e2e0e9cb21948901de0bc416380ad257e049408a8be917c22fcc5eb8b2f09c617dc33191e910e621c48e0884723de15e42ec86ef177e14a49614115836e04541ca821520ee4db4834424f8bee07a61ca9150822b1bd41738d03172a027433483730c96092c1ca812f20ee42146fe909921361f943f182fd26da0bfc295886924ca211c82c90691efa0c8422f845d123604540f441b79a1a1ed45c540ad80e200f401d867d074e0bc4a44849b06ee06dc4bc825706ee2cb400c895317be1954160887d015a229445481850f621d2c24283c3049248620dbc1b717ce067459441b786ee094c13e8b8881df00ec01e8071065603bc0db838b05e24afc1638ba106de41d20dbc3a706560a0c95f82c71f0503be01d803d00e254ac35783a7305a0614b2194890e2e126c1bb812507160bc41a883290c8e03bc1279363114a228c44e88a7100e211c41a878b036e09fc0ce8b2084ff552434b9518836f1ab43518b2d177a06dc5ea424f858e0cac730907481df0ddc1f580ef049e094e9e688a510925c12127d56f180903be1bb865308b244dc45288a3113a229c454880710be)))) (q (q (ReplayFast.packedGroup 6 0x401224ec49d209d187eaf7861e87ab0cac745427d84fa0f52311d5b11a4e36fc0d88d688a67565428344e7a1ba14cc2738f7087e70fcc789461fa08a3e640cf9006811b02346f381af03463aa230bc61701b517666e48da90342350a2e7cacf06b1100e4e4819100610fe6a7d86ec848f015c637415984560562002c32b000903fe07f9734804f091c1fc40058bb2009c0028525080615ecacc861f037206ec27285990b9d187e01385d9080615ecacc8201080617642be93ea8807100c01385d90af65654232857d2d49173e86d8f891f823ccc77090d7111e128c04480eb22a9100e2e780270bb2100c2fc45cf804e173a30cc31d20dd185e30b97eb1fd1185e0d181af1d5d17e68198ffb03423b822f6c5cf26ee119623290328bb30e2c2498027218d173e95490328aff4d44283403f8b1e00fc422456f9f1a3b940d590388a6740f40d38fe88a0f0dec7ab8ec103623dc2273c1a31ebd081e1038d1489ab432c6db44cf9ea23ed2147cedb213a41ac1478f2a899b42ac79590a50a8a3fc225ccf4b033e3ea2256cfab03423a7224ed01103423be2201c1410afe12721a6c34d080512760a4814700f25a3a243c4870799117e2398e5484a7094c85d845e869b13ac1a6426184c23dca24cc397072a000c5da4247848e06b483e445f88be409a23ccec91eee06ac80c445d8dfa5daa1ebc4371c2d0eceae38c5486530d4c6ad89c885431a8c353854a8533128ca0e42578cba5a9210ac53d2515081e1038e9303423d62103c1ab033e3aa20f8c8310ea6157c02380431e3906de2688437097104ee7fc8dd92055023681d845d200100de3e78c50805f5d841508498804f0234195955f005e1cdc2bd870b0e1a1c3c2cb84ad006e166c9ef96a5017a02fc22b81d30052009c03e807b292a184c09d83a3023e40246d8413b817e01ec05e8027040e0e3422b832b20122fb458e849d04ae4072046c4ad006e166c9ef813a806f12b401780050b361cdc2bd85930b2e1c3c386870b036e00dc02681552abe433404681c7038a0644aa28bd3005e1cdc86695450322144c002832b03e259948cc92f1058e44020f8d5450bda1cdc497832b082a5abc10682150832182475f902d0532128c0f88bed1e1e3bfc4448f1485330e5c2e74215a3320f5c31f8350806f00140db832b005e1cdc385870d0e1e165c2c9857b0b3612b42a49665053256541a697d527da05240e7841729465c7c371838d04c2182c0f7807902c25abc10680dd0c1200dc24d86d51d060cac0178737042a095c19484791e7a3ad48f34299805e1cdc2c980050a9201440db832b0e1a1c3c37c859b219a063c0c88d2f05320e8c1d943d1a98a320a1d9c32b058e3a2458e836f04a50a662a480510bda0754aa2803107a20a641d98e88836f00bc39b870f0af6166c0db955f219a071c2f6969b072e04920dbc02f0b2600142a487370af6166c2669595069a05240a381b7039e1b8c040802d285e107a266c32b023e00bc39b870f0b36094a256c02f095912e62188439221512c62518f3e87d70fac81d44ad8afa1cda255c39724ce472a24ec1251839124e448926288f310dc21890e0811b023480589b288c357646df445f93563d8a22ec1a11dcd091e7a981a31ec502367c682470119105e20b8ff5034606bc75344179dca3ffc0d0808c87d73e3c0d58ee686530ca4836424783563b92017c735000a1b84017952b0b360e1c123834d0cfa597c2cb85811f7207247ef4247800a00bc370952b070e597c2cd92112abe071c4b285971f3904565eb8057176503be275980b2e7d00be39a802f048e0014ba5871701de0fac33b976502290fae38b81251836258c60c402f8e6a001427585612e7e1b84908955f048e166c2bc802f038e522439991a30cc2148c35e86d90c120cac9db8c2b2c9a3b7c818402f848e166c1f583a7070e0cac01783f8848f1cd41234403aabe554c2a542478716091a200c4370ea9091e1b78005048e10040e381c52abe0cac2cd87170a4a164c2cb8f67024a40b45ee84370abe430c796882d09465bb2200c2472abe0cac2cd83eb074e0e1c1b783f99fe63e040cf902687e73c040cf8f0c87d7166c00286e129121ccc0e986371c0e25941c385930b2e0d648cc86a90d72468c29194a70b01091e2cd80050dc2484412383a70e520e1c1a683eb07e6025460a86e125f6152a1f9c6e1069a0dbc1c3832b04a50fae0e78e0712c90d360a4814727e2502a123c59b000a5d2c37094892f0201f42c9977884275514a4b411f86c22cca08ac02f024a306c4058bf881df04945cd400584260014077811f00e200f41239481074e06442be857b0229047e1098005048e52046ba85950656047a1a1c24f1005098e879852d1f8d091e82680708427001439a80ee84033e247fd81a51dc104f60b894bc823f0b1c86c90db1f82420c2958280822b047c2d1930b29e63e2a046c70f207100fe3b39644805f0d841bb8bfa800b084c01780050afa15ec01f916d011a08fc01f802f027a15ec2be8665040204541238c0b22523002123d6ab104a116c5fe4115822a091a09ec36f005e00142bd857d22da08fc01f8201022a098c0998f952aea04f4acc8e528653068476540d38cde034a178c2d50726542ca3d42df96fa02bc64b4295a1da4482149d5c7186900f6038803d074e1cd4b21427f8cd2) (q (ReplayFast.packedGroup 6 0x20c69e817103ca07047b0410d8b3622b2041c00b26ee06da005c6b50d56152c319872b04ce1f3c00086b70b6216cc095829f102610946c5800b069e1ae46af8d4d1a9600ec08884ff29c9002e84f800107b2360465740078f9e020c005810d02de001c40f820d043a001c40f8015010e557c35b85af0b6a07c438c830d2cb205e20f8c7cf000e207c0f8820c843b384c0f8c63b0d6e0a1c1a88f84800f573427b8015000218e431d86b70b5e16c40d48357014a07c430498331c9a37447c28e371a6e200400341f18352573427b955f0d6e16bc2da821d0e320c34bd7965903e1087631d86b706ae06a4ab695af1f0a09ba0bcd5a302f1083600083d91c6e34dcc2b8d59227a38fa0f8c8832b46000473680071a8d05e66e68e6d1cf624146b1410d801637c4041800107b21aac35a85af0b6216cc354854b02de083472d8813084a362c0868a4514a629b4c22834f07b60f7c6af8d5d26a63582086c16f0106002c106957f021a384cc1986b70d4a0904a0c410d8b6616c435a86ab0a96396c409842500020f642288d8b0d52574472d810d0b6a16cc08d8031010e1f3c00083d90b5e55b40bc9097232e3c944e384f7044a07c2106c6a90c761adc1ab8f85101505be444800b8106002c10695cd02de557c2bc821d2b6e575210ec0150126204cae881190d561ad42d885b3017e01f420f85472fad0836005956701061ad4355854b0d6e18ec1ab85b10b6652e440981cf084a362c54a89e115fe2b2434781891b4107267c28e468347373c72381a31b5d04e62bc94aa8017020c31d86b70b5e16c42da909f027234f41d883570b0211b400586092c260c4cafc95ed144e286c58085b8801734f41d895d1109e34f43e780012b5e537400595a31cea37346bf860d1b5906de2d785b10c1238c209cc13926ee020cae880830272072435b8095036e21b418941c9a80257420dbd413017104e604186ab0d6a1adc2d885b3076204ac14f854b1026073c212882c8107168c0418139036e1ce431d80150c7202946f58f60836f168c09c8083043a37c41ad858109ee06dc46285b10b5e1824c3588830ed60ae435586330e6e3d149e6873311520e3494641b78d521f3c00082ff036e07246e68e6d1b5a5fdc6a341c9ab4617643728d9d1c2e619c6c141b78d6a1aac2a586a90026000401c85b10b66376cb4387e12b0e362c3a187550eee37246c88d311b5104e644480838b4604e4ab3808308ae4ab42bc95cd0391020e4488719041a1f8404180150126005404395cd09ee04640b7884f0f9e000401c86ab0b6216d49c6873702b6572c29282231aa607c43aa8dc88107083444887e1109e06dc2bc86ab0392020c7038736810711b435a86ab0a961aa43f0884f0f9e000401c86330d6e1ac42d886a509364b741e980832b0211843a191e71b3a1ddc6e38d8f1cd2505c69841c98d6a1aac2a585b10b661b2a0dbc6b50d56152c35487cf000200e42d885b327be1e1c40981cf09ee1094ac38d8b0eaa2b9c1a78d5e8273168c35b813930664ddc1c5866f119904e684f85a3027207242c0846d1a7a0e2431d86b706b2213c3da909f0f9e000401c86ab0b5e16c42da86090e6e0e9c9d582232bb61b546a9806710360ac400083d91af21cc439e84a3036d07262d181c9043b1aac31990550e661cda0e4c8cd0b4504e62d185b511a204e435a86ab1a7a152c2da88d1213e18cc2d785b10c121cdc399935f068a07247428071043a09c423082b082732334ad785af0b6218246e8940f01060cac17394b90b6216bc30495af109e1ed484f87cf000200e41ec86ab0d6a16cc4098d53083e1d3c2a3959f1ad61db4beb895d021e04e46d448cd8d6e1ad4355909f0b6216cc095854b053e1b2e0e78813084a362c57986cb02492316120941e917738a417fc2ff071522266f88888915b38a4448c2ff28262fd2444d09f0b0116e60008dd70b72390a441ce2504563782343c86d0d0d20de00085af106d08362d785b506120832343c00107b216bc3434771861639f2306c4ff0ee10ee67058dcf0772391a137c001007238ec6d088011a6e375c6fb8de5086609bc023860c90ff29fc1b18a3890db00041ec862d0b6a08f49cd48658d6e0c4c6bd484f81a2371c07b8db6906f238446983df119920b66c589e0901700041ec8dbf30ae34dc0a88da0900336fc0b68e3a8ec3377c4c28dee89ab38ec721893d1ae50ac6319863b0562393c3da87cf000200e426a85c30ec228323f0cdf3045a374a354cde90d511c6638c8e208f9f000421884331cd11ed6aef95e289ab000401c8e4f09aa354caef85c28f4f16c4532957328111d8600083d910c91cf66e595ab1af91ce69c68d2f24f915162968544827313fc09c47319a9e35440cf8d4a8e4318b4352857b2b511c660b68dba8dcb372c6d581a11a891b2e2d985b11026109457386b9869e1e846b041f19aa6000401c80d103e21d543b28e731cd258946af46a99b92059c6c14461808e01146c243b1a1c6570c6cb81a71ad106a6aec84611a4e06a46cb436786ce0ec234ec01f00d6050a34dcecb1d651a3e1b3837f15a11a360d181af1d591a1ec30984309f119d6733884e8cdf399ca0783108cdb01bc70c465d87123d8416e96ad207d19463bb822684c30e247b0963b04c1060e1888183040a58da30cc6191f8118a67cb9043033e) (ReplayFast.packedGroup 6 0x4d744e940a18b020b0c58682c315c20ac40508b0509d61b84b9f921107fe4e3429186bd04aa055416c8b17266e52240b7851b217e4d7c09d40a189c60284aa4910f030a2b4490a8ab308d217c419f86012d7a2c4c91e9464814320e4423883b10921ec42718649019a246c5688b130db2028455998191539028633f93ab074a485435686df0a462c5c08d8279032a0ae405042d98a420a5a142c6691092217c32485a90bee176c13c82850f650b0e16182b10df61afc1bb97b111461f04423891b0dd60df416c9519161217c455d8aff16161b64a32953705f64a9a16cc6bf2f62228c423893b12361bac1e98acb161217c458594652d7a1b7c9d5923c85871afcbd888a511462274454880710be499442388350e96168c39b82c309d61b84b9f921107fe052c9c68297254e095436c82d9156e599c56e42d9876a1afcaa4869f0dd617c458883232d790b0e35f97b111521d2c44e88351146211c93288a510be0c9c56c8377058606140c48ac3242a1cb455242c38a4e2b5427188f30f0a15c4229951307fe0a5c56f9489071a1bb437583bb0aae1564295860705860afc16c43278d7e5ec4454874b1146211c452880709ee0c9c1e983b5831206141da838d072a5224558921510050ed61bb86bf0dd60eec1de868907690c9e22c86bf2f62227441a88a3108e499445288072a921e1434f84e907a62c0ca44838d0dda0c84193927287a71afc1dcd51d2f610ed60d087d887632b8422c86650dc64cdc2a38aef02de0ffc2c394e922a50df6169980f2cce17c417787d516110bc658d866505e10d7656c8ad50d7e48221a7d17f062729e4526882514e10c065438a4f14e629ec9628749114e21f450142ff87262b2a178cb0d160a209457042b18e6e168a14fd5c714650a5e33197cc850f049457d4271824a2b1a137c12514cd09b63df8a6884cf2a1c52786c714b909665608afd16360df409982d30c8e1742111c12515f108763718259083253f2039d3df00e6074a108c68908dd08364ef89e9223a27aa0f8c4571fa5072600082c704b60a5c7b041b7858e4afc86041a9824a283451988b914cd068e45c8a1482df2bbc2648ae082ab0ddc84a4139917228c2095c12514d104360928afc821700042ae40d186ba0bc205cc67306010266072821081070264243407fac6a3ef200ac51303a5004e025826c801710b46d940018016165400580010b3657c43368051009e01342d88012801700040358069003a01b4037800b0af615f434e80b9106e188c79d8d21000a0e04350400b800219b4028804f009a1aac35a85b12f2a002c2c885970027362c307400b8c660004025863900a2131435a86ab2f2a19b402685af0b62002c2c98d8b135226bc4c585f51b25002e3198001009618e402884c50d6a1aacbca806b003e01bc39585a30ad6510c2bc8d652b760d3c79d803b119d001e085844b0e4500060038015089a165c2c8800b0b3201fc31686a50e2a00042d785b10b6a373c73c8e471cfe0344219816d1c52004c7a2956d110e0dc41ba876080ff002c00380150b2e04e200ac0070016165c2cc83b90b2e22ec3908e288017001c2c8909f0b2e002a003c0010b5e16c40038593002a37c403f808330ba043473f40838b26165404183b8821b39bc6a48473194901fe00a80070b261654c1585ba802b18cc00385930b2a18e435b85af0b6a01fc08685152c724fc400a961302060c34bee85632fa6068c095410d800e164c714800700fe04342d785b52c261adc1898f6a821b01fc00385930b2a0ee203fc0070b2601fc041d4571c5101fe35b801508ae15f433a838a802b164c0db400b80020f646c0800b2f85004e1da8e50801716bc2d895e0800f1aac31986b50c5a1a94003857b0afa002c2cd93eb0e2a1cac041860b1c46004c0a495cd0702152c11f85ba802718b4352871527d618cc355872b0106182c711800107b21ad42d885b3002606e424481bb097e152c11f88131486109472c9844802718cc355872b04ce4fac31d86b7002605c400a81b71c46318c25f8359148628cc1c988d6802b05c49f5863b0d6e020c7118c63037e0d644e7815500e1004e35586a527d61ad435b86b1141618b4352871527d60054041400b800e15ec00083d90d6e16bc31685b10b6a002c2d187350e1e1824133810d2b9a004ca289595212e01fc9cd830c8027004c2d885af0c1206a4ad18e751b9a39ec6ca8dad0a5651e2086c5b10b5e1824000862309aa568c73a8dcd1cda35fc6a38e7b01a20ed427f8473266a1e9a00ac10d002a0e0a086c6b7014b399cb5c40158d6e226c163400b8afa15ec00083d90d6e18b42da87872d4a02fc03e807b28724e6c005870f2cd20ec443284d4801738a4a0280be800f001c005816f021a240400a86390c7602940bcc1bf271905be003859b021a22ec0b78e5b0b6616c435a86ab0a96204c2128d8b0c661cac133863b0d6e16bc0e483511a5e0e3435c891d197905be003859b021a22ec31d86b706ae072209cc8c51c5104360058888810716bc2d88e290c121a1a005c63b01061adc0058d3d06ae001c2cd81c88017020c00381010c66166c355872b0d6a18ec35b854b0016559c0868351032e34a401d8813025504366ff8e288017001c2cd810d001504ae31986ab0e561dc2086c177020204e49f54083800e04042cd863b021a))) (q (ReplayFast.packedGroup 6 0x1de5398a87149e246453d40738e8a4dcc1934031890e27aa013c58100020ac437d80a10a3e143428e8027000a168c01886e12e7e2694041921112a20f2c3738729038e30c403980970b920e247e780be80e700044a880de8063001428f8071007a0b741d380730062074c1a9865d280a3a2a018c001000a01c41d3850d00e6254436f851f05ba1c9401e83d9030a063c0c883cd014e0d6c1a4845d0c86197c1f685c9006207cc1078077007a0c9203bd3cd114a228c44e880710be212441a803d00ee048c094891113da3262094ccbf0d7e546a091c03d09c6149caa482fa814f063c29a895507d2084c11e851a804f028428e850d0a3e0ac401386e10b4648440418001014e2694091815700f204a405f80de82530d0405f8964814f0d2c0cb4083a912597c0774027804e0ac42d180a10a3e0f64094808329124054053408380024c9c0cb86fb0e4e1ca41d581410bde5d4c1528449263a1704320808301bd050680a83d9014f0504053815502bf2c34568890f0ab105569e683590ab905060cb80de8253065c28e850d0a3e40540949489249a12f4060838907e504a60cb8f9d12ca0e1c00086fb0e4e0eac35d821b18e630c41e59512804f0ac42d180a10a3a143428f812902824854172802702de5b3c314414181420ac428f850d0a3a168c094834b291205045868b0515de160c2ab41418b460d2ca44924d02be596c1ec867d2ad6544c25e81410d5e18bc31f8b0d15c22c1458b833f0dea192423484e30b5236e455989a71626033c55f83f123f6060ca4282ae8253000437d83d902520b9401394890aba0724053821112a205549e68359914a227440388350c8e13549e3852715b1084637d86af0e4a0d64318810a83933a440e482dd07a907264b2982d06b21004318863f03920844267402780021c9c77489510656009a172c0010df619f41ae87271dd21aecb3d896505ca4f7c78d435d8cfa5224242924d0c7e544a094c3d9030a04a41a594890aba191c1ae84d50b0615a226ac3d315d90d7626a835c8697000437d8727069504a600081850df619f40a082e5025245ec393924d2a26114c31f835106b64f3444e88350aba1e142b4c3d3160515761e98b0a8ab32c1457780c5162d155e5868b1702de2c14577845b103114860c4856884a70cac01396a504a5146e1f682088a2759a44b24479a2320bc2200c9a122810fae2b783eb08f208a42004147828e0524016808107e913a605783d3172d135622c86530ae620ec3a48807114e4f1c59d9136898b09441258a8c87e725949ef83f2897f24ec51b4489927628fa230c9eb064e1184243c9e10b0a278a230c653072e3eca193c327148d100e65196f918850fa6aa2840286fb0df4a1686ed0bfa1d521bec5ff0dd50d5619081fb0dd90a161bb8f228283596c758413b89ce050406d40a18142160414282b10276293453c835514e213ac370974b2422285c0a58395049e2a0c99b948914b60e9c61f8a3d10e60b5c3e54355949a116409f8261947a0736a938a00827f138c37a83a729122a0c2d486630bee04fc4d38a2a827f1bd416e8a0123d25b0c438824923de0df209dc001056202841428581000a095409f813b09d61b84ba592a7134a48444a882f905ea09840e68c410b7e2efa0e6d74b039a132482441cd989e16fc5e5413b800a01c401e83a705ba073409d8185064b0c946508cc922522e2a192c03d00e20e9c7aa9489064a326c643882919510c96192867f06aa2e548948cd286ab116433185f706aa0adc8948b8286ab33045b690210f090c9637a8b4b064a2fcc5ca839507d10c9616392bf0bee0d542648f91215e0c5ea0a92f8858732b46548ced177d0a16050858105860ac414284eb0dc25d2cb9f921107fe052c35f97b1114a217c14b83170649112e51788b914110c96b9f83ff0d7e5ec4452885f052e228c42392652e961b840d194890cee0e34375937d0649068e0d18802862f0e9ca958317291229643638a4a850b0a141e98a770dbe19dcae582cb1422242451b4285850a112c522893b145d112e2258451864628d436f88b92b96283a225c6bf2f62229442f84e325a24b3c1da844b089b248c518444b8cfa0f6c36f94892eba0e3435f84250b7a24244f844259246281a1edc92310050ed66538529052d0a1635f97b11146211c1d39489050a54645254285874e522435f97b1113a20d4452845906464b3c3c28185242a2f940e883172a9a0a142918a590d4655aa1bed33b0f090c9e527913f14890c8e1e98a6e858700040508581000a095416182b100ee13ac370974b134a48444a882610d7e5ec4452884906460c9c61d88b917750c9e7308ece8647312445c8bc480ef01c401e83a729121afcbd888a5100e217c1918c8100ee325a191c3230992477c2b38b8886470f4c66342c3800216040508005027e095415886bf2f622294451885f24ca0b0c27586e12e7e2694908895107fe0b440a5829706420e34a44838f10050b0e35f97b1113a20d4452884910be00143238071007a0e9c16e94890276061416182fb08b654b42b982e319310bee642971316a50b0e35f97b1113a20d422c8785058504ee1d3948902750b0e35f97b1114a201c1e98cbf23be2e02130c67d2ad631cc0e584c0827748541a981d32e5a584431f8260814302844f482b10d7e0f4c4f39489071a) (q (ReplayFast.packedGroup 6 0x12a203bc4c72ffa04a2039c0db004e01cc2c084d3061601dc33281412fbe04fa03bca6912d62972039c0db004e131c2bc807700e6161433286bf223e27e203bc4c7149e29cc4f58301061601dc35f8185133e286416d8488814f1bf452886c9272a4d3445180a72a36096c52c867b03390506528978d14a504a652785671509036e01380db025215e426981411e8633d41cd979918b5050601381290922134c245857901b6165c2638141000a06dc0c2830505e2161c65b83970d86536cb3a826b199d0c166798cd52d461b0c41c8847060906de00282dd2d5a06da182c91b0dd609ac68b42f1a0a23da477d90db0342425c809414182462c6a094c0db004e131c2c0814105e200ec7a18397025233d42c3845b0ce25fd445988b1115e203c93291ef094e4ac41ff869f0a920bee0a5832082530e5c01d97fd0cca3f648e98459116222bc932884723de1f4c09481850312253c89c814b274904a62ba8697025244e2178c14101b6009c2cb8197163608541cb82e5875e401a10ac18915a100060008214827b000409e42d1800218f2161c00107ed0ade00094bc856300047f342af80025b42152c0012f890a8e00089a481870004061428780020e7a138c001258109be000921684c300044a840978002025a11ec0012c65088e00082a2843b0004182414580020512108c0010a8507ce00093c083bb0004a5d41c9800252fa0dac00127c5067600086408307000435d41418b02036c01385970282060c002803b106614940da84c70cca06742c38c8719a6192499585f7298506d62c0803b000a20cc26384d7245a22cc42481a9036a32a42fb82c2836b1924ba29105302506a63ed983d238d0676332858109ee4144893871b02da22c4457884723de07740ce81a127f63bea0cec5730ae2116434b8ca912fe260c1be41838282160406d8027098e06740d484eb15de0ec42c3818283532c143d28aee833b05042c080db004e131c17897fd0cca2b8419f86490d1606d443741838cca2b8419f864911e105062c080db004e32b40a08005007620cc68c818319aa44a45cc4183898e192433185f7049e1a2c5fb88730746470443041419636036e7cd80270282124426985790b2e060c9bc80db0d7e1c1444e883528225a8c01b41838922120424584c7030600eca6a88a5114622744248847106a067206dc18511de17e4af980da833b1afc00282dd04aa191cba2819d0352199cb518691030a5ab455a41a98dd6246c2f896fb19a106765ec8cb90dd60e8c2eb88550cce54642f8821d19e1060e26386bf15e2199c88f8a9e82833e6c01384c702824de49e688a5113a201c8b184030fb202bc1c241418282160401384c7000a00ec4198377279a228c42386bf030654646554183a79a229440384e90fb105067cd814082af1afc5e3415586ee11e20a0c027098e5354452880715c61f640578a9e822b37ec2a44027822a009c2bc82b10e2e050413785a282830ac438b8115004e15e40aa81410b4604940ab416f90be212417141578e2e06a41d4948902ad05060138579022a0ac438b814082ab0ac438b8115004e15e40aa83a70b46522409281578d7e0ee453241558e2e15e40a0ce9f0b4504fec188a52822b009c2bc82b10e2e045409f85a302aa1c5c0928af518aa01c445c974b17a104fe08a82b10e2e009c2bc813f0b4605040aac12519c905061d3948906ee4f3445188470d7e1c5c092951919c504fe08a82b10e2e009c2bc85a3024a2bd208ac2b10e2e009c2bc813f02aa050403885a32e96045409285bf18b505560a083a70b461c5c092948916f233bc325824f17ae415cba5867f196e0adc66e41418e2e0a1c2d1413f85621c5c0138579027e050403885a32e9604949ca889d1152458c3a583772df23fba0a0c13f05621c5c0138579202a168c9e68271114622740c486bf108e20d48b18339071a5224a8c8222827f00041588717004e15e40a08005074e095416e85a3291204fc37096192cbe02844c689a5030a0d6c26e93cd113a20d42ba845b024a132a09fc717007a049409f94d5113a20d42938b71033a336a0a0c2b1004e15e42d186bf0e2e04940a086df0cee52249d5838d155216f4549414187a62be209fc3d31969048e091914515dd04a61b0833882472becbc98aee81bf54c457a40a184aa0b742e74083a73a342a013c58100020ac401380a107b2147c286851d01be1b844d280832e7e4844168838d07fe052c0918a4d14f211647f083210f9a201c42f8477052e431499b8a828247191c35f87010f96228a06fc0a10a3a1434158802701be048c13084511d8e12fc2718129124628ba094c6bf09c64b3c22686bf25aa229445184e325a219f442f86bf076a0f6c36f948922f6572c1c682d1084a22043128fdc824727a44f084bf09c6248c4ec40df8142147428682b1004e037c0918a4d14f229c422c813e82470e9ca4483d902461afcbd888a5113a201c41a8323025224442938a4682530f4c52c4123874e5224926952b06ba544c357818508a618fc1a8835b279a227441a83230f0a0f4c53b40df82524c9c09180df149a29e45388a5b218a2a0c22a850e824719dc0914129825210f41e584210dce1b7ca4496ff27560e347fb41298cfa048c06f89e882471b7c8bd97530bde4eac9c040df87a6279a053c39d074101ce03988af09dd) (ReplayFast.packedGroup 6 0x5a0a16dd6a315aa4cf490e964315be2a941c694c084ef1cd422c80af0cae09dc2d184c708f64f64402427788b21bd499e921d157a0efc550425789c21bd409d8a8f15161b4412b88392d3e061499e921d12962a6c544838d21a5095e9ec8a8a83cf1cd456b8a93015e44a4572867d1eda079a103d1eb2cb6525203ac0270af601d486a8257032e15f42bd82770b2e1c3c06f820707260d840c483af1ff9081e5618ac708265e643618ac9158a081c1ff841b05b2200a13bc2570afa09dc56d8acb12622a5a13bc57b0afa095c13b819704d615f456184590b46131caf786652f3a47546998acc84cf1924133427795ae2b1c4988a9284d70e4c0c482e484af27ac2be857b0339081e2a484bd271a52e4866419d95c6020e5878afd15a611ac54f4075804e15f42bd8083033a1c2c386812b0e1e276c4ef89e30cca104cbcc89e113ba277cb3d89d305824acc4f291870a9246649c68075292a47ac9a7407580ea2554102940e833b020c01382070339094e4f9966d1439081e2bd813b13a659b44eb419d804e15ec09d826d0107009c2be857b010606743d68863151d06762be8ae30af615f409d8ab72cda2a3a09dc3812cf605ca041c0270afa15ec0ce80830b2e04ec4318a9682771c3c386870b027507ce300896682771164b3d86652d5604ec0f98fa70b0e081c16082532b2a1e1c0a4860b04f9081e5458a91152a04cc10384f912d24b5cb724207acf65abca4a9187028e47ac8cc851283e72ae4b3582068277116433296ab05ba421c09d81f31f4e161c12b8373015e0b0476682c70c16096c1ab95b728a2255212bd08715222a542a484112cca106c8c38b111de613e44a38eeb0d1a411a0f9d08715262bcc1b980af225215247738ee51d362b948c3843703f6251c752413b85ba4e344aa93010a25020e0ce80270afa15ec041813b07022aecb368a96827759ec0b981f302765a9429941f386de0dcc59c4083833a009c2bd81f306b61c4c1c08711040e138422c857d0af6192433285a3098e51d412b808304cf02bc4c8887908f5020e04184f884af116468f883b0aea5efc47742078c3a2a4a0f9c57d0af659ec0b985a300e656540774173a2da05ca0d1c4e704ae141a0cec0270af60434587857d0b4606740d183810f7d068e8b680ef2eea2c520cec57b15f905ce4a393da81df51d430b408387be212a039c57f09cd009e0138073010605cc2cb9481267a099c077819d04c62d2c10381a2820b285c5078a0729d6607450840ef804e165c039933d010605cc13380710dc25fe4077857909b21244bbc81c7220d03be2cb817300e2001412a97f90dc24cf413386fb0b0213ac07781f324225cfc17c81c7087e041430b4267a902131c26992c7007a067413186bf133e112a131c24f1505026e04d930a82e7165ca4083a71dee4134b21819126163dbc7c5817327960c62041c083004e165c039933d098e27a44f386630c8e17dc4509394840f0afc2fb8d24836f27a44f3896313a9067650b83d31429057e52f8057146905061038141112d05567e1827704c504fe568805715f504a61e98802810704fc03980270106165c0ce815f092204a40aa415f8b2e4cf409481b725b6057a0dbcb0d15c22acc5688b17202a2d2c324893e82534cf4094419d8b2e4cf40cb8129a43a2acc1278b168107009c2cb80730106065c094849102ab0e2430b41298b2e04a48c24083804e165c041807282531b8409441418a5614a425c8fae827f01cc0138597258e134c0948b0d2c864b1c99e813f074a2b84582902f15a104fe5708b0515660cfc2344129a67a157499e84c7010604a4581856715b104a627183d31006033456f4083a67a487426386bf0c8e433cbd888a510921b74348407380e6020c53c8129010601cc0138597027e15e42488ce50d8634440028f47072e06dc48e9675031e06442b68d08827f04fc0418073004e131c6888ca1199219c48e588b3100e457c5c5413f8252020c03980270b02135c01d97fd1a223d1c68681a90bee33b45f4412980e6020c58640db9fa657cc30b40a78f422ba2041c073004e165c26380a701b615e4245808314c229ec3238665272a229444e8849225a1a44c0991d50be217dc3008a7714ea1b8c9ce834d076e3852041c0270b2e01cc06d85790922122c041832b08ca56542fc408389a6131c35f8bc71996191c33397b1114a212434585f10c02020a06dc0db00e6055c53d40db82ae16040538073004e131c65186bf0ace4b5468788a52ffa201c8b98cca814f01cc01380a70af2134c06d8a6b14c229ec52a86470d92284a06dc03b1f362c3a053c073014e036c3328397069e0dd44fd40db814e01cc53d40a7814e00ec0aa40a780762c3c039c0db00e62a1c01380a70af2134c533979914b5029e0138665025214942cb84c70b0229347f084f708b204fc52d858709de22cc403914f014e11ea09fc665098e5ff454185f70d1621cc43791c1225a5f944f691d50e3a0ffc10789e9071a23f450b412994e20c4c3d284d314b5029e828912701da10cc5c3407381b6009c26380730af2134c240848f0252199409f93430b0e1d6c0538a30827f60c4528412994d22974364866700ef447c501407380e6036c013858102ae13ac2638a4f08b201dc52e866702521b8c35f854704ce5ec488f83ff114a201c40787d912da))))) (q (q (q (ReplayFast.packedGroup 6 0x20844238b150cb65c8a046c3970dfe45f41064081871e28fa03ec22f20c501d66fc80a71bf21e842c28ae680bf0d0c5d9402985aa37b2013c02700ea00a402b87350af615f402f8a610b46026c638405f8e6a168c99e94810df2001412a807d28ea01c437097f9258e0b1ca79808d047a398423740578052009c2be857b00ae29ec3328a61148e1b0c1cb979d2cea0fe453a85f10bee155432c86d314ee4cbc5354057805201d4013857d0af6017c11f80570e1a165c38780ad01a6001412a86f90102035c2a88681242612f463996650422369c4a79497054a046c12e9433061d034e1d6839703a20b1c73096a5210a48e480f4057804e00a402f857d0af6168c02b824701be0d6cae389428103539cae38c3b22522d2202fc075000a00a4013857d0af61be41c091b101a61c342cb9087058e017c7308e8904fa03bcae6909728a2064407f89391d7a1a6c782808100f2058406e96c707fa48f476a8dc31d6e526c80d925b035e3b1479040ef89361494002908723620b1c7418e8904fa573484b945101fe24e42a48ebd0d3602040b089472d8e0ff491e858b0066097c6e18eb71086088c76a875280bf015c16380ad072e39848ea8e8904fa22c4096909710421a6c81b82de80af339c4318b72805301d4013802900be15f42bd87350b46026c39a948104ca4cf405c8057068502e61278a64813752041d38ef7209a590c0c7809b29e6056c7b7405f817200a401380ef0afa15ec332829f022a104c0af91ed0b0e3ae402f89310a11017e1cb86c32cea17c42fb805e822b571c51740ef817200a4013857b1e9902e60148075004e15f42bd80ef0e161c342cb870f025602e408a8a43143a199427086d12f320b4c1cb8b690956290448e8585029629240d18a44822b02e47cf81150d86054cbcc86c305a60e5cbc3966d13fe27d4b5a967482a727bc33282c12d660e5ca8394c5145217c49978a2681730b748d882650ce6054c52189f32d26093c36197992a0e02e45248a4b148217c410786790bd659949704153acd20b1c74186730dea116432496ab03a60e6438e88b3115e21248f781532d3e5e4c0c2835719fe092431b863f10d2219c2d38a5904ce29f20a9c1532d26093c2f88a63265e29920e9c673058e297c46c88d513f20a041cb80b90d86541c89d83f90456156c6da40ef805201d4013857d0af603bc0e98253149d074e077826d1f3e116433286490b46131c0e988071092347c23b89911099074e45991ca81df0e049d797d127b645b48d88643071a061449c82650b4607d426380ef149e536c52440ef81de1c7445988492e89054e0fe89f6822b104c511966d13f103be5348961150100a603a80270afa15ec37c800504aa00a439a85a3267a51d403e80710dc25fe496394f3047a3f4c046c333038e045203ec38112bd00a601480270afa15ec03e80ef0f5a218c04640ef804e15ec2be802900fa168ca9780df06b61874046d5c7168101f60148075000a009c2be857b0702421c8d8807d011a1c343d682c701de09f4085c2c11cad03be00291b1030a3e1c49c81f509c203bcbcc80ff128e084c1c681c70a920ffc63591d5116622bc3d8885f23de5f94b7e857506e6540207fc9390322063c12a8f49040a13c4b7f86e3285615240a995cd06622552077cf8717725e145ab408d80ea00140138381236215ec069407d992a2edcbc28b54805303bc03a808d004e15f42bd80ff0e1a165c3878125000a1be412581d1075a074c12a8787021602fc05e867b00fa01eca0280292daa16920e9d0cd082e5734264894f22ae09f416095c7168503fe11f857d0af6168ca3a800503a63f4cae68549129e03fc0e741d3a8ea131c22c818506665a7c41d880701be1c4c13f81d30c9e195c27c427f8db60c2417e846483a711dc23d83df015e13e2077c08d01de009a0e8c1d103a657349ef90cc81df15ec07795c710c62d1213bc2bf1a7d03be5bd81e718b9037e03980ef212e51443058e52811b01d40028255004e15f42bd82dd070246c406f80d30e1a165c092824b210e0d5c1a9808d058e18dc31f838d04fa1554bcc979d060e2c8c1408267a30e12ea125c1852d3e076e3a488b52459068e8c3854881bf01d40028027070246c416e845904aa1bd42be857b01a61c342cb81a3210e0d5c1a982c70a2609241c6827d2b9a2ad433280df0496474c2a48cff116650ac324886710d2169c67441a3800a0e048d881851272068c00291b104aa0b1c8438e83049648f41338373015e44ac764869b1d9a076c02383031d1a0faa133cb7b164a19241cb824f2d260afc5bb84f9288a0bda125c2c716e20a041b98898834711643c2883b0f62037c5ec981916f5037e33296aa81a70e049d793db03460b1c84b8e5280eb009c03a80d30147028c2bd80de8147028c2bd90d4814715f42bd80a31586015c56b40a38e6a15ec05184e1019a2a3422c87350b464cf426388030cc6099a051c459158e19240c483610146092c13f8aa884974b6c8178af283cf0b041b340d3804e01d439a825703ce09942bd813b13a6275c36e824b01a64cf44f342578e6a48720f3c7350af615f409d81e715ea2b6c54b8abb06f226e458487c30cb21b4c10387b1279e606455641e78af61cd42be813b03ce095c1b98277156e0b049ec87af0f721f8c41c82db030a4f3c55293d3072a) (q (ReplayFast.packedGroup 6 0x52e47858f2b0326128c04780c724f61d943b488310fba163c324866501663dfc01a816b0ea6157c36186072c9902ce0068fbb009a154c0138599216210dc70794b91e563fc485b84a3018e11b4b398025016205c446f938d2abe57340e0851f213a13346aa821102b502c60068fbb009a154c0138599216210dc85b80b1020252e479584a301663fc405bc0c708da02fa059c121012a06e40ca40b1801a3eec0268553004e05c405881bf271a49fc2f440b1801a3eec0268553004e3b5c795800f0bd2024609081b926b5003e0068fbb009a154c01390b70b3242c425184372b9a240428f8ff1214a11cc063400d8296084c812800d2162164485b90b30a56003c013804b003a068cb1389031dae01c40d78ef52125003e109800d2162164485990b70a56009c0d188da801b02c4859843701223cac0068213004e014434e90ab09ee14b4007927281630244795800d04264094b1c851502f642dc7f884a30ef61494298955921550246a5c804b001a084c76b80b101224302058c04b001a084c81280f5098e05940ef878f24a202c4b3180b3214a11b428f9665215642dc2d188c12c723fc2058c21301163fc4048d639004d0036109902501ea05947068e091efe04440488ed71cba077cb03878d0f1e496c3bb92510eda1fbcac4801709be0b4c2f286d10ea21d5c438881d01623cac02580270aa6140c21884730262598c05b8795001a192c30196f6816304744ac9645011211c423a9269016102467bf81110426409407a8e0d1c12091485990b7012209d48e7819f0f1a51e4460960724b614bc85582d30da211043a8881d0a0604c41129083030239dc1254091a972084c85b8ff1047e14bc088902501ea05947068e091e56128c0da81df2c0e24143c6878f0122496c420876d28b6005c16985e50da21fac45787490e3a1e142c641b5842642dc11f85312156110429290250296383c0d69093048e3bd41a496a5092e47ac0da424780e2065a11fc213216e409407a81651c1e223c3be877f0eee1ff43b387dd0f1a077c0d69093047e42aca5c8f2b0946516c2c78399213a51a49af8345000a01c412a8000847f1d3411f9630848b084c26385530b45084e2cc90b104263fc408b8595216e42cc295843724e6089c27b87790efa49443c18767048a3dfc71582471dae59fc24a80932cca3a1a123c1171d1e022c0d295d303160cdc1b2833505ce0e0c84942458b2a42cc85b852b04263fc408b82270efa1d9c2cc90b1086e49cc27b81770d3a091476b8e8f048e03ec125c2991e55091e21b8167008a14ac1138777293608943be87fd048e11cc8528e1b244a42ac85c849f0bfe002a123c2252c6242ac30389c3217109162ca90b304263fc408b90b70a561664858843724e613dc0bb8101295508fe795846d27bd084e11f8213214a166485885950a9a42dc8598f7f0a5610dc82d423f89ee575c7bf8213214a16648588595216e42cc2958437047e3cac0c98773111e42ac3be96650ffa11b4a25423f81f606ec8c0908284270f6412282130b2a38aa109c2451efe058c2cc90b1047e091c12594b91dae3a3c2ca90b7042642ca125c5992162091c11f84311e56064cb2342478936145c79584a3216d091685b95d709ee1664858823f086208ec79581930946591a11fc46d08e65f0476b423b823606ec9f04223a71a52e472e42138a563952106c245138507f60fe8f2f093e3cc20fec4a31de107d64738f0883db1efc60e41d391fe25cc483405380a63c0c27f82a683a3158401341b783ba467a0d1c04d20e506661c88fa1030d054e1b1825111c61a5434c89330a6d037e8b684f881bb0afc1608b2101ba2d84844974b01be054c0c281991682520439a893b16bd0666b8e800513e5054e16082bf164203745b090892e96037c1d4867f0572054c5a0825b238e2d645a984e30cce160c22d8577107612bcb6b8b5c82a70b0415f8b2101ba2d84844815302bf1cd4a40415385822d7c15f8b2101ba2d84844974b1276037a06ec2c113e60b0406e8b4107260d8427a818916b1037616080dd13e63e6c5af40dd858227cc0a98381058248b44588847124a246c27c916d0b3603720a9c005151d04ae1608b5902561e945a9412b85822d6416089f3057e2c8415c81991682471c547411586be538a07fc1ed046608ecbcd40df948a037c64e886316ad03be1b58709049a0da419e87492369037e56c80df193603bc61c83a7148a0ddc9e688a516ae212432a82c104f2522464c40df948a001407f8c39074e5d041c080df17720a041638395210903fea938b5681df326c35f971916ad037e1b98b5681bb164c01340d39422545c5038647071e281c16b94eb140e545c1b187031146099406985250209034e9328a072a2e53ac50780d3141a138406e84fd1431037650386f729d625f433b93851429034e0698a190dc20bec90840d3940e6024a8b40ad805a1b6a053c2c10cca0e4ca1f835f0fbe0eea04dc03d0075023607584a1080d01d6013809d00ea1bfc2c0808d013501d601385530dfe15e428a80a700ea4cf490e81b729aa1afc9a0407588c202b40f8827300ea1b72056c6ff030a53541bb889d08f220d45878b0715c6138caa4407596b63f4c03a86811ed9029e0138515032e02741d7861f1a55026e37f8afd160e27ac35f97b122ce0964451860104aa) (ReplayFast.packedGroup 6 0x1c42cb97d0836b06d4489806b00da01a403781b7122a1994483983111f6134c47b8825120606b42c041b7836a244c263981b121a198c323801306ee17dc4508706836b06bc2cc8692835f06bc95281cd035e004c035806900da01bc35081b5068a06dc26d857d007608262c881a2836f004c002825500a2013454c85970b221c540db41cd835e01ac03496d8835f16640098051003a012c02696270b2e16440e78549120612740d78fb10a5612b2077c18901dd06de2a4803a836b01ac034801f003a012c026806d00de06547b786a0835f01440268199a24e5e2488d419386c61afc15f8fa2812b0e9431a86f304dd01fe258911080a70afc4a4404f80a2012c0268fcd09463c1a011c0510096064c853401391ba004c04a88e900a2008c025804d00de16642bd85950afa12f4469869d0a920fd446788db0b06014a009c01311d622fc0cc804f071a01ac036922d0582192cb3688b705ee231c3a585f1013221ec1988255012a23a4035801f004201b410f830d0286082432c851f0b95004e027806b00d201b403781af0e521c9c03f8012835f01b40358331033201a41678e52833322fc45e81991192013c94387d70f7606bcc0d83a911ca5c0406941af917a0fbc0ccc04f012a23a4035806900da01bc1d383a3070223ac06988bf2262230a027c069009e012c0368199059e0ab20ccc8bd11ba066403481af11d6034c1cc8051009601b416682bf213a426c2d08587036906be04a88e93036057c472824f01a5066634988bc812b22f40cc86ff035e034c39b8094836b12f446741af835e232446e8647033223ac02787db23e6233a0d7c19911d619943e888be835b15840d141998d7e606c47285f7307e22fa04ac06900da0a0c15f8094819f034cb4989e480234ef422791ff04721b8c33c97152ffa4b742b293b916562dd404284bb097a004431780cf0a9e48f435385d283273c9c25090ac830f0b1c55a800c82bb0afc069414b8e6a4cf2060c9f92a4e28d204dc39501a5017e01e873524d500f601e838f00bd00f601e84f700be041404d403d80be026c38b803d290204940a2403d8cfa017c04d803d057e030201ec14b071a1c5c0ae92c7007a034a0aec1250209052e38b965f2c86049449d8bce828b0e3c082c2d706c6191c35f893b24524c943e4888d0dd618141aa40c186c6191c37b866904a20e4408287030d2a1a640cc818701821f5c42488692e8a114c8ee410584a219a437b88a5113a1eec42491630f525d14b9880c1098e544204dc09b007a073402f40d984aa30c40c1409b8cfa227cba5805f01b24afc1638717294a0e24092809b0baa17dc848831720e9026e19d8bf32ffa2f5a02fc0d900be191c378867d0136200c08283a90289041606c809b00be200c32386bf0bee041406986eb26064d8a082c9631005026e06c805f0296095438b86df267a572c092809b02ba5ff46b7810482bb191c5d486bf0cd20afcb468c572c9a17c436b409b81365ff49de8ba90be219a415f8d2480bf03640c9805f12de316cbfe815c83270364ba5815d807a28f20a5c0d9000a28f406c814b100652241c6800514360546a36831f1145052e06c80050bee286c994980e828b21848e0887301ae051413c824917dd05162d486630bee218442d91c1065a21cc22991b281b30e9c0a580d90289052e33e9765013905161d38693004d04c628f8495044104563058e2303e104362be8a9f05822b044f58ae3015e15ec0868afd001a04cc305845702923a6205bc0031885025e04b821a81670b1c00640b1836e15049b7409987260452014c1190052056a04ac2cd0019024e1818232811b52dca0e403f83d6178a014c5410a760512007c0e720a61aca006c00d1f76383c00790b30b2a1644af29025216e42c47bf80f5006a05a4049803f04e639740d68099024202548498f0b1e5620f42518029213a150429d853f215610ac04688450b1e0c6415a875328d20654112953d030502660e28222807f024c00790b30b2a40940068fbb2bca3dfc0b48591216203d485b81df0f1a1e4c3fb87fd007e15842b1853f2156127c1ee82ab2c62214c852403f812600fc4f04093801e42cc0068fbb02ea14940ae803f801e42cc2ca8591216200347dd95e51efe00a4795964f04e6409407a816903be1e4c3fe90b70132024c07c803f09360c2ca4095b2813300347dd800f216616542c890b12bca3dfc0148f2b2c9e09cc81280f51fe2044cb0384f702d2077c3c7925102ea3b5c75d8151088e11b4ab083f4807f4f7cb3e846d2c7e4292014d025216e00347dd81750052595c7f8402982d2067c751400f801a3eec0268553004e166485b800f0a4a14a4855954d001a3eec6ba8ff1216210dc85b8f7f02d600a476b810129723cac25180b6805300d40068fbb1aea3fc485b90b102e23a3c0d2802903c606fc7858f2b09465074b2a8765214a1d4c1128e1a805300349f48fba801f00347dd804d0aa6009c0b8800f037249fa007c0b1001a3eec0268553004e16640598ed700524e3400781bf1e5500a67f88ed7216210dc85b800d1f7605c42a98f7f02d6044ca7284f70a0238ac27d80291e5603ec0df81e48053044c04584a32f060264b22803f08da11c423a87650ec659943f4876f0f0642acaa8818b00521032059cff1001a3eec0268553004e16648588437216e))) (q (ReplayFast.packedGroup 6 0x191409786c10c02593436082b904ee0b0495185871526471c5b142138d861b143608c1684130824acc802682530654a408129042614942bd933d100616a410f93e90b2a2b2c56386f50d861554b668fd5063622aa10fc09d004d04a60949481159504a6a408ad1042604a4a4092d10b062b12094c03d15a24cf40944213a5b65204564419b8336034c0388aa28337066c5d98213176a15ec5d486c30296200cb598b1e8427084c0cd8bb3175a5e64119421383362ecc2928ba7043e200cb8686e3273e5ff420d91ff00222e945d48547079e084c91e979d2e922eba10fc19b1766087c119c57b1751088e0df8026843f1b0c2fb82132ce9066e0cd8717043e12648bf419b8d7e2ed40cd8ba909d61584b9f83ff05b2200ca44838d26ba2c7a0cdcbb50dc2066c5d381250d7e4cf440197b10c8e229442f884905c625d45d6421f86ea2c7a10dc2c10165084e24c838d0e2e0494bfc92372c862eac40196b7174d08262bd93f083fb1a0c411896883eb199438f91b71166189c68f41d384ee02ca0e8cd7710e5073e16083c2839b15f40a841b5858227dc0028a9282a3054464a81b5192607345db81cf186e2d54b499131191e06b45ff41cf82a2000a0e6c1b51926054464a81cd16aa59b45ff838123622b5a0e6c1cd115e1f4c61b812f2df2290a0e6c151245a32520dac151192a48b445787450c8e4d8c521415195ae06d439a8c9302a2322c01e8c7d02e6324436f867729120b2c1c68105186d06d656b9481176e4cf40da4151839a324c56b974b176e0e540a841cd95ae5d2c5db814b036b093c64841518d7e4d745aa412f82a22f440978ce715ea5d2c0af81b519c904be09783b282a304bc0a883b319cd05461418150825f29840978bd1039e339c0e681cf19ce04bc5e8871d11661ec45b998190afa32320e7c12f02a3054457a41cd99ca5e5c5b941b79cc202ca097caf5039a339c097974b19ca06dc66b41cd94c22bd400291b11b322dca0dbcaf5036e149437f803b14c106de2928af5036b1bfc66b803d196205cc67186770dbe5224165838d020a31520b9c6bf080a0b62097d741025d05465e8817318aa0e9ca44815082e72f442df8a6082a3093c671412f800a298204cc561013229a42a9812f146605cc53281af25b61cd40a841af81a60afc0d78a670e6a02ca0d7c66306c63a520b9c14b02a35324533412f8ac2026453486e10aa65864069812f0be217dc3008a6514c6052ca44975314ce14e4b7f8a21071a0542097c0b902961bbc5338c77112502662b08553072e026414f812f111644b48e9920114ca19c40088a50825f44d43748a21025e299a04cc561072e154c2f8817323a606bc45888b714ce211c3a59135144204bc519809913ed04be0d6812e835f158435f85f102e6154c1fc41738cd619c453293bd14a104bea6c8a628023106c00840cf819e27a40b9889d225a04bc91689ea819f029c4eb812f13d659b44e940a793a615f44ed80a7025e27ac160893113b20e0406781ad8702069e8b681958b36164c01340cf825e27ac4f280cf032a5312053c12f13d6029c43d4195871a4bc20b9c87d13a504be097817313d20dd44e9412f93a606540b989e913a619541608707114a212413c89e70dbe22a43a5812f2756034a0d1d33d13ce05cc1e989e882e715ec0b989de832b549c4ec41738e2e049427b90d502ab48740a0c0d301b30afc059401380260362095c01303a1015e009805680eb004c03a40278026009a050c01307d1001e0098006812b004c05040858026225203fc013065101be009847c80db004c731406b8026268a034c0131215014e0098f4880a3004c639404f80261c8a026c0130969012e00992248047004c44240218026118a00fc01309d900760428013803a004c39a80130346050403580690042027498a4013803e004c0d18903000a012c0288141097a262c00e806900da09ec1c091b1059a014c4db83731251007e00e804b00a2050425e81a30026013401188fb000a09ec00f838102aa0dcc49340218026001400e804b00a2050425e81a3004209ec1c0857b02e5008e009804f000a00740258051028212f40d1804d004609ec00f838102aa0dcc49b4023a3c222cc407804b00a201340a0858903ea004c002801d097a068c034806d04f6007c1c082a70afa46c429682cd079204ac011404f809601440a084bd034601ac034806d00de245439f801d02820144025801f054e15542bd88fe803f00740d1806b00de609a00ec04b00a2050425e81a3002601ac034806d00de007401d88fb12262454c188906803b004c0d1804b00a2050425e806b00d201b4037981b003e007448189af04f6025470e85f7059a247c794401fb036004c0d1804b00a2050425e88fb132a09ec04a824f128100760d1809d3036004c0a08051003e007402581ad122624343238405009e444c26488f70af21a740e981951e06069c806404f82820144025804f0a5601fa0d6c0130346012c0288141097a01a4026806d04f63dbc04a9365059a247c0fe8022834701440268549034606b447d814100a2012c2c980e0835b050479b41a383461654025804d039e06b434e806b00d201b403783310d42004c002804b009a3bd44aa4141841206bc48181b50026014400f801d009a1664b1385910af6065434e8140835f06d40d78013000a) (q (ReplayFast.packedGroup 6 0x16c0924041808e38d40588df50b560484bb18f65038a38f4a2a8e2d0a4a355c719828d055652d4020405b80b636f40588df5028a023c0b241458226016c6de819f006a02c46fa80471c6a03dc02a85ad0b560184b03878d09ee027c024955d1c65016e0238e35016237d42d685ab0b5202440e081bf1b3e38b471e8d5717260a34021808f1c66516ca2a8763021e046439d80351ae1011e0238e3900b616746de405b8326011c71c805b024b37146b8405b839638cc02480b11bea03cc0238e3902ea015401a814503be1e343fb879f03fe13dc71e805b02b6595c092802d1b3e12340458d3480b705d42d585a90a4a016c205840f1c820194252816d1aae378c11c8c4c83ff01540ef878f0eda1e343fb81750b5616a4b039491021e367c0ad81c50a4a38f46ab84a5081d072e023926f1c71064e9c68d71028a033a023c04702c105b62d685a9042e0a241458e2d0396355a0b2cd57039603a61db8e2c808f11140588df500aa16b42d5817118f2024408482251b3e05949f4935b271a1494012810f1ae200d4708806d138e39046f1843b008e05b46ab80e9011e48ea0b6c5ad0966082c71941658122367c11280b11bea16b42d481c1037e38b46ab80e9051a57fc3b287a3042e378c11b8e1082c3154c01341458356067c69a93511b3d04e60cf80ce824b16b42d5815b021e027c17540b1b0f23842031c4330b56169c27f83e480c303d40ef405b8b5616a4292853f1c6610bc2054059845208ac6fa80691c81015602a8dbd02ca36240b48d71023238440b68e3900c6058468d85ab0b52169caa6802928aa149427b85191c66586c717405580c601842d585a700aa02446c481631ae23844aeb813909ee1e743fa814480ab38446cf81251ae20cac0b18d8902d638e4089805b00b201540308d1b0b5a16ac2d382e704aa02c40e081bf1c5a355c047873b0e821d8c3cd95ff2a9607fc1418de3247a3752092c0631a3616ac2d481250ff2064c6c4954d2abe149412a82f508160844719419382ce055671c859f1c89049603180610b56169c3cb87ef024a557caba8d8909ee05160b383e51c72146471741258b5a169c1738303024904e62d685a71b3621ac173812583fe3752061ce67059d02669c680c30a9501de1d380ce8037026408286670272006c0a2807723ea04920a2ca870142280203bc6bf00ed04a602b81952245006e0678099020a04e40aa81290baa006c069856704c5006e04c81050272055409484552e96006c06084050c9217dc14b88272dcd006eba5801b02e6143c53c41298252051454186bf019e29dc967899f04a629ba0a2c6df0cee0b2c067412989ee04a40c980d3048a051454141938cce09440c98a8284a31b7c33b9489071a0afc12886f708aa199c3248ecf101a21c43eb832d1f0a5cc2094ca3d02521afc36380d282ab509409cc10502aa04e41254253ae96034a09cc73522da15ec09c8a6304be1b0c32495052dcd092e0aa81050132094c02b857b032a448c8b6824b0b0e2cf453a4253832a45b42bd825284bf052cac9425395022cf4534415582aa073e2c881af8b32009a0aac57b0e1e0d6c04c81cf0296055453281ad146606bc0af80ce82ab1c3c1ad8253013a0a542aa81550181096690e80d284a71c3c96d8140839f15ec08284550cce0264891824b0d862cf41298a811a3e1f944498c4b004e07640e78a0284a72cf422a8667245a5e644598d1f14e9092e097858714d1074605089f68273074430d40578b22015a092c9fb014229ea082c10504962972082c10514b6026409c89f5132221cc42381251236295c32c8195275e097a09cc66514ba41e436f866901a64eac092ca312a4e27d2082c24b14ba04143349079048a034a082c0990d7e447c4fa409984ca132452a84c9114a217c04c8a5304a6297444e883504b24b1422c8785019e06140829481209a04e40694105819e297409283b514b252241c683a7020a28c204cc4c904a6297412c86ff08da02640ca933d0b022964275973f07fe0a5a04cc4c904a6297412c85530132329c092933d14b109969b982598992296c12c824b0992065452e825f943e27d4b1e821b14ae45b412b838284b3132452d8253032a29744fa82c104365d048c8812884a71324125c9f50143192c16080a1072e0bda050c601049618741ad835f032a45b451c861d049617dc30085f106b60db40ca821b019e0e8c2eb91b125e202845138a290cb2551a125c2c10e2e1cdc10d800d04960e5ca4290d10746033a125cf850c39075e0eb8a8084930a0c06c401b803629c44fc8735074a5d0491b8a2322ca29ba00dc9f90582192c43e88a5109209e4537801b14e6091636f95cb019d07b61c091b080af166402b41d794f604361368005021a07b412481d70b6e27f432683710e06228c27085a70dea24820ebc1d7150d06d60da86cf048a29a45278a0303f21e6442b87c506da50c2122c005036a2b8c57e800506f22a7a0daca2d000a2b020d6c245035a06d4124ca69000a2bf20dac1ad1f3e0cac12481b504650926002860b1c4605240ca85ec8467065400641ad846606b427c81cd0702091c0c2846d14c606541b996a6848f06549ed4233846609145bd8247070215f464a8b7b14d2421c1b980af032a3bb2123d63d1839091639a921d0e6a074a11fc7352fa20e9c09d42338cca) (ReplayFast.packedGroup 6 0x22c2ca80690a4a43d42cc90f1086e3e5408994e52efa13dc3ac878100aa070403f818b21be5fe41c98f4c80ab01548634069a7d235d42ca90f7037e0704aa6859920063e5408990f502d63cd4878843701d6128ca0e80c70eca11b43b78069000a04dc08284f72efa01aeb3284bc80d30b9c9c180710269018e04290c680b7107487540598122400a02ad40f00f64602021d0bd2b9a139a020c591004d00ce07394b91e6900860109728801343c477680f102fa041c00490f9041a01b403490eb21ca43d42398023a66a43da004c7f321e23bb4078802304820024831804321ea4f44a078fc880133bb48788023048200cc02c800880671fcc3af876721e23bb40788023084e05f48758033088e439423983c700820f8c27b85b710b23e54b458054806743ac12080331f2a01661819318806743d43b390f11dda03c4019817d02d60564838805900ab400c023805480b31d9c43b82c51e69015671181bb2c8a3cd2023c49b0942145c79a40098fe603c47ca8427088210f487a90e52efa05ac23983e7059216dc0049605232608ac8384043884e110422390eb21ca0f1c239972680830f1c21483e0803f1b849084019808e06bc00f8e2f1a3616a40218e39088e010401a80191ae205ec28c8287009f1b8c2b540419c6a02346de80f5008638e400f8e2f0082362402a85ab009e34d471e805b1ae204440d5960703be13dc3c687930fee1ddc3fe8c2d2b1238cc292805880b7018c02d404f80b6013c00f8e2f01f22e3a02cd3272cca126c23697211c8259e4708404f80b638d40208d891aae018c6b88111009e022469a80431c7238d400f8e2f0082362428884952cca38cc02c85311c79018e02196391c71016e71a80411b12367c08b805b1aae023c027405b9b3e016c043808b1a6a03e400f967d1c5d016e0468dbd0082362408b8e35003e38bc02280550b5a16ac39d878f00b6380c69a405b8342018202cc5ab0b520632021c043011a36f2027c0eb003e38bc0208d89008a01542d685ab0e76013c3bc849b094205347198525264d013e2d685ab25c9010e2a9803983b2009a00fc5ab0b4e007c0238e390866018c1f183e51ae211b427b80391c6a11cc69a8221004d00e602381ae803f007c2188e350866164471c401f808636f402c8e390156007c6b880390fea016471c80411b12011402a8067009e37d41148231045a38446f18e411baa27141819412809f01046c4804500aa1fd401c8067044a016471c801f1ae205ec3f7806b1c6a013c6ab8685089e3904c3a822f1bc6375414e923c809f016471c801f1ae205ec0218dbd0fe21d743f687f70072013c71980a9020634d447a96391b3d013e2d585a901d1007e01c87f5008636f402c8e390fde1e3c3f687770fee01046c4804500aa16b42d585a90222027c043888f0a4a02c4033805b003e355c6fa80891a6a040c7088007009e38d42208e3301d3128420440b1808636f4055c0f301ea37d471a80071c21016e0208d89111e1494022805500ce007c6fa805b1c5a07dc13a8d9e80b703f40208d89063a38446f1829d138a48f4720822f1ba9007e68d8229046208b47088de31c8237542e281eb062a59e42f082f3003e060a02cc161008700e402d804309ee016471c84ff1ae205dca2880e91b3d016602d87f50fda00e40208d89008a01542d685ab0156038c08380fb0202019c6fa8d571a6a016411680891bc638446ea809f012604446b840ab8b3a38d40bf805b0fda1fdc01c80411b1202a4719814f1c7902a63fa80411b12011402a84411a46089403380f71bea013c708405b886210d471a8e41010a3842021c7f50eea1fbc40a87ed0fee00e40208d89008a16b42d585a9008635c4088812712f6027c1738087000a016c6cf80b11a6a022405580a91aae145c24d84091c6612cc2688e348163010c3fa8775008236246b881270b5600e43f680450b5a044404f805b09ca367a02dcd71034a023c02d40438fda00e40208d89008a16b42d58043021e046c04f80b11b3d010e02194ad1c7103a63f680411b1201142d685ab022e027c058c08f0116016e6ab94b91a69010e71e87ef105e01046c480550a56157a020c0550b56169c0208e2f008635c408c954d0a4a03a471994551c7210cc02d83e50fde20bc2af405b808635c408c80b100b503a602d80431ae255342928119008238bc2d485a71d021fe43f78875016313dca50404380b602446cf80411c5e00e42d685ab022602c40df8d570086023c04f87ed00c60552058c05b008238bc02a85a927d2149405887f9105e3a04719853f1c7210cc27f855e8163016c0488d9f0226010471780390b5a16ac2d387ef00c638e429f8e33009210a439d83e3011e022c2368d57119634d202dc027008f164c722404180824e340238e35016237d402d817127d24d6c07486891c8103a668d8e1109e655a412e821d0dc6509a046c59b1c89016e02d8041271a35c46cf81391b79016e02093011c2101060588df5008202440e3805a8083010471e405b81d236f2020cd9f008e38d40208e39086e02c46fa80551a36016c719843d079602340e081bf1c5a355c14684a328b6031c3b2846d10621b9cb3286d909ee1a242af8e410a4a10842ef813c811b0104013405b808e38d40208e39086e02c46fa80f70b56127c294808d0446355a020c0411b3e)))) (q (q (ReplayFast.packedGroup 6 0x43ba011c53d00510076138809680331bd489240178c324342007ca8d03122a5a005c21516190026a0981e4800f001c00480332081002600380091e6a039477680eb27f643c2004d4b9000e3bb40788054800f003c00391170016003c87a80071f9200747ca8111003249cc01190c70016006400b8817001e43d40038fc9003a3e5408884f72efa089c3be80270b3243dc878802500123cd2012c00f21ea00747ca80071f921dcca258edd21d50026a3094b921f20024118800c8047002c00c800f21ea001c7e4801d1f2a04440b18035008a010a00cc00f21ea007400c40178016003c87a801d002e006621b843b21e243e40318072802f001c7e4801d1f2a003c87a803528ba08948639365004d002e00790f5000e3f2400e8f95022200d47248019004a00b428084fb002e43ac216800b0ede517409a82d3134e24ac1179284801700747ca80071f92058c3c888170016077c820400b80aa002c01890028017003c87a801721d60074012802d2efa001c7e48f95022243dc011849f1e6a002c2fb90f928c2431a018c4c7001e43d400b90eb085a0094003804709a2006c87b8549097a03044a681bb243a00c200bc00f21ea00747ca8025005a5df427b80071f925994236848b092a43c47768437007e010480180170eba205c08e84d11e6a126c28b4017801e43d40038fc9003a3e5401a801728b90106088968b2492089a01fc00f004d00b60038fc9003a38147ca4025801e001c88b4017844a4d94863400f800e3f2400e8f950222058c72480190b2a4104019800f004a581c0ef84f70f1a1e3c3bb876d111e005c29284df0da20b4ca7790c70f7a59e4177822f21f10096016802521d500b62ca801d21ee01cc878837b001e01948208033000e3f247ca811102c6127c298874d029a3cd43be93df0ffa5272012c01d0b2a139c1bd9377001e00341148231045a41c487c803f20c5003e2ca90410066001c7e4801d1f2a058c01a8045004a3cd4016807306f6139c878800f21ee1d4c251876523ce032c23682bf17e2424a016c595208200cc0038fc9003a3e540b18035008a00b42e14025804a00b6007859121e1003e2ca90410066001c7e4801d1f2a04440b1842b087210c487590f921ca0f2c016960703be13dc3c68777111e1494007402d8b2a0074b15837a804b16548208033000e3f2400e8f9502c600d402285c3003a52e41bd401d804a0154012801d00b2400c07180fb1e6a0124011d0f5000e3f2408b90f7222e128c48b8226803b012487a8437000e3f24022801d02ce00b4776949b0eee01648018117004500b600e802521ea001c7e4816700b2400c08b813121ca52e479a850b0efa008e88b8226803b43d40128177044a017400e804b1dda04c4872804108da00b487c89c3004643aa016c02d218d0106012813121ca016480180071f92232c79a854521d6110c02090c680970894012817700b611b423990e50a3e051c863804b060601f487c405b80ba43d40038fc900b2400c08b802502ee43dc88b82270c0e1df487c87fd218e0834b1890ea80b3001c7e48025023652b487a81672bae147c87284f7047615e487b91171e6a5f0477680e50946117a02ac59921e101262ca8024808719443a14041a1f200b6117822b20c6024c8384025804e05ec0038fc9208243dc7258033004a14942b0814320460a1c016810f200614f4ac4947921d61df430b87fb0b2258ac87890e5093e0f72012d0f7004e410401980250a2a009a012c17b000e3f248208e4b0286408c143802d004a043c801802921d6230429886172b12589c3be962b21e21fec0a790e4805311040278c58801f59e48634007800e01540134007801e016c02a904102ea010caa6815b1f2a043cb0380f501e643c48498007218d003e03090f509ee557402a90410066018487a804302ea13dc02d805921d6012402090f1085655347b2815b00523e54801802d03be1e5401a800f0f1a11b42e18f350fee5aa411290e5078e11cc2048eed0bf639dc22790f88087016c02a8f650085018602a8160806703b40198eec80b7149402c80552082010487885a301ea14fc2b090eb009210ac02d8f95006a05a403091e700ce11b43ff806880c30154820805b1f2a05a402085a30a7e43ac2b1856102ea43c42928225003a01b403080550082168ca39804280db0154820805b1f2a05a402085a30a7e43ac2b090f10a4a01840218507038e040c83d40618856016402a904100c21e543c6846d0fee01a61ee965d21ca0f14b54405b808201542d185610a82392c143404180aa0102014c17500aa41047258169218e00a47ca405980aa010402a849b21ee43c42d1849f00b5015687b859921e2015402c84a302f23cd202cc055271a392c02a8901200604642cc90f100d214940df8f3501d650743b287e92942237caa1851f21ca0f7487590c705ea084202ac59521ea1664878843721ee3e5402a80591e6a128c03681b920064324063846d27d5016602a8f9529720162036c0551f2a05c40f2810100b3432402c40558b2a01a429290f50b3243c421b8f950122400c08994e52efa13dc0368eed092a0152036c59500d2149487a859921e210dc7ca80912006044ca72977d09ee03c4036966108da0156b32805521ee166487890eb093e01a42ca81bf038201fc25e90df071e28c2036c0912006) (q (ReplayFast.packedGroup 6 0x6f41234051802a002427c83730c3a00aa00ac02b0012005401bc0a109f100560158059003a015c2be80370c5e484c00a4037832a15ec0e8857d275e028402f979d13e500ae00e819500ae15ec2be8003001200ac5408a03149e29a436683df09c2016400a82c101ae484c119945900a24ebc51f824d0d0607f4411812d0a06030c2a992fe805700dc015857b000600240318b5118ba31d405781f280c700740ca857b0afa5f441c08247210e0e8c0de8027058e2ad48118e88806f00ac0ca857d18862d841c08373000d00ae2be802b0af620aa015c57b0006079cb788b7a803b06542bd857d000604ec00e80a700562a7c0f38ae28057020c621401d814e000c0ca857b0276065c2be800904d62a345668ac3158e0b0433284132252543456485f10be65f9a001c01d0006002458781950af604ec17f812f0afa00ac27c979d16b100ae0ca857b02760bfc160800d293e009c2a994d91611007600180090afa00742bd812e803b2aecbb380ce8037047c0034015803600b2001c0031c02000c00a800514f5000e0048003002a00141978a74802b06542be97d10702091c84383a3031e06f40138059058e3984a218e888007000c004857d0af628dc5a48c3b025e31a41b980af0e8e5e3c134400fa4022a6a004c015032a002432c93af0afa15ec015819d001e00ac00a8195001219649d780570afa15ec0c380b7003a44a401b402b801e00ac00a800900ae018c03382c1032a45b432c93af0afa15ec00684570c1601a40358bb103e2120c0cb801d1e9e1324a73406b840a090c8e64067858206548b68659275e15f42bd800d0c16019c0cb949f03e201a60a183090159019e0ca800d0c1615f422b8659275e0074adb9799052602bc7704063801e00ac00a8195001219649d7857d058e018c006810b057a11ac0cd4063832a06da007c19500c606dc004819500c62e348b6857d16b219649d78b4906b6015c007801d16ce13240fa400f801206545c6916d0cb24ebc5a4801506b6003c69d4063805600540ca80090cb24ebc2be84e100c62d440668b6080c700ac0ca80090cb24ebc02b8063151a076cbc98b43003a019606c819a80c700540ca916d06b600ca029c749116a1c7a015c015032a45b40048659275e0d6c2bd812f00562dec0198b448057065432c857b00ae00249d780150afa0544015821b2252311400e8ac6805700540ca857b025e15f40a885210cb200249d7866500c500560048015014d00760ca8659275e15f4369857b0df2035c3409213003a12f431f84672cca014c97095410056110c2f1806f3002009ca4c82af03ba455a00ac19522da002402b857d0da615ec32c86f900b200b412580d70d02484c00e84bd0c7e0144233966500a64b84aa0802b088601bc2f18027002a600426194990562182c15b91568013065402b857d22da15ec1c18009019e01641d1802d049603fc06b806b2e910166163815d046500260ca857d0cb215ec3698d6d017a008c02c8fd300120802031c2c1039a04bc1b38c5c80c35fb4a7e8219083100a61c08005293e115c1c08005058e0184011857b04ae3f4c0d6935f08ae472400283970051018632c857b0da64ebc011857d00b2001408a405d86ee033a02dce1f01921842020cf8500b900fe140800c804715ec10440138df200fc38b916d0656095438a92c90c5618bc2bd802700ae0604ba68041028200b400d84c10976105406a80230a72004a020c1810e2e015caac960b097602fc1858041005901260be832b26ca56dc16e80c9046e019201fc17d2b6e1c5c02d81d9007e0ef43ef912d23a900fe0ca80490e2e016c01f835b034e01841af891d01bd018648e8a38809300fc0ec804901a63e1475540498e2e016c0ec803f00c200d412a806300ce4d941d782372c1a070c02440678e2e016c0ec803f00c200d412a806326ca08dc154960c807f05f40ec832b26ca56dc16e80c9046e00fc1ad8eab01a60196b5683a3295e0ab201fd36501920cac16e8255280a1c5c02d81d9007e46c431880d32c1a1c7403288b705760f02032d365019246c414880d280c707646e08ccd123a21fa030c0d1147a0dc4666405f872627c202dc39714060b04195838d00b6026c501969703b20d6c1c08a870d7e4ce490583c280bb0e24003405b872e020202ad4cd2619013614280ce809713ac151400982fa0022022c2c1001d010e00480051c46387c06481e5009a03ec084859b0096010c2bd857d008a0154388871300b6405c02c820080b700146d2935f032e596c85482ac808b45b480b804480ab166c0028e2300a90166002820680ab001402340438b360e2c021404b8b3600140f281090012366caaf81491ff63f0427b90d70b2a436c1eb90d8809318ac7d64009800a0022023c6dd0019011682e90650362001a021c493000d010609487ab1df500a60148b14807f466c6ff8356807b47f40a04035806a28b405089ee806b033c01f8735145600d4511803d143e05cc51486df0cee5224ae582cb071a034c42e8a1a807f033ca40933d01a6093c5144035807e006c50e80350afa28aa01ac19525b6034c01f8a25143e1c5c3238153006a286a01fc6e100be033a01aca2d006a17dc01f4035945a00d401fca2900ee48da01aca2d03d20962019c1891a7500c60018850805b27cc0508a4e805313dc0da40258dee) (ReplayFast.packedGroup 6 0xdc400c8377006a0dd41ad801d00ba46c406986211405007600c83770026065401e4019832a006a008c3a70013065496c81952ff2027491b80110df6006439780270d4600240f0807101a603041a1838f21fe43f4294852b0aaa43ec7e580b9264e0b4200cc1952ff202740139671032a5fe400e801900e2050200cc01d032a48dcbfc8011008e006454a82bd0465006600881952ff248dc00e8047169600dc00881952ff248dc0d180410b5213143238233057a2a5c00c8a908083200c54d804116162bb4581858301dd011e0cd8aab15622ab44768aa7018a033a01bc05f001900760ca80132ede011a005c00b004d004e370821f00120e9c1d281952ce2011a004c195243a0024a29801c8013065400686dd0022065400486df0dc24134163800d003a5014a0a8d872f02108c0098595033100760ca82c7001a004486d8013832a00240db8583164500460ca964280131b840148195002500060088b0f0ac2164457885950b26033c0048afd09c2014435f85530002141441088a325ce2a7a000caf115fa04b40998ac104aa00dc24f80552882141c7e9801d032e0d1c4e0800080ab038429c853d04c23de201bc2551ce2403c241819728820b7400080e0802301442a98011194e2c6200bc005002e0654003801523620ddc02d401780b20d6c2bc803b003e078c00282550ac2073c0ca880910660b749f5806b00b60e8cb5680490352096ca57809100aa60342a48789061215341ff885f002e559415682b31ace2d34107866100ca177447c8036802f2ec411a801680b7016c059406b807600140f18809279a2274453912d0f160154b8e922d030d015616e883303b209542758561030a52bc04881b30a9204b4291980d1da61b9c20094590b99013605080548007000c0264069800604fa033c003092500ee001803a80cb000c7a2406380065cb202fc0032371016e00192be80b3000c1c4405780062c1202ac0031401014e0018b0c80a3000c58d404580062a1a021c00315a101060018b16807f000c5704037800632a2019c003153900b600185808057000c7df401f800604ac2c0401580063e12005c0150016065499e92c70dc2387c00f977900f24bf49ad401f9c3e5674bbc40158006002c0ca86e10df607041d381e1003e0a84a03823d002a0e24b01400b8ac205fc0118e230015008e0ca83a70035002e0ca800d0016008c96d82bf1551008e001800b15f606540068af3057e2aa449d921d158d002e0018195001a002c0158023160900ae001819525b646e4011c195267a1b0c15f864700464b1c96d8ab1154e2ab44ba97b102de2292011caab243a3dd2005c003032a003400591b9243a04fa005c195267a15540068ca705822a6a004c00300561bec0ca86e12ff24b6c99e81cf001600240118285000d008e24d935f0682008c27584f1083e0384a2093e701b6436a011c2610132008c5ad400b800600ac0ca81cf22464b6c0cb90130016191c264802d031225d45618579158d00b6001800b159622e4556402b8006126c016819500ae00ac019883f024500ce891852509ee15848938027086e454c45791ef29a6061401b402b8006015c891849b0a4a2c6c015818500662bf42b09127004e10dc01bc1fb1fae4e340b891751eb500ce0018b1b12ea195454f402d805a2c3a018c003071500b60018b0d10220dfc54b402b95e2116c2b98749114e4fd454f4029832a4872011c0430aca53c200dc003008100560018005006a0e1c0038b011d2d004e163803e8013158c70f80268007000c00481950346520402c4009802600240018195036e057c96d8197013a073c051814b004500262be8003029606540048013039e00540cb801b25b602740518023a93e016c00680450f8d006e0098009002a06541638046802b0654270800329020b1c006810b057e03340cd4013832a000c90e82c7046615ec0018195047e001490e86dc801315ec0d68003032a15ec0e9815f20bd000e2be801b002a00b401480230af600ac0018009032a00cc0038035042600c40094033802a0caa009c0131f1100c671382e905da5b24830888d07f65dc4376402d805200540ca8005000e0dcc1b78a8a803700a42bd802b002a00240ca81ad00360cbc5314029802a0e0c1ad8009002a15ec10980030dea06b4270802d005200d44f98a4903f2169ca7a4029805a065401480dd001900b62bd81ad001206540168029001a02ec160805509f100b60158009006e193c2bd8055035900ae0018009002a15ec0eb810d000a2c52011c015004500766c6904a802b00ac00e8033002a016405081ed13e100560ca80150b2a15ec2be802d0702091c84390230a0d00b60168033001202ec0ca80150b2a007402b857b0afa1be403280710ac600c400682c109f201545a24031ae9a095422b924b11f217dc401867b0dc6179cbf6955d00020a6c1708f92805b00cc0158195003a15f401680dd001a0b1c0f68b4106e600c2019c02b032a007402b857b0afa000c0048393006600b40a880dd0736003402982c72e660f442299212806700ac1c980150aa6002449894d909f100560158003002a01441b0803280a300ac00480bb00a2007400a8195004e017c2be857b00c62d145a0805587be1b34300805480c7019403881d906e60b040068bb1046a090cbf68803072e1f9a02fc1952fa2))) (q (ReplayFast.packedGroup 4 0x5a5c1ad9118801f0064004804d0089002e0ca802b0061000e001800f001606541c69825030d002e0058000801f0004012800b832a0e8c00d400380120062000c0130016000c00081952a1e055c5694001801e004c001802700120002007c59b001d004e001819500ea003e00782c1293e0032005c00f08fe000e005803300061872008c025001200740098b31002245fa004c0290011004e0ca821a8013004c38b819504360022009c717032a004c005402b80ce00aa009c0132edd002e0058050801f003c019400182ae0002005c00b004b065402d400b805201a40058035007e015c021805309c6009201ac0290af201a2012c0cd019d008e35f801d0e0a22a43a588a3108e1bb42a98009058200e41e14009801e00940118008804b003c501864700764d8c4518847001e280c00281950d7e006c0c382dd2d5a175c0c886eb2a3217c40308b9680230e541cb8b30801700242b0800a801f00dc549800f0af22a3a007c00f153e007401a8a950022065427186bf226e4e3c4518a9124d64cf40098a9b151a16a401240378d9200d454a801d2ebd00d60078a9f032a4b6c06c8a88801f033c54b8615152a20fc548801d0d7e4f343db88a3113a2a24423912d072e1bac00785f1277500c6018800680232a5c0088b49117224ecbab8b28803b) (q (ReplayFast.packedGroup 3 0x14000803b00222024a28971c800b005c00040038036000400680270012073c002803b05ba005c2b1801f0006008c130853b03aa52e40528f111eba26843098311040613cc2e380208047001400185630aca073c02784b7297202948408f10801b00240e78001000a078c01d82dd0006030c006971d012a018c3718631268a07bc00b8da5004600b4200802e801b0024000803b0a4a001416e81e30186000c0f08595039e02440dd84e50a92005c016846d001a4d940248237051e0042006c00d062259248328e6b20ba02d47994023ae3a0044163828e80270b0c0e48026801f003c0118019001e065400580030282) (ReplayFast.packedGroup 1 0xf032a000c00a801d00160d6c02d91b10001000e00380030016095417c80050df60024000807100961b8400940058016000c0e780190492)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38789 : (runProg 6 (evenMask 217) (s38789,get4 s38789 0) p38789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s38789 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,Z7357,(R u1 Z4 1)⟩,⟨Z892,(R (R Z4766 u78 78) u86 86),Z892,Z892⟩,⟨Z1771,Z5354,Z1771,Z1771⟩,⟨(R u60 (R u56 Z2677 56) 60),Z6459,(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩⟩,⟨⟨(R u68 Z172 68),Z3837,(R Z7641 u28 28),(R u68 Z172 68)⟩,⟨Z1102,(R Z4893 u78 78),Z1102,Z1102⟩,⟨(R u110 Z1952 110),(R Z5655 u109 109),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2848 117),Z6716,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4086 u15 15),Z7797,(R u68 Z371 68)⟩,⟨Z1327,(R Z5023 u15 15),Z1327,Z1327⟩,⟨Z2152,Z5806,Z2152,Z2152⟩,⟨(R (R Z3179 u46 46) u64 64),Z6891,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4506,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,(R Z5160 u86 86),Z1533,Z1533⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),(R Z6166 u64 64),(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3441,(R Z7118 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,Z7426,(R u65 Z26 65)⟩,⟨(R Z968 u91 91),(R Z4789 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6514 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3875,Z7662,(R u65 Z218 65)⟩,⟨Z1164,(R Z4921 u15 15),Z1164,Z1164⟩,⟨Z1984,(R Z5685 u109 109),Z1984,Z1984⟩,⟨(R (R u57 Z2929 57) u59 59),Z6767,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4126 u86 86),(R Z7836 u64 64),(R u65 Z424 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5061 u86 86),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u110 Z2181 110),Z5958,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R Z3235 u64 64),Z6972,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z654,Z4569,Z654,Z654⟩,⟨(R u27 Z1571 27),Z5206,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u112 Z2500 112),Z6254,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3500,(R Z7160 u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3750,(R Z7452 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4838 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5530,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z6561,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,(R Z3982 u78 78),(R Z7692 u28 28),Z281⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z4951 u15 15),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R Z2027 u111 111),Z5723,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6792 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z487 u78 78),Z4212,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1474,(R Z5103 u86 86),Z1474,Z1474⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨Z3325,(R Z7021 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z737,Z4674,Z737,Z737⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5258,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2598,Z6314,Z2598,Z2598⟩,⟨Z3566,(R (R Z7247 u28 28) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3791,(R (R Z7521 u28 28) u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),(R (R Z4860 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5553,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,Z6634,Z2806,Z2806⟩⟩,⟨⟨Z333,(R Z4028 u78 78),Z7743,Z333⟩,⟨(R u121 Z1271 121),(R Z5000 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z5762 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3037 121),(R (R Z6838 u28 28) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,Z4306,Z546,Z546⟩,⟨(R u32 Z1503 32),(R Z5137 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u112 Z2269 112),(R Z6090 u111 111),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3382,Z7070,Z3382,Z3382⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4742 u15 15) u78 78),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1734,Z5283,Z1734,Z1734⟩,⟨Z2648,(R Z6406 u28 28),Z2648,Z2648⟩,⟨Z3615,Z7301,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,Z7371,(R u1 Z11 1)⟩,⟨(R Z913 u86 86),(R Z4772 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1788,Z5363,Z1788,Z1788⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6489 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3854,Z7645,(R u1 Z176 1)⟩,⟨Z1134,(R (R Z4904 u15 15) u86 86),Z1134,Z1134⟩,⟨(R u110 Z1959 110),Z5662,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u56 Z2878 56),Z6736,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4101 u15 15),Z7806,(R u68 Z378 68)⟩,⟨Z1331,(R (R Z5030 u15 15) u109 109),Z1331,Z1331⟩,⟨(R u110 Z2163 110),(R Z5826 u109 109),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z3183 u46 46),(R Z6914 u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z609,Z4517,Z609,Z609⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5167 u86 86) u109 109),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2418,Z6193,Z2418,Z2418⟩,⟨Z3455,(R (R Z7127 u28 28) u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7435 u28 28),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R Z4794 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z5396 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R (R Z6530 u28 28) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z230,Z3879,Z7671,Z230⟩,⟨Z1172,(R Z4927 u15 15),Z1172,Z1172⟩,⟨Z2000,Z5700,Z2000,Z2000⟩,⟨(R u121 Z2934 121),Z6774,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4156 u86 86),(R (R Z7852 u64 64) u111 111),(R u65 Z431 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5065 u86 86) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2194,Z5974,Z2194,Z2194⟩,⟨Z3246,Z6980,Z3246,Z3246⟩⟩,⟨⟨Z660,Z4600,Z660,Z660⟩,⟨Z1599,Z5225,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6274,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3506,Z7181,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3757,(R Z7467 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z4843 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5534 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6567 u64 64),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z304,(R Z3996 u78 78),(R Z7697 u28 28),Z304⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z4970 u15 15),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u56 Z2033 56),(R Z5730 u109 109),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2952 57),Z6808,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4220,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1481,(R (R Z5107 u86 86) u109 109),Z1481,Z1481⟩,⟨(R Z2237 u111 111),(R Z6026 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3337,Z7041,Z3337,Z3337⟩⟩,⟨⟨Z745,Z4701,Z745,Z745⟩,⟨Z1680,Z5263,Z1680,Z1680⟩,⟨Z2605,Z6330,Z2605,Z2605⟩,⟨Z3574,(R Z7256 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3806,Z7569,(R u68 Z160 68)⟩,⟨Z1082,(R Z4867 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1913 117),(R Z5560 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6654,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4044 u78 78),(R Z7751 u111 111),(R u4 Z340 4)⟩,⟨Z1294,(R (R Z5004 u15 15) u109 109),Z1294,Z1294⟩,⟨(R u57 Z2102 57),Z5774,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z6845 u111 111),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4414,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,(R Z5142 u86 86),Z1509,Z1509⟩,⟨(R u112 Z2281 112),Z6110,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3390,Z7076,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4749 u15 15) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5290 u109 109),Z1743,Z1743⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,⟨Z3620,(R Z7306 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3686,(R Z7391 u64 64),(R u1 Z17 1)⟩,⟨(R u27 Z922 27),(R (R Z4776 u78 78) u109 109),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1796,Z5372,Z1796,Z1796⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z6493 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z188 1),Z3861,Z7650,(R u1 Z188 1)⟩,⟨Z1151,(R (R Z4910 u15 15) u86 86),Z1151,Z1151⟩,⟨(R u110 Z1965 110),Z5667,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6742,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4114 u15 15),Z7818,(R u1 Z389 1)⟩,⟨Z1338,(R Z5042 u15 15),Z1338,Z1338⟩,⟨(R u110 Z2173 110),(R Z5837 u109 109),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u110 Z3203 110),Z6934,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z639,Z4533,Z639,Z639⟩,⟨(R u32 Z1555 32),(R Z5181 u86 86),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6214,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3471,(R Z7134 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3727,(R Z7442 u28 28),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R Z4815 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5411,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6538,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z249,Z3883,(R Z7677 u64 64),Z249⟩,⟨Z1178,(R Z4932 u15 15),Z1178,Z1178⟩,⟨Z2007,(R Z5709 u109 109),Z2007,Z2007⟩,⟨(R u121 Z2939 121),Z6781,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z453,(R Z4169 u86 86),Z453,Z453⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5072 u86 86),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2207,(R Z5985 u28 28),Z2207,Z2207⟩,⟨(R Z3261 u111 111),(R Z6986 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z669,Z4613,Z669,Z669⟩,⟨(R (R Z1604 u91 91) u96 96),Z5230,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6294,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3531,(R Z7201 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R (R Z7487 u64 64) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4849 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,Z5541,Z1865,Z1865⟩,⟨(R u53 Z2760 53),(R Z6598 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z321,(R Z4011 u78 78),(R (R Z7704 u28 28) u64 64),Z321⟩,⟨Z1235,(R Z4977 u15 15),Z1235,Z1235⟩,⟨(R Z2052 u48 48),Z5742,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2956 57),Z6821,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z523,Z4234,Z523,Z523⟩,⟨Z1495,(R Z5114 u86 86),Z1495,Z1495⟩,⟨(R Z2241 u111 111),Z6042,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩,⟨⟨(R Z754 u111 111),Z4732,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1698 65),(R Z5269 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6350,Z2610,Z2610⟩,⟨Z3589,(R Z7280 u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3827,(R Z7596 u64 64),(R u68 Z164 68)⟩,⟨Z1090,(R Z4874 u78 78),Z1090,Z1090⟩,⟨Z1928,Z5572,Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R Z6672 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4066 u15 15),(R Z7758 u64 64),(R u4 Z347 4)⟩,⟨(R Z1311 u28 28),(R Z5011 u15 15),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u121 Z2123 121),Z5782,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6857,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4471,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R Z5148 u86 86),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2318 u46 46),Z6129,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3417,(R Z7081 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4754 u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,Z5302,Z1752,Z1752⟩,⟨Z2666,(R Z6449 u28 28),Z2666,Z2666⟩,⟨Z3635,(R Z7342 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,Z7413,(R u65 Z22 65)⟩,⟨Z956,(R Z4783 u78 78),Z956,Z956⟩,⟨Z1805,Z5377,Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R Z6502 u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3866,Z7655,(R u65 Z208 65)⟩,⟨Z1158,(R (R Z4915 u15 15) u86 86),Z1158,Z1158⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R Z6747 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4121 u86 86),(R Z7824 u111 111),(R u65 Z415 65)⟩,⟨(R u27 Z1353 27),(R Z5050 u15 15),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨Z3231,Z6959,Z3231,Z3231⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4548,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),(R Z5192 u86 86),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6246,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3491,(R Z7144 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3737,Z7447,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4820 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5523,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6549,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3954,(R Z7687 u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨Z1182,(R Z4942 u15 15),Z1182,Z1182⟩,⟨Z2022,Z5716,Z2022,Z2022⟩,⟨(R u121 Z2944 121),Z6787,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z464,Z4190,Z464,Z464⟩,⟨Z1470,(R (R Z5080 u86 86) u109 109),Z1470,Z1470⟩,⟨Z2217,Z5993,Z2217,Z2217⟩,⟨Z3317,Z7009,Z3317,Z3317⟩⟩,⟨⟨Z732,(R Z4629 u109 109),Z732,Z732⟩,⟨(R u32 Z1620 32),Z5249,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2576,(R Z6305 u28 28),Z2576,Z2576⟩,⟨Z3539,Z7229,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3784,Z7503,(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),(R Z4854 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z5546,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R Z6618 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z328,(R Z4015 u78 78),(R (R Z7726 u28 28) u64 64),Z328⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z4993 u15 15),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u112 Z2067 112),Z5755,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2980 121),(R Z6829 u28 28),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z541,Z4250,Z541,Z541⟩,⟨Z1499,(R (R Z5130 u86 86) u109 109),Z1499,Z1499⟩,⟨(R u60 Z2252 60),Z6062,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4737 u15 15) u78 78),Z758,Z758⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨(R Z2634 u59 59),Z6370,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3595,(R Z7292 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3831,(R Z7635 u28 28),(R u68 Z168 68)⟩,⟨Z1098,(R (R Z4881 u78 78) u109 109),Z1098,Z1098⟩,⟨(R Z1946 u46 46),Z5580,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6686 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4078 u15 15),(R Z7768 u64 64),(R u68 Z361 68)⟩,⟨Z1320,(R Z5016 u15 15),Z1320,Z1320⟩,⟨Z2138,(R Z5794 u109 109),Z2138,Z2138⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6877 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4490,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1517,(R Z5155 u86 86),Z1517,Z1517⟩,⟨(R u112 (R u110 Z2385 110) 112),Z6146,(R u112 (R u110 Z2385 110) 112),(R u112 (R u110 Z2385 110) 112)⟩,⟨Z3424,(R Z7107 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z882,(R (R Z4759 u78 78) u86 86),Z882,Z882⟩,⟨Z1762,Z5330,Z1762,Z1762⟩,⟨(R u56 Z2672 56),Z6455,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3644,(R Z7347 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R Z7361 u64 64),(R u1 Z5 1)⟩,⟨Z899,(R (R Z4767 u78 78) u86 86),Z899,Z899⟩,⟨Z1776,(R Z5355 u109 109),Z1776,Z1776⟩,⟨(R u56 Z2679 56),Z6462,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u68 Z173 68),Z3839,(R (R Z7642 u28 28) u64 64),(R u68 Z173 68)⟩,⟨Z1129,(R Z4896 u78 78),Z1129,Z1129⟩,⟨Z1954,Z5657,Z1954,Z1954⟩,⟨(R u56 Z2865 56),Z6725,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4088 u15 15),(R Z7800 u111 111),(R u68 Z372 68)⟩,⟨Z1328,(R Z5024 u15 15),Z1328,Z1328⟩,⟨(R Z2157 u46 46),Z5809,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3180 u64 64),(R Z6898 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z595,Z4507,Z595,Z595⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5163 u86 86),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2412,Z6174,Z2412,Z2412⟩,⟨Z3443,(R Z7119 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z7428,(R u65 Z27 65)⟩,⟨(R Z969 u91 91),(R Z4790 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1816,Z5389,Z1816,Z1816⟩,⟨(R u53 Z2731 53),(R Z6515 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3876,Z7665,(R u65 Z219 65)⟩,⟨Z1165,(R Z4923 u15 15),Z1165,Z1165⟩,⟨Z1986,(R Z5686 u109 109),Z1986,Z1986⟩,⟨(R u121 Z2930 121),(R Z6768 u28 28),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4134 u86 86),(R (R Z7841 u64 64) u111 111),(R u65 Z427 65)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z5062 u86 86),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩,⟨(R Z3237 u59 59),Z6973,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z655,Z4582,Z655,Z655⟩,⟨Z1593,Z5207,Z1593,Z1593⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6262,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3501,(R Z7162 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3753,Z7455,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4839 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5531,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z6562,Z2753,Z2753⟩⟩,⟨⟨Z291,(R Z3984 u78 78),(R (R Z7694 u28 28) u111 111),Z291⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z4967 u15 15),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R Z2028 u111 111),Z5724,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z6795 u28 28),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z488 u78 78),Z4213,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1475,(R Z5104 u86 86),Z1475,Z1475⟩,⟨Z2230,Z6010,Z2230,Z2230⟩,⟨Z3327,(R Z7026 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z739,Z4686,Z739,Z739⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5259,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨Z2600,Z6318,Z2600,Z2600⟩,⟨Z3568,Z7250,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3792,(R Z7530 u64 64),(R u4 Z156 4)⟩,⟨Z1077,(R Z4862 u78 78),Z1077,Z1077⟩,⟨(R u117 Z1903 117),Z5554,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6642 u111 111),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨Z334,(R Z4029 u78 78),Z7746,Z334⟩,⟨(R u121 Z1279 121),(R Z5001 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5763 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3039 121),Z6839,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1504 32),(R Z5138 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2273 112),Z6094,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3384,(R Z7071 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1735,Z5284,Z1735,Z1735⟩,⟨Z2649,Z6409,Z2649,Z2649⟩,⟨Z3616,Z7302,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,Z7375,(R u1 Z12 1)⟩,⟨Z914,(R Z4773 u78 78),Z914,Z914⟩,⟨Z1789,Z5364,Z1789,Z1789⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6490 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3858,Z7646,(R u1 Z180 1)⟩,⟨Z1135,(R (R Z4905 u15 15) u86 86),Z1135,Z1135⟩,⟨(R u110 Z1961 110),Z5663,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R u56 Z2880 56) u64 64),(R Z6737 u28 28),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4102 u15 15),Z7810,(R u68 Z379 68)⟩,⟨Z1335,(R (R Z5031 u15 15) u109 109),Z1335,Z1335⟩,⟨Z2166,(R Z5827 u109 109),Z2166,Z2166⟩,⟨(R u110 Z3196 110),(R Z6916 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R Z620 u15 15),Z4520,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5170 u86 86) u109 109),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2423 u15 15) u48 48),Z6202,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3456,Z7128,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7438 u28 28),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R Z4797 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z5403,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R (R Z6531 u28 28) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z237,Z3880,(R Z7672 u64 64),Z237⟩,⟨Z1175,(R Z4928 u15 15),Z1175,Z1175⟩,⟨Z2001,Z5701,Z2001,Z2001⟩,⟨(R u121 Z2936 121),(R Z6776 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,(R (R Z4158 u86 86) u109 109),Z436,Z436⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5067 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2196,Z5978,Z2196,Z2196⟩,⟨(R Z3258 u111 111),(R Z6981 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z663,Z4601,Z663,Z663⟩,⟨(R (R Z1600 u91 91) u96 96),Z5226,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6282 u111 111),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3527,(R Z7187 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R Z7473 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4844 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5536,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6568 u64 64),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4002 u78 78),(R Z7699 u28 28),(R Z306 u15 15)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z4971 u15 15) u109 109),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u56 Z2036 56),(R Z5731 u109 109),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2953 57),(R Z6818 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R Z4222 u109 109),Z493,Z493⟩,⟨Z1485,(R Z5109 u86 86),Z1485,Z1485⟩,⟨(R Z2238 u111 111),Z6030,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3339,Z7046,Z3339,Z3339⟩⟩,⟨⟨Z748,Z4702,Z748,Z748⟩,⟨(R u65 Z1689 65),Z5266,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z6338 u111 111),Z2607,Z2607⟩,⟨Z3575,(R Z7264 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3809,(R Z7577 u64 64),(R u68 Z161 68)⟩,⟨Z1084,(R (R Z4868 u78 78) u109 109),Z1084,Z1084⟩,⟨(R Z1919 u109 109),(R Z5561 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2817 53),(R Z6662 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4048 u78 78),(R Z7753 u64 64),(R u4 Z341 4)⟩,⟨Z1296,(R Z5006 u15 15),Z1296,Z1296⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z6846,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4418,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1510,(R Z5143 u86 86),Z1510,Z1510⟩,⟨(R Z2292 u124 124),Z6122,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3412,Z7077,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4750 u15 15) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5291 u109 109),Z1744,Z1744⟩,⟨Z2662,Z6426,Z2662,Z2662⟩,⟨Z3625,(R Z7332 u28 28),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R (R Z7396 u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u27 Z926 27),(R Z4778 u78 78),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1797,Z5373,Z1797,Z1797⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6494 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,(R Z7651 u64 64),(R u65 Z202 65)⟩,⟨Z1153,(R (R Z4911 u15 15) u86 86),Z1153,Z1153⟩,⟨Z1966,Z5670,Z1966,Z1966⟩,⟨(R (R u56 Z2884 56) u64 64),Z6743,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4116 u15 15),(R Z7820 u111 111),(R u1 Z392 1)⟩,⟨Z1339,(R Z5045 u15 15),Z1339,Z1339⟩,⟨(R u110 Z2174 110),Z5855,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u110 Z3204 110),Z6936,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R Z646 u78 78),Z4535,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1557 32),(R Z5182 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6222 u111 111),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3472,Z7135,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3729,(R (R Z7443 u28 28) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),(R Z4816 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5417,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6541,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z250,Z3884,(R Z7681 u64 64),Z250⟩,⟨Z1179,(R Z4935 u15 15),Z1179,Z1179⟩,⟨Z2010,Z5711,Z2010,Z2010⟩,⟨(R u121 Z2941 121),(R Z6782 u28 28),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z459,(R Z4182 u86 86),Z459,Z459⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5074 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2210 u59 59),(R Z5986 u28 28),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R Z3263 u111 111),(R (R Z6991 u28 28) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z675 u46 46),Z4614,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 Z1608 32),Z5233,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6298,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3534,Z7220,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R Z7488 u64 64),(R u4 Z144 4)⟩,⟨(R u53 Z1039 53),(R Z4850 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1871,Z5542,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6602,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z322,(R Z4012 u78 78),(R (R Z7711 u28 28) u64 64),Z322⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z4978 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u112 Z2058 112),Z5745,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2977 121),Z6823,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z526,Z4235,Z526,Z526⟩,⟨Z1496,(R Z5127 u86 86),Z1496,Z1496⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨Z3353,(R Z7057 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4733 u15 15) u78 78) u86 86),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1700 65),Z5271,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6358 u28 28),Z2611,Z2611⟩,⟨Z3591,(R Z7282 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3828,(R Z7604 u64 64),(R u68 Z165 68)⟩,⟨Z1093,(R Z4875 u78 78),Z1093,Z1093⟩,⟨Z1937,Z5575,Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R Z6678 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4073 u15 15),(R Z7760 u111 111),(R u4 Z351 4)⟩,⟨Z1316,(R Z5012 u15 15),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z5788,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6861,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4474,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1514 32),(R (R Z5149 u86 86) u109 109),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2319 u46 46),Z6130,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3418,(R Z7084 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z859,(R (R Z4756 u78 78) u86 86),Z859,Z859⟩,⟨Z1755,Z5305,Z1755,Z1755⟩,⟨(R u56 Z2667 56),(R Z6450 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3637,(R Z7343 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z7423 u28 28),(R u65 Z23 65)⟩,⟨(R Z964 u91 91),(R Z4785 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1808,Z5380,Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z6506 u28 28),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3868,(R Z7657 u111 111),(R u65 Z212 65)⟩,⟨Z1160,(R (R Z4916 u15 15) u86 86),Z1160,Z1160⟩,⟨Z1977,Z5678,Z1977,Z1977⟩,⟨(R u57 Z2926 57),Z6754,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4122 u86 86),(R (R Z7831 u64 64) u111 111),(R u65 Z418 65)⟩,⟨(R u27 Z1355 27),(R Z5056 u15 15),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2178,Z5914,Z2178,Z2178⟩,⟨(R (R Z3232 u59 59) u64 64),Z6964,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4549,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u27 Z1564 27),Z5198,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z6249 u28 28),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3495,Z7150,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3738,Z7448,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4821 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),(R Z5524 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6550,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z3974 u15 15) u78 78),(R Z7688 u28 28),(R Z277 u86 86)⟩,⟨(R u32 Z1184 32),(R (R Z4944 u15 15) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2024 u111 111),(R Z5717 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2945 121),Z6788,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z466,Z4198,Z466,Z466⟩,⟨Z1471,(R Z5082 u86 86),Z1471,Z1471⟩,⟨Z2219,Z5994,Z2219,Z2219⟩,⟨Z3319,Z7010,Z3319,Z3319⟩⟩,⟨⟨Z733,(R Z4642 u109 109),Z733,Z733⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z5250 u109 109),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2581,(R Z6306 u28 28),Z2581,Z2581⟩,⟨Z3540,(R Z7237 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3786,(R Z7511 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1064 117),(R Z4857 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),Z5549,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z6622,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z329,(R Z4016 u78 78),(R (R (R Z7731 u28 28) u64 64) u111 111),Z329⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z4994 u15 15) u109 109),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R Z2079 u120 120),Z5756,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2981 121),(R Z6830 u28 28),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4251,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1500,(R Z5132 u86 86),Z1500,Z1500⟩,⟨(R u60 Z2256 60),Z6070,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3373,(R Z7065 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4739 u15 15) u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1718,(R Z5277 u109 109),Z1718,Z1718⟩,⟨(R Z2635 u59 59),(R Z6390 u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3596,Z7295,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3832,(R Z7637 u28 28),(R u68 Z169 68)⟩,⟨Z1099,(R (R Z4882 u78 78) u109 109),Z1099,Z1099⟩,⟨(R Z1948 u46 46),Z5586,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),(R Z6702 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4080 u15 15),(R Z7781 u64 64),(R u68 Z365 68)⟩,⟨Z1322,(R Z5019 u15 15),Z1322,Z1322⟩,⟨Z2140,(R Z5795 u109 109),Z2140,Z2140⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6882 u64 64) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4493,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,(R Z5156 u86 86),Z1518,Z1518⟩,⟨(R u112 (R u110 Z2386 110) 112),Z6150,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨Z3425,Z7108,Z3425,Z3425⟩⟩,⟨⟨Z885,(R (R (R Z4760 u78 78) u86 86) u109 109),Z885,Z885⟩,⟨Z1763,Z5338,Z1763,Z1763⟩,⟨(R u56 Z2673 56),Z6456,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3645,(R (R Z7352 u28 28) u64 64),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3674,Z7364,(R u1 Z7 1)⟩,⟨Z905,(R Z4768 u78 78),Z905,Z905⟩,⟨Z1782,Z5358,Z1782,Z1782⟩,⟨(R u60 (R u56 Z2683 56) 60),Z6466,(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3840,Z7643,(R u68 Z174 68)⟩,⟨Z1130,(R Z4897 u78 78),Z1130,Z1130⟩,⟨(R u110 Z1955 110),Z5658,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u56 Z2869 56),Z6732,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4090 u15 15) u109 109),Z7801,(R u68 Z373 68)⟩,⟨Z1329,(R Z5027 u15 15),Z1329,Z1329⟩,⟨(R Z2159 u46 46),Z5816,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6904,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z599,Z4510,Z599,Z599⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5164 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2413,Z6182,Z2413,Z2413⟩,⟨Z3446,(R Z7122 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7433 u64 64),(R u65 Z28 65)⟩,⟨Z970,(R (R Z4791 u78 78) u109 109),Z970,Z970⟩,⟨Z1817,(R Z5392 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R Z6526 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z225,Z3877,(R Z7666 u64 64),Z225⟩,⟨Z1166,(R Z4925 u15 15),Z1166,Z1166⟩,⟨Z1995,Z5693,Z1995,Z1995⟩,⟨(R u121 Z2932 121),Z6769,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4144 u86 86),(R Z7842 u64 64),(R u65 Z428 65)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5063 u86 86),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨Z3242,Z6976,Z3242,Z3242⟩⟩,⟨⟨Z657,Z4586,Z657,Z657⟩,⟨Z1594,Z5223,Z1594,Z1594⟩,⟨Z2507,Z6266,Z2507,Z2507⟩,⟨Z3503,(R (R Z7171 u64 64) u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3754,(R Z7460 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4840 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z5532,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z6565 u64 64),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3986 u78 78),(R Z7695 u28 28),(R Z302 u15 15)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z4968 u15 15),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2029 u111 111),(R Z5726 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6798,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z490,Z4214,Z490,Z490⟩,⟨Z1476,(R Z5105 u86 86),Z1476,Z1476⟩,⟨Z2235,(R Z6018 u111 111),Z2235,Z2235⟩,⟨Z3331,(R Z7028 u111 111),Z3331,Z3331⟩⟩,⟨⟨Z742,Z4690,Z742,Z742⟩,⟨Z1659,(R Z5260 u109 109),Z1659,Z1659⟩,⟨Z2601,Z6322,Z2601,Z2601⟩,⟨Z3570,Z7252,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3801,(R Z7567 u28 28),(R u4 Z157 4)⟩,⟨Z1079,(R Z4863 u78 78),Z1079,Z1079⟩,⟨(R u117 Z1907 117),Z5557,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6646,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4032 u78 78),(R Z7747 u64 64),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R Z5002 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2097 57),(R Z5766 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6842,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4382,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,(R Z5139 u86 86),Z1505,Z1505⟩,⟨(R u112 Z2275 112),(R Z6098 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3385,Z7072,Z3385,Z3385⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4745 u15 15) u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1736,(R Z5286 u109 109),Z1736,Z1736⟩,⟨Z2659,Z6410,Z2659,Z2659⟩,⟨Z3617,(R Z7304 u111 111),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3683,(R Z7380 u111 111),(R u1 Z14 1)⟩,⟨(R Z915 u86 86),(R Z4774 u78 78),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1790,(R Z5365 u109 109),Z1790,Z1790⟩,⟨(R Z2715 u120 120),(R Z6491 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z182 1),Z3859,Z7647,(R u1 Z182 1)⟩,⟨Z1137,(R (R Z4907 u15 15) u86 86),Z1137,Z1137⟩,⟨Z1963,(R Z5664 u109 109),Z1963,Z1963⟩,⟨(R (R u56 Z2881 56) u64 64),Z6738,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨Z384,(R Z4104 u15 15),(R (R Z7816 u64 64) u111 111),Z384⟩,⟨Z1336,(R (R Z5034 u15 15) u109 109),Z1336,Z1336⟩,⟨(R u110 Z2167 110),(R Z5830 u109 109),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u110 Z3198 110),Z6922,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z621 u15 15),Z4529,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,(R (R Z5171 u86 86) u109 109),Z1553,Z1553⟩,⟨(R (R Z2425 u15 15) u48 48),Z6206,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3469,Z7131,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,(R Z7439 u28 28),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4798 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z5407,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6533,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z242,Z3881,(R Z7675 u111 111),Z242⟩,⟨Z1176,(R (R Z4929 u15 15) u109 109),Z1176,Z1176⟩,⟨Z2002,Z5707,Z2002,Z2002⟩,⟨(R u121 Z2937 121),Z6777,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,(R Z4166 u86 86),Z440,Z440⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5068 u86 86),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2198,Z5981,Z2198,Z2198⟩,⟨Z3259,(R Z6982 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z664,Z4603,Z664,Z664⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5227 u109 109),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6286,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3528,Z7189,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R Z7478 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4847 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z5537,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),Z6570,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z316,(R Z4004 u78 78),(R Z7700 u28 28),Z316⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4973 u15 15),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u56 Z2040 56),Z5738,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u57 Z2954 57),Z6819,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4230,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1487,(R Z5110 u86 86),Z1487,Z1487⟩,⟨Z2239,Z6034,Z2239,Z2239⟩,⟨Z3341,(R Z7052 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z752,Z4705,Z752,Z752⟩,⟨(R u65 Z1692 65),Z5267,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z6342,Z2608,Z2608⟩,⟨Z3577,Z7272,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3823,(R Z7586 u28 28),(R u68 Z162 68)⟩,⟨Z1087,(R Z4870 u78 78),Z1087,Z1087⟩,⟨Z1924,(R Z5564 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6666,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4053 u15 15),Z7754,(R u4 Z345 4)⟩,⟨Z1305,(R Z5007 u15 15),Z1305,Z1305⟩,⟨(R u121 Z2117 121),Z5778,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z6847 u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4469,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1511 32),(R Z5146 u86 86),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2310,(R Z6125 u28 28),Z2310,Z2310⟩,⟨Z3413,(R Z7079 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4751 u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,Z5298,Z1746,Z1746⟩,⟨Z2663,Z6442,Z2663,Z2663⟩,⟨Z3632,Z7333,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R Z7397 u64 64),(R u65 Z20 65)⟩,⟨(R u27 Z935 27),(R Z4779 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1802,(R Z5374 u109 109),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R Z6495 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3863,Z7653,(R u65 Z206 65)⟩,⟨Z1154,(R (R Z4912 u15 15) u86 86),Z1154,Z1154⟩,⟨(R u110 Z1968 110),Z5671,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2916 57),(R Z6745 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4118 u15 15),Z7821,(R u1 Z395 1)⟩,⟨Z1340,(R Z5046 u15 15),Z1340,Z1340⟩,⟨(R u110 Z2175 110),Z5856,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3206,Z6938,Z3206,Z3206⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4536,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5185 u86 86),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6226,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3475,(R Z7136 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3733,Z7444,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4817 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z5521,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6545,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3885,(R Z7685 u111 111),Z251⟩,⟨Z1180,(R Z4936 u15 15),Z1180,Z1180⟩,⟨Z2013,Z5712,Z2013,Z2013⟩,⟨(R u121 Z2942 121),Z6783,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z461,(R Z4186 u86 86),Z461,Z461⟩,⟨Z1447,(R Z5076 u86 86),Z1447,Z1447⟩,⟨(R Z2212 u59 59),Z5989,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u112 Z3293 112),(R Z7000 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z676 u46 46),Z4615,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 Z1609 32),Z5234,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6301,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3536,(R Z7227 u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3782,(R Z7501 u28 28),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R (R Z4851 u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),(R Z5543 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z6606,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z323,(R Z4013 u78 78),(R Z7712 u28 28),Z323⟩,⟨(R u57 Z1242 57),(R Z4991 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2061 112),Z5752,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2978 121),Z6827,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z532,Z4246,Z532,Z532⟩,⟨Z1497,(R Z5128 u86 86),Z1497,Z1497⟩,⟨(R u60 Z2245 60),Z6054,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3355,Z7058,Z3355,Z3355⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4734 u15 15) u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1703 65),Z5272,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6361,Z2613,Z2613⟩,⟨Z3593,(R Z7286 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3829,(R Z7633 u28 28),(R u68 Z166 68)⟩,⟨Z1095,(R (R Z4877 u78 78) u109 109),Z1095,Z1095⟩,⟨Z1940,Z5576,Z1940,Z1940⟩,⟨(R u53 Z2822 53),Z6682,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4074 u15 15),(R Z7762 u64 64),(R u4 Z352 4)⟩,⟨Z1317,(R (R Z5013 u15 15) u109 109),Z1317,Z1317⟩,⟨(R Z2131 u109 109),(R Z5790 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6868 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4478,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1515 32),(R Z5151 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2320 u46 46),Z6138,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3420,Z7085,Z3420,Z3420⟩⟩,⟨⟨Z864,(R (R Z4757 u78 78) u86 86),Z864,Z864⟩,⟨Z1760,Z5306,Z1760,Z1760⟩,⟨(R u60 Z2668 60),Z6453,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3641,(R Z7344 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7424,(R u65 Z24 65)⟩,⟨Z966,(R Z4787 u78 78),Z966,Z966⟩,⟨Z1813,Z5381,Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z6510 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3873,(R Z7659 u64 64),(R u65 Z213 65)⟩,⟨Z1161,(R (R Z4919 u15 15) u86 86),Z1161,Z1161⟩,⟨Z1981,Z5679,Z1981,Z1981⟩,⟨(R u57 Z2927 57),(R Z6763 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4123 u86 86),(R Z7832 u64 64),(R u65 Z421 65)⟩,⟨(R u27 Z1358 27),(R Z5057 u86 86),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u110 Z2179 110),Z5947,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R (R Z3233 u59 59) u64 64),Z6966,(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R Z651 u109 109),Z4551,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u27 Z1566 27),Z5199,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u112 Z2498 112),(R Z6250 u28 28),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3496,(R Z7155 u111 111),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3739,(R Z7450 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4824 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5526,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z6557 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z3976 u15 15) u78 78),(R Z7689 u28 28),(R (R Z279 u78 78) u86 86)⟩,⟨(R u56 Z1186 56),(R Z4947 u15 15),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2025 u111 111),Z5719,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2946,(R Z6790 u111 111),Z2946,Z2946⟩⟩,⟨⟨Z469,Z4206,Z469,Z469⟩,⟨Z1472,(R Z5086 u86 86),Z1472,Z1472⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨Z3321,(R Z7013 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z734,(R Z4644 u109 109),Z734,Z734⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5253,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨Z2582,Z6309,Z2582,Z2582⟩,⟨Z3563,(R Z7242 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3787,(R Z7513 u28 28),(R u4 Z153 4)⟩,⟨(R u117 Z1065 117),(R Z4858 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1888 53),Z5550,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2787 117),(R Z6626 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z330,(R (R Z4020 u78 78) u109 109),(R (R Z7732 u28 28) u64 64),Z330⟩,⟨(R u121 Z1268 121),(R Z4996 u15 15),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨(R u121 Z2982 121),(R Z6831 u28 28),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4290,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1501 32),(R Z5133 u86 86),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u60 Z2258 60),Z6078,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4740 u15 15) u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1723,Z5279,Z1723,Z1723⟩,⟨(R Z2639 u59 59),Z6394,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3613,(R Z7296 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3833,(R Z7638 u28 28),(R u68 Z170 68)⟩,⟨Z1100,(R Z4889 u78 78),Z1100,Z1100⟩,⟨(R Z1949 u46 46),Z5653,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4082 u15 15),(R Z7790 u64 64),(R u68 Z366 68)⟩,⟨Z1325,(R Z5020 u15 15),Z1325,Z1325⟩,⟨Z2145,Z5802,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6883 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4494,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1519,(R (R Z5157 u86 86) u109 109),Z1519,Z1519⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z6158 u111 111),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3427,Z7109,Z3427,Z3427⟩⟩,⟨⟨Z887,(R (R Z4762 u78 78) u86 86),Z887,Z887⟩,⟨Z1764,Z5352,Z1764,Z1764⟩,⟨(R u60 Z2674 60),Z6457,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3647,Z7353,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R Z7369 u64 64),(R u1 Z8 1)⟩,⟨(R Z911 u86 86),(R Z4770 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1787,Z5362,Z1787,Z1787⟩,⟨(R u60 (R u56 Z2684 56) 60),Z6470,(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩⟩,⟨⟨Z175,Z3841,Z7644,Z175⟩,⟨Z1131,(R Z4903 u78 78),Z1131,Z1131⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R u56 Z2871 56),Z6733,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4092 u15 15) u109 109),(R Z7805 u111 111),(R u68 Z377 68)⟩,⟨Z1330,(R Z5028 u15 15),Z1330,Z1330⟩,⟨(R Z2161 u46 46),(R Z5823 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6910,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z605,Z4514,Z605,Z605⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5166 u86 86) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2415,(R Z6190 u28 28),Z2415,Z2415⟩,⟨Z3454,(R Z7126 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7434 u28 28),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4793 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R Z5395 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R (R Z6529 u28 28) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z3878,(R Z7670 u111 111),Z228⟩,⟨Z1169,(R Z4926 u15 15),Z1169,Z1169⟩,⟨Z1998,Z5696,Z1998,Z1998⟩,⟨(R u121 Z2933 121),Z6773,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4148 u86 86),(R (R Z7847 u64 64) u111 111),(R u65 Z430 65)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5064 u86 86),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2193,Z5970,Z2193,Z2193⟩,⟨Z3244,(R Z6979 u111 111),Z3244,Z3244⟩⟩,⟨⟨Z658,Z4598,Z658,Z658⟩,⟨Z1595,Z5224,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6270,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3505,(R Z7172 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7466,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,(R (R Z4841 u78 78) u109 109),Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z5533,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z6566 u64 64),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3988 u78 78),(R (R Z7696 u28 28) u64 64),(R Z303 u15 15)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z4969 u15 15),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2030,(R Z5727 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2951 57),(R Z6805 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4218,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1479,(R Z5106 u86 86),Z1479,Z1479⟩,⟨(R Z2236 u111 111),Z6022,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3333,(R (R Z7035 u64 64) u111 111),Z3333,Z3333⟩⟩,⟨⟨Z743,Z4692,Z743,Z743⟩,⟨(R u1 Z1663 1),Z5262,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6326,Z2602,Z2602⟩,⟨Z3572,(R Z7254 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3803,Z7568,(R u4 Z158 4)⟩,⟨Z1081,(R Z4866 u78 78),Z1081,Z1081⟩,⟨(R u117 Z1909 117),Z5558,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6650 u64 64),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4042 u78 78),Z7749,(R u4 Z339 4)⟩,⟨Z1288,(R Z5003 u15 15),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5767 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u60 Z3066 60),Z6843,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u4 Z555 4),Z4398,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1508,(R (R Z5140 u86 86) u109 109),Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z6106,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3386,Z7073,Z3386,Z3386⟩⟩,⟨⟨Z811,(R (R Z4746 u15 15) u78 78),Z811,Z811⟩,⟨Z1738,(R Z5287 u109 109),Z1738,Z1738⟩,⟨Z2660,Z6418,Z2660,Z2660⟩,⟨Z3619,Z7305,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3684,(R Z7387 u64 64),(R u1 Z16 1)⟩,⟨Z917,(R Z4775 u78 78),Z917,Z917⟩,⟨Z1791,Z5371,Z1791,Z1791⟩,⟨(R Z2716 u124 124),(R Z6492 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3860,(R Z7649 u111 111),(R u1 Z186 1)⟩,⟨Z1146,(R (R Z4909 u15 15) u86 86),Z1146,Z1146⟩,⟨(R u110 Z1964 110),Z5666,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u56 Z2882 56),Z6739,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z387,(R Z4113 u15 15),(R Z7817 u64 64),Z387⟩,⟨Z1337,(R (R Z5035 u15 15) u109 109),Z1337,Z1337⟩,⟨(R u110 Z2169 110),(R Z5831 u109 109),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u110 Z3200 110),Z6932,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z637,Z4530,Z637,Z637⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5178 u86 86),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6210,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3470,Z7132,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R (R Z7441 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R u4 Z986 4),(R Z4814 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),Z5410,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6537,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z248,Z3882,Z7676,Z248⟩,⟨Z1177,(R Z4931 u15 15),Z1177,Z1177⟩,⟨Z2003,Z5708,Z2003,Z2003⟩,⟨(R u121 Z2938 121),(R Z6778 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z452,(R Z4168 u86 86),Z452,Z452⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5071 u86 86),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2202,Z5982,Z2202,Z2202⟩,⟨(R Z3260 u111 111),(R Z6985 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z666,Z4604,Z666,Z666⟩,⟨(R (R Z1602 u91 91) u96 96),Z5229,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6290 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3530,Z7195,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R Z7482 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4848 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),Z5540,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z6578,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z317,(R Z4008 u78 78),(R Z7703 u28 28),Z317⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z4974 u15 15),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u56 Z2042 56),Z5741,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2955 57),Z6820,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z520,Z4233,Z520,Z520⟩,⟨Z1490,(R Z5113 u86 86),Z1490,Z1490⟩,⟨(R Z2240 u111 111),Z6038,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3351,Z7053,Z3351,Z3351⟩⟩,⟨⟨(R Z753 u111 111),Z4730,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1694 65),Z5268,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2609,(R Z6346 u64 64),Z2609,Z2609⟩,⟨Z3579,(R Z7275 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3826,(R (R Z7587 u28 28) u64 64),(R u68 Z163 68)⟩,⟨Z1088,(R Z4871 u78 78),Z1088,Z1088⟩,⟨Z1925,(R Z5565 u109 109),Z1925,Z1925⟩,⟨(R u53 Z2819 53),(R Z6670 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4058 u15 15),Z7757,(R u4 Z346 4)⟩,⟨(R Z1310 u28 28),(R Z5010 u15 15),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z6855 u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4470,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1512 32),(R Z5147 u86 86),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R Z2316 u46 46),(R Z6126 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3415,Z7080,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4752 u78 78) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5301,Z1750,Z1750⟩,⟨Z2665,(R Z6446 u64 64),Z2665,Z2665⟩,⟨Z3633,Z7334,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R Z7400 u28 28),(R u65 Z21 65)⟩,⟨Z940,(R Z4782 u78 78),Z940,Z940⟩,⟨Z1803,Z5376,Z1803,Z1803⟩,⟨(R u53 Z2722 53),(R Z6497 u28 28),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3864,Z7654,(R u65 Z207 65)⟩,⟨Z1157,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1157,Z1157⟩,⟨(R u110 Z1970 110),(R Z5672 u109 109),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2917 57),Z6746,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4120 u15 15),(R Z7822 u64 64),(R u1 Z398 1)⟩,⟨(R u27 Z1352 27),(R Z5049 u15 15),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2176,Z5862,Z2176,Z2176⟩,⟨Z3211,Z6940,Z3211,Z3211⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4546,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5186 u86 86),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6234,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3489,Z7139,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3735,Z7445,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5522,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6546,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z254,Z3886,(R (R Z7686 u64 64) u111 111),Z254⟩,⟨Z1181,(R Z4940 u15 15),Z1181,Z1181⟩,⟨Z2016,Z5715,Z2016,Z2016⟩,⟨(R u121 Z2943 121),Z6784,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z462,(R Z4188 u86 86),Z462,Z462⟩,⟨Z1469,(R Z5077 u86 86),Z1469,Z1469⟩,⟨(R Z2215 u59 59),Z5990,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7008 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4626 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 Z1614 32),Z5248,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,Z6302,Z2560,Z2560⟩,⟨Z3538,Z7228,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3783,Z7502,(R u4 Z148 4)⟩,⟨(R u53 Z1043 53),(R Z4853 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),Z5545,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),Z6610,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z327,(R Z4014 u78 78),(R (R Z7722 u28 28) u64 64),Z327⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z4992 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u112 Z2065 112),(R Z5753 u109 109),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2979 121),(R Z6828 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4249,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1498,(R Z5129 u86 86),Z1498,Z1498⟩,⟨(R u60 Z2250 60),Z6061,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4735 u15 15) u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1706,Z5275,Z1706,Z1706⟩,⟨Z2623,Z6362,Z2623,Z2623⟩,⟨Z3594,(R (R Z7291 u64 64) u111 111),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3830,(R Z7634 u28 28),(R u68 Z167 68)⟩,⟨Z1097,(R (R Z4878 u78 78) u109 109),Z1097,Z1097⟩,⟨(R Z1945 u46 46),Z5579,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6685 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4076 u15 15),(R (R Z7767 u64 64) u111 111),(R u4 Z353 4)⟩,⟨Z1319,(R Z5015 u15 15),Z1319,Z1319⟩,⟨Z2136,(R Z5791 u109 109),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6873 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4482 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1516 32),(R Z5152 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2321,Z6142,Z2321,Z2321⟩,⟨Z3422,Z7097,Z3422,Z3422⟩⟩,⟨⟨Z877,(R (R Z4758 u78 78) u86 86),Z877,Z877⟩,⟨Z1761,Z5312,Z1761,Z1761⟩,⟨(R u60 (R u56 Z2671 56) 60),Z6454,(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,⟨Z3642,(R Z7346 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7425,(R u65 Z25 65)⟩,⟨(R Z967 u91 91),(R Z4788 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1814,Z5385,Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z6513 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3874,Z7661,(R u65 Z214 65)⟩,⟨Z1163,(R (R Z4920 u15 15) u86 86),Z1163,Z1163⟩,⟨Z1982,(R Z5682 u109 109),Z1982,Z1982⟩,⟨(R u57 Z2928 57),Z6764,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4124 u86 86),(R Z7834 u111 111),(R u65 Z422 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5059 u86 86),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u110 Z2180 110),Z5954,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z6970 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z653,Z4566,Z653,Z653⟩,⟨Z1568,(R Z5200 u109 109),Z1568,Z1568⟩,⟨(R u112 Z2499 112),Z6253,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3498,(R Z7157 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3741,Z7451,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4825 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z5527,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),(R Z6558 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z3980 u78 78) u86 86),(R Z7691 u28 28),(R (R Z280 u78 78) u86 86)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z4950 u15 15),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2026,Z5720,Z2026,Z2026⟩,⟨(R u60 (R u57 Z2947 57) 60),Z6791,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z476,Z4210,Z476,Z476⟩,⟨Z1473,(R Z5087 u86 86),Z1473,Z1473⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨Z3323,Z7017,Z3323,Z3323⟩⟩,⟨⟨Z736,Z4673,Z736,Z736⟩,⟨(R (R u32 Z1630 32) u64 64),Z5256,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2585,Z6310,Z2585,Z2585⟩,⟨Z3564,(R Z7246 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3789,(R Z7520 u28 28),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z4859 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R Z5551 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6630,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z332,(R Z4026 u78 78),(R Z7740 u64 64),Z332⟩,⟨(R u121 Z1270 121),(R Z4997 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),Z5760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3036 121),(R Z6833 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4293,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1502 32),(R Z5136 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2264 u48 48),Z6082,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3376,(R Z7067 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4741 u15 15) u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1729,Z5280,Z1729,Z1729⟩,⟨Z2647,(R Z6398 u64 64),Z2647,Z2647⟩,⟨Z3614,Z7297,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3835,(R (R Z7640 u28 28) u111 111),(R u68 Z171 68)⟩,⟨Z1101,(R Z4892 u78 78),Z1101,Z1101⟩,⟨(R Z1950 u46 46),Z5654,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2847 117),(R Z6710 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4084 u15 15),(R (R Z7795 u64 64) u111 111),(R u68 Z367 68)⟩,⟨Z1326,(R (R Z5021 u15 15) u109 109),Z1326,Z1326⟩,⟨Z2151,Z5805,Z2151,Z2151⟩,⟨Z3158,Z6886,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),Z4505,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1520,(R Z5159 u86 86),Z1520,Z1520⟩,⟨(R u110 Z2391 110),Z6162,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3430,(R Z7117 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z888,(R (R Z4763 u78 78) u86 86),Z888,Z888⟩,⟨Z1765,Z5353,Z1765,Z1765⟩,⟨(R u60 Z2675 60),Z6458,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38789 ok38789)
