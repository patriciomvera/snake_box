import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31804 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726492) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 9372080992216517935150) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 1022435873675477028) (lf 59928820162573) (lf 59928820162573)) (node (lf 1728691) (lf 990900779605344276) (lf 1728691) (lf 1728691))) (node (node (lf 1646737) (lf 126450682773511) (lf 1646737) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 117654187327542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308434414017740820) (lf 124809335472216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 115457101795695841518534718) (lf 999902481704796186) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5570256915) (lf 138546787041308) (lf 5570256915) (lf 5570256915)) (node (lf 34638441930791) (lf 112156629172300) (lf 34638441930791) (lf 34638441930791)) (node (lf 16913244364) (lf 7969741114352389636108) (lf 16913244364) (lf 16913244364)) (node (lf 3522861) (lf 120960775880792) (lf 3522861) (lf 3522861))) (node (node (lf 14966595739) (lf 918828888426643500) (lf 14966595739) (lf 14966595739)) (node (lf 55531042086981) (lf 1135033558256894048) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257833) (lf 990882087504740366) (lf 15638257833) (lf 15638257833)) (node (lf 3375457) (lf 882808893406216248) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335429) (lf 963865986829303854) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 918833286473154612) (lf 12416524453) (lf 12416524453)) (node (lf 990906280989769868) (lf 1022425978875985968) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023543) (lf 120957017702422) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 126450682986501) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1135033558256894006) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 846754804666581004) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 103365100175396) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 113256140750876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416614568) (lf 1144027563506171982) (lf 12416614568) (lf 12416614568)) (node (lf 139652943757518) (lf 7969822179145682452492) (lf 139652943757518) (lf 139652943757518)) (node (lf 3359035) (lf 7969849213937586257956) (lf 3359035) (lf 3359035))) (node (node (lf 14966841487) (lf 1026915279752134700) (lf 14966841487) (lf 14966841487)) (node (lf 98531217785703672605851654) (lf 124805308334094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859755) (lf 140750105985038) (lf 1859755) (lf 1859755)) (node (lf 3391851) (lf 1153040264211398712) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155205) (lf 98962489376775) (lf 1155205) (lf 1155205)) (node (lf 24741897609229) (lf 5637619766) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439695047) (lf 140749837197368) (lf 122609439695047) (lf 122609439695047)) (node (lf 7852597337) (lf 999902481436360726) (lf 7852597337) (lf 7852597337))) (node (node (lf 1171471) (lf 1144040758115811430) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 1135020364117164090) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 8559955859918876213260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326223) (lf 972874287273410608) (lf 3326223) (lf 3326223))) (node (node (lf 1253401) (lf 138546787385372) (lf 1253401) (lf 1253401)) (node (lf 138551150149804) (lf 1135024762163740756) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731139018789) (lf 1153025967607234572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 990896382766727206) (lf 3342661) (lf 3342661))) (node (node (lf 1351717) (lf 1026916379263418414) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 124807187447830) (lf 5436416071) (lf 5436416071)) (node (lf 17248886993) (lf 990876590349172756) (lf 17248886993) (lf 17248886993)) (node (lf 3506553) (lf 140751448539216) (lf 3506553) (lf 3506553)))) (node (node (node (lf 598033) (lf 126450682740743) (lf 598033) (lf 598033)) (node (lf 846773498580123812) (lf 1144026463994478646) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027432137) (lf 140752723623998) (lf 14027432137) (lf 14027432137)) (node (lf 1711436586065756268) (lf 120957017735194) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5436219409) (lf 95663954444316) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 125351037190202) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311374549144) (lf 792721504743063564) (lf 119311374549144) (lf 119311374549144)) (node (lf 3490077) (lf 891817190561988670) (lf 3490077) (lf 3490077))) (node (node (lf 14564139161) (lf 963864884029079596) (lf 14564139161) (lf 14564139161)) (node (lf 21475344440) (lf 1144052852273938516) (lf 21475344440) (lf 21475344440)) (node (lf 135805324288199) (lf 1153043559793541132) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 999902483181191216) (lf 3490133) (lf 3490133))) (node (node (lf 8412526040113757855876) (lf 927837186790375470) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564335817) (lf 124807321747518) (lf 14564335817) (lf 14564335817)) (node (lf 679987) (lf 7231952420594004721684) (lf 679987) (lf 679987)) (node (lf 3506559) (lf 990900782826569796) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155655) (lf 810742499852582956) (lf 155655) (lf 155655)) (node (lf 7046766631) (lf 963869282075590708) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 1022418281623388198) (lf 114912724082885) (lf 114912724082885)) (node (lf 958565) (lf 990910675210141716) (lf 958565) (lf 958565))) (node (node (lf 7379454317793767374980) (lf 112159112200268) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1144031961552699446) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106587159) (lf 124809469722718) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310257855) (lf 990899680496353306) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14161191059) (lf 5637619740) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1144026463994544204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701915) (lf 846773496364531724) (lf 69825498701915) (lf 69825498701915)) (node (lf 3457327) (lf 17181671584) (lf 3457327) (lf 3457327))) (node (node (lf 12819112079) (lf 963864884029325356) (lf 12819112079) (lf 12819112079)) (node (lf 97926681115943860034904068) (lf 124805308317708) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909421) (lf 1153012773601722382) (lf 909421) (lf 909421)) (node (lf 3490145) (lf 999902483718062136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 1035923580733145134) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 963869282344288308) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 1044959919931719728) (lf 52232238784583) (lf 52232238784583)) (node (lf 974903) (lf 990883187553255446) (lf 974903) (lf 974903))) (node (node (lf 24740957921293) (lf 117656670388310) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 963882476215304250) (lf 3288719377) (lf 3288719377)) (node (lf 119311441649815) (lf 8190993956846249820172) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211529) (lf 140748495519780) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 117653516222492) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716906541208) (lf 8486466157483194499150) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556818512) (lf 1153022669072302092) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506491) (lf 1044956070835716132) (lf 3506491) (lf 3506491))) (node (node (lf 999903581619568782) (lf 9298185928430976794668) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 127008023060679) (lf 140752723230734) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501029) (lf 990900779202691086) (lf 8389501029) (lf 8389501029)) (node (lf 3482023) (lf 1153043562746331192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 122887) (lf 1144013270325116980) (lf 122887) (lf 122887)) (node (lf 11068532859376786292748) (lf 125351036928054) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 936862535504150670) (lf 138001461510206) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1693418338862694456) (lf 1153029266813255702) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 9961593105863934074886) (lf 94561892663324) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12148170899) (lf 6443139130) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 6493929530858903093260) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277077) (lf 972878685319921720) (lf 3277077) (lf 3277077))) (node (node (lf 3825410069) (lf 7895990184446622285868) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 126450683035732) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 7969885229540465754124) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260743) (lf 1044956070969933862) (lf 3260743) (lf 3260743))) (node (node (lf 88255274414891845003001860) (lf 918829986595946542) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 124809334931478) (lf 5973286981) (lf 5973286981)) (node (lf 17181769936) (lf 936836693356052500) (lf 17181769936) (lf 17181769936)) (node (lf 3375485) (lf 122060556173406) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605869320014184452) (lf 139646432886789) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498580074636) (lf 113256140750902) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5839167571) (lf 124809335308356) (lf 5839167571) (lf 5839167571)) (node (lf 141304224719069) (lf 990888685379911706) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14026940559) (lf 98962489376796) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 125351037239354) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564262040) (lf 936836692819181580) (lf 14564262040) (lf 14564262040)) (node (lf 3260709) (lf 140750240350270) (lf 3260709) (lf 3260709))) (node (node (lf 50031738707987) (lf 1135001672419295276) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1135024762163822678) (lf 1597507) (lf 1597507)) (node (lf 1108013067185963206) (lf 720658413281001486) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3490135) (lf 990896383437815856) (lf 3490135) (lf 3490135))) (node (node (lf 56628540203047) (lf 95663552102446) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302231115) (lf 124809066578008) (lf 5302231115) (lf 5302231115)) (node (lf 2007267) (lf 936852086518841364) (lf 2007267) (lf 2007267)) (node (lf 95666437472284) (lf 990910678565584966) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 286731) (lf 1144008872278605868) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1035926877187260468) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 1022431475763118118) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566549) (lf 1153043560330412052) (lf 8389566549) (lf 8389566549))) (node (node (lf 9597722763) (lf 1144027563506122759) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 138546787336246) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 1044959923018727518) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443547838) (lf 990910675612794906) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12013756563) (lf 125351036928028) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 1135019264605683788) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232909938767) (lf 7674638245168773726220) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 990888686051000356) (lf 3375413) (lf 3375413))) (node (node (lf 12819062935) (lf 963864884297777196) (lf 12819062935) (lf 12819062935)) (node (lf 8412634141899923931268) (lf 1022424876948422668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909411) (lf 1153018271159943182) (lf 909411) (lf 909411)) (node (lf 3424613) (lf 990896383974686776) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 98964972453940) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 1144013269855060020) (lf 3959808043) (lf 3959808043)) (node (lf 52232104534031) (lf 124807187726392) (lf 52232104534031) (lf 52232104534031)) (node (lf 7986798679) (lf 846777895082197014) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 125351037239303) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702697) (lf 1135019264605519930) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 6493920523659648335884) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 972868789715271718) (lf 3326217) (lf 3326217))) (node (node (lf 10256777027746147745798) (lf 138546787287068) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957843482) (lf 1144027563506221134) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811075) (lf 936852085981970444) (lf 811075) (lf 811075)) (node (lf 3408193) (lf 846777896155938854) (lf 3408193) (lf 3408193))) (node (node (lf 2617548835) (lf 810743596881182766) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 124807187431444) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389500973) (lf 1044956069359321102) (lf 8389500973) (lf 8389500973)) (node (lf 3506547) (lf 999903583498125374) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1171591) (lf 113254932594695) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 927853678659469366) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 16846127292) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 990910675344359446) (lf 1024123) (lf 1024123))) (node (node (lf 13892968591) (lf 94564442800156) (lf 13892968591) (lf 13892968591)) (node (lf 31339638464533) (lf 139646433132602) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 7674521151578461880332) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 107764757299268) (lf 3211543) (lf 3211543))) (node (node (lf 10805780631) (lf 810742494550982700) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148527) (lf 126450683084884) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099005867797004452) (lf 1153035863212032012) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3490125) (lf 990893084902883376) (lf 3490125) (lf 3490125))) (node (node (lf 125906229436579) (lf 95663551889454) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 1130507970409906202) (lf 7047159881) (lf 7047159881)) (node (lf 140753059315888) (lf 7231862348601457147924) (lf 140753059315888) (lf 140753059315888)) (node (lf 3473789) (lf 990899682912272446) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1384583) (lf 113258623778874) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 117653516222518) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 1022431477910601798) (lf 14430134467) (lf 14430134467)) (node (lf 1153060609606975676) (lf 7969822186842263846938) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11879587985) (lf 112155286749212) (lf 11879587985) (lf 11879587985)) (node (lf 134702322458773) (lf 1135032458745249850) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696389844702937114) (lf 6493992581253686394892) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227943) (lf 140750643003460) (lf 3227943) (lf 3227943))) (node (node (lf 10403070090) (lf 963864884029112364) (lf 10403070090) (lf 10403070090)) (node (lf 13624713411) (lf 126450683084890) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 990876589946519566) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342681) (lf 1153035865627951152) (lf 3342681) (lf 3342681))) (node (node (lf 88859811120685952419553286) (lf 1144009971320127534) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 127558583844968) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 140750106034196) (lf 2023651) (lf 2023651)) (node (lf 8925921308) (lf 1044956073788506192) (lf 8925921308) (lf 8925921308))))) (node (node (node (node (lf 548899) (lf 95666437570606) (lf 548899) (lf 548899)) (node (lf 11879653543) (lf 98962086772788) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1022418282294476848) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980549861) (lf 103364831658006) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403045515) (lf 6443139079) (lf 10403045515) (lf 10403045515)) (node (lf 792729753094504590) (lf 139646433230902) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103367511405016791359471638) (lf 5534662810227242549260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 1153043560733065242) (lf 3195139) (lf 3195139))) (node (node (lf 46731190509587) (lf 112156629106716) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825639465) (lf 963883575726997582) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579599) (lf 1153018271025725452) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424567) (lf 7969822192339821985828) (lf 3424567) (lf 3424567))) (node (node (lf 14966841499) (lf 94564443177004) (lf 14966841499) (lf 14966841499)) (node (lf 1630279) (lf 124809334849548) (lf 1630279) (lf 1630279)) (node (lf 811051) (lf 855787292823371790) (lf 811051) (lf 811051)) (node (lf 3408231) (lf 990899682509619256) (lf 3408231) (lf 3408231)))) (node (node (node (lf 106501) (lf 98961684070407) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 9371972909123995729972) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945547) (lf 1022431476971077688) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114783959) (lf 891816090379272214) (lf 17114783959) (lf 17114783959))) (node (node (lf 918813498284261508) (lf 1144039658604183652) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 113255738097722) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 103365905481776) (lf 3162383) (lf 3162383))) (node (node (lf 118207768879251) (lf 1035945568885194780) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685050028) (lf 9372081009808703979598) (lf 12685050028) (lf 12685050028)) (node (lf 1859779) (lf 140750105968652) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 936852087726800934) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 95663149203502) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 138003474448404) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7449927727) (lf 720658413683654676) (lf 7449927727) (lf 7449927727)) (node (lf 3408249) (lf 999907981544636486) (lf 3408249) (lf 3408249)))) (node (node (node (lf 204807) (lf 8926265398) (lf 204807) (lf 204807)) (node (lf 103915728511141) (lf 112156629106742) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448525) (lf 972881979761164350) (lf 14027448525) (lf 14027448525)) (node (lf 2072827) (lf 792721505682587674) (lf 2072827) (lf 2072827))) (node (node (lf 3288473615) (lf 95661404307484) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 1035945568885194810) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510288969) (lf 8559964867118130970636) (lf 6510288969) (lf 6510288969)) (node (lf 3326231) (lf 14765490336) (lf 3326231) (lf 3326231))) (node (node (lf 12416393365) (lf 810742497369554988) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 1135032458745249876) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1153040261258608652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 891816092124102704) (lf 3244369) (lf 3244369))) (node (node (lf 6641602578041397330052) (lf 1135002771930955822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 124805576917028) (lf 15638012103) (lf 15638012103)) (node (lf 974947) (lf 990888684977258516) (lf 974947) (lf 974947)) (node (lf 3383707) (lf 1153040264614051902) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 8926265402) (lf 1384581) (lf 1384581)) (node (lf 91276186993368266130636814) (lf 126450682986550) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933972369429) (lf 1044959921408114758) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902529118) (lf 855787293628678170) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 6040240156) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1144052852273938490) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810636) (lf 8560027917512914272268) (lf 1810636) (lf 1810636)) (node (lf 3375405) (lf 140750777221190) (lf 3375405) (lf 3375405))) (node (node (lf 1279038238836817932) (lf 1135001672419328044) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 1135033558256894042) (lf 14161633475) (lf 14161633475)) (node (lf 7047258185) (lf 936836692953399310) (lf 7047258185) (lf 7047258185)) (node (lf 3473755) (lf 140752253747248) (lf 3473755) (lf 3473755))) (node (node (lf 8486285992611741450374) (lf 95663954804782) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1022418281489170468) (lf 13893197963) (lf 13893197963)) (node (lf 2056403) (lf 8191210134026410508308) (lf 2056403) (lf 2056403)) (node (lf 113258757996572) (lf 1153043564893814872) (lf 113258757996572) (lf 113258757996572)))))) (node (node (node (node (node (lf 155653) (lf 138547525812252) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 98959939256372) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 124809335046180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224480056518695862450) (lf 1153030366190682132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1384601) (lf 138547391594554) (lf 1384601) (lf 1384601)) (node (lf 97318524510375) (lf 1026938369496236086) (lf 97318524510375) (lf 97318524510375)) (node (lf 12544308436063486509076) (lf 1022439175700070488) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141304358953183) (lf 140750106083354) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10134659219) (lf 139646432886812) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930775) (lf 1026932871938080844) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826911) (lf 990883186882166796) (lf 1826911) (lf 1826911)) (node (lf 3359023) (lf 140751985180760) (lf 3359023) (lf 3359023))) (node (node (lf 10805764239) (lf 9298077842039919706156) (lf 10805764239) (lf 10805764239)) (node (lf 97926090784102505085681668) (lf 1144052852273938528) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 1153011674090078222) (lf 15638241481) (lf 15638241481)) (node (lf 3408225) (lf 936852088934760504) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597573) (lf 95666437832750) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 963869282075836468) (lf 15637749925) (lf 15637749925)) (node (lf 990904631520952460) (lf 1022431476434206768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1040503) (lf 140748227002390) (lf 1040503) (lf 1040503))) (node (node (lf 7453250302387237781643) (lf 126452763508820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 1144040757645852726) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653084887) (lf 7010402336126691033100) (lf 135804653084887) (lf 135804653084887)) (node (lf 3547567) (lf 882795697656070180) (lf 3547567) (lf 3547567))) (node (node (lf 83418980840614172431630340) (lf 1026933971449659420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416614552) (lf 963883575995449422) (lf 12416614552) (lf 12416614552)) (node (lf 53332690018385) (lf 990893082486964236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 990896382632509476) (lf 3391803) (lf 3391803))) (node (node (lf 855771900466610318) (lf 1135001672419639340) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217821732469624815622) (lf 1022418280012775438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 990896381156114446) (lf 2056363) (lf 2056363)) (node (lf 3441003) (lf 999920075904106552) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1220741) (lf 1026919680013271092) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 117653516009526) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 140752723574840) (lf 113813078204559) (lf 113813078204559)) (node (lf 7047159865) (lf 140750106050582) (lf 7047159865) (lf 7047159865))) (node (node (lf 9961448974183116652550) (lf 1144040757645852679) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959840803) (lf 1144027563506122810) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061472918) (lf 1153002877862707212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178773) (lf 120958091526192) (lf 3178773) (lf 3178773))) (node (node (lf 1677910037) (lf 139646433230876) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1144031961552699476) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 7969876222341210996748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 1153025969352065062) (lf 3162439) (lf 3162439))) (node (node (lf 55528894341157) (lf 1035923578652377134) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022424877619511318) (lf 5973286983) (lf 5973286983)) (node (lf 17248886961) (lf 1153006176934510612) (lf 17248886961) (lf 17248886961)) (node (lf 3539321) (lf 120960776110168) (lf 3539321) (lf 3539321)))) (node (node (node (lf 335897) (lf 138546787041285) (lf 335897) (lf 335897)) (node (lf 792728653582860428) (lf 113255335444534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432081) (lf 1022425980218163268) (lf 14027432081) (lf 14027432081)) (node (lf 208915598884980) (lf 140748227035162) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 9731956877) (lf 98959670804508) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 126450683035706) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564376728) (lf 103364831576076) (lf 14564376728) (lf 14564376728)) (node (lf 3522845) (lf 936853186835775550) (lf 3522845) (lf 3522845))) (node (node (lf 7969822190145161576596) (lf 94564040228908) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 21475344432) (lf 117654187360342) (lf 21475344432) (lf 21475344432)) (node (lf 135805324288167) (lf 1153049057351761932) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408215) (lf 1044938479454978096) (lf 3408215) (lf 3408215))) (node (node (lf 1368103) (lf 927837187193028654) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 124807724400708) (lf 15638077641) (lf 15638077641)) (node (lf 111830139851395718072385586) (lf 990893083023835156) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539327) (lf 1153030369411907652) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286727) (lf 94566925910060) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 98962086740020) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 124807187578918) (lf 121510062301387) (lf 121510062301387)) (node (lf 958549) (lf 1153040261795479572) (lf 958549) (lf 958549))) (node (node (lf 1006739467) (lf 1026932874152804428) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 6443188278) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775721031) (lf 127558584336488) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153061709118619870) (lf 990900780007997466) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10403111059) (lf 117653516009500) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 963882476483821644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332690001999) (lf 7010555458514021908492) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178801) (lf 140752387833950) (lf 3178801) (lf 3178801))) (node (node (lf 14966595727) (lf 94564443127852) (lf 14966595727) (lf 14966595727)) (node (lf 125907571876035) (lf 1022418279878557708) (lf 125907571876035) (lf 125907571876035)) (node (lf 893027) (lf 846773496498749454) (lf 893027) (lf 893027)) (node (lf 3514795) (lf 1044938479991849016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 1135002772535476270) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 963869282746941492) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 140752723509296) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800679) (lf 1153012774138593302) (lf 8523800679) (lf 8523800679))) (node (node (lf 42334217805837) (lf 117656670437462) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 112156226453562) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415255) (lf 1152999579327774732) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227913) (lf 792724804620124198) (lf 3227913) (lf 3227913))) (node (node (lf 98966248267908) (lf 6040485916) (lf 98966248267908) (lf 98966248267908)) (node (lf 34638576115739) (lf 9371909873022863589454) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556769360) (lf 855787292689154060) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522875) (lf 846773498109362214) (lf 3522875) (lf 3522875))) (node (node (lf 999903581619536014) (lf 9371972904725949218860) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 118211393151171) (lf 140754333843470) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315693645) (lf 1153030365788028942) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 1153049060304551992) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 8925954102) (lf 188423) (lf 188423)) (node (lf 11068532859376786243596) (lf 126450682773558) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 999913480378728590) (lf 124807724630084) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13872483031964266987576) (lf 990900779739562006) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 13892722831) (lf 94563637493788) (lf 13892722831) (lf 13892722831)) (node (lf 98968060313746) (lf 125351037141050) (lf 98968060313746) (lf 98968060313746)) (node (lf 5973401685) (lf 6789077436038792790028) (lf 5973401685) (lf 5973401685)) (node (lf 3293461) (lf 120958628397112) (lf 3293461) (lf 3293461))) (node (node (lf 5972893717) (lf 783720899202629676) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 138546787336276) (lf 4228309039) (lf 4228309039)) (node (lf 134705812644005) (lf 990900779068473356) (lf 134705812644005) (lf 134705812644005)) (node (lf 3342663) (lf 140752253665318) (lf 3342663) (lf 3342663))) (node (node (lf 88255274414894044227608580) (lf 927837185984905262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 1022439171270885398) (lf 7047028805) (lf 7047028805)) (node (lf 17181769904) (lf 972865490375082004) (lf 17181769904) (lf 17181769904)) (node (lf 3391869) (lf 17181671612) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1106053) (lf 139646903238710) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 1026933971449659446) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1022439174357893188) (lf 6107603027) (lf 6107603027)) (node (lf 141304224719037) (lf 1153018271965249562) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10805715085) (lf 1026919677798285340) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 126450683084858) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232909840411) (lf 120957017620492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309861) (lf 936856485370658884) (lf 3309861) (lf 3309861))) (node (node (lf 50031738707979) (lf 1144008871808253996) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1144031961552781398) (lf 4765294659) (lf 4765294659)) (node (lf 1108013067185963174) (lf 7305586271203111387150) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3178841) (lf 1153025970023153712) (lf 3178841) (lf 3178841))) (node (node (lf 88858040197222780681601030) (lf 95663954755630) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996995) (lf 15235514528) (lf 5167996995) (lf 5167996995)) (node (lf 2007251) (lf 972880883537870868) (lf 2007251) (lf 2007251)) (node (lf 98964972404764) (lf 1153040265150922822) (lf 98964972404764) (lf 98964972404764))))) (node (node (node (node (lf 548875) (lf 810743599364210734) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1135006070465806388) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 1022435873809694758) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566517) (lf 990876590483390486) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403029131) (lf 117656670355540) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 139646433181750) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 140752723886174) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067261) (lf 1153040262198132762) (lf 17249067261) (lf 17249067261))) (node (node (lf 14161240211) (lf 138546787074076) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 1144026463994642508) (lf 3825655861) (lf 3825655861)) (node (lf 69825364451415) (lf 990888684440387596) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 1153018272636338212) (lf 3424565) (lf 3424565))) (node (node (lf 14966546583) (lf 8412679162496524402732) (lf 14966546583) (lf 14966546583)) (node (lf 1026930679425286276) (lf 1022425976460066828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909387) (lf 846777894545326094) (lf 909387) (lf 909387)) (node (lf 3457381) (lf 8191210153817619808312) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 918833288956182580) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 1035926877187604532) (lf 11745468587) (lf 11745468587)) (node (lf 52232104501263) (lf 1022421581366280248) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986798647) (lf 990893083158052886) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552835723) (lf 126452763508832) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 1144026463994478650) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 6789068428839538032652) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 120957420437542) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 139646433132572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104749883086422042) (lf 1035941170838765646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811043) (lf 972880883000999948) (lf 811043) (lf 811043)) (node (lf 3440961) (lf 990893084231794726) (lf 3440961) (lf 3440961))) (node (node (lf 11208532131) (lf 95661404373038) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 1130507970007253012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315497005) (lf 140752253468686) (lf 7315497005) (lf 7315497005)) (node (lf 3539315) (lf 140750240579646) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1237127) (lf 8926167094) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 112155823800374) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750412365) (lf 127558584074344) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040507) (lf 999920073622405142) (lf 1040507) (lf 1040507))) (node (node (lf 7600842263877932630150) (lf 1035922479140667420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716797751741530148) (lf 117653784674362) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510288981) (lf 7969669056758351577100) (lf 6510288981) (lf 6510288981)) (node (lf 3227927) (lf 108864268927046) (lf 3227927) (lf 3227927))) (node (node (lf 12416393367) (lf 810742494819418156) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 138546787385428) (lf 69823216705591) (lf 69823216705591)) (node (lf 1044961022799544484) (lf 990910674673270796) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440975) (lf 1153022671488221232) (lf 3440975) (lf 3440975))) (node (node (lf 99517413531813) (lf 95663954542638) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 1022424877887946778) (lf 13490512069) (lf 13490512069)) (node (lf 974965) (lf 990883187419037716) (lf 974965) (lf 974965)) (node (lf 3506557) (lf 990906279982137406) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1646727) (lf 8926167098) (lf 1646727) (lf 1646727)) (node (lf 34637770743847) (lf 6040485942) (lf 34637770743847) (lf 34637770743847)) (node (lf 14430134419) (lf 1022435875957178438) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606779068) (lf 990893083426488346) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14027071633) (lf 113254932594716) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 1144039658134208570) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 6789140486433576091660) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260711) (lf 936857584882286662) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 94564040261676) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 138546787385434) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 792721504877281294) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 990910677089189936) (lf 3359067) (lf 3359067))) (node (node (lf 96218610196643) (lf 963865983809404974) (lf 96218610196643) (lf 96218610196643)) (node (lf 13758980291) (lf 17181728928) (lf 13758980291) (lf 13758980291)) (node (lf 2023635) (lf 7674701299961603538964) (lf 2023635) (lf 2023635)) (node (lf 9060139036) (lf 999920078051590232) (lf 9060139036) (lf 9060139036))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918829990421299246) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 98962489425972) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 124807187660848) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549813) (lf 855771900197453846) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 9060483156) (lf 11476787339) (lf 11476787339)) (node (lf 855780697969082510) (lf 1035953265466703926) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 122610110882003) (lf 720654015100207116) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260675) (lf 747687708834709540) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 113255335444508) (lf 46731190542357) (lf 46731190542357)) (node (lf 466985) (lf 113255738146894) (lf 466985) (lf 466985)) (node (lf 14967038159) (lf 846777894411108364) (lf 14967038159) (lf 14967038159)) (node (lf 3473719) (lf 990893084097576996) (lf 3473719) (lf 3473719))) (node (node (lf 12819030159) (lf 1026915279752085548) (lf 12819030159) (lf 12819030159)) (node (lf 56630151028807) (lf 138003474382860) (lf 56630151028807) (lf 56630151028807)) (node (lf 614443) (lf 936852086116188174) (lf 614443) (lf 614443)) (node (lf 3424615) (lf 990906279579484216) (lf 3424615) (lf 3424615)))) (node (node (node (lf 172037) (lf 963869285229969460) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 9372080995515052818484) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 972878681226281016) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781975) (lf 936852086653059094) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046280383705464964) (lf 1144039658738401380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 113256140750906) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 7969660049559096819724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 855780696961564720) (lf 3211535) (lf 3211535))) (node (node (lf 14429659287) (lf 1144031961552699420) (lf 14429659287) (lf 14429659287)) (node (lf 138551150149804) (lf 117653784674388) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859747) (lf 7969849200743446724620) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 972880884745830438) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 963865983540707374) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1044959918052671508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523735119) (lf 990874391325884436) (lf 8523735119) (lf 8523735119)) (node (lf 3424633) (lf 140750777450566) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598023) (lf 9060483126) (lf 598023) (lf 598023)) (node (lf 97318390243469) (lf 1026932871938015286) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858316945) (lf 124809335259198) (lf 114912858316945) (lf 114912858316945)) (node (lf 2089211) (lf 103364831690778) (lf 2089211) (lf 2089211))) (node (node (lf 5435957263) (lf 927837185984806940) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 1135024762163740730) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 1153003977374351372) (lf 6510288921) (lf 6510288921)) (node (lf 3244315) (lf 122058408460382) (lf 3244315) (lf 3244315))) (node (node (lf 14563877013) (lf 9371756731943835041836) (lf 14563877013) (lf 14563877013)) (node (lf 17047216302) (lf 1144039658134208596) (lf 17047216302) (lf 17047216302)) (node (lf 108203214782563847118798918) (lf 999920072951316492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 936852088397889584) (lf 3375445) (lf 3375445))) (node (node (lf 8412490009117514285188) (lf 1144009971319914542) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399365) (lf 124805711134758) (lf 14027399365) (lf 14027399365)) (node (lf 974931) (lf 1153018271562596372) (lf 974931) (lf 974931)) (node (lf 3408255) (lf 999920076306759742) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1646725) (lf 9060483130) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 138546787287094) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 124809335406672) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093884496544902529086) (lf 936852086921494554) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111379) (lf 6442893340) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 927853679062138956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2064605) (lf 1153011673955860492) (lf 2064605) (lf 2064605)) (node (lf 3391789) (lf 972891879459455056) (lf 3391789) (lf 3391789))) (node (node (lf 10805797015) (lf 1144008871808286764) (lf 10805797015) (lf 10805797015)) (node (lf 8338874188302428700867) (lf 1144040757645852762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258153) (lf 972865489972428814) (lf 7047258153) (lf 7047258153)) (node (lf 3490139) (lf 1153043562209460272) (lf 3490139) (lf 3490139))) (node (node (lf 1035920284480454790) (lf 1144009971320176686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 927853687049044106) (lf 124807187562532) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 1153025968144105492) (lf 2056371) (lf 2056371)) (lf 117656804573212))))) (node (node (node (node (node (lf 548869) (lf 139647037456412) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 927840484519755828) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 1044959919126413348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007157) (lf 990906277163565076) (lf 2007157) (lf 2007157))) (node (node (lf 1646745) (lf 138547525812282) (lf 1646745) (lf 1646745)) (node (lf 105015240155307) (lf 1035945568885194806) (lf 105015240155307) (lf 105015240155307)) (node (lf 1761367) (lf 1044959922616074328) (lf 1761367) (lf 1761367)) (node (lf 141304358953151) (lf 990896381961420826) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10403094675) (lf 112155286781980) (lf 10403094675) (lf 10403094675)) (node (lf 31339772698647) (lf 1035940071327039564) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034775) (lf 1153012773467504652) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408175) (lf 122060555944030) (lf 3408175) (lf 3408175))) (node (node (lf 12819112087) (lf 927836087278747692) (lf 12819112087) (lf 12819112087)) (node (lf 97926681079912863791333380) (lf 9371981942711529554020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 846767998940528654) (lf 15638241449) (lf 15638241449)) (node (lf 3440993) (lf 972880885953790008) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138823) (lf 95666437881902) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 98962086985780) (lf 12416589993) (lf 12416589993)) (node (lf 990906280989720716) (lf 972874283179769904) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 974951) (lf 1153011674626949142) (lf 974951) (lf 974951))) (node (node (lf 1155085) (lf 138547391594580) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1144052852273938486) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881943) (lf 7969633027961332547596) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 120957286219812) (lf 3383707) (lf 3383707))) (node (node (lf 810731505810817156) (lf 1035941170838618140) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 963883576398102606) (lf 101716906541208) (lf 101716906541208)) (node (lf 1585320401457315920) (lf 8191183108030599725068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 8191327236412815376420) (lf 3440955) (lf 3440955))) (node (node (lf 999887088542466190) (lf 1144008871808598060) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 98531217821735768226848774) (lf 1022424877082640398) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1663147) (lf 1153025967741452302) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 1044956072177893432) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1351813) (lf 1035926879268028468) (lf 1351813) (lf 1351813)) (node (lf 11068262641749675245580) (lf 6040272950) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122609439662223) (lf 140749837393976) (lf 122609439662223) (lf 122609439662223)) (node (lf 1693418338862825560) (lf 990896381692985366) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9961593089371192508422) (lf 1144052852743716988) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959840787) (lf 117653516222522) (lf 3959840787) (lf 3959840787)) (node (lf 9076798001593970114710) (lf 6051207673089068548108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 140749300826160) (lf 3195157) (lf 3195157))) (node (node (lf 3825410071) (lf 783720897055146028) (lf 3825410071) (lf 3825410071)) (node (lf 4228341815) (lf 6443188308) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 990899679556829196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 1153035864956862502) (lf 3211591) (lf 3211591))) (node (node (lf 88253503491431971867082756) (lf 1135002771930923054) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1022425977131155478) (lf 7047028807) (lf 7047028807)) (node (lf 15638077617) (lf 103364831641620) (lf 15638077617) (lf 15638077617)) (node (lf 3187075) (lf 999917877149286488) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598041) (lf 138547391594550) (lf 598041) (lf 598041)) (node (lf 846773498580123788) (lf 963883575726948406) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 941365585509941392) (lf 1022431477776384068) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 208915598884972) (lf 990883187821690906) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10805715087) (lf 98959939239964) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 138546787336250) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 855771899526365196) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195173) (lf 120959031050302) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 94564442882092) (lf 1269787) (lf 1269787)) (node (lf 175926021652528) (lf 1144031961552732246) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108608413863) (lf 990873291411587086) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424599) (lf 140750106263600) (lf 3424599) (lf 3424599))) (node (node (lf 56628540153895) (lf 9371873826633658515502) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638143177) (lf 124807858618438) (lf 15638143177) (lf 15638143177)) (node (lf 2023669) (lf 1153022669609173012) (lf 2023669) (lf 2023669)) (node (lf 8926167047) (lf 990910678431367236) (lf 8926167047) (lf 8926167047))))) (node (node (node (node (lf 548871) (lf 94566925942828) (lf 548871) (lf 548871)) (node (lf 3825541157) (lf 98962489393204) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 1022424878693253158) (lf 114912724082829) (lf 114912724082829)) (node (lf 958517) (lf 999920073488187412) (lf 958517) (lf 958517))) (node (node (lf 1812045835) (lf 113258623828046) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155279) (lf 125351037190198) (lf 105015240155279) (lf 105015240155279)) (node (lf 65427317923927) (lf 17181728988) (lf 65427317923927) (lf 65427317923927)) (node (lf 1153061709118619838) (lf 990906277566218266) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12013723795) (lf 6040272924) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 112156629221452) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 7231916387398939181068) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244337) (lf 140753058922600) (lf 3244337) (lf 3244337))) (node (node (lf 14966841505) (lf 1135001672419541036) (lf 14966841505) (lf 14966841505)) (node (lf 125907840311491) (lf 124807187365900) (lf 125907840311491) (lf 125907840311491)) (node (lf 893003) (lf 7674638246268285353998) (lf 893003) (lf 893003)) (node (lf 3375461) (lf 140750106329144) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 1144009971790233646) (lf 1335435) (lf 1335435)) (node (lf 3154485291) (lf 9371909858729212428340) (lf 3154485291) (lf 3154485291)) (node (lf 61029271347279) (lf 140754334122032) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523800663) (lf 846773497035620374) (lf 8523800663) (lf 8523800663))) (node (node (lf 80999653353768227677749252) (lf 1144031961552699399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 112156629106746) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 5534689831825006821388) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 828753601639153702) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 6443139100) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 113256140849230) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 882808890453426188) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 990888686185218086) (lf 3350935) (lf 3350935))) (node (node (lf 999903581216882830) (lf 9298194935630231552044) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127007486173379) (lf 124805308383252) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693613) (lf 1153035863346249742) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 972881985733853246) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 112159112134710) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 138546787074102) (lf 97318390292645) (lf 97318390292645)) (node (lf 999913480378695822) (lf 124809066807384) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1693418338057388088) (lf 1153030366324899862) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11745222795) (lf 963864884028997660) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 126450682986554) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 846759202713157644) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326229) (lf 140749837697080) (lf 3326229) (lf 3326229))) (node (node (lf 5973155865) (lf 8412499018511429255212) (lf 5973155865) (lf 5973155865)) (node (lf 8523341879) (lf 139646433181780) (lf 8523341879) (lf 8523341879)) (node (lf 128108474179749) (lf 7969930265536739541004) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375437) (lf 1153043561538371622) (lf 3375437) (lf 3375437))) (node (node (lf 99517413499043) (lf 95663149236270) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 1044959918186889238) (lf 5973352521) (lf 5973352521)) (node (lf 15570960560) (lf 120957017686036) (lf 15570960560) (lf 15570960560)) (node (lf 3416479) (lf 140752388063326) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187975) (lf 139646432886791) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 1135020364117164086) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107619411) (lf 1044959921273897028) (lf 6107619411) (lf 6107619411)) (node (lf 141304224522429) (lf 846777895350632474) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11879456909) (lf 1035926877187244060) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 138546787385402) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002698) (lf 1044923083876270092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326245) (lf 972885282389688388) (lf 3326245) (lf 3326245))) (node (node (lf 10404224881745549475850) (lf 918828887084318764) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5570617411) (lf 9372081014206750490710) (lf 5570617411) (lf 5570617411)) (node (lf 1044962122311188646) (lf 990874390923231246) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211609) (lf 1153029268558086192) (lf 3211609) (lf 3211609))) (node (node (lf 88859811084653856798556166) (lf 1026916379263664174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 16846127264) (lf 6107537483) (lf 6107537483)) (node (lf 2007219) (lf 120958896734228) (lf 2007219) (lf 2007219)) (node (lf 98959536390151) (lf 999920076843630662) (lf 98959536390151) (lf 98959536390151))))) (node (node (node (node (lf 286739) (lf 95666437537838) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 1144013269854765108) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 1044959919260631078) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 792721505414152214) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476770955) (lf 6443139077) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 126450683084854) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 140754334498910) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249059068) (lf 999920073890840602) (lf 17249059068) (lf 17249059068))) (node (node (lf 7748434236364146507923) (lf 139646432919580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 9371981929517390020684) (lf 466999) (lf 466999)) (node (lf 69825364451407) (lf 8191147079233580695564) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359031) (lf 846777896021721124) (lf 3359031) (lf 3359031))) (node (node (lf 12819062927) (lf 8486466138791496826924) (lf 12819062927) (lf 12819062927)) (node (lf 1026932878448541828) (lf 1022431474018287628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909355) (lf 990893082621181966) (lf 909355) (lf 909355)) (node (lf 3506533) (lf 1153025970560024632) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 927840488210939956) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 1135006070466150452) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 1022424879901212728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 112711552868493) (lf 1035953267547095140) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 113255335444538) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 846758103201513484) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 140748629737510) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 117653784674332) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124557991190806554) (lf 1135020364117311566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 120958896668684) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 1153022670817132582) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 918829986595913774) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1022424877485293588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523735143) (lf 1153043559927758862) (lf 8523735143) (lf 8523735143)) (node (lf 3252619) (lf 140750643232836) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1368199) (lf 117656670355510) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 963882476215304246) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 17181925564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007707) (lf 140752253534230) (lf 1007707) (lf 1007707))) (node (node (lf 1187857) (lf 1144008871808172060) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530132) (lf 117654187327546) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973385289) (lf 990874390789013516) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 114361827065936) (lf 3277079) (lf 3277079))) (node (node (lf 14563877015) (lf 810742496564248620) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 139646433230932) (lf 69823216705583) (lf 69823216705583)) (node (lf 1099004218327990436) (lf 8191327223218675843084) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178833) (lf 855787295105073200) (lf 3178833) (lf 3178833))) (node (node (lf 125906229469349) (lf 1026916379263451182) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399367) (lf 124809334964250) (lf 14027399367) (lf 14027399367)) (node (lf 958547) (lf 1153012774004375572) (lf 958547) (lf 958547)) (node (lf 3539325) (lf 990910678028714046) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1187973) (lf 117656670355514) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 6443139126) (lf 34637770711055) (lf 34637770711055)) (node (lf 117661905731730) (lf 124809335324742) (lf 117661905731730) (lf 117661905731730)) (node (lf 1139548161054572732) (lf 8191183115727181119514) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14027202705) (lf 5637586972) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 1135033558256894010) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825607806998102042) (lf 7969732107153134878732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309863) (lf 972886381901316166) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 94564442914860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 139646433230938) (lf 13624729795) (lf 13624729795)) (node (lf 7047274597) (lf 103364831592462) (lf 7047274597) (lf 7047274597)) (node (lf 3391835) (lf 1153040263674527792) (lf 3391835) (lf 3391835))) (node (node (lf 127005338427555) (lf 963865984212058158) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 17181925536) (lf 13758980235) (lf 13758980235)) (node (lf 2023603) (lf 7969849205141493235732) (lf 2023603) (lf 2023603)) (node (lf 8925954076) (lf 1044956074325377112) (lf 8925954076) (lf 8925954076))))) (node (node (node (node (lf 1138821) (lf 927837189676056622) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 1135006070465839156) (lf 15637749927) (lf 15637749927)) (node (lf 990906280989769924) (lf 138001327194160) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16443547829) (lf 936836693490270230) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 125353251864660) (lf 13624270987) (lf 13624270987)) (node (lf 855780697969049742) (lf 1135032458745249846) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311441748167) (lf 6493893502061884063756) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 792723705108496420) (lf 3293443) (lf 3293443))) (node (node (lf 46732801187861) (lf 963883575726948380) (lf 46732801187861) (lf 46732801187861)) (node (lf 466969) (lf 113256140800078) (lf 466969) (lf 466969)) (node (lf 17114587351) (lf 7010591487311040937996) (lf 17114587351) (lf 17114587351)) (node (lf 3506487) (lf 1153022670682914852) (lf 3506487) (lf 3506487))) (node (node (lf 14966513807) (lf 1035922479141044268) (lf 14966513807) (lf 14966513807)) (node (lf 56630687948871) (lf 1044959917515800588) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133264657432618) (lf 972880883135217678) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457383) (lf 1153035866164822072) (lf 3457383) (lf 3457383)))) (node (node (node (lf 303109) (lf 98964972716084) (lf 303109) (lf 303109)) (node (lf 783720904639398026) (lf 112155286782006) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609573945543) (lf 124809335210040) (lf 122609573945543) (lf 122609573945543)) (node (lf 139654554501334) (lf 972880883672088598) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 918828891447050372) (lf 1135033558861054054) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691421747) (lf 1026933971449659450) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 990873291277369356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 891809493980594224) (lf 3244303) (lf 3244303))) (node (node (lf 14429642899) (lf 6443188252) (lf 14429642899) (lf 14429642899)) (node (lf 16912982196) (lf 117654187327572) (lf 16912982196) (lf 16912982196)) (node (lf 1876069) (lf 990896381021896716) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 120958896881702) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 95663551856686) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 140752723279892) (lf 1646665) (lf 1646665)) (node (lf 8523735087) (lf 1153003977911222292) (lf 8523735087) (lf 8523735087)) (node (lf 3449251) (lf 972891881338503248) (lf 3449251) (lf 3449251)))) (node (node (node (lf 204817) (lf 125353251864630) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 1035940071326974006) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 138003474792510) (lf 14027448521) (lf 14027448521)) (node (lf 2072701) (lf 855771900465889306) (lf 2072701) (lf 2072701))) (node (node (lf 3288473613) (lf 95663149137948) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 1144031961552699450) (lf 101716973740181) (lf 101716973740181)) (node (lf 103971162662587912732344344) (lf 990876589812301836) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3277083) (lf 127555966599272) (lf 3277083) (lf 3277083))) (node (node (lf 12416458905) (lf 94561892745260) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 1135033558256894036) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 1044956069225103372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 972880885416919088) (lf 3391829) (lf 3391829))) (node (node (lf 8412526037914533249156) (lf 918829987132964910) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 124806919094328) (lf 14564270277) (lf 14564270277)) (node (lf 974899) (lf 846777894947979284) (lf 974899) (lf 974899)) (node (lf 3441023) (lf 140752253861950) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1253521) (lf 125353251864634) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 139646433132598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623812) (lf 1022439175163199568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902398014) (lf 972880883940524058) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812127763) (lf 125351036895260) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 963882476215369804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16913244364) (lf 6494001588452941152268) (lf 16913244364) (lf 16913244364)) (node (lf 3440941) (lf 120960239009872) (lf 3440941) (lf 3440941))) (node (node (lf 10805797007) (lf 7896125292435443646508) (lf 10805797007) (lf 10805797007)) (node (lf 1613893) (lf 1144052852273938522) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 120957017636878) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539291) (lf 1153049059767681072) (lf 3539291) (lf 3539291))) (node (node (lf 1035923583082487942) (lf 1135002771931267118) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 1022424878559035428) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 990899680093700116) (lf 1859795) (lf 1859795)) (lf 125353386082332))))) (node (node (node (node (node (lf 90119) (lf 783720902088310828) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 98961684086836) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 140752723410980) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1024117) (lf 1153035863748902932) (lf 1024117) (lf 1024117))) (node (node (lf 1646761) (lf 139646903238714) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 1135024762163740726) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721043) (lf 140752723837016) (lf 52232775721043) (lf 52232775721043)) (node (lf 141304358756543) (lf 1153025968546758682) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12013707411) (lf 113254932627484) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1135019264605585484) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 6789194529629104635916) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440943) (lf 127558114082920) (lf 3440943) (lf 3440943))) (node (node (lf 14966595735) (lf 8412643133699505373228) (lf 14966595735) (lf 14966595735)) (node (lf 97926681115941660810297348) (lf 9372081023002843512934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 990883187016384526) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473761) (lf 120958897029176) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1204359) (lf 1026916381478387758) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 98962489638964) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 124809335144496) (lf 1695823) (lf 1695823)) (node (lf 974935) (lf 846767999477399574) (lf 974935) (lf 974935))) (node (node (lf 24740957888523) (lf 139646903238740) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719401) (lf 112155823800378) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 990869992742436876) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178761) (lf 1044925284241702948) (lf 3178761) (lf 3178761))) (node (node (lf 83572884127876) (lf 1144027563506122780) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416516248) (lf 8412679181188222074958) (lf 12416516248) (lf 12416516248)) (node (lf 193520556818520) (lf 8560117989505461846028) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473723) (lf 1153040262869221412) (lf 3473723) (lf 3473723))) (node (node (lf 999903581619568790) (lf 8486529189186280128556) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 118211393167559) (lf 124809334865934) (lf 118211393167559) (lf 118211393167559)) (node (lf 137454121730218) (lf 1153029266276384782) (lf 137454121730218) (lf 137454121730218)) (node (lf 3285391) (lf 140752253812792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 1135006071070359604) (lf 1613957) (lf 1613957)) (node (lf 11068532859376786292772) (lf 6442926134) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 999913480378728646) (lf 124807321976894) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1693418338862825528) (lf 1153025968278323222) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 81605370723237347941498886) (lf 94561624227868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170915) (lf 6040485946) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 6124994649384040972300) (lf 1777753) (lf 1777753)) (node (lf 3227925) (lf 103366442352696) (lf 3227925) (lf 3227925))) (node (node (lf 5972893719) (lf 783720898799976492) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 125351037190228) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076771388835266596) (lf 1153029266142167052) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 990910676418101286) (lf 3227975) (lf 3227975))) (node (node (lf 88255274378863047984037892) (lf 1144009971319881774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1022435872735952918) (lf 5436416069) (lf 5436416069)) (node (lf 17248690353) (lf 855771900063236116) (lf 17248690353) (lf 17248690353)) (node (lf 3219847) (lf 140751985410136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 598057) (lf 138546787041287) (lf 598057) (lf 598057)) (node (lf 846771849111306380) (lf 113255738097718) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 1022435875822960708) (lf 1728595) (lf 1728595)) (node (lf 1711436586065756268) (lf 846773497304055834) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11879456911) (lf 98961684070428) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 139646433181754) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 891800696545394700) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227941) (lf 999903581619077182) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 1026915279751790636) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475295280) (lf 1035945568885276758) (lf 21475295280) (lf 21475295280)) (node (lf 135805189808295) (lf 1153002877996924942) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473751) (lf 7969849220534656024624) (lf 3473751) (lf 3473751))) (node (node (lf 56628540137507) (lf 963865983540953134) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 124808529707088) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 855787293226024980) (lf 2056437) (lf 2056437)) (node (lf 94567060045852) (lf 1153040265016705092) (lf 94567060045852) (lf 94567060045852))))) (node (node (node (node (lf 155659) (lf 1026915281966759980) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1026919677798301748) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 1022425978204897318) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389566565) (lf 140752253517844) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812062219) (lf 963883578881130574) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904807) (lf 126450683035702) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232775720983) (lf 17181925596) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118423230) (lf 1153035864151556122) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 14161207443) (lf 6442926108) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1144026463994593356) (lf 3825655861) (lf 3825655861)) (node (lf 69825498701903) (lf 7305703363693911605260) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309873) (lf 846773497975144484) (lf 3309873) (lf 3309873))) (node (node (lf 10403111055) (lf 1144008871808499756) (lf 10403111055) (lf 10403111055)) (node (lf 918844288368394372) (lf 1130507969470382092) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 892971) (lf 990888684574605326) (lf 892971) (lf 892971)) (node (lf 3391845) (lf 7969849224932702535736) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 98964972421172) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 98962489688116) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 103366441852984) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523800631) (lf 1153018271696814102) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000833945388945089052676) (lf 126450683035653) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 1035940071326974010) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 6051198665889813790732) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 103365234393126) (lf 3293449) (lf 3293449))) (node (node (lf 10256632912558071889926) (lf 125351037141020) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909018) (lf 1135020364117262414) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 891816089708183564) (lf 843875) (lf 843875)) (node (lf 3375425) (lf 1153018272770555942) (lf 3375425) (lf 3375425))) (node (node (lf 10805772432) (lf 810743594062610478) (lf 10805772432) (lf 10805772432)) (node (lf 127008023044291) (lf 1022407285298987028) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501005) (lf 1153040261392826382) (lf 8389501005) (lf 8389501005)) (node (lf 3424627) (lf 120959031279678) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 113258623778870) (lf 581639) (lf 581639)) (node (lf 103915728511147) (lf 139646432919606) (lf 103915728511147) (lf 103915728511147)) (node (lf 999912930287337614) (lf 15235514556) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1693417238545760312) (lf 1153035863883120662) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 13892706443) (lf 94564040146972) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579221) (lf 138546787287098) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 7010438364923710062604) (lf 6510288983) (lf 6510288983)) (node (lf 3162391) (lf 104466222415934) (lf 3162391) (lf 3162391))) (node (node (lf 10268893333) (lf 9297942734051098345516) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 125351037239380) (lf 8523341871) (lf 8523341871)) (node (lf 1099005867797004484) (lf 990906276626694156) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457357) (lf 846777896827027504) (lf 3457357) (lf 3457357))) (node (node (lf 125905692565667) (lf 963865983540740142) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 124805308432410) (lf 7047094345) (lf 7047094345)) (node (lf 17181573296) (lf 140748226986004) (lf 17181573296) (lf 17181573296)) (node (lf 3441021) (lf 140753059151976) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1253511) (lf 112159112134714) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 1144027563506122806) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 140752723673156) (lf 6107586579) (lf 6107586579)) (node (lf 1153060609606975708) (lf 7010591495007622332442) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14026940557) (lf 3892756508) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 139646433230906) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002650) (lf 140748226920460) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162407) (lf 120959433703492) (lf 3162407) (lf 3162407))) (node (node (lf 10404368996933625331722) (lf 94563637608492) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13356277955) (lf 125351037239386) (lf 13356277955) (lf 13356277955)) (node (lf 9076843046387410583718) (lf 1153003977508569102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277145) (lf 1153030368069730352) (lf 3277145) (lf 3277145))) (node (node (lf 88859811120682653817520134) (lf 1135002771931168814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 124809469231198) (lf 6107553867) (lf 6107553867)) (node (lf 2056439) (lf 999902481302142996) (lf 2056439) (lf 2056439)) (node (lf 98965106622492) (lf 1153040265822011472) (lf 98965106622492) (lf 98965106622492))))) (node (node (node (node (lf 548883) (lf 95666571755566) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 963869282075623476) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 140752723427366) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 828750302433181718) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624254603) (lf 8926265428) (lf 13624254603) (lf 13624254603)) (node (lf 855780697969082534) (lf 138546787385398) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 103367511432038939215151126) (lf 140753059471464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 140752253567002) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 112155823800348) (lf 1220629) (lf 1220629)) (node (lf 466997) (lf 9372081008709192351820) (lf 466997) (lf 466997)) (node (lf 69825364418639) (lf 8560081960708442816524) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408183) (lf 7010591500505180471332) (lf 3408183) (lf 3408183))) (node (node (lf 14966546575) (lf 9298122878036193493036) (lf 14966546575) (lf 14966546575)) (node (lf 1026932878649892996) (lf 1022435872064864268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811083) (lf 1153022669206519822) (lf 811083) (lf 811083)) (node (lf 3359079) (lf 7969876246530466807864) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 98964972666932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1144013269855109172) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300615) (lf 1022425979412856888) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114783975) (lf 855787293360242710) (lf 17114783975) (lf 17114783975))) (node (node (lf 774698310208405636) (lf 1135032459349426276) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 963883575726948410) (lf 11879686289) (lf 11879686289)) (node (lf 135804653068439) (lf 7010429357724455305228) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260685) (lf 828759099197292592) (lf 3260685) (lf 3260685))) (node (node (lf 10268893331) (lf 117654187327516) (lf 10268893331) (lf 10268893331)) (node (lf 139100905971885) (lf 1144027563506270286) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 999902480765272076) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 855787294433984550) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 927837185984872494) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 124809334915092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927759) (lf 1153049057485979662) (lf 7449927759) (lf 7449927759)) (node (lf 3375481) (lf 972886383780364358) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1630343) (lf 8926216246) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 112156226453558) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 1022424880303865918) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 1153043560464629782) (lf 1007675) (lf 1007675))) (node (node (lf 1140973581) (lf 95661135872028) (lf 1140973581) (lf 1140973581)) (node (lf 93091568007182266614972436) (lf 1026938369496236090) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5973385241) (lf 8191029985643268849676) (lf 5973385241) (lf 5973385241)) (node (lf 3293463) (lf 118759873577048) (lf 3293463) (lf 3293463))) (node (node (lf 10805780629) (lf 810742496966901804) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 1035953265466703956) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 8560262104693537964044) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 882808892869345328) (lf 3211601) (lf 3211601))) (node (node (lf 125906229502117) (lf 1035923578652409902) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270279) (lf 138003474497562) (lf 14564270279) (lf 14564270279)) (node (lf 958515) (lf 846773496901402644) (lf 958515) (lf 958515)) (node (lf 3359103) (lf 8191327250706466537534) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1253509) (lf 8926216250) (lf 1253509) (lf 1253509)) (node (lf 61027123585063) (lf 125351037141046) (lf 61027123585063) (lf 61027123585063)) (node (lf 48933972369477) (lf 1022439174492110918) (lf 48933972369477) (lf 48933972369477)) (node (lf 2089087) (lf 1153022670011826202) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 117653515976732) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1144040757645852730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16913244364) (lf 990882087370522636) (lf 16913244364) (lf 16913244364)) (node (lf 3326247) (lf 120959567921222) (lf 3326247) (lf 3326247))) (node (node (lf 156132597514252) (lf 1026915279751823404) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161600707) (lf 1035953265466703962) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 855771899660582926) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 999920075367235632) (lf 3440987) (lf 3440987))) (node (node (lf 783718705347707014) (lf 9371909855430677545006) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 1022408385884373028) (lf 13893198019) (lf 13893198019)) (node (lf 2056419) (lf 990896381558767636) (lf 2056419) (lf 2056419)) (node (lf 9060171804) (lf 140752254074968) (lf 9060171804) (lf 9060171804))))) (node (node (node (node (lf 1204357) (lf 95666437783598) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 1144013269854797876) (lf 11879653541) (lf 11879653541)) (node (lf 936861435992506508) (lf 1022424879364341808) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 138554908639412) (lf 972865490509299734) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 11476885643) (lf 125351037140999) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 1144039658134208566) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748119) (lf 6789041407241773760524) (lf 119311441748119) (lf 119311441748119)) (node (lf 3416479) (lf 828752502127525924) (lf 3416479) (lf 3416479))) (node (node (lf 83417800140907063963435012) (lf 113255738097692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 1026933971449708622) (lf 101716906541208) (lf 101716906541208)) (node (lf 17114587343) (lf 7231952416195958210572) (lf 17114587343) (lf 17114587343)) (node (lf 3522871) (lf 140750106165284) (lf 3522871) (lf 3522871))) (node (node (lf 14966841495) (lf 1135001672419590188) (lf 14966841495) (lf 14966841495)) (node (lf 98530627489893313900199942) (lf 140752723214348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 120958896685070) (lf 1859787) (lf 1859787)) (node (lf 3260777) (lf 990910677626060856) (lf 3260777) (lf 3260777)))) (node (node (node (lf 565253) (lf 98962489376773) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 113254932627510) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1044959920468590648) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986815065) (lf 120958896750614) (lf 7986815065) (lf 7986815065))) (node (node (lf 918828891648401540) (lf 1144040757645852677) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959857203) (lf 1035941170838618170) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 8191020978444014092300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 936845490254381104) (lf 3260687) (lf 3260687))) (node (node (lf 963853893275631750) (lf 139646433181724) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16912982188) (lf 1026938369496236116) (lf 16912982188) (lf 16912982188)) (node (lf 64328477483045) (lf 8191210129628363997196) (lf 64328477483045) (lf 64328477483045)) (node (lf 3260741) (lf 140750106181670) (lf 3260741) (lf 3260741))) (node (node (lf 8338730055520019054755) (lf 95663954509870) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 124805308399638) (lf 4899528773) (lf 4899528773)) (node (lf 7449731119) (lf 720660612706942996) (lf 7449731119) (lf 7449731119)) (node (lf 3473785) (lf 120960239239248) (lf 3473785) (lf 3473785)))) (node (node (node (lf 335889) (lf 126452763508790) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 1135019264605519926) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448465) (lf 1044959920871243838) (lf 14027448465) (lf 14027448465)) (node (lf 1711436586065756268) (lf 972865490777735194) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957261) (lf 963865983540641820) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 6443188282) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564376776) (lf 747685508469276684) (lf 14564376776) (lf 14564376776)) (node (lf 3440925) (lf 17181409440) (lf 3440925) (lf 3440925))) (node (node (lf 14563942553) (lf 918828887084285996) (lf 14563942553) (lf 14563942553)) (node (lf 175926021652528) (lf 1144040757645852756) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563297027211302) (lf 140752253452300) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424597) (lf 120958896963632) (lf 3424597) (lf 3424597))) (node (node (lf 8412526040113556504708) (lf 7896134300734210031662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 15235252384) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 7010591491709087449108) (lf 811059) (lf 811059)) (node (lf 3473791) (lf 1153043563148984382) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1384593) (lf 126450682773509) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 117653784674358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544308436063486623764) (lf 1044959922079203408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 14093884496544365527102) (lf 120958896783386) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3422773267) (lf 126450682740764) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796951) (lf 112156226519116) (lf 31339772796951) (lf 31339772796951)) (node (lf 16913244364) (lf 846767998806310924) (lf 16913244364) (lf 16913244364)) (node (lf 3457325) (lf 140751448309840) (lf 3457325) (lf 3457325))) (node (node (lf 12819112091) (lf 918828888023990316) (lf 12819112091) (lf 12819112091)) (node (lf 55531042021443) (lf 1144039658134208608) (lf 55531042021443) (lf 55531042021443)) (node (lf 15638257893) (lf 140748226936846) (lf 15638257893) (lf 15638257893)) (node (lf 3318163) (lf 855787295641944120) (lf 3318163) (lf 3318163))) (node (node (lf 1035923583015338118) (lf 1144009971320225838) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1022425978070679588) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 1153029266679037972) (lf 1859763) (lf 1859763)) (lf 126450682527749))))))
set_option maxRecDepth 524288 in
private def p31804 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44d60288055053144ce32a865715c944c602b84bca25f14ec2d081dd04c544b615b845ea25736941378f42a2533bbc2a08ea4a24f057c0d7512587e2112a771c07100520772744cee11aee10ac7714dfd9bfa3a240b98d44a24711642e7445f88be173a333c6510ccd448629785b90c66448288fc23121670d5488f47cba1661f2a890c1e90ab9447e2de906d8ca241b288ec60f0b52198632886608dff1ea437f511b9e3e37c41688f8ca2330fbc8025117975a2e24856c173179d1c0e8568702a007400c1b05115846242da331c6510cc54036118900ca227093c2d3511183c60a8413d510f9b9e33bc0b98e62a0db19843ebd06d0fad44361a783491031442e28986788e43338c0b98e5a8ccf199c39051098faa1a8c1af50938ca2424c3305107893a180a169c2bf05a5441638d90fca20708bc85b51018082011487fc2af0466098a879c2a521e543f615e830f061143ee3848726a05b40b42f150f983862fea87bc51d0d1543d6814872ea1e708b413d47938f521e4a878c5b50ab543be32d828d06b51aae3da86ab00d1434e8698068a1ab01a486a81c4a1db183c2d4852d05f207042a286610f231e443de87cea1d3054c0444c958ed61b3e3e286ce8f5b1f343d685e28d8b1f1c3624b6b81f204c259bcc950cb643a4595cb370a0a141c2848b2a966f43b459b851116d543b62898515164943a632d90e916ea43ae596851716c543a632d8b2321c32d942858b30964714342878b22a1bb43748708a00a1b7293486d8aa4a1cf0afc1608a12a1cb0c2c3ee87198f7a1c623d7c7bd0f5e178a35cc7c50d71438e1a4834d149943861a88aa48ecf18c424a87670ab51d5e3ab86b38f8e1aca86fc15f01e2022286ec35321b70d544e250d981e6022286bc04b0da204c286ac6e50d511ab603486ad0edd434e35587b50eb10c7e166831e8dcf1ed437348bb917222ec04450d181d20222867d00306bd1dee0b080888d0318b4289846d09de1dec3c587290fc20cc42ca8680a19b097419f50cb855e0a6a81ad0050c2240d2864c3310e5613d2863c20b038943162d886648e571cac39b877ca187196c31b868ca04b14a43b9d0250ee51d963de8764a067195c0b39032a1831cdc395471b8e361e763d4879ca0e3195c1a99070a17f0a9413e47d78fae1c8433dc6530cf6177419650bd8f06149a85dd0290f9142e61508296a16f195c1a29070a16b11b428284eca1671f343c150758a5e41d2858c62b0b6a19e2857c39d0ab542b63ec872ea157116422450a987be0222853c6ad00d142961f28088a0e715942c347a58f4a16723bac6390d151a7e34f87ca8d4b19543eb87db0d4a1a7c3e4877520e6163433250a387e24286068844aa13f1f643b9509d8cda3c2a33fc6530cfd426e2dd867ea1331f2c3e687308f1318bc33e46a18d421e22271c4c9092d137e26f808509c5130e11382b8897b130c2f984bca12f16f4329862f06ae19ea84ac3f907ee00da849d0772123194c31585b50cf5157e297855ea11f14dc1d8863b0ae14236349868ca117087410b8550a11314dc29d81f88f43167413d87a10f9a1c12843c6a10ef5197e28a8653210a197c3e486a50ee61f5c80b50858a2a0fbc2dd86530ba6175433c902309d9420e3e68774a1030fd41f98036a0ff19e4811d0230ee91e6e3cd87dca0fb14e429d80368e9f1ea43a7507b8ca619ea83cc5350c32154283bd06d0fad1e6e3de879aa0eb0e742af47678f3a1ea43b350738caa13b42ea8662a0e30b0419646798ca619e23a6c4ed080a1dcc3ec874ca0df1dcc836c7d90f911c263d48708a0d71c243d487de8d5b1e9c356506986de0ed217ec045042e06cc0ee42f385e617b417e506781e206ba832c05504320a240fb40b78082097405b50638212041c3014ef5816e025c11d85a68937126c25186029de73bcc77a83c11df53bce1e183cd1de541860218159011141162b283d92089417e29b85a6a0bb06cc0ed81d920b7187417b50598366076a82bc2f705e618741118586a0ab015c1ba83f10765414e10c821704c111062208375076541460dc823ca09f3fec82683b9076e10f41b7841ca09b0f4c1ea841c9ff711047fd504b82c20f94823504987e2169a74dc20504163a6a822c0552089411e02a821b011104960828124a08b07ec01a83b6a08712cc2568602a083015c1ec8088a07f04141748124a07b098481dc041016d1b963e386e4a073085c02a81b303f540de1448055043207f2003c013000e0004034839f0d4e1d0e3e287428ccf1a943e48666a06b163433350338666178427950318cb21864338502fa05e199c3e486a50e421eac19685990bc540be2c5858f0bc60cb4816c7af0f7a1c92815c103025140a63ec8720a04f405429250258fb21e02811c69f0fb540861d58036a03f0a941b147238ca61c8c394869f0d421f6c3bd86790b2613c280ec1a7051a06922a7c5350a9d406e36987b50d7940660e082a1048d405e32985bb07de19e42ed84ec8e6b1f8c1b186a38d461cd280ad0010f01404e30985b10cc140463ed900f8f9a1c8a806c2bf06591d5632987730eea1a9434f87c90fb6197c2c4867886471ae43e2875486430c8c0418320a017181c2d78660a013133c31390078c1a0c5c32450058caa11ac27650038e5e40063ec87d69fff02ac6714ffd815605da7fdc3750775) (ReplayFast.packedGroup 6 0x169a8f1c46b09dd151e1c08546a3c3075c17d51df862a19228eed02309e1476e84a85a6a2a718748a951d98cc241dc33e51d78c76180a8eac61d0a9d474e2cb84ec8d03059c34051d1899611f28e7c1d70aa147360f4827a8e371c6c18451cb8c26198a8e4c75f0c91471e35787c8892f125c17f8648a38b1aac35e51c3810e020c27444e388d2138a8e0c5a504c946fe160832ea37b03ac20f51bb843607f28dcc081072146de152835ea36b41bc27851b382ba0c9a7f6c4911fd946c635087c0a35f1b1435351ad83ae15528d5c61121ee41bc80251a9845e0cc28d3c75f0e494696234847ca34718b426491a18cfa467e80a8526859f1d043af87af08fe0b3c32450d3a1a6115a8ced0870fc219f28cdc4cf0ee645228ccc0952075465e0e68260a32b11ac3e651938dc205da8c8c3b1088d462e8c58526a30f18dc34547558eaa13b42c685930cc241dc33c47cd8c221f343aa84ed0fb6461a8c7c22b066946362678526a3171e0c3c0869f200219842c48678a313400427691878b2619e28c2c3990929460e2b983990ad1460684384eea2f3422c8bc81f6a2ff15cc2638644a2fb41dc330517b836e07623b0c7610fa545e60d98550a2ef0dbc1d951758cc242ec19750af8c1211b426590aea2e71ebc3bb84eca2e33bfc77c842b1afd45be10e81f6a2db420c276516b87061cb403451698c3219ba3c5c78b0f6d459e7818ef90922388a857c381215d459634f87b8a2c7058427351618c1215d4323515f899242f63e690bca2bb1d7c3bb515b8c0e134c3e687b90c91456614d829d047207ea8abc4950eca1dda786cf0d1e06190c76651558aea41762d5905ca15f42bc802515383ae0bd28a8c5b10cc11f36841869f0f99453e099914d8d9e1a6a8a5c6190a9d45261f687a68ee71dcc29351478a8611f43b08794a25f13e433750f78b5e1982878d06f0cc543b685d8330a193134c29250c78942139a862c3ed09d942d61f784eca15f11f43a08776a11b182c2698644a0bb0e042a1504f899e19123a9c7530eca125281fc36f076d40d634b869aa067132c322500587da401280bc65121d9403632b90c88e9b19543a64ef58ca240ba5b5c535225d1d9e29787668fb30fb481946818cae1a023e6c65120691f1e0208ef48f8b011482e47bd8c6242ba3ddc057209d1ed628a90168f67195c80647b180962daa3d5c52f21e11ea632d90f68f4f195485a47a5807a431a3d1c65121891e7e32d908c8f13194c3c4479782b240fa198c6570661150e2968542823f00ec08f455b8a5e156a0e3c03d038d072601e81c8838b00f40e24385807e0e121c1c03f07050e1e01f8386816300e405840ad807202b2057c039015d04ce02581328263012c0984135809604d2097c04b025d048e01d81228187012406140c78092031a062c0490189032602480c883db01340f641ef809a07ba0f5c04d03d50e2601f8388839700f40e541f1809a07c2090c03b02410e8602783a08747013c1d1439f809e0e7a1d2c04f074919f6329867c8abb14bc2ae46fb8f9a1bea3aec7cd0eb91e3e3e6878e8d5f1f64357478b8fb21e5a38ac7d90e29006e3d3801a8e7f1e9c39f46f38f4e1bca374c7a70dd11ade3d386b68e931e9c3cf46bf8f4e1afa3a3c7a70e911cf63da873c8de31ed437846d38f6a1b4a363c7b50d8d1cde3da87468e3f1cdc38f47018e6e1c02371c7370dc51da63c587688ec31e2c3b047518f161d42370c78b0dc11dfe3d487a48ebf1ef43dd47138f7a1c4a3a0c7bd0ebd1cb639687408ee31cb43b8474b8e5a1d2a387c77f0e1d1bd63bf86f48dd71dfc37546998f8e1a6239dc7c70e751a5e3e286968ddf1f1437745e38f66178a358c7b10bc51abe3d585e28b3b1e8c2ce40698d6201a2354c6af00d11a9e35480688d371a9c034401b8d36006a34ec69d00351a6634c801aa28b0e042d58615080e029413381c10a8d426e329909a865b195c19643358cae0cd2197c657065d0cce32b83328ccb1944332500b8ca2402a278c65509e113d632a84f489db195427644ef8caa13ba279c65509e5151629685448a8f14b42a3513780ae44da21bc057086d449622c9124a19708cc86547758cb61dd205bc0ed016d422e29a908aa0d3015c8344ffb80ae3fea220c0570881416610b9058a08b08748224125808604920fbc05503ed07e602a81f883f701540fd41ff80aa07fa1dbc057076d0eee02b83ba876b015c1da43b380ae0eca1dcc05707711a3632d868c8d1f196c347468b8cb61a2a348c65b0d2107f602a81fc83b701140ed40bd808202f205cc041017106fe29d81be86f714e41bd4129808604a2093c043024d034e02880d28ae314dc2b8502b808640aa09fc053027d02ee02080ba817f010405f412b808604aa2a8c5350aa115be29b856e8adb14dc2b6456b8a6e15aa2b4c5370ad1076602281d883c301140f041dd808a07720efc04503bd0e460238390871f011c1c74395808e0e521c9c04707250e5e0238396a027194480945538a6a154a2aac5350aa919d632c86748ce7196433946718cb219c2337c6590cdd44ce32891329dc70114771508980aa422234bc6970035450e04e85a6a28301a408f86c50d510dde1db853906ee180a89fc603022a44ea89ec47108e600da89dc5a10b3e028c83e51399e563d3c1828e2c886f10dc89bc3750769)) (q (ReplayFast.packedGroup 6 0x421c3e98664a5fb1a4c33752fb862a0d1488192f9a1ea0d7a97bc22f06594bd62818774a5e7054c1148326a5e317d417a478f8f1e1ee280ad0150cf1496e286925aa5df184433052ed806200ac09c87aaa5d7418c96a52e985a20712973d0550b4d4b9609f92e3821e043430152e187e2479296fc39f0d831d2c360473781b602bc35a873708560e7a967d2cf0d354b7623d92db81f2048a96cc4130b4d4b5e1df836b02424ab41c152d582ae049a852c22921494b4e2ac81eca5a3054c10d83248def15640f683a50e961bda967c6cf025d4b3601c80df0d354b2e2b084a7076d4b26018802d02e142a60ae80e521514296014802102c24292963c5550b0d4b1630e8554a5870f642b2904907694b063a586d8a57f11ec95ec36b07051c3e354870f05594aee1a783470696293a95cc0870106139a95bc12f002a07aa95ac15d035d4ace0af92ab256302040d752af86b21a3a4c4c4d3099e2622956c72d0d994aae0af84e6a5534aa4282850b13c14aa64f9850713bd4a9e81492a58e5e0d82951c161064d4a860759126a53f0f14355529d8b4a098294dc61b0ce94a6620685a6a52f083401e804b028a429a94ac14b01f212440995293887e034a948c09302e14a3e36386bca51b15341c9528b8222180a944c0f902414a1e0db81dca50b12a427342f1844600c483182f12507152c0ee5281842e07da93fc4a9027d138624284e0a4fb0414093527b81f605cc090527993fe14544fc5277812602e293ac305036207ba939c08b018a02bc938c6b30d7549be08f920f0261031e04580c6a4db15241c9467b8e621cbc80790010cf517662ec85df24d741ec934d0110659499e04a926581de02e2810d13d0f5612ec09e9020a4c7087c0ee52558442076a90ec6bd0da604c2854c0472151005e85380690daa1d2c0998017073d41962a683968e0711641f8921d08961c0c32d8b5d81a20d6a4c6c47d0eba1ee2381c45907e2487422590650b9a26342d39255052608ac2b9870306b60d0c349830d16b9497e3d190bb22052d765ae86070cc61f3c3e4875f2052191c2ee8629065a292a5aecaf515422d7485b86290c16497a92ac45907e24874225898d0b4e111c83285cd07b20eb42bf839324aa1072930c7690f81497e8d38646a4bb19dc1ad525b8a1227ca92ac29324aa0d6a92cc46d08d22d2a92bc627099e141424a52558d2613ea929c6090c46191c3df87b70f2640042a1922d8b1241ea912c6af0f6d3bd61608ef4a44719843c88542a1df1774196506588b20fc490e844b088e26342e1822501ce488487785a7046a48b483286850ad64892877c45907e24874877844aa43b116490e85cd0d0e26341f8922d0cb21a5290ec3f108b208a40d0844907b2488c22c83f10342112434383ad0afe4872928c0d91d7d493e0ac82e70651493604780c4a48f036c6b9521d87e2263434a86590b4e116422483d904520e4c90e841ea43f1b4c0974dd1807600fc01e8dd0a43b0c9c1ad807d04661f1a4c6c3f108b214dc29a898d0452161c1ec9246931b17c42fb85370a7611641f8921f0b9a487402880e7051a0684067819b088e1eac4c6835aa49716f4118906ca43b11642e68537044a17c41f8921d089149260ac82fa8e0711641f88703248f11240d08446a48b036c8a65243810a021c1935223a446161a919c07f2465490603f923580fa0ca2917c46d08d22d324c6c4590d0a0c844c692250b99263681f805704520f642c3861d13191c0e02b855707e2116491785cd0ae608a41ec85870a6a488c22592350cb61a4c34285a706421874381903f131b0ddc16d85548e0748f404d82930456030402b839907e2487c1a187ab046a1894186923f2482191c305898d0e0627ba920c7bf0f721e74807855b0b72271485b89d8a47f189430386470f7e1ee43ce869f0ab61624330523d82a60c9a381c5b9054a09f4381835ea46b116491785cd0aae0f6411492350b0d48de8b286628f5744f425f462b8c5642443cd87aaa46b0fc4911844b0a6a0c9c03e8153246e48d291cc5f50c0212fa91bd2390bde48da91dc115006d48e625f85f9246f169c149835aa46b0c8430e903f076e107c2aa802f03ae40ea911c3f10d0e1a5430c83210a3640fc31e855505b6488a917c225245e48ce03e8326a45f170c2ab8459245e489611283f10cb61a1c342844b2442489481f841f04a2169c90ed21d244f0214193503f87a640fa912c22500ae0fc490f83ab074e02240a984bf0bd618042fe9225244e0e4c20f52318ebe1f72917c2250aae0fc422c86950cb20c9c042922d0be24872916c5a7050a0d6a915c1b1038948a612d81daa44f410c2d3844b04a24882912c0570a6a154482185a70c0606d4225809b2279488e32c805706ee40fc334841ca4430a3407382b8a43f011c020841ea43b14e42fe83b70a36112c0cd84bea4373f647d0835d1ee948660ad812aa42f41dc331521588d211fa909c0eb017d484608f920f8d8a1b42906c11d05a9482e3508526a413083c85352078c0e198a902c61122a1480e2648526a40316ac2a351ff87da101a8fec6230cf947ee3c285268eaf1d5c05851f983ae0be28fbc07d024d47d631d83b10ad1185e0e186170a8947ce15e87aea3e311ac31187cca3df184433151ed8c3619c28f5c58f0cc147a61198264a3cf08cc14d51e58466) (ReplayFast.packedGroup 6 0x10ec2d353cd868e1eca9e5c5190ee94a6e19b929aa793110c2d34287850e169a9e3c3bd01021ce495f83fd01714f162488130849703ec168811e848b09142c7824aa7870f642b29136a783152c17e53bf83621bd437581c5054a07aa904c03d028e012c1e89208a77b19b434a53bb82b6049a9dcc203036207229dbd20f02414ed603e808109c900163a390a7000a0e7a9d9c09b050e034a9d8c03f0792429a9d7c3db082a0e3a9d6c08f01854eae1769348a74b186c30c81dca0fb026483e53a18b424e925d8cbb118614e369c693a105ed4ea6800867ca74b099c9318264a733050c9cbc0f9025d4e3e9c78c6d078e31fa9c8d0a70d920482839c5a10bfe14d429d85e904ca098483993a4a39f02340564a0fa72217a48e78a0f273216842ff9397274e0bdc931826701da449c5ef52638a6a14ec93153a782b613a29cbd1cf272d4e8e04292b0941f473c9d18a0ea74b0bdc0ee53a38a6a14e41c99397810202149cb414f829e040c09353a1a73a055c8338264a73f03c4609c157035d2dae0c5829e941f4e649c885e9239e19c42ff85350a6e14ec2e182b5056e0abc0fc8bdf035e05440ab82f703ba30c42ff85e905ee14d45d88b6b180232146338c13178e15041828a0e96d7190c5b584d3182a2f341828a0697632ec41688bfaa733473c2d0826527322f7c9cec157273703ac0d753998b42473c13093910bd217fc29a853b05ee077403f8083272f06bc5ef53958a6e14d4913c229244e161a9c9c41901714e462d091cf271a2f7a924c32124920c9a9c7c3cf0796319286ac1b121a94e360ae81af01e203ac132538b88360e529c4c159270f089419353858122034a9c1cbe917de148c5f3538182c20f5c274537f8daa04c2582c15702552c0e582857516054df60988c9509b94dee06b90a6a69b1ae4061534b8852434a5b5c5350a6e14ec9a58b6b035e0214041815703ba161c9a68c3f26f30c54506537787b64d4a93fc5350a7649fa9bac66d19154dce8148710a6e300ac05c536f887e0ed29b6c54117c54dae1ad81a2a6d31cfc36a53618be217f429b8539098212fc21e83b4a39f0cdc29a853726c2473c9a58b6b224e06bc04280830b0e4da43368c86a6d3322c9b3cc810c8630f2643cc97190e190c621536587ca161a9b1c0cb08954d865f9935f8cda2faa9aec3330b3613ca9adc5350a76088c0ee51478b560e048a3535998de11ec64353578a0a11b42775355856e173a9a9c5350a720e4a9a8c26f0e1d4416319834b224207a488247ef8fd61fbc044534f882a0f6c1c85073808641ca9a6cc0517760b4461f534b80ea01dc0d7534982b204aa9a3c0690e5a0e229a2c34921e94d0e5fc85411869473e8e7815d00ea06ba9a0c0ef08c94b46377869aa4ff08840ee50eb8cee2cac8754c83855e0d6a5e5cc77190612445e551cf96d64ad287ac34d148d41ce082809320f92dae03f80f101d62daa823c07f035d36de3be90c1065d36ae349868a9b07186433a4ad3a1ea0d8a44fc61d239d20e6289850915a91f96569850d15bd1dbe1ec907280b3012c02c8d6e8d5b1ab426e42cb83760b2a25cc15524fd0ea60aa805b89522eaa02cc4b9009e36ac44f84a91b5e0ea402c8da7116218742a493451b6d01669a08d670752013c6d5889f095236bc25a8db5090a12e40268d8908f61f9402c883900b61dbc29e82fd1b060b449688d9680b7014c2918d7f1b5a05440798089208e085c6cb82d11b05016623d800d0012016402d82cd0c36048c364873f07060ff42808db2a6830ea40278dab113e12a46d784b9009a362481582ed0c3a365c3218db720e7087483948b186de0e4a1d4c04f1b56227c2548daf096a36d424284b9009a36241d483d907aa0f4c81c8db71b5a369c6c185230a821dbc23d8d6720561874458476f801a016402d84dd070e1cfc3b7489f809a36240278dab208a36dc9a08daf113e02140438643064e365a44fd3411b5e013c6d5804d1b1241146db889f027e054c9a1489f897200cc0818d67268a18741c98da708f6227c32185411b2e0bac6c15345809a36249689342a683013c6d5815517570f5c27244b9809a36240278dab17562ea425c815509520f5c09f803325c6159c1db44b99afe36bc0268d89009e36ac9a085651b6e06146d284b923664d0e3218d96a68301346c4804f1b562eac5d49341006600c408681fb0962021c1db534182a201346c4804f1b562eac5d4813f096206140dd8da503f612e610c821b1b220d746cb44b1896212e4301533f843607ea99ec103029e04fa99dc1b303b14ce6076903aa66f09d4795456f8432089c2b7525788da495a99ac57122de15a2999c5550446153a998c0ed01ea107a8dec0f3237940562698623202a149a997c0f1224d47261a68789062a47243ee532d84524cae0ae83288f9b11ac28a87cca6530fc422c9190a64f1a4c3ba46dd8d7e1b72992c4d321794c8e3db8648a64311b498f47bd8a5e1ef298fc66120de42d298ed1650c894c6e1d8863b0975442e316910aa63343043f1907aa62f1a4c3385315869a41ea989c21f05714c46322878b0ab54c3e164906305f54c3683d859506594c2e389875f0f5e0b5423c864885a70c5c16953098c7615a2983c40308a21722918c57f0b911e56918907a8ea3101c3a88794a60b0f7c1cb5303857a1aba980d0b525ff))) (q (q (ReplayFast.packedGroup 6 0x50a4a128f58a3af018c05480ab214e4ec41e68f571eb6105426c8a20a07b050c787806301ee00ac013803127a203ac81d815d207a08fc7a7823305a2048c36486e92456507a82dc0270216399c0b98eb91a1205449e842f181020ef41ec83e307ca0f7c7ac8f5b1eba3d5c0a580671c5a0bc475c406787ca3d740a583d91eb20ef407b91d700cd0bc601d80630056042c73381731a12060c05c8d8b07fa4b9a034cdd70076018c015802700d238b40858e6705e23ae40a8905b252648d40b98d091ebe4f44075818301721064a0a83d91b160ff47ad8f571eb24b9e06d93e6a5270544019928d1eae11ec7ae928387ca13a291acdd700d238b482d87571d720544178806301ee00ac013801f252a4e447ab80d5011241041f18f591eb64b5c06f83fd2819416e60d8c1d029605247ae8f4f2506415e25584e48eaf00c4027804d1eb2509479542f180d238b41de94311eb24a547ab83c91eba0554942406985e23d641ec92951eae01a41e483c71eba1ce67ad8eb90a97057c07993f280d30bc47ac92951eae0f646eb8143009600ec0318027006200cc03492cb0a9601f406a86ab0d6a1ce475c93d101e603946848f5b1b164f5411f81d903b60b2482d47398056009c00f803118363074272913d05b60c922a5c01f28464102034c2f11eb24a547ab83d91bae00c47ae90570a7a152c0ec87571e9e01a429e847b07b2050c025803b00c603dc0158c1b183a48d41c487390e761cb436786a70d9a4b74949825501724b9c242831302654a4e684826501be035c1198f5b2526362a91ac02b07fa02e468483ff286901a623d8143009600ec031802701aa01a43968389286e3ae23abd2350ead50de03e93d101e634241ff8f5a8eaf007c3ab454ba0ae152c6eb82f11eb24a547ab8143009600ec031801f059a0b2496e82f70d9250dc853505785e23d6494a8f5707b2375c0a1804b025a00ec03180f70062077416682c925ba1b0c36486cf214e50ec82b8565227204baa1dc01f286f03543abd42720810bc66eb803328620bc47ae94370ead50e606f8f5aa86f050c07b803106d611eca1492dd059a077429e838723ae1ce2a14c0f70d86475e36793c485e350c41788dd70286012c01d80630062306c60e83e5252a3d5c1b594290d3650dc3a181dd0592475c82b8557278e0e8aa1bc36b0286012c096803b00c600c434d8743286e50e40fd8327227150e61f2855709c20e8aa1bc12d02c244e42bf81faa8630efc94a8f5685e3375c0a1803b05e23d74a1884dea853009c00f9428a86b3d6c2e08f64a8630f94025806301ee009c00f848502661b54853942981aa0224a11c15f1d714f1e24284dea6d34b041d151d785920f940158027003e00c427282eb0b0e44f48eb529580664a32178c03100660bc43abd28d1ead0c66166812285e34a5436886c502864da496e853d059a0772033c1430096018c01583e307be3d6c7ab92cd278e3422031c0310402019c3ab8e2d28463d3c10682151e1e3d8c18c83d907ca0f7c7ac8f5d1eae0bc46eb8063059a0c440ee853d26d10bc6a118f4f042a3d8c1068f0f040e3cac1008031183630741784319a8463d3c10a8f63041a3c3c1038f2b040200c460d8c1d06320bc6a1482f08633508c7a782071e560804018831903f550be80d812ea6d311ec1b5929526d20e1a18cc03328463d3c1068f0f042a3d8c9468f571bae081c79587571c5a15947ac942f1eba0c64031542fa862508c7a7820d1e1e00c410081d9040e3cac013942f04ca3ae4a19c15f27a150c6a1182c905ee186c27d8f5ea85f00c411981f6a83b15342c3406386d6019c031941d25ba11ec29e86c90e7e0e1aa16c55703f550ae79594298ac607eaa0ec49100ce018c96e847b0d861b2436687430e7e1dc4a0e84dca84f057475c54258aca07eaa11c201284346cc75c541f83ee3caaa0ec06704020dac1cf83a30706155c229858707c63d6aa00c1732801506e1ef8392a8330f641db54178a9e0772a0ac1731a1203aca08c41b017113960b083e509c91d5e3ab9410a827009c00f83db21b14f061fe87c581d602e23abc75702a23ae23abc2151ec6080401882071e5607ec2b28f59006608347878c1b183a158c97193c1251a3d5c1b582cd0aae07dc1868103021a1f146eb806700c603dc3ab8f5d08f6048c36187430746122c7b0819f033a479a3abc033041a3c3c10a8f63040200c41038f2b03f64a347ab830d020604343e2823f0aca3d641f287571d715046a088f4e8eaf009c00f808927a203940798d091b163d6c2158756a823054c1008326a81f03ac81d540d81723422941c10f00624b8c16d9282a81707ec795540988f6501e1c78f56a80b0dbc1e9838ea807037c1ff80aea803023405753ff8c72146434853b7845202229cbc143276e4e5a9fec08b01ae03129fdc09101c602e29fcc493073d4fde1f084e6a7eb04149dd529f809e4a7a9f9c01f004e02229f8c01d004a02229f7d063024d0b6e17582db0c054fb603e93eb810213a29f4c37107214f9e027836b22d54f961148586a7c7025404b85a6a7c315341c8528d87be4a329efc27501854cee10b933aa7bb10ac06253db84de030a9c8c03b27214f6601d814b079a4e429ebc36b0ab20e829eac08b07fe02c29e9c0e320754f4602080eb01111d5e1e380db07fe022c3ab8456a79f) (ReplayFast.packedGroup 6 0x1400186d50265431e02581470d5542a60ec91d503b5419610485410362071a82dc0e701a64ecc8a150578aca0ed2823c42f019141061ef906488ab03b417843238646115281ec5a5089d3d8e07981ae9ec303bc20c92769eb303cc8934f57893a137a050c0e901a5027e050809f0b4d01a607780689e570b1c01b4f0f806a076a716c1b325013076074846485ab0afc9e6937305a9100e2d783ed08051d5e0a890d88e7318e4346473786b21a32377c2c7059242522a5c3e90805152692680fd285d0e8e35c86cf018a003c09743898a3e2aea192c0eb05e3024c81d42eb81f24e5a0f7c3c706d610a49fc415582864a2209cc38f280a0dc4223411382264a2a02dceb900b6043e0419046821b09542d34109836207aa083d2990171016e02d8eb880cf0f5c0444063811e4f7202dc05b0212041c0138033183630740ab80671eb604349f993d11a12018c1e783c7079a0f047b18f571eba3d6493692cb0c05018e0828e67020638b40728d8b011a00e406a804b00c6043c7ac93dd0d7a1aac0a393a71eb9043e0828e67020638b401c804b00c603dc01993a71eba051c34d86b90d9e49340988427090a0eca086c0811826016a033c05b02ae040c71680f7004e007c01881ef01e6504c7ae80891eae051c1de83e307aa3d8c7ac849106d64f1436a8747021a0e8a02dc0671ec6016c7ae864328423d3a086c5570ab2502a034c4170171016e02d8eb880cb03bc9c9405b80ca019c7b18dd70076018c0f78f5b00d23d6402d8f610302062c7338d8b01b6023c215929f0d7a031202dc0691eb2016c71680671ec607bc7ad83cf02be01946eb8493085204341ee8f5706d60e7c3a586d90f61043621484930096018c013801f27a2022468480d501ca4b340038d8b0d724f72034c05b1c5a012c0338f6303de3d6c1e7815f00ca018c013801f07ae4f440448d0901aa03949668d8b0d72022c0348f61085e0312034c3d702be431a02dc15f00d2016c7ac406980ce3d8c0f78f5b00ca375c0858e670076018c03481831b16036c94f86bd249901960338f631bae00c40a080650286052c0a48eb91c5a3d747a7810b021e399c0868d0902e602340aa8f5700b63d641b581391eb607be1f0854a82ab00cc60d8c1d07ba055497183930c3a0c920aac4ab09cd04e660d8c1d07fe500c35a873d070a14f42a08f0f03ba0b6c25584de821b375c0a18e2d021a05247a7814b1eba3ae4032814100ce3d8c015802700624f441eb83dd07c23d647ab8f5b06d601a49e081390e8a1cec1c2853d0a823c3c0ee81db05d609549c6413986d64f5c1d0942d1e5501a6214842b1ec206746c540679bae009c0348067029604e2033c069004e019c09ccf5d207a3ae2033c0690eae019c6eb806301ee007c019813902421b0c36486ef0e7e055417883fd20b63d5c1e492bf07120e0c7ac853d00320f64820876f0b0e3cac2ab81ef1d7205440ae913885e3375c033875700d200cc09c937102ab018c07b80d501de4f647ad413988f63d5c7af83df08360e3a034cdd700ce1d5c684806905e205547ae814b0e7203dc09086c90bca018c01987370272415c9c893d927620f0c7ad8f571eb215241d984590721415e9f98f5d0296037c06b8eb91eb6362c0a891d7246a3d6239cc06301ee0ef41f19439272104e62428d0900d2019c07b8dd705e205547ae814b02421b0c36785eb0bca1cdc9f981391c5a04cc2608031284a509c89c473781ee052c09086c90eae018c01980d527b24ec47ad8f570a92118c1c841558eae018c07b8027003e00cc1f2926d1eae055471681432846022406a8739272105561f2875700c603dc013801f02aa022406a873727220efc9428f588e6f042c733808d003e0f940138155011201940a48eb91e9e152ca1b80e509ca3d6c6c5848509523d641b5873685e3375c60d8c1d05e2050c0a581491c5a3d747a7905725c50bc6684806900ce375c07b8027003e00cc09090a901aa037c06b8eb91eb6362c1f1854b01123d740a892351eb210fc17891d6a46b50a471651d7804e007c019843f0766062c97650a99a1201a403380f71bae1d5c031803327220ef485483fd23ae0f24a0351d79bae019c684806921520ff43ab80f700c64e441de80331eba501c1de8739878e1ce2854c75701ee018c9c883bd02421b2435b803318363074057808d0116399c6c5810b02260444716860321523d749658f5907821ce2854c0f700c64e441de812100664f64a148f5b1eb210fc178c561076901a63ab806700d23c3c6eb803b00c603dc013803305e23d740a5847b1eae3d7c1ef838f07fa10547ad80df079a429c35386c90d66047c05782d101163d3c6c590a91d710bc61f292931d71019e0348f0f1bae0bc408d811d1d72475c68481731cce3d7c0858113022238b403392351eba4a4e0af84e8a46b019c025803b00c600c40198c1b183a11eca048f57082a0e4c7ad853d0a92037c1e686030d4e1b949dc942aa3af00ac01380eb017240f47ae847b1eae416e20d8f5ea07b0f94a1942f19d72375c178905b1c5a01a4787903d27e6475c2748f5ca3af03cc7ad80d50286012c01d806301ee0f3485386c902460b34168932b1e9d40f66eb806905e2416c716903d1a123d7c0a1804b1e1e00ec03180f70062057c0ae8f5d1e9e0bcc16881230d921ba48eb922b1e56)) (q (ReplayFast.packedGroup 6 0x474623491d0a6bb182ca3f4711a6ba1c42906c2bf241952461c98424a91f059ca2e535da13e40a49ae50338c4e40caa46c11302e1522e37f8248a9133d7ca298d34866b46fc19a872509e6165c3d7548782ce2a4aa42c33528b9520e0b98480a173078c85c835ea9034c2c392547f8a5e1894a18469d8dd61a72a06c2c7281951f631b856aa8f708ac3bf43358cae1ddc3be87af2182166419a530b8c164c2aa3cc3dd071d51de23583ef09e5503611a940c86e70dcca3854558a6a46b4a2a9470a01b0fbc8065475808a0104134547383c615aaa37d2c528de15428fcc61d23f151c68d6889f28df0f7c1c7546d87e210828f0c61d23c147ce31491f2a8d718ec2b55469815616cc1245467810601f415c5465844a48cc15c54638b661dfaa30c22505710dc61b883fa89eb0fbc27a542f862a50ba6eccdd91cd205cc689545f8822169a16bc1c105ad5176235945b87da13caa2cd3e30171515e35c91d4a8ab0dc42d3545381da02faa28c3710729513e1ee8392a89b074401b544b86e20e3aa24c62709961922a23cde31ce605cc6914a0194020d2c552544580ae0ebc01b544381de0bc2a20cf9f1bc611ec7cc543f862e0c5450a543d88d613caa1dc26527f6479aa1cc05300a206aaa1bc37908e950d601991d6a863195423587aca85f0c5c509542b864e0be2a14c0830436049c17c53338aaa4ccc0ec54278f3a157aa12c3f1224a111c9c288b1083d45b61f89125270a1082885d10b08da144c8b687daa847024c05e51118b9a44442b552f18bca4bc28cbc235232d5086a108349068a29f2a10cad1069a2902a0fc62f200240a483d8595216d15162d4860f0a8948b634f9001245a19828f4c62923d150760228079008601dc19382f2a36b0fb48da911ca82b492417a5413806e015c944540d839a06faa05c79f2813179433853db8c764f6aa03c30f068a3dfa9fcc231223a42ec85b471b83d21c6c9f3c57522414f8633087c920520d2431790b70b2a4f5a1cdc7c90b2a0e6a9eec3d907654f6e1ad8b5d07624c6c2b8844f08e607d484a53d98e021f529ebd17d20f54bde15f92f6a7ab0c4c3148646a7a714dc8ed400580960012810c51b20414efe10693bea78b0efc9f351c98c464722980c50726011bde1e286f6a34714348d1437780ae0dda3a6c3ed0e9941c63179070a34b18448d24839811e4f6a3f2c8390fc94bb603b92ec8bb316442ec515f8a0a457a945c2c12515005e0a380168eaf014c3ab424b8292092a031c0db00c54f0606d93dca767051c9e253b181b64f52939c0d724e54afe1e192bea5bb051c96e52d384124b4a974c20d25d145863129160a72f18dc93650d98446436282bc3d920ad4e4e1ef93e0a71b0874a12522b840648aa3dec5b70f79031e06b80c6a453087c914525181b64942923c0e1248d1ec60a187b08f5318e43d4479780861e5a9a6d34d0e154e1604893d2a4fb055c93e537381ce4eca02cc04900b122c61e988b0a663038c9c2531987ba4d4a97ac6370d2146b630e91aca2ef0f4c8bb443787aa10da834c3d320d141660229058a5cf034414f507186a64c64838528b845e0d4c19652898c6e4cd2795c2c91e554a1684384f2a3d30c5432342d38c1a0b4a8e5c34725f24f3281ac2af23d1226e86087d50cc50e6e814832c814f24b4564889b1592029c51382bf0736163c19990c10faa472c5a9489b82ce2d122aec16709e10e6e1cd8b550d262b240538a27057e24b42c6858f168a059c1998729210e13c4279850308da1dd459e40a787362d54053855d16a622663498895866e47b22aecac90c0e198c2c787c9205242dc53a439b95924a141a4928886db145427840a7814e24b2122c31514e9029e5a2898b0b622d4c053869316aa188c2c4858f03ca2b220f3c58d09e107961a4816726320cc2053c98b0b5a2d3c2d88b530c3216cc580858d0b1245a45a2892d25962d449458b55014e116420a8b1d0a9e15cc564816714ea440c39387290f3a421c3de84f125ea2cf2053d28b16aa262c2d98b010b5a2d3c2d88b530c3245a49658b51125a2d1429a86590b9e17242b980a7081e169c0f289eb159224b42c78167068e0cc4393879d224229d20f2c58d0b1e0a1453a8ac90e721a3c1a28167167a140c236900c814f262c2d68b4f0b9216142e785b3160216c45a985350cb2029c58e83f12662107c3e382b8814f262c2d98b010b622d4c2d68b4f22d224b430c8b4525962d442e485731592059c31285cf054216342c4858f014e27ac1a383310e4e1ca4384879d210e09f42ad843309e1029e4c585ad169e16c45a986190aaa16cc580916920622d149658b510b9215cc0e0833903a224b456481670c4a16142c185cf054214d432c858d0b12226c44b889511320acc53a80890f8e440c0a0841f0e4e1ca484086ff0f3a421c07b82450aba156c27980a9014e07940f3836d073640d2945c98b0b662c044968b4525162b22965c57f246210542a7528b8b1a16242c7834902ce0cc439387290e12421c27885030a2a2c74892912301820344150827d13d54a26940862f14e94a161608a74a50316242c7926aa4ef10642e7526d8a3a1a423bdc2250ef548d63d6871706110bb60ac812b05da4fba8ebc551072547561e680e10d35450e07780bea2730f5421e83b8a1b30f7ca0e4017892203f40994005802e) (ReplayFast.packedGroup 6 0x132c26f8fa0a233145488c5431869e157e2de907b0fc61a8c80f42498492182ca188a470abe2b543f284cb2391543e3d7908323a5157ea188adf0492291c1a686232a1e140c28a8abb07e2116499490a1088e2bac4e98399212216d40f4855eaa1f291c18a834d0c46182c33e87dd0fb61f8c3af90830d4647a488c835f0ae62aec15094c788b21732a18c249283e531a91ac46b062a188c329860b286248d43dc94d983c654748f445e38ca6178aa0fc3150692507c95254c786922a2c47d846b02ce1a04a498a810fb647f484885030a2a2a549948a68a5974a049f0424984922bbc54c894316ea182c23592caa96b182ca8953a98c4652d43f293a90f6d31663f28c58a95b16f483d54a98fb641ea985c45929b251b2474ca2b0bb22b523cdc90f0bb223a22afc79b0abd17661a486230ca60c5c15f85d926161c94a5445e38bb2178c3d790c129531f74986535da1224d743ed45d98b321762388ca370e22250aa3bc1ab034e026406947b391361ecaa32c5bd069e485c83d51f195be2bbc62c902d8a2a2aea7b3cfc71f6a11ec6f84c5995be2bb48f88aee984b0f742744b6f897e12f423883b493ff0d1c4ff48e184320ae2325c4bf097a17e42fe847308e2015ca564389943647cc5234335a6161f3a124d50f04920b5419093790f52137c1c48ad485ab0b543d484df06424de419a838989963e8219ac9370e2228aa16aca2f05aa1ea418b835909be2d8c1908a8b09960d147c74249a952543c305824915da186c3388adf148e0cdc23587a90c520c544ba84df15aa132c19a89d3069608b415288e1071214442df94c70ef21ddc38487650ebe09ec24a864b03c607a41cc85730ada2baa1c4cabb071211648919125284a17242c2922091c33e3ca328f66866b1ea456a846b06b2543495790c31576140c8168aea849352a4a87860b1282186c338866f066e1ea426f8b6f08d6547c2658c59066a26fc1a38248866b0c5419a816711a23094470424988d623ec4b289bf02ce530411782a5294a1be43ad872908fa421c1be947709e629a42c682492a11316631384cb2a1e11ac30583592a1a4abc861850318b20d145348a95205b44641ce915698b33164a908335205a059c468552191f625945348167045e4032a8fc93715024b2e0b3833496df2d8c4cc8469151640b4296852f16de4b2c5b8551d8ae615aa612c2a5205a3094a328c3a85ab182c51782d5023a24f216ac9f9145e0c5c16a5519a1320d82a88c4fb1e11543ea54869315da25064a0860b16e611ac0b38335152d52a6a54950f23de1f3c3af9510aa1f52a48f787d50d4653ac52389d3062a0d2c1b0516d88b245b2a54c60b2a1e546423586631dea1f2481489bf295223eaa8cc60b2a31543ea8d860b2a1a547423586631dea1f2484f950eaa3b182c5b18469205e2a2aa8dc60b0c7253ac28e86910686546423586631dea1f24a6088faaa3327e45458231113642daa8bc57f0b9954563058b631502544e2358ef4a96b2b54a5a8a1aaa23182ca888a46a95b52b42d3546d88b251b2a88d1df09962b52a87ca81298e29a2a86c51f21471164851498d8c1626348ef550b8c16250449e846b121e3bd447d550988b20fc420f550787b60e5a906d16523bd1c460b3846b0c160afc388920caa070c541a2950323bd54160d1868703491dce283877329c9540e3e186a306c1484607c8143242154068a68130a9ff0d64a7ec51f0d210cd632b8629068a0b0419a548d813e5232a7dd233256953e6a229334a9ef4b6413253eb862a291a7fed12702be4faa371c167291e1df43718ffca3c71dcc8f147018e021df2a7ac3b509794c0e8ef87b70c524c0a912c657058218a491291dea9e7283c8f2549d88a2113234cc46b0c160d14160862923be1ee43db875d28621c54a58847f0a6214cc184830b009a1a6286bd49d02611a6634c814321ad53ae31c94eaa9e318642aa54ef8a3e4bd2a76c49b09bd53ae28e94e0a90b11aca4254e98d86047aa37c047008a1552a26d44d28dd539e31c84baa6f30c5c9bc54e58a0e4462a71c57323e953861ac8690a3bf18a48ef548b8b624544152822d29161f4280cc5cd20321542a64d4c908f9537e105870e8c7f1d0430886510a5a41741c087af0c7e11f2a6ec46b0a8e41741c091ff08fa090c321835e8037047c00d86c89deb0d1477a51b7869646daa6dc25b05e553669c28448a9af015c89e84b10229535611682a528d1534e9f180bca9071f2484f945d08d61f3c3a087d10e9e520c8ff54d185421732817c651068a0b0431a902e8bbf16642ef832c84930294124448d891a1ebaa67c54107095336549834b13f5532e0b98ceaa99315cc1be854ea98f144488c54c5a1764542a61c5bf0efd5306814909f08d6059ca3f54bf80aa015c2b854bd8b4a098a379c1eb0de61b52a5dc31506c13bd63148ef4a973021c0fc54b78f9e198aa5ac317289152ce1ae8ee4a423484409754b1807600fc24054afa0c604a2a56c23b047200daa55d3ef05f140b632b82c1220618d481654a982ce5292a53c11708fd52961a382310661528e23d8f00a943440c8d391e8a41b0c5c906549f868a46faa4ec01b0da9526e18a8345254e440aa4cc3470462525e0b3948f0e560cc2a4ad2330f8d40ce3059032a91302aca445493a106403ca3fc4f30b360cc2a24c60b2891)))) (q (q (q (ReplayFast.packedGroup 6 0x538e32c8a0f25360abc119833729ed53768b2908c8f171e2c84654d78c325326269860b0e821d7ca5d54c38d5e1ee43ad94bba9924232905d20b0f8149be07c926ea95352a409c54b584620cb2a54c4d30c16540a965c63b2595528658d85091639524e5a985091695523e244937ca91351c409c5485968a133c59d5483846a07daa3dc36f072151c630584d323bd2dae0c68b6aa8c715cc84654558b760fa2a26c50d231948b63dc922d0f6d4ee628491d8a6fb051c9be469d807a1a749dc5265a7c6499298dc51b26354f5630693d4a84b1964a7953db8b76143c80a53a986b606a20e3c1b1038d4d7618a830aa61b08cc1578296a35f46bc09151bf8a124312375c167237d07b60688298838f1bd437581ed22c2071a983c16728b54c162698138a5970ec4262529d85820d4c965528584660a628c9d1930e5149ae12685a6a4a718040df5235827a04528f8d081006e0e3420e46e38c3a1b8a8e9d28127ad26961f889a4a39b075c8d6841b04d1471e31d857f0ad141de83b911ca36f078c18451838c6e51ca8bfc52d238e44728b4c3ab06f545560298051034545160f487250e320c22885c46b08d22d8a87ac7cf0f921ebc84f91d2a1db04ec94150d787c61192859d039052d0fa61f49462a143182c8aa507f843a07f262cc09f02e12c3632a86790fba543c3ed4a9588b25092510c0930f89269622c930b116210724ccc3550b7a08c4935498181a242842d2829a8f1b40a43c6494187de530a474c0d1035523461c6837a90f74004814930c90f347d48bf931a90b708bc2d890b2908343b4331483f8c4e132c23487650ebe12548c190328f4317a429a905905e91e6e8a194530b9d1d4631c86028e23354c3368d588dc751bca26469987b6111a2d5c22d054a47322a3d003212114ce35f80c28a6316c49f044d7847a169a203d099236d1016185812d097d0e2e1a6834f137d0e261a794ac85ab0d34a5d42498bea1a420b4c52f0b7207a43d0413985aa05a487a816915be0b5409c8a1b275209242c885b50d31092650d83170c46400c83d41398272135c0b48adf08d6092455682d50c360e242da85bb15d614c455d438984922ab419b89750b66243c055861b0cb20fb443c887b0c46182c83d910b0bc61f7c3ee87db0fc62b5428185150f261d3c37f874121061a8c55d8407080a5354a2e94dd06fa11444e9816515d24284068853507f21bbc22692c505de0744a6b9094827305a416a90f502d214cc4ba84d704922ab456f82d50c1604e450d93a9062e0e242de85b50b76274c5758abb0a8e47d42bf8ae887132ab423586230ca6182c83d85e30fba14543af8abb0c8e15cc8fa8aeb0a5e0e2209cc65904922ab4311860b0c3619c409c85bd13a608cc2a3945515d104e655683ed0ca641ec2f187df0a06145455d85ab15d251c48d6889f0716170409c45ab8e9e1e4c29685ab28f64512299c16905aa43d429945e3a0fe4012299c16915be0b54311853314364ea42f1907b2122164434ccaeb0c76291c15e92348bc705a41248aad0b66135c56f860b0fbe1f743f187930e9e1d0435194dd15d213e46c14533a2d2135a298ca47062a14c4574838110b6494ca718ad48a6315fc2a791f506fa2b54265898c89af05a41248aad05aa19dc3058aed23e231642d786610fa21e4c87a909315d647d42b9857f20ba2ba20b4c2d50c460d242ec86e30e2205a4517846b0a621e6a0b4c16905aa1b8c38883490c460cdc26b899911a211ac298c167292e524c2ca94a889af0d2411784d72936525c47d44d78bc62a2a0b4c2d50dc61c443a883ed08d617641a486230c1645a4420883f141a4de4160935d290a28cc0b5816909ae16449129235099618ec47444d7858211ac1a486230ca6182c83d910b0fba1a6438c87af09ae0c2c298853321ad24662bf91f490b7144c857485981a20a722f1c2c10692188c305822f294241c42f185730b6a16ec2348b71165a47d45b14751849217647cc8a2e8a8f16ac1c08659055e53cc11983e7253a09940e080a50ea2151a388c5d90692188c1248a21161a11ac3888337123226040b3822f23520794394859325091c4612485d91f322882371c2d50692188c33b82490c1613dc34a8fdd0dc61c4423585e305822a5c42c885b0cc61f342d791952126520c3e78a690a062a549ed875f22fe47d2388cb730b5e4f8454546e384922c4458694b514b10b56124894105aa2c4c5ba8aef260a1c4419b89430dc62692982cb750e2245a61248f998c3613e433a42d592821a4c16a8249225e286c18b832109f22ab48b4930515d20e047cc42d592821a4c12482d5225f186c8974b838b560e041f68dab0a0640143bc87930e9e2e0c82e5305a60a0e5c1ed85c8970715cc98349418492182ca44894116262dd45778b830cc61f2484f948f128525064a0833ca907092427b84df2a2a132c7fb49418492182ca85833f12822bb456f8aad0cc616bca41837d070246b457449418492182c4a0951b0cc654543e48469205e427c52c948f151554861c09482a913092427b94890d2a3f2aa4cc2252365522612484f72912542ca4c83152a41526652c8a8b148e52644df5489849213dc1ac8faf2876092427b94892a433e1c91992b51db1522618a835d14b223eca448964aa3f03ac95a543b84660abca1d551d9f2a19b47c85513890a) (ReplayFast.packedGroup 6 0x29cc55e8b48957f188c83b907a94d72b2c00685a90c46181455f800d159629ac5208acb231604e2565c60516b22b2c5ac86230c36179481190bd168e1f74871867ca17b186c2f58b5920462a843118139138229b458f8a90a0472d64311800d0c0a15d485887dd0ebe2dde982864496b3186c53d941f159d2d5ea0f8a90969f186c5364b47954220fc5434b3fa13e462258fd4e515c3408c9934a6b8c4629aa565d30523912afe1a691d8957b15d48f44a778756111a535d11d0f9240041a4867c93db0d343c449c18a3615f24a0c5a925dd21e626492148cff19fc33e859521dd1f5e11889408f8344743e787410fa21d3c23583812356100c291847c890311ac1c084808e93185c3c886608e7f194429689410fa24472358c46b0b524c7a2efc46b0bbd187628f868a8bbf141c98f458b875a4cd224bc62f253900365ac861d0c0a1794006849713da29dc314831506962b2c16091eb228a1c5c3dc8b5729b20c22203c40722a113aea5290bb0cc9125e30e800d14ee2d1c314800d16b2194430e86050bca13ac5ad835929d61a4459f85030a3e11b45a78b1f099e42d498f8777210e162c3b2875f092e1ac2275d41f1595120e30285eb10f100360068138855347d42e09190801b003430e82a916b218743028abf14910036269800d16b218742f584eb22be1dcc2418a6b0afb47d498d90ed259513ae5ac85032649120e56b94a915050e16a2e906f20b90cc62de823106aa1f5c8f7400d827200345bb431b807600fc24142a9a9522a32006c9c116b2187416686050bca04e455e800d0272134c85e85030d220d0c5249471062a1efc3e087c30f3a1a84351852b06ca114415085cd0ae6448456c400d88d6134c3288347046242f48f787d10f9e1f243ea87410ebe40a4a6086a3296211fc23e85df065a0cc407d85dd09d6423432483cb06360c7408f86c90e921cfc2be85b90efe16bc1c2800d214e0aa41b14abd8272134c5ac89c1157a0d1c11891ef0f9e1f243e987d50ebe40a435086a3065a177484685730a560d8c22894d0957b187457049c1938204e2535cabd295229aa4e0c9c116ef2ddc3028b590c4a18748cd8abf153d466e5ac898d0c3a18145468b85a8e20d349164b7796b218745c28623131a2dda4e0c61d0bca466c3e787d30ebe1a844e084d306b21a442818526938351c44e0519b96b218143314ad3a3520a945694b598c3a186c8cd8b58a64f16ec28a8678a3372a74a548af0a32b2434a5488f8a3171844269862323152bde1eb83b695d70f8c9db4ae3862e18343234ad988de2baa3a6c5b301561d32525c525073252723b1c4cf200d11be566919b200211bc56c84df0c4e292c57b850d0cf21d8c5714a4b88de2b6426491950d26292c18a951324664ad478153158f02149a8cdc46f15b22b34264878108de2b64293850515c5465657a8a4b0c0e2bac2378ad9099e477c3dc869f0cc2181c575846f15b2133c8ef87b9210616343d38ae288df11bc5754aaf8c4619e2237d19515ea178c2378af68bc71474993446f8bc6143c2378623155e19e28cac5e314960c543148ae30a0e456c56644058c520c543e787c90e321d7c84f91df216a131c2f08404957f48dca384aaf8fc61a8c16a8a4a8bc7178c571498d8a1246522f1cacd08d6292c55f851b08de178c1f88aeb155e2bdc31c8dab08b2134c4c6837d09f61072557caeb149618bc1a6907b0fba1d7ca3845e3959a2abc5758a4b157e146c23785e315ee51c43af86391b561f3c82e8af48bc718bc28485e293af057c04483d707c21132440d001071121fe317931488df162423789d70b7a2bdc28e86391b562bac5258af50c0e19843e7875f28e22b32237d4eb15ee16ec55f851b01a2449455794eb15ee292c317834d15c6121457585090cfa1f6c84190c50baa178423791fd0fc61a8c3f086a10fba1d7c38c8623110221fc5258315239247a4184830b09b6136410481310daa429c29480e106c91d8e2da85bb157e16f44eb85090ec6466c55747638b260fc422c95570732495ca858762aaaf03442245553aaa628faaaac21903720a0c0fb5553a3ea290a86ac20321a94ade36986f1256d554604580c2aa9f097422a554d84b24cea3bdc3dd008e0144073877aaa973dd46ed847b1ed955267788f0308f6373a092c157024946be0a580fb235d551e3648122aa8b129c22655438d2a172aaa0d51922393c7678e866d1e3554fea958914aa7b1f3ca44c75f291154ee1f884590839482e28284cb241554e622c85c8aa6f11b428890b4aa6b15143c8911c82ef059c0bb55339d8e19b4765553183120a62a97c6072a5b0c541a291eb0e620d82a95c315068a507ca54893306c21cc480786eb16995316a629102aa530fb43bf55278c0e477c3dc91eba01e1a7c8f590b68f4317fc3d054cf8796533a823c0db208d20e606c8838a5db01bc97652018c2a480282ec61121ed185e30a905c8b5b16b430b540b8d26502a967c04d259d0b3e30682cea28b0b048a29114aa4b17946d551858ae646122ccc7770efa1ebc86085990665548e22c8446aa37088c17955158c3619baa87c28911c1461631b91870ad2140c8c2550ba1061e9aa61c4d30c161eb4a6154dda9ba44722a5c3810a95540e2bf8552a9ef01f4232478f8aea42843c7908ca9bb15d4a6e54f381a2113a2a5c4530a95)) (q (ReplayFast.packedGroup 6 0xa0431f80ff001a186c30285eb0a3227042188aa10b721e3c5ac8a5f07321d261f895228c2f186c5268281001a0cc431f81390c2e186c2f58af513822b04a3887b92106539457246178c5215d43c593e6886318943148aa08503003430b83310bca14b407f863f0b5204e44a087c920521f3c3af87410fa21c245358a430462120454284df260a19441358605068e0cb42f085dd08fa42341be83810a8215cc583856b154e078c7168a651e4e3c842df86870efe0a042188f248c2f186c30b83308c7f18fc19881390e921efca5489bb14fe003419889410f92427c24080ff0c0a1f04a72874f2a1a29923dfc749001a18fc19889410f9e1d7c982860523be290a3a7c9dd14b91d2631f83310e921d3c3c8c9bd295227423a7c00d066204e44a087c9213e1f3c3af84810bd6539499285030e9e26dc4e089c28e9f0cc431494a9170a2b623a4d4eb01fd18fe198861b0c7e1a5e4e294a913b118fe19880ff0c3653ac30bca8729522b6a2bcc04d21a912662df82312221101634b831d29d10cc6198800d0af2185c88e87cf0ebe03fc30285eb0bca126452091e923be15d42678acd158a27049cb851d156a0d0c283840489330cc400685790c2e16a42f584990bb61894314862714e229e44e0930114c51266198800d0af2185c88e87d30d421264282918c89330cc4006911d0f9e1d7c3e8879d01fe18142f5863f0aea191426391e914e253ac28e89b929ce0e6424c463f8662003430b911d0fa216a432880ff0a5a18142f5952d14e229e4a7589c113721f5c531457986621944006852d0c0a2b2488e87cf0f921c643af902914ea18a416083452a4e47a49ae949f0f5e15e407e948e8c2f29cc56383310c0a54b22adc7d50d460d8418a8a728663186c19880ff0bca538453d8acf13de0c541a38231254e42da198c0ff0a3a186c006852d16a62d042678acf0c0a49649128a7a85ff189c1ce85b716b103fe17f83310c362d8407f800d0c0a44743e7875f0ab5179e8de92b48ab747a453e454b8c4e413a24cc5b90ab5120631294dc885b185c3c987bf09a642342ed914687d306d411e43858b52488a17fc139260a0e1400685a925de03fc3e887930c0a1f3c3a0875f0c9e15142a1837d0c8a176c314847f03820c3408b82f305fe186c34a83e9066229bc9808a928807025405b927687d317a42f390492a12448c04a80b6870b0cc430d8aa529522be2195c7910c2d0bfe00685a901fe0cc4302874914c1090618a88de81ff0cc430282cd001a29442a587cb117e277407f824105fe46d42838b5485ff1814166800d066229442a587cb117e277407f8ad102ce24ca120c00d0f9618141988a510a9622fc4ee911d0faa1a8c3e4909f0f9e1d7c3b282cd01fe0fb42f285730ad20e643288b2123ea2d0c313922f22fe13cc568832b0482190c1b042418662189c30284990c920bfc53e40ff8b5219442bd85790ae614b4235838120ba120c1c287d10f9e1f24a9087930e9e1d0484f92010c7e100c8ff848108fa52c480280ff01be02340a58aff023e22b436491f50d6e2244056842d04820fa245fc57b0aea15e41668b15118622fc5af8aff870211ac2d4905d070a1f443e795210f261d3c3a0863f080647fc240847d01fe037c0a591408a9700342ba833116f62bfc3e589dd14a215cc198800d0a9647d42418b648a972bfc52887cb13ba0cc42a58b3095ff0cc45a64afb8b92172c07a84648f97003452885a90ae60cc430d87cb169a4bbc3e986a10d2a2bea3e5c00d066215cc5288b0915fe54e42e48b551642114428387cb0a512c262b98a51001a44743e986a115f62bfe30d869495f7172409c9305157b11442954aa78bd2179c22c90492a1217340dc93e304a208f2529c94122ca51c2528c61b0d2a0cc430d8b61027200342ba8b870ae62df45288b390a0e539484f87810b9211448644a51a3ea54e45b68b170a0a42ba470c0e7051623822a5c00d0b5244743e8874f0a9604e24eec33113ba2c2455994a914c1277600686050bca2af42d48a51154e294c4ee92f5272e53f42818afa93bb0d649fc89dc95f72bf457d932115fd29460068b47157a44743e4909f0f9e1d7c2f5813929ca51c452889c122be29525a3caab2952295a583caa9157f52a452a4abd8c362c1c55894a914bd29aea9e911c8f971f2c88e48df8156347a28bca67283e2ae2241c4cb0ec10cc6811833116ae00342d48b47283e29ac28186230c0a0d24849911d27ae2a3c3e785bb0ebe120c5334331968e507c53583310a2e237c28a8a6491bf2d1ca0f833114fe145e5a3941f14d6144c28b8a6686632d5c5a3941f157a29ac281800d0662034489288df0996144c52b8761870241743b091a491bf29ac5a3941f157a04e42848a7e86630cc455e8a6b0a1a04e2198cb57168e2af4006834911be0cc44f948df957e44742c985bd0f92427ca1e816711bd2d662ba931096af29ac5ab8b5915792d5e30d8b57168f186c5a38ae520472af45ac8a6a970b272c24189ce968f2af45358b4716b3142409c47918f2241725a3cabd14d6188c00686050bd604e4287850d170a29fca6e8a6713822a3a565cac9283e29d255eca6b0c36524c55e911d00192af63e7875f14d6003430285eb1596142428a8513163a2cf44e08a75157a2d42565ca6b001a18142f58b450a1e1434a508b3b1382) (ReplayFast.packedGroup 6 0x2f045d14bf98a6e14ec10c81fa97830abc19f4ba396fe16845af8bc117462fe414c81890d2a2fca5fcc5370a7607ec51d807f010606bc5f84b65a70a2d925e0cb7f16712eee2d091350bfa17fc29b853b0a7240e41778299052e03340cd819524752e8e2d082971476317a30bc2a10b4214d429d874f14760a5c14c93850312185a5bfc3150a7e179c29a8c3317762dfc61f85cb0b922bfc9bb93432a562bca5bfcbbb14760d6c2f3859f0b422dfc5d182990b8a2e2c61c83d9089230dc215952b15852eee33685e718792dfe0c48bf2947714dc29d8a39843a07ea29fc5e71862311c29f85e9141e179c2d085ff06b650fc17a87a1170e54c45ef453f8a7e2f040c28bde8a7f2dfc2f38c310b4217fc29a85370a7617a41828c0b03f640e410e905305ea2fec629895b147228ec50f853f29892dfe2f3830f18612d7e1ad85e7062a30ca5adc30f03862fe25a3d46720cd2cc6a9f89028bcf179c9219352962f2c5c5f24b218a6a14e49a74b1797b615645f845e79776179c172927e8bcf2eec6048b17166214d42f38bbb16b62dfc26993bd1901263e1e583d118cd179e5dd898f249e179a4c7c98f15ea2d1c29b8b2117fe1564551952b15b12c869ca82250b9a021c5dd85370a724e042f383b705ce40ac9b04af58a6e14ec99f45e796622d7c4c78af50a022c842cf85e696bf2eec4c7866d15e92cc65988b5f16f92ffe631854117fd2cc6598898e975f1504600847b175d2eee91992b517bd2cc629a853716622d6a5afc161272a4e1c2e5498f931e2c5e0b08327010e13a24c7ce07272a314c9ca821b182a08946148221180a31b464285a10a6e3a3c6048bbb08f6263c5af8243162e27c2747d395192e283c34a4e07a72a381c34a8c969c0f4e5464b85ff0a6a14ec2f48a0f03b64dd49244c4d95a254ac53e4c19a6ea314a604c2e72691300e5908bf096bf2d7c0f48a7c97ef271c1a289da8f1b03cc95a45ad8b5a1e3497b4bbda7e240ea216c61508592e761148aae9717089c3df4b878a6a14ec57c4b85a0ce2fca5bed3591779185e30b8bd883f308740fc4b7ba15a2eb25bcc07900ea0ae25b6c08100fe1efa5b2cc1917f2090c5c54b619812156461b4b57882e0e425a7c5370a7212a41db4b4797ee15046064b41989a190c6184b398ae6550a598c57516bd2cbe884911c96434db45ec4b17973a4e1414c4b15980e30ac1218b9e9613301c62182d117792c1e2f885fd0bfe17dc2f4818502fe44fa57fc5350a76096457cc21f03b52bd6601854118d12b362cf85350a720f6c21083949583042c83e4ab58aea325a557c3e30f7d2a9e09c8b5494f30f842744a6d87c24342535cea51d86090c6754a639d5233bc1218ec48e0b3f5423d8fd08df71bec3824a538272225a440c8810f6d294631185090c164c1459f9322947f4c1432448ad8bca17ac45649dda1622b624e1c05700a20fc485549419aa23a3c0b98e0691bf16ec55748c38c6e52fa25cc3d7097212a401983b2917f08b485f478f8c4a1e3a456c05300ae1312448c575247d1e66217927280cf015c033449983d212643cc900f222916560559193235109fe92092b484f309fc2ca827884f716e413d486186aa21462de876089eb11b427a483f8afe41e224cc63109311f5e3199144859714dc31d83b12596180c2b892e305951f2e1fc80cf089d199e33383328f7f14dc29a85868f17183c9f04761a0da1d842eb92688ec341ec2e9906c8cff421c3f0877d21820d2433f43758ae215ac1ba93dc84f70d4488a81e921f609ea3a7c22303b51cfe9f180b68c7f086c924461b801a0bec17b8221236505a611682a502d1185e1218b8889d71a4c95744998b6e41d21b6c3ef06d9116ea028552880b024c01b439ba33a13c2198c5e10bb617541a4928123a60e6c330431b801a011402182f885ff116c9b142ed96564382161c00d00f20114021807728550a0600682f505da0bea10bc217285105ae2bf91790ad503fe85d94b480370e6492b400d8662006c265848501fe003430d86050bca05ac3b082c329fe147c09c84df128212043e787410ebe4744819837d0ae6294c140874f151e2a9c2b542c382d6006c198800d027225043e986a10996294c29385050a16299a0b5c33102720cc400d84cb090a03fc30d84df02d6147c1408ae529522a42140c50509f63fca0b5c3310036132c006861b0c0a05ac1408b7905fe2cba140c01b06620a04905947085032d3c0b5861b00360cc4265800d0c0a0bfc550416b8bca006c198861b02d620fc3c2920282d714142858b2e80370cc400681390c2e294c20282810bd6270400683310c2e04e44a087c9213e006c51f94e51489006e14085eb080a270407f851d0bca181400683310c7e185c348834302724c144a087cf0e820c6c2d487d10fa61a843e490290ebe1c24166823109d60cb42f085dd05860b1423e847f0c8a19241bf8573063a006c5338abd0931006e11885a90e7e05ac0b388510035101614080ff0a3a1794302800d066218fc30b8691068604e498289410f9e1d0418d87c920521d7c24085a9059a2b64430823109d60cb454785e10bba0b0c162816b02ce11f423f864906fe101230bc61b0662185ca54878b14da4c1409c87bf0f062a4428385268f7f185c30d833129521e2c536813921065394548478b8662185ca5493050272))) (q (q (ReplayFast.packedGroup 6 0x30d40a490a7009a303414b8c350a6a077417e8bfd05a21fb20eec1170bfe14dc2f4903905f1072e1de83cd078226dc633400b852e30d40a48117007617fc2f484e1063a2f4c07d800b059a0be408f886d0d92307c0e58ba5009203648538be301e606bc0af81510c89072e14b81170bfe17a400582f910da307c61a835d0f2e2f8a005cbe3052e30d454f853f17fa0c745e980fb052e30d40a481dd023e1b2435b8c1f00162e4412183768017002c8a1841918d1002e60f853f17fa0c745e980fb052e30d40a481dd023e1b2437486c509c214dc11f81cb24564ba4606800b11da150c51d8c6c8a870a5c61a8149007615dc3d086a68a7f0c745e980fb052e30d40a481dd023e1b2435b81170a6a14ec43681df183e08fc1bb8b9104be312a1bbc08d01ba02b20eec31d17a60a5c61a84e10292045c01d85f10bfa17fc2fb85350a6e14ec29c85e905a22ff4625804510da07749ad8ee303be0bf412f8c1f010e31b411f8c0d1722037402691cf0d6a1aac94f898f18c64dbc89f431d852e30d429a853b17c603cc18e82cd05a22ff40ee8083035d0c765f183771722150c14b8c35029215145d2817f18ae0c7429f454582fa2f8a2a1c297186a037454f8c1e89c308541088c6d0b8a307a14bcbe30f1a0a5a1bbcf6118d10a5e5f192b509c2307c57a8c0d156a315c2d0829706ee02dc35985f10b3e020407580e517222e94579808b015a05cc5e9817b03022f0c63589df0d22112c18385430a8a31b255acaf5181a138460f8205016e013455a803b02fe2f4c0c2818917862e940a191c510712bce29a853b047e090c92a8bfc816f319407080db01be307c5d28b91016e312a55ac3bd15ed0dde57a86d1007630340268af31786050c55a8b390d4e0ddc5ad8c6486ef2bcc5e180f906ee1b441f083d5169e319a5adc0e1183e1386a4c8be286ef2bcc5e186d101f217c42ff85f70a6e17a42708c6726c20ddc5a7d3b318c513865798bc30da2058427087b096732f0c29b8539077a2bdc5ce8c6d078a318c1db84850f6119161de85f10bfe17dc29b85e918ce0f0c9b0864495ef14d429b8af695e72bcc62b818517c52bde9f2938e95e70d0c5798af71672277c2e64b39830e2f8a57bc78d17c52bce0a9938693bf31ac62b85f118de30342cf85fd0b4214d429b85c127ca170c63283d907ca307c14b8c63088e12ec633826d091610a44ef4ab5840a082460f886918d92a9624285370a72123c2498c6715ee318a551c04d04121a9a29fcba50a7e5544947811e953f21a46368643265e319a50ac57518d9263e1de898f078a26de5a78c6290db17fc2f48aff05ee498a434c5c318dd1e8606c835d17c62e943cbc18918ad185e12f9384816f024405b453f814a14fc30b817f17c519161bb8c628c2f03dc5e980fb01fa2ed45e1804300a644ea0f5c207060a07aa29fc5a10a7e0a7c5fc829a8a7f2e9462b831d0116035c29f86bd0de2005429b853b03fe303430b8bc301fa03e41838bd3176a07ac1038203186a1e5c5fe4617974a315c18e80f7014a014c30b8bd3227603ec0218bb48c2f315c2f881930d2205d41a485e7869a26ca2a1c31d0a6e14e41da8c63086626dc1a989ca863b14dc29d826b04ea0c7229fc5370a76030c9ef826b063b07fc606417582ea0c742a1853f0bce0d1450f830f067a30c22a1c31d02ea0d2c2a18bf702e9150e0ba83430b4214dc2a19039052e0abc5c345438bce14fc0ba83430b42185c157829714762ce42a146178bce17fc2f482f5067e14fe29f831d02ea185c180835d182e2fe461546178a7e179c621453f941e0c740ba83430bce17fc29a85370a7e185c322831b15b22bcc4bd834b13b61e844348aff177521a62d0853710d22fe42e192e7187e2d84834934290d316845b2829a8f430c5418e46458a7e287c29d8a0f0a6a077c29f831d0bce14d45798b5b12f5185e18e81750686179c29a853b15e625ec1a589db0c2e077c5ad8a1e8c2f16842ff85e90f420bd45c382968a7f05d41a2831d8c2e14fc18e89c7055e25ac5c3833f0a6a2a7c2f385ff0bd22d7a30bc53f0c2e170c2f4853f141e2e1c4b58535153e179c2ff8c0717e6070c50a939f05f1185e2a28c19192d151629b8aa30a6a15d454f453f8a6e2a8c29a8a9f02ea179c29f85750a8730fc1ae8c288a7f05d41a185a114760a5c4e3831da57605d618e8a0f0a6a14ec0ba85e90cde185c3a7853f156a2fcc4b585cf162a1064909431d8bce14fc0ba8ab517e614dc551886910da14d454f8aa50b9616a43078573147631846218c17223a30ac10887d10f9e1e4c3af85450a86189418e83170c8a4efc1e486a901b206245d44ab582ea185c5c580851709185e0ba853f0a6e2a8c29a8ab5153d05d65d185c316fe14d429f8a9f0c2e2a945d18573223a1f443c9854503821f4c37085a104c602944818bc1022e293ca438174978314fc29a8a9f0c2e2a945d18573223a1f5435185e70bfe17a480b943f06c12dfe30b833f16fd185e5d18a0f0b8614fc4b58b7f0cda309c1528617138d2dfe5d1853f0a6a2a7c2f385ff0a7617a45bf8aa5141e25ac3a78b5f85ea2d7a5bfc5730a6a2a7ca9a81c10b862dfa5d1c5370a7e2a8c29a8a9f0aea14fc5d18c1915492e8e32e869496ff14d454f85e70b4217fc2f4826105ea25ac5afd0f9142914fe5af853f16fe) (ReplayFast.packedGroup 6 0x14e429a941b0dba17345f385350a72026406f8b8927162faa04cc79717b20c745ed80e701324c645f48bf117ce0f3c107803d00a2011c29d853907222e24048803701ee040c5df8147259e0c149c48bdc87232f6c0268bf117ce0f3c5ec820f007a0e4435486f5072a2f745ed8bf1041e14d4458814f162e49d45df439597e20f3c5ec820f17b6013401e83910d521bd405281b10b42089483083d317ca4b4c135924f04ce0ae21c8d31917d2051c0a78bbe81332fc45f383cf175a0e445c480df0b9a02640a4814b17ba1dec5f440998f2e2f6418e8bdb009a2fc4107803d008e14d429c86a70d6602645e783952801026618e8bdb00a214ec29c8099158200dc5df80f7259e0c1c0ca8be0872b0ff41ca439187224fea3cbc6dd0b9a2bfc5ef478d845241821bbc53b0a72014404880370bfa17fc0c1817d022901a600480690f2e0dda372c5c91716173a322c7f7283e1fca270c14324dd0dde29b842720d22f94215937717cd01a603484e106ed0e4620d8bea86ef002429a85390c8a0f6c1bb839107fa1b949398b928dcb14d429c83db072214dc22c90688c8b030400486450b3e0304224853500121b941ef85370b0e03042d08227043a3084607829904de236a372c0c10b3e14d429b86450892205c63c46458b3e14dc37244e180d20304004859f0a6a14dc1cc84e10f1a19143fc844918fe205e492857512451fe629a853907b60e441fe927306ee2c845cc46458a6a14e41ef839107fa0e64060859f24e6205c2248b95080a1fe49e88227043a1914611826f1821205e1bb85c1173d19161ef859f0b4211245ca87f9080a236c32293d08f1b14d429c8be707b60ddc1c88b8907fa49ca270c39900d203042cf84510892138400483990a6a14e4a0d8537124a2c5c5fc85cc89c30024270800900d2167c1cc80c108a2112440b9319030217c42fe84bb02f61e3448e481780120e642cf80c108a211243fc8047227621a42f880c10bfa17a43fc85ff008e17dc89f85350a720e5498c891b07fa061c25d891d0996205a434c3990be217f429a85392632040c260891d072a246c49083fd0992205e9398b968c8b087414c4069801201a43cb881717d60ddc29a8539083619141c8808117be02fc12e85cc902f14d429c8b8916f64c645ef8be91812506c5ee864317e11fb603781ae8f2f0024374c40525624d4a372d069207e1ade28d844a89c303ac0d78405810a4d4a1bbc5350a720f6c5ab4069818200242cf853709c21adc3748797012601a42259069080a17c43cb83770bfa14dc004859f0182024c034844b20d2131437287ed191231d42498bc88fdb167c060844b0be22edc6448c7b17921ec436a817f0d7e1a4462d8ab7208e0d540ba479780121e5c56693528f432c8c8754797818200242cf85371642112c8348797080b101463e842b18ed1e5e00493190a6e41a42fe85f1097605ec3c68535164e2ca4592857500124c6429a8b210a72506c3cb43858c1e0e123cbcc9118fe148c642478d97961e34245848f17891e366398493178d1ba635b80c1001217c42cf85fd0a6e2fbc36e844b17ce41a42178be526322fa49c184bb09162c92372c5350a72024c20d91b928210dde029810b06ed1b765908bea8d6f06042bb46458a6a14e4a0d457797be2fac2a2cbf30a8719b427d453f8cda13f2270c009020a4d4c0428126880b10bc2198c70815b49c405642978dba05ba0eec0fd0261072e1838816838b1064280400980122ed40e28c6f0b3e072c63484fd083e00245da939d17c5072e634866d1895072620c9142838b2f8c0c7c1571ec502de20c84f8802b4c1426e400980122f8a005c2712759002600a8c1f052e30d405b8009172203ac00a8c1f052e30d40a485370a7605fc0c28189031a2f4c5e18ba518d603ec55281310daa06bc35f808303f620e46064009801600240b98bd317c605fc14b8015183e30d405bc35d18ad005614b84e11869002e14b8c35022e08441068c1f10da2ff2004c00b052e30d40a48009178603e40c78b91038a047c05b8014838b0a5c61a85350a760b341688bfd1896097c0ef418f80122f0c07c800b18ca0a5c61a8149022e037c00a811f059a0b445fe886d26b6173200ac0f90096319414b8c35029200ec29b85390d861b2436790a7077a4e3c1e08c63076e1214099830514763032004c00b18ca0a5c61a8149022e00ec2ff85370bd2014c0e581dd0d9214fc0048ba500921a9c372818f17fa0be4168824b023e2f4c07b8015038a07241bb8b910486307c476886914290dde29d8539008210120c7c00b18ca14fc01d81cb052e30d40a48009174a012435386b303ba1b2402981170a6a14ec29c804510da063c166811f01ee003c07d803717a6024c5c880ad047e1d3c2e6418f852e045c4368c1f009230d40a4803b0a6a14ec17e81df181a08fc9a840098016319429f81dd0d92072c0298297186a052401d85350a76063c60f800917fa01145608bd301f6047c16682fd26b6077c6258c0d18da08fc12f8aa317221acc1bb400983ba1b240c78c1f0016319429f81cb00a60a5c61a814900760b44125811f17a6002400a8ac10d4e01043728b91048607120c7c297186a045c4368bfd0496063c5e9453f852e30d40708c1f09c32a7c5f141dd801602dc0ee431d84320a2c84441dd8076002c63281cb052e)) (q (ReplayFast.packedGroup 6 0x79219ac01f0b7a010402282630b9608ac2b983350bb207963f5862303ca20f21abc2bf0c46266219ac01f003a2a7c41886230c120c5c440864685ab007c1a787f11012188c18b9003071101ae0b38822803f071c40a941f1031007619a85af05aa071c00e8531103e188c2de93d706ae214a00ec477066a0ff40e3801d003e11e4403401f88ee0cd41fe801d0b5e16f400f880f10fa08b424b401f88ee0cd42d7860f003e447c406401f8c1e216c88e87c92002425c425401d80d6007c00e80230dc511de23b8047235a0cd42d781c70906206443e85bd069e183c9eb862f1095120e02391ad066a16bc0e3910d0ca6209c3c5881488ef0b5429884830b7a11dc19a85af0c464f5a298c613106d120e23b83350b5e071c40986130c46208c9dc882488ef071c886433585aa11dc4448335038e0d3c40f4335838e011402383350b52207c44e8553065615cc45190910fbe1e748908852866b01040239509066a20d432f883c866b184c311917d066911de0e38045008e4b1423b881b11160d3c30785a9249621ba23bc045008e4b1423b858f0b1216a443e907110b911de02080472a12071c23b8483046214c2329c23110a114c640e865f1045120e4308482892f0d543b04483838e0104023881b221a54243b085bb103911e64138819102a183c298447790e2197c43b4335838e010402394ad20f6206c2dd950910390b5616a8611038e20541a78623242e52b2195c045008e540a16ac62f0c22071c16a946510310b5630884968483142433f91be838f071c58b82d504822bd40e38335109608bc90287d1065611dc426432b8f2614b4329848306564284a2a88550ae6217c8fa884e88ef181c02080472a12213c3588856866b0c5416a8241038e44743e7875f0ca6188c57a852d066a181c32391610c9251242b984770f5e0aec23c831b108a20ec8fa883d0f9a20d223cc07700f20c9a23bc0770086011c03c847908ee0c9c6f04335a0260c4c15e833485ab071c1208af50c0e45443ea86a30f9e1d7c31182d5008a011c42e8553258a15cc4538646848309043fa880b106644044064833838e1766a0f85d910a5202e88088088feb2a9412081c7283a1fc619b8acc8483071c12088a5047e220c2ec8ac1108d090612087f100f201dc3fa82cd0652070c022880b062e3c52405c045062e3c723fac7f5283a20dc50a88328feb071c3fa886f283e21323fac7f5101621ca50ac1c70c460104023882f069a542441a85bb20f652243ee480b80ee01d403c807b064e212c18a84e9035e28523fac23f045e0ce40e382c3283e010402382bb06920cb486095090fc6213c46f8a528fe31864551889c84832c7c5518b1f070201e403b8327008e01ec880824110160c5427493051f2d090658f838100f201dc19381c70482212c3f88349045e525c42b42418082011ca5482410fe92c7e0e38b1790a6507c4394aa5954a229257bc04b229d2bd688081c7159b202ca0f880c91bf143c46f4ac1867e507255ad0252a6d229e18a8317105d225e6db84ee911b010c023888c91273734a658e60911b3bbca518dcc90eb44a478341c7838e229a2efc3172881071e0e3801f003a05c20e3c077004601ec0e385df09d2225ca758359255e224c861851f099e228c1db8ac11119177e09c8077004601ec27485df10ea12141d98ab52952213c566885f15e718dc39b4acd89a62b0255ac4d3156a212a560c39d1fd52ad603b8079156921d656094eb10e92b06a5494eb10a9177e9e585df10aa52a443a45df89a601dc03c85df10962ad619383151f41177ea5488570a0a134c28f8ff8838f071c02280470c1644043498a53260a2a9455a880b0f461f3c3af85df109a53ac42a86270906401c42e92c5105d177e02080472a12177a55ad4a9101a51c48b287a28bbf202c42785b10bbe215a552c8652952220a551c6cb29522a7e43e861911051b2e42e861910c9071e1ac887304d6214c03b80430082011403c8629062a0b041a283271a3a3c5c6ef8e6f0d262294a93860723d6052ca6287170f7249ec18486cb0406071a50ad3051d91229e43588a72952221a376c60916b11ad68b2864e8c331864a3740b181ba090c83286ed0dce1cb435a94cf002602c24efc3d328f526de069802f005a026c04e905f29720ed24c7c03900924dea4c6d219001a4fba492c083010e04ac093800d2869248e32c833c90db04e449642cf921e0b3c48a800d11ca2424486846b10da294248ec98d1219236e12891988c0b18bc47742cf9212243c00688e50c0a0b3c489891d23de241c3e7875f062e4c14a2486490c9e242c312857311b50b3e48786050bca18646d5869312224c1448682cf1706241248ed1ef0f92427ca72890c91b747d456c46b18a2a1ac2436c31311dd0b3e23586550a0614b400688e50c0a21b448a88db1216189c16791fa91b711ac32a93cb120e53943bb91f311dd21b62358623163e2cfc48387b728c654e2434cc2701b22e9a1bbc04106ed0d0612e8340902f11ec17547978be217f43cb84c08ff3171c5f9479787aa4d823bdc0d5035d1b769b487b080bb017403086dd02611bce1b5839e8dd31bcc09746dd8daa1d1c1cf46a9878a429a1cad01b27310e462e08c8c863b04e451340e781ca06ba034c8f7283e242a004c0090dd201a204cc0fd26f901a600480691742) (q (ReplayFast.packedGroup 6 0x529486080790faa1754331482da0364ff205dd3e3017520ae32a952890530fcc1bd4827817a02fc01591f68fff352c68185591ab905e645781790ffd1b7e2f0833282f305e430588a082f300e401d882702f21b7c3a088a108d652c2413c16715b12096332906f2a6d120e01e804d25a2120a0b6c0fd02d91d4e0fe81ff010e00d41da44358c620e742db851107de11b43a98434803b00745364823803a2c1a033c01d00cd207e00e89d6903b00748ed481b803a53e240cc01d23e1192e00e864a902b0074a224813803a504a3abc01d0ead1bbe00e86ee90230074795480f803a4f4a406c01d20411eae00e87aa9017007489e4809803a44fa403c01d21bd1fd600e90948fe3007484047eb803a412a01bc01d006d022600e80888ea3196c3a847e9a1e213ba3e0d3a50ce10e4e0a2812e83ab24940418087024e04ac01981d50725185630a87c080d70f3403547df975e00222bcc03d0af11f5e09c8aca8f9b0d1c56947cb8c524d7234ec04d0d39085e006821686af146c1ab42ff87e20bfa08fc143023d1bce1df86f28213080c08447b38d26172a238c47122d11ebe06b955085eb003417a42fb801a0bea17bc00d05ed187e006861e8f271834981469d83621a723c5c65521e91d861f8930a8e3700d499a46338c661c6a3aad3052909184e30987b28e57181c77a46f78c1a47ca375d4b31d851b8e01f93c48d97003498746b584121bda358c5090ea9194e1a286ea8c8f00741f2822721bd1156177954c823f03e408f425b84b6115230cc14301f2124c009937e80d7148c035460f84de36c2304c5e50bd613022efcceb1dfa17661ff8eee8b1f0abc9c2458d84a64f2217cc00d05f116261e083cd1a9116062c085ca8abf0074575453182b62632009c6bf0e8e0314009839e892f12bc3014483841609b4084438786d60efc1c344778072035c34d446f82b630921abc01d0c760ec42b894f30f9607d484a913d027a131219ac75f0e3218a418993d5061215cc8c1432b84e209bc7a043299b1e361c1368da2863700bc019817085ab3ba41ae8ecc85870f241c141c781b2037465340b3846e02cc13140c9801a0b2417d407b828e04c203cc7292182421c3ea84f300ef163433240758dd61caca2d406b8296123c00a8c950f61011e00e805321d1011606d842b0191010e181939880833f4c69e83ff1fa1008e88a90bb201500760e3801d004601044134023838e007440c88150582010c01185a90c1e45d403587e88087071c00e8819068a205200ec075008a01d4023801d008620348d6887d0046212c18a954080eb008c00e83470c0e0b0c15d889b2969010e0218347008b0d2c425404380820a94011804310fa2cbc18a884a808708b415280230b62199400e87c90faa40a4351832d06be0aec186831a8083011402392c50039008e0118aa48043169420f401d8082008c4238607106e198c0118041108e181c00e87cf0ebe071c4098831068e1f2481494b50bba2dda00ec0410ae6010c421801d1092071c01080790aea0d5c4224041804600740e3807700ea01e403d8041105a231416a8573008622ec88e87c920524f3444342d58046007446283170c260ca445c832b05a90ca6011801d118a184c88e87cf0ebe47a443542d5803a008c46288c10c4a48dc3234043808a011c2a940418082184c03c807b062e010c29e85a9223a1f3c3ea875f0d460b542b985870c8e176c313836106864bd4a77851d111e22ac98088a885ab0c5c021911d0f9e1d7c8b087c92052071c23b88b310524f342374043808a011c021855300860c5c23b88b50c4a071c413887d10ba0d1c8a24043862e15cc30981c70086207c30983170ae6010c16a832b10a6441445142d590fa21749e691a727a9010e98286b523dd010601181c7008a011c4158041116e0cac2a988bd0ae64414365404180460c5c30681c71056220c9e687250ebe008c8b088bd08ee15cc8f4886480470b5403c8023283a01dc19480410086011488d42d580460104529807700f613a4a0e883709a63f1a020c6930081008e02086930082071c010802300f60b5431b9187066a4cd216ac2d50c3201e403d858688f30d143eb42d585aa071c19b8b790b9511de0e3802100f20d5e0fb947c85ab01040e38021004601ec16a8637266a1a4c6d583358c3a14741d942d580f201dc19480410c32197403d85870d26172c15088a7066a0b5454f883110962b642ba910485ab229c16a91cb105d0cd603d861900f2161c0e38827105215d47d542d5868a4be488a427b846209ea020c2d5003a01dc03a81af0082071c416881116f20a9475c866d1d850b5600e82d510920cdca0e42d5859a01dc03a81af008201e419481e5862e54ca020c01d00ee01d403c804110920ca418b81af1d99010600e88951022071c03b8075008201145bc81af14c5007e0b98e6a803b007c1a7801d0c46157a00ec01f003a50740f28acd28ea0a8423c41e5803a007ca0e81e506ae20220f2c01d28ea50740f282a1003e0074a0e88a72395007616a801d1106188c00f85bd003a0d5411889990cf60aec15f884706360c341b042d580ee01d403d87f105aa0cd433681af09d211dc2ec888d106d11de03c80770652010c02388310bbe21ca19ac01f066a0a8423b84799062188c18b834f219e52b223bc01f06ae079600f82310b7a) (ReplayFast.packedGroup 6 0x12c4604acd858e0be2195c32b06512b2e177826284a309442d34ac18b42099255dc093020a05c2327c65b2919094e12985a68c9b4bd485945d38c9a174c3274ab59c623dfc1838f30934f269c6e24aa582924e42551d263043e09648bd8602953f00ec01f8039197128aea0b92871455230602788c0930f261c07080dd19d1268602589a094db00ec01e8039195d27b619a872493af275c4f64a5386060c1c7994a5186060c1c7564a3f8a3e4cc2517c44b089a0fdc1db4967a5ea4562492c92512cd082e10582111d3d24960708924945714ec3014a15807a15041e59346818f11dc35c80c693ff156450849ed9e36083c7d249d7841a085479449ab841a085475349938096264a4d4c055043202224d3cec705a23a824d0c0491ad9266e11c82332151264e0248d6883d7015404441b1836207aa4c6c21f044a0bca4c3cce101be3afa4bbcd7301ae338242ec85d01be036c64d485d99d2035c6bc47a190ba1e824b3d251248e36324a6c21f044a0be249bc3032421249606c8d789237015c1e98088918b18ec81c48b980aa22e2460c0491ad510d61218434917b036406e8c9a815b02b49fe48bb81f204ca45cc811006e06cc17d48b78296050c70f46a9809e1aa245ac0d901ba327a459c36f006d22be2868505127d1c7e1fe94008e3b1c7c38e48ab8f62483c0aa48a9807e45aa453c5090a1e145a452c65b0cb21a54647865909f5228e2fc85ef02a2057c25f48a186a60d544de489d952654ac573489b8d0e1a5244bc59f083d1b0621580630d821bca447cedb0a463b5a446c00d05c6180a445c88b1ea2082c78d488b841a084478848899e6a08147a948879d66081c7654387a55a0e1a441c10518b10e9624893b325820e92440c21903ed21f62358a508dd311ac37448778c761302439c50923ba1fa2390c7211b89003e137800e8c3310cc30c487184e20c1c007486f96662aec4f1847914d121ae1e084290c312196345818d0d1921866c8842b1edd21766b3842b1c051f8e10682111e251e866f28d671b8636f46ea81450f41007e00f8d188a33146453b475d8a0e2ad230ec7e30eba187444a86932a551f8e3ae861d112a195c15d88fb0d2621844324737a952246a30ec85d0eba1e2c2fa82bb0fc6219439b88c7045e0cb439490870f52187447b88f32a6e23e239bc75d10ba1f8c43285f52952232c39b92fb054a23723f1c75d0f1619dca9582bb118e23ec117832d21821f8c435485d8eba1e2c16382c905761a4c432864510ba231c47d822f0c460cb486087e311be424433e88f311fe140c28687f5055223da435c83311f1217e28489348bdb0b7c3ae85ed0ce21a4c42f8865aa56240a42fc75d0cae0aec42f88fb10c3188c47a88f90c16164623585090b222c3242fc2df0bda19c4349885daa561d763c582cd05761d74477485b89f24bf23d6c75f28e224223aec90f0c5224244869471260a182c23586550f721edc3d690830eba1c542cb847f0f961e9c270478b8f1623bc2fa834306960d3446c891529fe53ac3cf8907121a242c4878913099e181c8ef915d2a6d1e2e2fa82bb10b62174a7094eb0a06218442f834511ee1e2c47c48618bea216c1a1879e90bf0d14480485d868a0d1c46b478b8c0e11b4313878b240d216e1a283491205215e23691572a6d215631b879e8abf0574079855e803b014400e425584aa07660da81d890a70f349828098874310ac03186c10741000602583a3018a000434d48518516416a1efc1b300aa0f7c2a6905924d61fc49f4482f8c1620ba427c031005608f231ac635120506ee0dd81fa909b0d44481484b82ce225a289c9370a2624f2424c1a3034e0344290484795ba141457347c382e6371a3d0c3050a911da66ad8e9502e638323b3c0d122b11a667da95071f810e5e4ef8699072d1cae0db81de8e3f1c7c284850d14511c7e517851314551c7651b8a310a0a28b221ac54108691b860fd829e87170e2c4ff8aee82ef1b840bb42ed96560bb236fd3f127e605c2176c7a105da2dd20bbc0ab02ed1576807908302ce1574277859b0dbd15c616381da886b259c21a89ab283e25da21ac977133615c44c9846d086a26a43958966886b1a4c21a4571908e10d6424851d1326266c4d0846d1092140c2b889a70a3e261c2db839d099e10d43b384510ae617222b8c57115e625322b8c8490a3e261c28e899312ce25dc2b884990e3a269a2b8c8490a3e261c28e899312ce15c424c89a68ae3259c424851d132618d44cd89a10c6e51f42b8857307320c54267925724c2193238ec967069621240f18629062a25dc160851d061226844c9899b0e3a1c7c267846d0ed21f0c8c2864c909325dc4b38315230e269c347835908f22532423c6931352181c33187c9205253ac4a6911512cd1e963058a3e8e1b4c148f1470b862618a4324454fa0b2153c81c46e78b5e4bfc8a4454f8afe153a008c0d90e1a1c2c37386b90f4a004406148458466520a421c225044209a2420c2f5058e07da083c0ef04aa4f8c08340178096005c1e1914c907b0d3480189ec8fd3188c28486788b23164c2c891728f8b4f8c3e246e9906a14248c045db8ba6176c3f4400f840a4adc35e80c3001e0044374483b834e2d740d2483787aa10fc60e432f8bc20cba41ac7e1106714248fe483182ce2102417c4d32975175632c85a680f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d65b48b7309ea2cd2519c0ab1ac2356c3368d368647036c191924c93d73f1c721848f1f991a06340898b82722b2237dd4d50df616aa13dc9eb16a229d413d898a8d032a9ca0f8a8b15024d1434045998cae16624f1c9f913ea278c0b384f4936328344d88479146533b619e8720817f02fc81d8c3925b2517c04b841c99d32dcc2888b3499cf0c5423c464d855e08cc326826299cb02e450793e299bf181c98e92069973102c2d34caf8a420bb476d4c9ba94a326a653c8930cda1c8264dd49f137d1f0e72e87c319c9325e19e833f058e073417c49e5812627941784c959e0a19b476d4c91a5c20d6a644d4db0e412b4e06c8ad298ff3ddc1ae8fa298fb39e46f381731a552bd657a8fae98f33dac7238da51f2a2b4c7a14c779a3637740b98e6c98e7134c58c4c71916e372a637c20704223cba636c0d71afd31ae10880d91549225e004837d112d2b06560888d04d131a62678b1898cb133c6324c67899e2b12632c4d315f9288e26984cf14452c4e5898f028b0b16142c1808895f306d457c4c6387b6512a630c08d011e32aa051c23b0145315e8bb90550845310e1e883cd1fe102ee8f280ba8ab3229496c4179807215640bc4b139e16148c77f4b0d9d9e2c34763439386060e4a056c08b01592ab65568b13283e29621d1c0f51885000e0a38c5680030e8c000869b0d7a000c90f4c5f899e24a261cc0ef1872450a62bc14d1c2d312e01f803d1d4530ce6198ec11af63b2470f8ad31d61311e1289384988751641288c39a3324a6261bc7e5108d076699d81d925cd156666f855919d930d6316862f11ed30ce76080d91af51ffe01c87ff02f115662ac8ce693cf134c26789e698634f8c99c4c2b87d208f40de82f498530f6c1ea837a984b169c9f183e8984711b48858b3c9843388477b84911e012d0e98284cf1685307e81c81b5053a08f260ecf011e0a148c77e4c1988c611840444c17810a53da608c235006d303e0e6828088ef1ae423b40bb81de02ea606c6951e112eee0068bba817b4e1405e9143012e112a41ec3151079302e287919f11bd301e74c8d6102e63842555caab283e295a17ec2330532098c2e681b3271a0bf48e3903895bf4a642e749439bee3a140b98d3c91f723ec4a1490fa05a2b7a47dc8fb283e243a5cfd545173d1bae3758eca980b29a428a8a8a98032a5c1898a34940b0f041e38fe081bb3b0c06e8cea83eb0a740f9c1f503e645622e8c3e507c21742312cad91406189480343bf862a0c5c5024007877e10ac0034bff80a2015c2264833a46a00da33fc2b5056e022213dc2a504f50cc620585ce80ef0cc41a48509106619fc3ed84ed0d3e01da5fec34d14892fde1a394b497e30eac3a447b5a10a198c3e4909f20021ed25f7c30f10792fa62ae83490fb620ca52dc30514b52f9e21083f329212f962158ef6850b0a142d34be3927a278a5f0d12b04da09c46c44bd9a0361eba1d0c3c107412f4e6fd8d4102e63a1a00fc01f1bb5249e4938907283e23ca5e7c51d230d2f2e0de8036979335fc77f8e631de21b0477c4bc78f6204c407e8dbe8e874e1417881ac80271ec400986d4800f016435580070d361af43a180c50de6369a5e2c9bd0a12271a411c18910451bb631286ec8bb346ec2ec4477809211da5e1c20324e9201604d8804970b050c96d48bb81d62e1228cc14311750fde1fb85188bab14dc2ea48d187e62342238c3f708e10b2e28d82ca978300ec8d74169869605a240dc63b10352eee2268b9f0896015c3774b95a7c62e525dac1ab2872042c01b4bafa70a095c9e74bad809e01246d44b1f809e2c7a5d4c8c9283e231a5d3c63924d92e967008e8b02e6352a252c1a3094a06a25d1c7d7154d2e866be8dcd1c4233ac416c82d0f610b5616a8ec48ea715943a949e58cb227925cfc44d220e2dd62cf844a93cb2dd40b849e18a36113249ec93d0a1e14244f0493d93f6141c4f24921924224f44938509123d24f6283850f127d24864a189210a2a24f25b2cec51afe03645b24b9786060c047144b9596ba40ea5c9cfdf1f520d747bd497b9fba3e9c1ae8f788417082c74e820d1d6d201614890508c8b1914402496b92f654ac4b548af86fa0024149945e90bf014c0d245138a26250c457893a8a27144c457885e972323e4a0f890c8bb338b40ff82c705e915c62ec8cea83c315c40f04b899aca329c0b98d70970b4dc496a41bf837e1fc25bfc33f067a097c17c4b2f81b603846c8497796fe2cba45ec8bd12ed2e0e74b8e0f02e6357a5bfce4f1e8a0c147ce4b7b90220bea4efc3dd13be4fa42244b7983b2169a5bbc0df01c2036c64e4b659d8a35fc5b28e23001e3ad25baca0f02252d967668e23060a3ad25b0d0c322b12d7e0dc81f696bb095c2d34b5b87e211225acc5e90bfe17f44044b5782e634d25a7c1731a712ce611a8262966721147168262965f3dc47a28f9d1c9e36b406c8145001d2cae18383051f292ca67238e2b060238d2579c5f502290cae12e945286530cac1948af31ed12c9e7028d4f02e63a32592c41f09f92c8e1f884f695a7051456940a387ea028a0ddd03903760be2590c22925452c7e0258e4a962f167c20e4b0d86ba3ae2583c59f084515c617b857105e52bd67c3835d1ebd2bce13a8f2c95df204417b4a858c4e18a43128a8495d70bdc17985ff02192b4e182800e9183) (ReplayFast.packedGroup 6 0x9ec08e832114463b1c4378a59862a2822511c27b256604745114a319d0237bc0b98d368bb71254349827b092a176c34384fd067a047476c827f030e4acc51845db867a0ff424a811d0d0e140c32d832114b23b645868ecf17be3b1c2e385c311b650bc37b8ed51dba338c1e782150072037c5428165032e064c2ed89931aea38640a2830321a62824215864310ad2a1639092190c863b5a52cc32104f6125408e8687030e4acc27d8a319f0e3ebc71f8fc30606133c5044a23944613ec7e148db81da236c96c499198ee28c41ae8c7c908f05cc6f6411d892a04744c8884706422a140bf868e93230c844238a85092a047442392af230e0c844c88599021e07f452c868f030a0ce419e8a0f160a1a2c2f285f50be604540df4a59a5661a2c34785e5030a2bf43388a5895fb063c570c15715bb419c2e7484786421254349884683cb40ac0ab80e70359047608e8321150a0c8408e8add03ca0cf256ec3171d8d2b5613889e6950b0c5c7664a7184ba1baa08ec49504f6264432d827f0302063408e8a71150a2b543cf85e50be219bc20192d895ab2c1413f8317157d06fe32d8ad504b2093c0df911295ab19bc32d85cf0f66102c23084150b0e094c2aa4abf9bca39dc0b98d28950b13ec18b8fa694e30c5c7c6411d862e29c408e4405880a2c5a08ecb0504fe4acc7368ddd1f0a04743aa816718cd29c6349833c94d33764a23835d1285299e6c98e31001e3cc2423c33d09f6211a52cc4fb1f9238fc6f68f871f860474187848f14e128c66eb8d0902e6399a50fc22316f126464c8827a911f28b42288c1d0cda223a4c8c991143e0c8418b8ecd1f1a4acc7d08a0b0b9e3e7419590670a4634a40ab8fa91bca06040b98e76945b3bf43368ed493232644349849494533e8c7cf85231f3521be1908edb10de3b1a50fc4951322147c190865b0d261a3c34585e50be219c419c912d28b20c5c7668d2902fe06bc73b815702e63792246c3211e1621bc7664487890e1232505cc171ec5264619084fd067a211e18b8f868fdb14242868990892b125413d471d8ebe40222ccc06d0fd9164e0b98e08892b164c38e8593092a164c2cc8847141516662c986270c1a54ac2cc8a929417189c505471d945a287c518871d0aba1e0c8c64495892a2b72425c46d1095286641e8a068b27296438e8a290c5a46343c18781210640048fe86790b260d243d38a189453285c5f48a2894b3296443d87e494b32fbc52c8a4310f7188c18b82bf069221ec9524a598c5a282a512cc6501562622505c763236246324fecb3f262921ce0b38872932326440558b0a93f3289450c94a9141527a60b98e9293c72d24a548a8e93631324634498ba22a42ec903486f8a0a1bda385c4cf0c1a1c2a199c623066521567e28ff90cda3fca2ccc46d0b311c8e6a8866d1a9d166615f81670b310cce11782bf02ce1c8c199482b81a2432a412cf7b1e9a3ea46da8ad31cad1f6624584931c7916662cc93568e03061c38047bd9b3e38fc7c3879d9ebe2b4c79e44c3898617223bec1a72056329a380c18308951a0618a86808df74e1489280bc8df314bc2dc882a8def0c5c18a8a0a8d030d2c1af45ab869616e42d5436d95c20db2329c6532189199e11794690df2427c81487d88ca71c04a6a4641907a2902318c83d1489179e18a8a3c8b6f52a4533459ba83e29ca2cbd41f12c501d60b3834500e913d655f8afc89130d142444397a8a20e5a0a9c15325c913ce1a785e68913181c16084892a4d126624c89e889df3ee47db848f1c711256a958a88891340bc8f584890e2e1f2a1a8c27b10d90cbe1a586fa84f70cbc3408693092a147c8c392af02722b242cd87250e52421c277827b08da2a0418a835084f7059c32b813909e6165c53a83150dee26c444c827a89df2dc45458ce713f112564c58139167a1a041978139092a1a4c27a92af0a062d14236816709de1df4860865314e913d6542859b0b6e1ca484388252a6e0c5443744958d2621548c3834306b2140c09c859b0e52421c4f18231168a308c58e816720190cbe3338aed065e2e045b4868109be2dcc0b38a970582125428f8653062a1ca46a4908713f912565b48b7308da18c46748b3509ea0e743bc87770b321e743b287bd0c82125251ac48f0916392a4fad509207e1d222dbcb7115162cb46b289f9073a16dc0f494270e4d199e30386630f9240a44fa84df0d0204e430386630f92199c564851f213e40a42cd89fd81a254341ac84fd21960cfc7e48faf1f86121c1a28a8b260e29624facad516c6194c54041e7a1e2079a4f6c46d21e242d21a8cad516ce11e44fa432f865e2da426f86810c4e0d4431b8a97062a2dcc236800d0a6e196c57683450582194c0b380750e4a1ca45888719210e0c2c27a948d0a3e53f434587031cea123c73843518d020c841978a97146a2bb419e940706b20d42412ca812a6e29a219ac2bd06690cbe30386630d0218dc33394fd068653fc3e487d50d460cbc9f58360865f40a484f8d6502ce0cbca3f46678272199a2cdcd6502ce326a0f3c16703ce166a333c0a71049166e33087c9213e059c27884ef0b3617843334825967a2d144128b1c89eb33a427a435195da28d44fe8a9718023524873835113da44526b2c9f9222a2a2a6a5c10d083d33a66748b689a932bb44fe8b8108f22a5a340c68111f5)) (q (ReplayFast.packedGroup 6 0x1542e0831d023a02c444b84612056005c34a86590cd204a4a5780310c7628e200bc0b1023a0c7402a86950cda19a42e088970cb2329ca57863b025200c409580850106161c0db90d902824864516898706420a443be84b3002e3b5c76783cd1d5e38641018ea114a2120a148c0b1023a0c7402a86950cd2170444b8659194e52bc31d92190ae60d0c14884bd111e0e6455381390c562d42148c3210cda068475c8eaf1c322bcca9941b7883e470499940b180aa0c7408e8413083606dc10e80b1027a28ec34a86590cd2169c9f18b5f051e0a4414c81a88163104c51d86950cb2169c058828f0522068a0dbc41b082601542e0831d023a35a432c866d0cd206dc09e813b25062f7c2d393e30532223c5d1449586b62c3214cc053095e12dc25a88291796180a0dbcd690cd219b432c841b082601542e0811d0c9650949c28321034a0a6424a919900fa04ac0db8b3c8c970c74058811c88c7095496340b1816209fe1ad81a68163146c13f4055823a02c402a86e9021e118c0c0817f02fa05ec2e6840b1eb230643cb88a30b4e2d7c8ac863b0c95118e37494c719da17342288463031e4ad451846e9863a359434a866d1d720c7434a866d02ca0c845d18ec70dee50fc503835d0dd135966768d65205611826b2cced01620c7408e86950cb219a46539219025204ac01880830b9a1e5ca57863b03f533b620c85cc84ff4cc49b540b1863a04740588053027640ac676810f274605ec0c2827f27a235b2676c0b11ad606446b34461994e33b2058d4c7016217342288463083211840c792b5146205fc0be829c94630c749de8ba318ee1bdca1f8333140e0efc812911888c302c46b585cd0816105420c83fd063a1a54336914b284a4b2475c81df188502c608e946b298e0ff418e85cd08c6106420a84611aca35c40878f59031e4ad425e8b7916de0ed49de8621006a505c518816506da346c7c08f8b1e623d3c0588f1494630c74518833318ed35c66b285cd298e118c60294769acb173420c84631aca063c95a818d03020c746b6d3bd132135966b581991ac935ae2e6841508320ff418e86950cda19a46538129025600c4041941718863ae26b4c31d0d2935966b284fa9acf0c7434a8d658cda35261908b0c99d3329c34a4c05863a0d6a1c5c38b180a14a25abc26d16ad2d8e7bf8b631ea9338679b8f5504de3662611c29d261a4e12602c781184640043038c04993703640708d9a98873b446218edc802f3af46708ebb1d6e3b0470a8e591d5600e418082070006005a246ced7091a3b6a619c003186531c67578af31c3131a631d83b498873abc75080b119c5080e74d8eab04063a72611c7830f021a7c8008663180b436c86e8a01212e2762600c3d107963bb25f7cd751c323ae47578ad31d8d2f1e19084f3257650fc44e89db02ce39ca5d6c4bd00ae1eaa5c0c3ab019e4f2411a89548b37166c5634b798bca17ac25f48479a6a211c73f460f8c1e3d2254ccc43079e3fd250dce131ae239a45698e64940f0c5c50349af864214541948b97062e26ba1b6c6f7287e0db41df45159ed2368c7c88e4515a63d02199c5150ded0c4e50d831312ca2a2c54c8333148d2dce5b9804b1c4101167728f011b9a052c60e81a3096a01125b9cdcd1e02388401d91d50d9e2f1a022cefd175a35f41388ef71b9a3c04022803b28ad2dc61e683c11fd12da61818af69673129c8834515877e1454a1f4af395a635d24d3cd7d1d6638847658ad31d8522de45b8c71028e36e24adc8b31df60f2477548b3879a0f1c77640b3a97a02cc59c88b3083d2556405880d15e600da4a9c95312aa52a44a8495981a608f49e44957934e3d7243fc95b12b214244ab462f869a18bc872887e94cf301454c472b8e5628c42918a379cfa34cc0b98dea943728dc506941f143512567c18e3b1eb612546cd44db9efe2ad453384db07152d9e7798ed30856004a4d3cf851c7a36745698f3a836f2f7c08e8485134e06dc8218b2c96c7366471b8ad31e6d2d5e1388d84968b22c4260472b9cf637a40b98d30836f1cac0db9332966b372470e8eeb0f623bec59a86d0967b12146e28e191daa3b445968143178e12843688ed7166b1b1496e4b2d9cb635d476886c11da511de1098dc51aea338c76b88b704e21ebc1e8847689e70d242794a5981d627be8cc829a8f8b08d4405449595a63ce218ec693023a1474190833d0c721a4432d84fb092a37b46278fc91f0e1bdc18b831d0a0e3b641df817f031239fc89287c516ad1e766cf879d1c7d1a5e34b89ee944714dca4645dbaa9e1baa24ac12b02524864976448d8a463b520dfc6f7077e141c9bc411d84f606fc2ed811d092a0c842468a591d9912560df85db023a1254281851f14452c761908e631d9a1bdc0b383151405288e1908ecd14b21bdc1df9537213e1e048c641bf892a288c2ed8599021e2c745969187255e07f4345868f15fa17942fa85f30be205fc0c2866f022a06fc19c4b2d963a125451185db0302062c0c3818d15fa1e7c2f985f5022a179433785f1021e430c2cc8339219607f40dfc1bf09f12c7624a8a230bb62c74a04868a963b1254511818d2815288e19e8a230bb63b7a588c5f50d19288e19e8a2290970b044254a07862a281a2edc4950d26176a585c14521a52a167e284911c81176e19e85da90df4cdc6c545db8bb6) (ReplayFast.packedGroup 6 0x1a549de81b709f10a66a1f86f7056214241cd4203863a0404315831d0d2a19b4080829882530bf400781290406040418e939f0edd0bf6007812901e2047417e813b035d0bf608e800f0202080c094831d01e2171c0d788a30d2a136c20282fc840704740078101025203c4997810f0b324e8c044813b063a1a5433685c7273e228c25e820304ff03b429c853706ee2dd41da412982520c746748101001e0c7408e827f00a604ec18981a906824e149fd867f074e1d22076c0ed09050c4e007831d06b60abc19c933917be1a5432c93e284ff407413f4129801e0404815901d180a069a080c321023a04040c081291d96059428d831d04a90406007832b0252114c449831d02025264189944703160ce486582b112850c4e094832b08a6003c08e88932932511c9d181010a36140c2e3831d1ad2360c5f3872b055e0c4c59344538252040408e851b001e0c74815939f1db2068c34a892306720efe1578a0f20b504a6190811d0a360c7434a866d025205940c082551d8d04a608e831d0d2a19b4195851b0a0604a463b836d974650fc1df8a070b764052189c3130dee50fc1df83ef0b76114c43985e6856313cca1f4129801e4e7c90c902b023a0c7400785c30d2a19a433686590656040428d85c7090a28b40d1937306da2384a358bdf1dae416c2d3800305623b3c27883cd09f204a4a57840f006203dc25990a902f254cc6718e191356037c57b44f1956a0c0c1808e2686db40d49d0905a8657003c07685c706560db40d78d690cb20bf42788405880a1cfa278c11d001e0db41958d690cb2060428d834102020c7433a85e91862432c395436d9ad21964195800f1db22fac39f43418b1e4cc2195c11d0a36003c18e832b27464cbc0c386950cb20bf446d85390a6e17f42f8836c8657003c18e86950cb219b417e8bdf11b50bf632c80ed19ca514a080c321001e171c0c681a105fa21740cf81990686047428d85030b860c74242832b1d963b644498923113619ac37b943f077e0fbc7108efd213605143ed9083216a13c4233810102621b541a0921915310d06765814500963b6494b83411546275c67b898f1b010d0631d84b3206e1ffc44390a686570cac336889a86570bf40cc818d11361964334832b0e422f7ca57432b8342047425985f10332063400785c7113628b432c831d090a0d6c14284f9081e2cb217ec00f0b8e0d0417e89230e7e0cac004837d162d0d0600782fd0cda0d0217ec00f031a0c7417e889a8907236ca2c42fd8cb20d6c1578bdf186107e62b281f8807b38646008af6802f083c50a400f9ad2005c08e803d09060bf432586e902f6136c0be8125021e0ce419090cb166626bc28a8de31b2a38cc7a888b51e66050c529800e8c970bf401e8d690cb2005c18e811d02fe065476c866b06720d6c507928504665234462826285fb120c01e8017063a192c3b781e5063a005c01e848305fa1dbe19087690522511a17ecd69023a005c241831d007a192c0c284db0312063c19c82fd06b5136e33a8ffd16f1120e26d831d002e00f4087818103160634241818706420ce48658b33178e1452241c32115e900f66b48017063a047437480eb27464a840d7813b007a2de425e848302fa288494889e5224a00cc634448381d606bc09d92a116f219d425e81570b3219643b781ad0e860ddc12b8b8109064cc461191e5278617323b7c0eb035e04ec9508b790cea12f40c4865906720d6c5078257250a479424185cd28b20fcc961436d876a130201ec31d002e35a437480eb035e04749508181031a062c1b6872b0276050432c833904ae097c2418321023a12145e3888b1ed239147428f231fa63f5402580fd026200f436791d48e572f1c7d746e9802e0c7426d864b864218ae78282911d95136e08e851b0a06005c18e83211d96136c1df943f0dee0d0c84d87db21064464503441188220dc22aaca53172e38ca26dc3210dd512be5f1893d24f112568b785cc89071e5c231d29924c9118650d8e7286db432c4f742998642325476382918dee50fc284937884ab50fc311836c84071cac9bc8c7683c31bdca1f83bf0f6a50ba058c10f274603ac3df9458802f005c27c405b96c6015627992bb138e54ac4ed4017802e01540c8817b1acd015618e93bd00aa170402d8017063a1a5405881b7823a225c32c8669013e059418e8ba302e20c6ca4681110c4218ec0db93a302fa4a4c89294f4836f0c8432c8897111e2ce43a4836d1d8d02c60c081991a91016e20d801700aa0c7408e93bd0162166408793a3265a06040bd92a1064a41cc9e88b791146016a058c31d277a104c00b8055063a047434a86590cd20c8405882f1284a1252058c41b010201fc3df805ba5b2118c31d948c802f01542e0831d002e4e8c02d86950cda2c1494980b1030e1cac5d140b180aa005c2cc810f2746016c08e831d0d2a19b494981b7160a4cb405884bd0aca4e3483f80352146415a0dbcb05265a170408e81b7097a0784458951720d244940c4899083c312f420f950900420fd48e091370c7615fc25f87ab03c2494a0dbcb05265a02c60c6899080b7015400b932d2746043c2cc811d0b820c7407592a10826106c9e886950276196433686690f7e4f8c96c940f04aa08d423194250aaa202c31d82cb10ee12fc069876f102a063402d895716c6326c1ae84da802f))) (q (q (ReplayFast.packedGroup 6 0x398c7118d7f05420d8c26d872f0a9240043c4447588ea50dc017803509ad18ae142828f0c551cae96e92ad257d1c3e8218485221e4e140e4841b1791001e712820d000d0fee82485208657220c195851d06563c2427c84df0332065c0c9851f04f60c6c86183bb116e0ff462c80f71c463c0c1fd916722e23be4098841507861b4477895490e764af2195c165016a003c00685030332065c0c992c90656553ca1182f1022601fc06a86490c7648cc0fd829d0c9e31e2324c6490a410cae0c9819703323ba4387848506551c3e0cc8ee904f6137c78186f796860d24335d30518cd0cae95d8cef1afe2f64195464f974613cca10870d1139164e9078b848a9f02d419f436d96520c0c1b643318662169a1bcc5870b990cce2d285a3184a153c14e41299cc6373caa4895b17823c0a05ac00f001a0cdc094889b0d2a196c341864f016a4e8c0c5851d0a3e432c1bc85a708820ccc27d85928667196c08793a30b320cdc12e84632a3e4f4419985cd02ae46b42c38c972511164e2c982ef273e098a2c9d2b3219609ec2cc859307ea0fcc40881e704b2526417c4593a56609ec5058b271712054c5d2842b07f726c46394379a56609ec19b824f04ae07fc27d81e683ff003497541e79712250c6ec8ad502a7354c2c98e90816b079c00783370252226c335825d016a0b9c37540b5801e0cdc09486950d0619ac12b865b16ba097423185cd27c6097c006864f113608fc77e8ec301c2147428f83331ba229c416c860306f20fec05a815303464cc40ff826b25861fac4ad88b7163e537c752466b801e0cdc0948695001a1a0c327865b11260b9c17785311d9619ac13186e98b8619fe78386431e0119ae007833702521a5400686830c9e224c173889b049e1baa094c1e7025105860b092b9064d04a6094825d1e12547c0c6897a825304a40f3c00f066e13ea094c1e7001e04a412c8f0920ce52640c6815716220be2094c1e7001e3c240c0810f030e062c0c68b6121862e0c17381fd02510e2e367839283cf003c19b838b03ce13ec784906702ae2e0a0f3c38b055e003c19b81810332140c77484f314024aeca66860703ce276a088c5fb022231621c5c00f0a0619ac33f818b031a432c57e8bd30b9e0cdc228838a8cff19ac00783371e12443c17782630466173c11b84fd224602841ad814f034519ae007833709f60604784466998de2222325cc390e7e173a324c73f224518ae6198b648b030c147594561828a053470f4483841a031a229c02d004a00ac11b881c88235164077935486672d749f18410864b3d0c5958e4685631a0c327429987921c3a148c419268106de0dc81b684ab17342b0844883cb41341da41e189f62faa0dfcb5710dd049631187950c910476964829d05324cfa089c1132521003e1908581001e04740f093cb084e06fc12a8485056205ec092817d064a0794148862a83cb38446da8e57105a35820f0c2550b020ac40bd811d1ffa12f45bc81e503c10ac608e800f04aa160458285992746043c0df82b10e72114c07593d102761d0a158c581001e078412a81bf023a3ff40c28b79067219c20dfc00f03c20ccc08e8739141e095432c8483021e3ff40df817b02fa2de425e86710cde19a41d892c90c9613e40fd92e105623cd42798e351b2e09d459589c68cd3095408e81e109063ff40df817b097a2de40f2d3a306360bf41da41bf823a003c0f084831ffa095419981e50b324e8c08787391746283c32c845327a204ec0d68b79097a4fec338866f1702097420c8b93243606fc2918f9c8c973f7c1488f948c5737946948e35105a365a158c291104a3f7c12792e70561079609281e48907003c12a8333023a1ce424145e7807600fc6ff4333801e07842c08185141e095432c811d1ffa2de433784f906664f2c6484333823a003c2c08ffd2746061412a83330c722f3c5b7433383c2003c08e8581030a09547fe8b790cde13e4582817f141e0d6c19982330ab1163e27c8f088b03047400787a904aa003c241436d860e3cd212ac00f023a147428d850304aa0ce42c74255801e047428e851b04aa0604281858120ce055c2c7825d06da2afa2c7c36d1f191606007811d0a3a09540c68187031606042428581287e3d4c73b8e351f2a365c07e92bb01b2023c06186bd0da61ec403d8de52432486a2c0c00f04aa06342818ffd243620f49828a4110f62862278c01f157e0d745e944db8e6a426a12ac00f023a147428d84db02ca095476644db9d9a0c5c58e4333957e0ccc60344839e160a4476641e1867a0782229c00f180e0a4455f41e1823a003c3d481e108a63f320f0c11d001e1ea408e851b001e0cf40f0445385223e320f0c1e11f1910162788ab51c6e0c1479b439b98da33ba195ce230f62373a18ec059214e001c36a87b0862705145b4427f84fe3dc213ec5bd04f90bf632c82998c76288a003ce4d1c9235bc0038e4e84ff3dbc6c88f6d0d8239aa101cbe1003d07fe6119330836f07dc2c081fe825339547a58fa71ef22b4c6d9410187860f247f1400f864204740078203265e0404094817b036e2de418e827f12464cbc0b285c7067a0ce450782af22262e8ca4683e70c420a64514427f823a003c101932f020204a40bd8b79063a06dc33a8694836f003c2e381010252080c0bd811d265e12f49d1812501e206bc451827f063a) (ReplayFast.packedGroup 6 0x2a491385cc8153000402c8003001e0b942d0833f04c62fac20c853e8007000c2e54059800204a457f804501521a4c5fc85c30b8e00241be859f067e097420f853f00b104a602280a90d2613ec05480450d26226c37540b580120df42cf8b2481532fcc00040598b3e00241be841d0a6a2f745df8c030bbe296c5ed404580022fcc9af869480072e742e74001816a000c00080450a3a06340c080b502524ef4054932f273e30c44a1805902a502a60078001008a147409493bd0a0602d40c3818b031a043c8d993a3015203ac5de8a5902ae004428a84f30c9e4aec10540a98002011428e8129001e4ef40c081870316063408791b3001a29a4170849b25d64b5431d803103f60a7428a84f303fe02a2094c001021e46cc022851b090a06340c581872746060405a800f001a04a495080eb2426503c5de87c7233200bc04b814102ae004415c833f0baa0ed433781c90836179c334897724362cbc1e6831d0f4104a60008181031a011428e8129265e419c0ab8bd328424c1408c4129800206340c08129031e173a0ffd30513e20d1c56841199ab227a4705404580024acc0c6810f030202d402280f120ce0ae40ab87c7067e0464349866d04f6054c37b8942823302d4007800103020114078810f0572419c0ab91b3031a062c0c393a30b32046428f90c30d1a06ec1dc85f50be60a7c17c81150b4a08e411d8af9006e23441bd90d915f5046629080b5001e000402280f1021e0ae419f87c7031604642e4912f16b6542481f88b10a9a20fa08cc001030202d402280f1021e0ae43e3906702ae0a8413d818d0a06114422c85c5087210f42d3822b050615b45e985290f0e1e0c3c086ff200204641a489dc823325aca348b0f0aba2aca022c001016a04640c785cf008a003c000810f0316063408c818f0b9e4ef4101829d22b217342b181fe8407043c0c791b3031a062c0c38181001e00342e682030a2a0ca423084f3041753340b389da840707f42b192ea823300040c6818b030202d40078203008a043c8d9827b2566430c5b085cf037630e408c921a8407000405a8203277a082c075921323320fea105c10f236606340c08a688407000405a82030c92484a101c00103020634094c10f236613c208cc20313cd02a67ea8f7306ba3e7a008ce2d159a07da000c0b50002000e32c833e800302d40018045002202d400093850152000c007800d0d2a19b465382e705c23b2c24d81a10dd21baa080c66d067d00460018011016a0116349833e802302d400093850152000c00786950cda329c173819d03423b2c290884901961bac2e182b9257219fa000c003016a0cfc3498003016a0cfc33681010152003c0008c391862004416f82e105b22e8c761820b023212940224119801e0b2416386010bea067c1ad87c7010201fc03693ed29a64f8c2e68811103213041d785868023003c08080a9001a00440d184b7092d0046080800f001a410c24d80b500060cfc3368001187202a4618819f06b63b0c3e3807f00fa48cc00893ef024e18ec018812880233bf476582110231000600180b5067e19b408080a9001e003465382e705c20bbc0a78ecb0936410c0d180110b86171c1ad8f070512085442e85611c4216040004011829e068c76582cd1d8608441ad826b1d8622f46be8a6b1d4a004415640019182388477e8b711afa2f94000412983f6269a080c0a9000602d419f866d04f6137c080823d2a0a30e439f814f124a04a4761423d816a000c054810109be09ec19f866d001e30e461889251d8604a417788270a421d844d2883f0f7504a677e8d7d1cc23c046e6808f131200ec15282ab01861ae4024814b23a9046645b8c2116e5040626f827b067e19b4653814f2a0a1484a368f01144a33aa054c1970152121400180b5001e00342a7866d056206640c981191106040208cd54f05e248cc37541019afa3b94a1092bb1c423734675811b02322f6409840a9832e220c2a780030cda02d405482f1246606642ed40a989be003c00680030a9e0ac43368d7d0332064c13d8ee5116e3c045a18e21069a0d3c6e68ceb01f22f64097400788920954a0c85cc800702d4007800d0656001c0d0938500061ce48878ee905c253b47818059a60a5082001c0b5000e4e140ce81a10656003c13d84df221e3ba478182e705de26240018ecd1cc633bc7118ea9007202a402580fd041a0e4c36a84d9214d001e003832b016a053c325910e800f0cac05a800f001a068c2c78059047a121428e83632a2254540e4841b082604a417382e105de53b4821835b050a398c6258ecd124a0e6c2b087e3000e040434d80fd08eb1b3c03d41298b1e0d8c00795112a2a104c20d80b5039208f428e80590656068c00682cd08ea0d6c142870f124a0b7c16c820b025111d62c78363001e5444a8a841327da2e521cdcdaf1fce3fbc3608fea86c708f428e80590b1e0cac0d1800f001a443c17382e105de53b476690430ac20d6c135836319de35fc7798ea922e2120a1b1cf09081618ac2d3423d8b1e0cac0d180b5001e00341b1839b06b21a2419f951508264b649f18c25172a08f403e9233058e52aa1cdc3630c92163a1b1c32b034602d4007800d221e0b841b183590d12180c831847486c7003c006832b221e0b84a7682e71d9a158478182ef04f60e6c0d18343016a140c5a1898914c6)) (q (ReplayFast.packedGroup 6 0xc17c80c6815319b450780a8822707fc05a85f102ea06642e581132779066610481fe82eb0714083c2090b99031e2d082630be21a2c6498b09162a21fa05ac0c703b6498c00780b5033252640ba81070406063c5d841db816a031c0cc949902ea17fc0c782f6816b031c0cc818729322fe40ba81070a6a14dc05a800f24c6082c47588ed11c615d461f81db1799082ea4c939f1761080e93181978a6a065c47540b5818e0664a4c81750bfe0bd45c38a0f018e14d429d85ff02ea0664a4c82f5245202d20cccbdf02eb031c2d0817520ce06045fc815716d6066412e8b4682eb031c3fc810702ea19b42e44175867e031c12e80b4820f031c5c5808520ce170c5f940c7818e041c0c78202820f13ec083817517bd080e08385cc82eb19b42e541078a6a14dc10184fb17be283c29d85350e9e17c4000866d0b9e07245f9818d0f3e041c0ba4203821e4e8c2c34107962a2ea2063c0c703fe4a8408341ff8a8a2f7a0efcf590b9904a62ff85350a76080c0ef411d87ca470c3df41078302041a063c11d018e17fc29a853b09f6283c09482f7001e077c5d888e711d64c143ef8c848253031c2ff84fb141e047409481fe823b0474104d3a3021e1efa08ecbdf018f150c2e580010b9e031c2e785a1155e088c131811c840704a417b41ff85f60c820f0c225249d076e1828c14833317c42fb818b030e2d620cbc00917f615046294179801214d45c68bfb086a314a0acc2ed192504a6004837d0a760884854411d80120df45be8b151195044e4118690820f17c42fe85ff0bee17a40c38128819311ec09140c7838a283c0e440a3821a309201ec00f001a000401e931709f63b6201ec093007a000405180ed1db1028e003814f007a001c0ce819300023b6405184190826106c76a80c7090a12d459640c7833a067c000800f0a424124a6392f3001a0bcc575833281470004003803d033e028c586403d800e064c000814f0e41001e01e8007018e196c28f80c901da0d0408340c9807a001c007800d00024c5c06381130cb6032451f938523ca104c76c40c9800e196c01e8001018e541406485ce82274fec27e8107aa0a3c22064c0591db1031e00780010cb6003455d929102260324341825b0b9e041ca2140078126001c01e80ed018d001e0bc80c7007a0474209800723ca5252003c179018e00f408e84190836104c0038001001e00341ad81a322aa4cc49c28091298e11148e681590452490c92493e50bea1c6c4084179818e00f408e8001161a06841ad92d9051e2fba0accd4b1849047627c80c6814748cca2c40938cb21a545fa405981de1064a2c4007807a024c0b28001001e003416685030332065c02c8f6115764a4418d802705920324577825b124a13ec27c86590826106c0898007090a126c821811d0c9e371c59a88b31dc235dc70d8e890025001e003852080b30004007800d00b100f60008ed9001e003401e931709f5011609c8244807b003c006804500023b7c34a865902b2170c2e382a11db21c8405184f922aa00f42fa8601058e0b2417185310fe2154476b841f116213040ed403d808a0564051800f0002003476f86950cb23b6427c81a30b8e28b42e182a129da3b5c0ed84850a36410c9b98851261205e42d3840f1d9e396c6718e191d5e3b7407e80df028e0824183803c83b7068c0608ba30a4221245a1904913ce13cc311822b04fa41ac1c440a38002003c0068edf0d2a3b642e38a2d0cb20d6c0d0828509f2028c1f9840f07e214842428b2d00ae204482141d593ce0a944c4415983aa00040228eb91db21c84007800d02b2000458641d58002076c00080451d723b64390800f001a07840acc2dd02b20ba4193863f045213e40ea83fd1885078602280011d8e0d6c0d0826b117a07842428e5b1aea386407e93ad028a48720f0c1a100023b1c76f86950cb23ae476c852109f241241478c7083b71a1c76f4045800206640638045281613ea022c0c7008a041427d865918b1011600780010332065c0ed800d1dbe1a542e38a2d0b863b741e7885d131a196476781650a060444a468c5905ee03dc9199387254605040f0946104d6011424290431b8a38645b38d74808b264c76f85c31dba32bc21380450c7a155c21385671dae38641d28ed283c30abc32741db8332065c45e80011d72003c0068edf0d2a3b3c96481db05fa2c3499f8eaf1b8a38646ba814310e1076e0f08199032e0004007800d1dbe1a5432c8ecf25920444a4682fb05ee18f411092a303b615fc76e84771d71078600081991d9e059428190350c9d031e0008ed880b319d460640459d5e35d46718209018d00060228187008a07840ab939b000201140c6800f03c200241be859f0302063c20f84f900b107860008535008a17fc29d800f03fe547c0f041ff8be217f42ff85f7001a060409441e185f2097c08781da825316640c5880880b32e645ea8c5b02e62edc1738157187a0d748338c26808b011400085ff001e016457f814f129a48f417c40a98392173a02cc001008a003c02c8a0f0bfe14d429d8beb0cda000c2e5874f029e0be202cc1e10001011600085f1001e0034022805905ce02a4507869325fa1e7c0cc91170392490c37240a9801e01641738045000202a45f58129219a02d2094c00117d617c42e3868d0332445c12e81c88153016400085350a6e) (q (ReplayFast.packedGroup 6 0x2bc7b8842f165e01ac7ba815f0a5238bc29a814301f221ac7b7805707ae019ca198d1927fa1af43698131090a4ed2057c17f1ed605f46c8806b1eea057c2948e2f0a6a03cc1f0808b83d60224797829d04ea072a035c5291c5e123c29c8e6b02fa05fc6c8836102ae05746ed87b100d61b4436a8f710d661afc04582911a31022e6ed8f6b1c5e14d404580d727fa1ebc1ca842704d63cbc60b83fd015e14ee008800e86c314e41b08e6a8a7314a4717848f073e3dc400fc5291c5e03f403d86d10d8a03cc0b284c7256a4e8c0c78f53003e376c0aa824b1ef2552c78984152082172a1cfc48f0a46214a1b0d27d02fe3dac0be8d910a5238bc24784c70a0614d46ed80f900d63dc4079839f011207ac1b08f2f053a09d441045378a5238bc0a2839302623dac249818d1ef510a67b788610852062c7bd4535821e3b12245c46f1bb507269d38dda803f30b40e4801e873f376c1de83e107b60f547ba8f6d2a963dbc0a5836b0866122c1cf87450d8a04840648531859a003a294c1831b2205440d7851502f6061c7bd80eb01e6346400f8f710f323de41fe84f88a2b040c96a441d883a227214bc2970189144610a86a889eb021c10083b306d222a2278c20327090a4e0d381a526620a4c0f24417a60a1ab2077cc2d01de105c13e4291810a30b40e4cf7900cb01940e48003052113be07c929705a2551a056cd29015a365a276d525262d138e1f89123047a094499c435586aa2132097c0fd060e04ba1cac307072a4f7a26dc3e5011208a4a8d44d983d23d3226bd1a715c513162c987b0898316c48a893d9048d0d860299130814f04e4022cac90982029c33287d50d4629d4022834506c113065a984c1144e00343eb8b55262e1a4c49680010eea0d42260c2cd001e24b225dc98312be12244b641d983b24cec10f8858896f14245f444b588d612c628489fc866b0cd439944a589ea2aa224dc001016112661ac8a55068a181c18a8629298a0b048f5897d0e2e1cc411990b90611125e24b88fd295224ba24bc4972952238c2d688c6892f239c2d688ca892b43c427642f3830a30720f3c50508da138c264921108fd02c6007803d031a06040c58187092a0bcc32d940b0a3a147c13d8a0b01620adc833827d02ae125a058d2b3281613f432d943b001a173c2e68683016208240f342f3a8761264a4c906702ae0bcc0eb81cd2452015463e4499821e50ec8cb91b303ee016a24ac03d29f600f4909818d092a125c0ab906709fa2bd224bc03d030213f442344959f32003a241c20306b5067e861819f230d11de61a86351275118ea7793ff076d114e11b8c10889306940d3835901a5111648a834512050e761ce800888730034a0a443596922cec5398b1b09322b1a20fc7f514ee00da20ec34917f910462d885af12fd10264b88895142d0e8e1d1879a87f7338ca298eb887bf23cc39b8906876b237446c94a911ad0ebe47b89292952242a19ec4ef0fb22a120ccc33d03320cfa001c00308a50166001805881db000c07643a58006118a088c00302210cc600183308747000c20840078006001a1cdc003197100f6001803c8723000c50f438980062ce21bbc00312b10d8e0018b5c817f000c05f43418006156205dc00301750cce001888c8657000c1d1431d8006303a128c00304a10bf60018c468147000c05142fb80062b7a178c003175d0b8e001911285b7000ca69410d80060432129c00304a50ac6001948c8557000c1ef428f80063162144c0030b190a1e001926a850b000c3a84281800614c213ec00328b1097e0018280813f000c04f425b80064b8212ac00320b509160019048847b000c9f1423980060a1a115c00327dd088600182da843b000c258420b80061b2a104c00325d5080e00191e483ff000c96c41e580064a620f0c00320c5077e001904283b7000c24d41c58006169a0dbc0030c05066611982af159640d20cbc8b9281905e647a941f121105d61a488ee82b308740dd41299102125208ed46d18ad044eaaa81b6820f114454c40ad81ae02b2063c40918c502d65da81a88153014442f40098a22215a001c5770006002499781de80130474001c0030aee00241be80b5162e031c0c78003191600241be8b07162e0ff464085770b3e14dc29c8bb708f6052ca9d81e518ea02a42e3810706ee21a2063c00906fa000c06340b5800604a464581130006322c0048c810aee2edc23d80b502ea2e641ff8c7b01e605620bac003191615dc0758159a56a4d9a094c0030aee2db40948c13176d04a60018129173200240ac83ff072231ea0acc0031902002423d8129173215dc2f885fd1602245c6328173189e2f54000817b097d04a62fb80b10aed044e0018c4f18124d9a083c00300121b8c2e38213184d031e1c88b16816b14d429b8b0281533234001c1ff0b32041c05a80a9018e000c9c48b4118a5041e063800303c202d40548543190d02d605480c7016a17c42cf85fd0b8617145c5868b07b212ec2238158818f000c0ff818f03321732054c003016a17c42fe84df274e0f5c0a784c4800707fc00184fb141e2e1c2ff949904120be40548bb1001e065a054c00309f6283c5c385ff03fe526417c8338800707fc00184fb141e031c0cc80a8818f283c0e48106815304a40bc8c1a8007044c33685cb022602d433680a9141e17fc29a853b0e9e) (ReplayFast.packedGroup 6 0x1f3c3e487d30eca1d7c84f86a10a96010c2b990cb00f21f4437f8963151e10441178575151a154480c90390b8e0a7200dc01b14890176026851f0cba0c8402e94ff06b20344a8685e50c42432c19d81d900f2032c3e78a4314061c7452340cb8ca2181c03c87cf0ebe032c0849379150228348038c2f1f120afc24341098f9e1d7c3898109001e238a084c2d315c6070c80485730aa22a0a065c95112ca1d8c4b040798c0e4544805895e80bb003c32e80050769013632e800529d626f4a75865d000a26cc4dc91ef0f924ffc1a194c10769010e267850524ae1e9c292839907ce1144223401b9486481c37387cf147a1d9400d8748800b00145208347046229cc303883111e9001609c804300f2070400285c108b247d42408ad913c6185452e400580f2070402193ff0c72147c32d83f7260a16a497787d30d421f3c3a084850a7a1844295804d289e00142ab91f5055227041d8857325062c8c233849f140a0e140af847f06fe388436e8ef6800b14f4a2791c325464fb42d492ef0fa61a842958bff0f9e1d7c1a184850c3e1844135842703fa032c5918109089a28140c4819503363b2c4438eef1c423bdc730814506fe03f402e800482130fe429e83a7093a110c2c382cb103e28ac43a40cb97fe111c225849d0712033c16582bb02121892026c135009a112c0c480ca809b14f41f89451164601347f2413585520ec459182f30979010e03c853d0382147c2d4861109be4c141a892ef0fa21f3c3e987090e821a84021863725ea2af42958527026a0fc4a288b231fca0e0452b850514a904d61a1853d084e111c22588b1018206240ca819b1dda256c70f8e5f070203f408380e108ae1d643698135273221e2083cec104f2170ca39404380f216a41a892ef0fa61a849828abd00f216a428f835125de1f4c35087d109be194402180cb89f63072026c38109022972021c351260a14f4296852b0a3e2ffc26f826b0cb64e8c0878a2f019607f42c38089236606240c1814102ae13ec7ea8f47020e28a47288e0900860134139826d040e09dc367877f1ee64b341f382fd1aa507069e5851f230e196c26f93051fee140427189f480f318442138079148e29249828a4508d607044ae81cf0f9e47ba0e7c7410ebe11f41be91ad14061894804857f2aa5070630882a50f4608b426087cf03821d043af847d06fa4b142a9857f0c4901e603c8a8d00f247bc3e49029279a079c1188347065a17742f087cf0ebe1d040e741e7801a27e20e7c82f151501e61188611068e01e441886130cc605943e49029065a0aec2ee886d0c22198c3e7875f0eca1d043e8846b04d6147c213865b03ce0ba41b0830706d623f430886630f9e1d7c3a0846b260a337c417847d08fe15cc2f5800d115a0df408b895308e2154c00181cf10650dae2dc87090b62522c45f86f924e50c1e541830714110ba631b82e915062824006816a86c32a6c5088307801a20ba174d46323e90b2e0068811036d0a4611a81c484ff071411b87c484eb041414741f391da23fc3858938819703cc0658a2e83e3106c45d41e181e2117a015c3f50056114c0e241cb815629820e4c35103921ea447d41c98d2623ea097c2cb211e47d4163916e821303fc33040ef870e0482057c207060a2bda045c26b03f101ae96f924c803b0074762406781d210fc4db401f882a13e200ec5291c5e00747bd8181031606347358d911ed603f40338f2f053a09d4183801f0d7a1b4c3788393273204247a98ddb1e260ba400783b4803f14a4717801d1ef6062c0c08e6b031a3dac00f80671e5e01ac7ba815f1b2209d424293ad165e4fdc7b8406b860e364413a8485028e12440978f6f0dae1b5437a86bf275a017c59781f11ee2155c89c4067803a3dec0c6818b00ce07cc00f848500d6022c9558f748117007c2948e2f09223dbc9c685ca80d7019c135801f0a5238bc00e8f7b030239ac0c58d91031a14d41de806b1eea12447b783d507b20f4c7b88f7d1eda2cbc01f93ad0d7a431c1078f1313360a6a035c01d1ef6062c29a81811cd636441f083dd07ae3dc47b68f6f06d650b41d04067803a3dec0c68f6b0a6a07f48618054803f00747bd81811cd6062c6c8808f0a5238bc07e818d1ed6019c7ba807b0daa1afc00f8f71165e018c9ef93ad018a3dbc797826b084e1d4c00e8f7b030239ac2948e2f01fa019c7ba807b0daa1afc0c58d91003e3dc4597818d1ed6023c9ef8f2f275a09ac7be92091c5a3c4a00fc01d1ef606047358067003e3dd2033c5291c5e00747bd8181031a3dac0c58d910a6a057c0e4806701e6022a033c01d1ef6057c29a806b00ce12849da406b803a3dec0c58f71165e14a471781811b223dbc13f84290782004c245401d8a5238bc29a8c2d00d63dd40af80af1cd603f40778d9100a2039400e818900ce02247b88f6b1ede0f742498f6d03de1d2c36c83930f6204d47a98ddb060e4b549d58f2f0062078499f863b09bd03be0358f750a5238bc077848509263dbc1eb92aa81df0304057806b1eea03bc0e4c3e107ba0f5c13f40ef8a5238bc0578e6b00d63dd40af853501de02247ac80d51ee210bc92686bd0da61ec40e440ef815e14a47178e6b01fa015c0368f6f086603bc36a8537256a3d4a077c6bf0e8e4ff403186f31a323dc40778f6c815f01ac7ba80af27ea376a057c17d1b22))))) (q (q (q (ReplayFast.packedGroup 6 0x3cd41af81e90e661d7c0f9405d884e173c21d80ac8087003c1da83150642071417181130b9615cc79a81e911da017456c40038a3e000c34980788007030405d851f0e92270c01183f10cb60a44122825b0006043412b80bd020e40fc1b786390085041e32d80230006096c1f882910a3e1d2405d810d048a095c05e8251298e0f6422c89c3235a4f942c382f515d64bc408782c9277620342468350817b196c31b83ad0416204a05dc0230cb6091405e80c104ae02ea060c4fb28d902f618a8004817700141f8851f224a1164011865b04b60a440948321020d008e002851f0cb6008c1f882ff2a1a449422c82450e92033c0608693100a0ddc0de80bd01760cec18a81079d8e06243808404817b008ca86851f224a033c32d82ff0e9203041bb803528c2490c05e94c68183008c28f8079a30e01e205ec463214a1c0a05dc3e9067e0bd2026c66d1f3d008e011804d0175008e00280bb00460c54349801d168e519c9c38ecc817702f4a75800501760d1401180c120521cbc18a835e8183440c88a8176817b02f400280bb068a0b04011831525f605ac060835f129e1cc48078bf68197176420240bd800a02ec28f802329fe0d640688621062a0d1416083650e661cc438c900f06160c2409681e3035a0a7c0b2918e8177001405d80cb020e25c405e8350820f001405d831500461e8c3ea86a306cd032e05d8607000a0c5401193ff29d60d0c06589c9080e25b2065c31501830d7c84c900a817b181c26791df0f721a7c3d1900b02d502ee28f8023156225e457680bb27fe2b6c26780bd12260cfc0558d091a664cbc1fd40bb86b22764558897901761a141a18aed0b66001428f80230cb644cc57283ed02d22b6408380c108ce032c56d85050ca6244a065c91923ea2bc42b9842d159d03060068885019606dc067812f01822b6a083ca1d066a1a0205dc0050a3e461c9578ad913b216e4197891280eb4ae49da82b880470424a7793ff00ea0a840028023017625e44cb89ad13460d1418a84cf020e11e44a741078a3e53bc9ff80d110b2259c0fa933f25723e3a05dc0230a3e0424a7793ff00ea0a84002865b054a041c5768adb13b2133c068829b10b2259c4c0831503ea169411d8c1f267e4ae405d8f1904863482083d49b0009008e002802324be008c15281090542041ca778ad90a3e1a442f293ff000a273c068829b053a259c18a903d21160e644488ad6820f147c34885e529de001456c83150c0e1e8c3e7875f23d245848ef8573099e274c57480d10536154411d8c1e804704249ff8075000a05ac011897112ea181c267810682d712ec2524023800a0d14160851f02121a4431093ff05420c540118607091247ac4a4871701a246dc14e410982d6042400281c112da402c3e789750ebe51c44b741c182d604241ac8005131605dea54894682d704241a18005062a54643d1410986b201d408482a50d2d04261ac834300ea00144bc894f13060b0488a8629062a1c9439484790e32421c4d6830903c6267c84789a32292265a083d20d21ed01d628f82a1000a1a4c27687b3230e1a3c9e592af0b9e15cc83f834308a20d4419c82cd020e01d4252810913e6273c4a4813582ce1652084c2a50812339c4ca407580ea0a9408485051096136456c410992e6339c4ce407580ea252c4e882c1045e0cb426783150e4a1d7c2e9407588da141403a884b139101d603a874d1289041e1da82a51192339c46940cb836e0b2c163858a800b147c00d92af000a032c3498a968197147c00d92af0d26147c00d80d129d60014543950d14be2a44060c4cf0a0a45243bb909f0eca1e045259256809b147c27540438596204412f827f07d1006e002851f0cb6006c02683f108b244944e18749019e01e4349843115422a5c06093ff0c720eac0c4804309f61082021c9c5149a028c2dc852f152e0e6453d930500861bb41658a9d1eae4b1420d8c1c8183271455085b90a5e10c4526874907320fc44fa903f150e028c26786ed153a4b140218a7a80f344941f8865b2a721a3c89193cb044e488412889f4809b013403c85e510b501e60268005138a01e431c8a8714f6132c26f84f71fed01e60028a4d068e18e45438685152e133c26f84f71fa9013600d851f000a196c3488dab152e0d0c2188aa114be013454e878f14f5017626b93cc809b27142dc852f149a195c54b8a7b0086003402e804d2985017653d846b1521013600682cd14be29ec29e85e105760b140db804d12d253242d982a50462195c37e87070e4a529445f90f3048e167404783eb0d3901361b991ac8087195c509942f21ce52049e6401b8c6e006c021857f0ad215ac716845a8087147c8c38693000a006c54e8a5f152e0e5c53d9305085a0e042b991f509be14047f2401b8a3e461c3498005152e1d249948399150e006c3b292571521006e28f91870d260014a778637149a271439293cd142600340b58707152e4ca454384cf224a06240cd80c10e9211641fe886710c60d0c21384df11621c0c77d81071c3e3b244ad80e1054e2c2a002c51f0cba0014026801b0c0e26fc02189b50e9252dc1cc89bb0eca495c4de4043809a1974002801b137e26ec37389bc803701341a8835901a2432c28f92af29fe18dca86805d009a006c521849912c201e43e98a7f02ee23da00dc01b0c0e0344865800d00f2) (ReplayFast.packedGroup 6 0x11476f80191c86013c741808d01aa03c407280eb003a368469c803901ee3f1c0a383cd020e109c2158fbb22ee3ed403f86d10daa1acc35f898f27620a8c9d6407f808a013c741808d01aa3b7c078801d01ca36840758d39007203dc7e383cd020e109c040842b1f760ecc01a80191c8601fc07e807b02564eb441c826b03ee3cfa095cedf011a03ac69c8045009e3a0c06a80f1003a03946d0803901ee3f1c1e68107084e10ac7dd91771f6a0ffc04083b306d2318435e86bb0e7a1acc1619403099209ea083c0191c8603f492686bd0da6431c9d98213040a3eec081cfcf208a3cfa07bc08d01024e9a046cc131dbd013e08292d51dbd011676f927d011a3ed40228fc7079200647218147090a3a0c07e807b0db21dc400a80451f8e013c7e68edf0a4602da027ce83009e3eec25984ad0032390c07e808d1f6a01147e383c9090a3b7c0ab8c5502560034199807b03be3c7c36a82dd1f1a1dec94b404f803201141cc8609009d02de0c78fc0808b02347da84851dbe055c00c8e4324fa3a0c07e80b7010e0f5c1f08fbb1f8201147e681ef0e961b640988145064e3e3205bc0b71dbd023676f808d07ba02de0ab84e8811b3b7c00c8e431f8e02347e684bd06de3f2c9d7927d1f820e7c741408d816e34e47e384851dbe02340c08e82811b006472180fd011a01ec36a86bf1dbe055c0c5818d1b423ecc06b87af27be09c479f8f6501e208640f5891b07b63eec9e08fc0816f3b7c0f88fca809f3f2c33884fa808b3154251828080333b7c28a80191f8e01147e083cd04be3f342918df1009e060c6d0842f02f6003c7418fcb169e0c8c1fe9213112a13fa027c0191f8e01147e0825f1f9a148c436404581ee00647e3825f01e605ec7418fcb030604f496a8df100d6052c07d8045018a0484363804f016e34e2062c00f23da13ea027c25f1f9a060c0278da0811301945a7406b9ece031c1ed841508ca5014227404f811e1af436d93fd0a0e05ba00cc0f7027a040c1f0875702f63a0c07b84ab095212140a8825f1f9a060c0c28da11f6609b400c92d51be100666d0808f01e60f847dd8117009e007413880d90186006435e83c50d8e3f3c0b581c104463e34007824b1e3d013e7dd8225020e26344d480890ade3e347e78f3f22360c044ff4019807636840478201009e031403586bd00321aac0a48f8d0452089410d8fcf037e1ad479f410382f63a0c07b84a91f76121412f8fcd1f820f040c1813d1b42036c03186c100d61aec7da83690d664b549508df11a721c7ca3c40f782a204fc0bd8e8304c234e404681031be22d3c07b825f1f9a060c6d080d704cd09b612f8fcd084e10cc25c8fba84cf21b41d7850b0a0a0a5a130c0eb02a206ba12fc1871dbd091e7c6820d048e3c7a12dd0310a01091e7c68c55040e084410a8f3f1eca3f3c94a82aa84870f0c1e48fbb06de3ed210fc25304461534787928c8113087c044423382aa14c45c241b9a71a15940dc8437038901ae219806a845b142c4f6420b8a0a247a0fac4590986448a0f9c6af0f6e1e920f3c315062e238a0f2cf05213a3b6a03cc48504f5006e4e8801b139e274c282846d099e189c29384b10f06276c841914900f2272400189ca803707944ed801b0bc627620f2c9d303ca272c33b851b24ba07cc08789b32366015418a81e71f2507ce33b805503ca272c28d8ee703cf14244e841e593a6143c41e89b28037274c4e881e513b6481c3e4909f0f9e1d7c4e694e528e2006c4e541e58c46181c4e886b108ce14240f289d50b52447432f87c91396400428d90b10afa2b620f2c9d10a121a9446f90b11396246456c41d984ae07920dec0a709a6317a057c58b037a02ba0e7c00f0a25067e0038b4b158e481c0e7855a800f001c2cd8b4c800f010c0ec86930f5210d431b9187033e2194003892a83b31a4c1ac92af2816000449541cf868a29ca0e4c0730405009601282ca8387009413f402b804a00aa0e0c02509b506f6012845282ef009420f416b804a157a0b4c02512a902ce01280b2825f00942c24113804a2bba086c02516f504260128356820f009432340ed804a1e32060c0250ddd02f60128810817700949e840af804a203a054c02510150226012880680e700943f84071804a418201bc025006d01be012808880db078ca3540578682079460e405393ce4aa47f9405180021a3a012c59900da01bc038802500e61b7a012c02500a6014400381a48053409c33c4027828a02ba012c06f00da06bc01283430176200c32c806f00da015c014807100e6009c3f980a9018240c433888950f8219cc3fe85e50fde0c5405e82bd076a18cc99a8800818302ec40186930c8902f6119826101da099a054c645004a01bc036807100e602f434386df015102f64618801004e00941a180bb100640c43fe93170aea1fdc0068496804f1fdc05d880300de01b403880730fe6009c3f383370fde0c3c322802511860d6440084790769009e3f987f7004a440c39387090c8a230c1ac88010b560ed2012c027004a16640b891548177191405d87fb0fe612243fb40bb80de01b40d78027004a14740b880a8815b0fbc2eb85e10a0e125203cc5072169017601183591055010e32d80050046147c34984ed1132461c9e592af1b561884021800f076a0c54001912d04fa1a3c1a18321047e017415090370392)) (q (ReplayFast.packedGroup 6 0x649c28039001e4a6c071933100ce06bc95a815716fe17d4348805480cf009c0d3801900723a1462e8e451fb60bc47e9803fa5420e7c7ea4025817a009418e80a8807300640138ed9007200fc32d805518b900fe9fd933107e24e1400780e3035e4ad40ab8aea80730064628938527f6003c01c809101c613c40e483f31826003c164810d05ee074c8d94039a32e0a2ca06402780324fec04880e3031206840cd802706b6062476c801903124fec0d0819b0072034414988af051a0a549c2823f0c2e3acc710800f059a3b0c7778efd1d4a0f1c0708579028a050c76582e71b9900e60c48bec804f000c2244019803201fc7304019803201fc76c8c0900fe3b64000809900fe3b2c0138f01029a0064035819b1c4203f476c8f050112123c0988efd0daa019c01c83d5007d019e0cd84bd07aa10fc2428f01029a2fb4007819b05de388425e8b6f1d4a03f409885570dae1bd40468bc300ce3aca04cc07f004e3c0476c806b0336000404480991dfa029425e863b087e41a421b8422814b01fc035819b004e3c0476c80011e0a02640448efd1e121a1422c82ec813301fc035819b1c4203f476580271e0205347828089091e04c477e86d5106e00e677b814d1e1233ac2e385c100723c1c06e8510811338841cf8f04804f00640ad8a79004d00fe08e8836804f006403f8bed0502056c0138ef7094e2eaa013c07f003201ac0cd8e211d96009c24981a11e09009e77e8ed908de3bbc1e38425007e051407e804b17da0a04675857101be129401384a31d663c14044934a811b09ac14a81b11d65022610682111d4a1154761407f80fe0062042c5ef0bf212fa037c06f1e8101ae00c806b00ff055c073406f8aaa39141828f9080d7006476c806b029e3882035c12d0002069a032c5f30455011668181731ba50066449818301ca2e0c0228019224e054c6dd818b0ed206246fb92b5073e511c593835d0b8e376200ccb831126060c02280e502e6449c0a98cd50312062c3b492b5073e2c9c2e38018808b224c0728cdd1b82060c7098045022e0294449818b001e1da4166848f00c34c142624045a24e054a00ccd131a7a0d7469140139dbe004c06a8c550032368406d80d701b23f0469c8f6504fa103419540198026018406a807f1f8e0064721804500ca05f404893fb1d06062c7e689eb1f961064a088fc11ece148c04c4065802601fc00c8e43008a37c469c80df1f82062c4f5817d1d062d3c7e588ab003e3d9a009c06b1f1a02dc03f8fc700ca13240098fc10a463f3476f808d1b42006472180451be203e4a4c801d0302063403d8e831f661b5404782710a6501ae022807f00ca3d9c05b8fc70992004c7e085231f9a0f3476f80191c8637c407c803b061a091c189808880cb006472180451be203e40a1806500fe3f1c00c8e4300d612447dd8485016e004c7e085231f9a0f340228df1028600ec0258c550d92429c0378f8d09de081c10882151e3e3cfc7b28fcf036615940fc8ffb05060712037c0191c86012c0228df10076050c03f8fc700263f041e686c9214e01ac2488fbb090a3b7ca4c801d04260814081406b80fe3f1c00c8e43008a37c407c806b08ea1b0a035c0191c8601141198df080cb048429881228027023403f80191c8601146f8801313d63b7c7e580f300d6013e45585310989004e76f80b7002601940428fbb07aa01fc7e380191c8601146f880f90286012c62a80f308ca0ff40278485099a45dc1d984411f6a0da427a88a907060714037872d02ba1b347c6812304220854166911b1eca3f3c1268390809f019400c8e43008a37c445580851f760f540c0804e810b004c0468da100fe3f1c00c8e43008a37c407c814300960f0c30c8fcd00ca021476f80f301e23ed406280b107fa14c439540c58032390c0228df101f2050c96b80ef07fa15ec86b8fce80cb114403f8fc7008a37c47b3847b1f96105412d8698802702346d0807f1f8e006472180451be2109c06280651f7612440094065884e02346d0807f1f8e006472180451be203e462a83d5087a27ac03d8fcb0daa1afc9fe80651a71031605b807f01ee3f1a046c07f1f8e02dc0628fcd0a463f040748edf003227ac72180451be203e40a1803b009601ec36886d50d8a023485380f11f6a3d9c96e8531024103c61ed80f081ef133404640f18402091c0ae806e818b062c76f40b7816e01e603c886c816f01fc7e380191c8601146f880f90286023405b80c5040203c426e876d0d8a048c166932b1dbd03c603f93051f8d0316046807f1f8e006472180451be2050c01d804b082d02de046807f1f8e006472180451be2050c01d804b082e3e3403f8fc70032390c0228df10286091c7da8f6709ba1dac3b686cf0d8a146418892dc811b01fc7e380191c8601146f880f902860f341e483d10786090c7e08fb51f9e3eec76f816b1f1a023409986d10d8a02dc88d84d5170902de9c984151f95023600c8e4318aa0c140dc8f3e811306347d9408781b64eb2042c03b2722429c00786c9063101fe03f80191c8601146f88089010a021c1ee83d707ca3eec7e5808d278e1ec2046cfcf1f6a3f0400c8e43008a37c40a1803b0da21b54362874703de3f3404685111f1a031418f811e811b036c76f818b1b4102269498ede80ff3d6476f404f9d0601146f88c5501123f2a022cedf016e) (ReplayFast.packedGroup 6 0xec0c6801701fa018400a800b02ba057c6998d1b1a560c0c1c986d10d8a007c0488531102d00ee00b8061002a002c0af8d331a6e123c027847b003f007c696401780160544666401580160544666800b02ae32d407e800b02ca05740ab815f010600ec00a800f18ee01246988d2b03160e4c65086d5011e036c35f8395018633fc1358010802b00ec0a0815f02ba002c4368d33002a005c35e86db1a6e062c68d8d311a563284181808f01b6021c9268063102e05b41aa84271a5e34b428e91768077057c005818d007634ca024c165146e00ee698839f1a6d005e36386d302aa13240ee4015873e34c2005c00b00c205440ae81570282005c02f8015199232c4683804b01fa00ec0248d11073e0f3468a818d0316342c5bb914d0725012603c8d15091e013c23d804880f3063468583030002205c024c01f1a1900560a88079002a33442e38cda802b055c0a88079195a03ec00b8141079a012466b852310da09ec0078485059a00543b686c50272048a024c017079a055c0a88079195a00ec0ae8ccb00be0504041818d0316333c64c8049011e036c34d86a70d721b149d693df04d6331ca338259198a14ec125407982ae057400b814100be01e403d9305014e170c267804f1966190c660407b81fa012c6a88d2919860e7c1e6803b1ac206340c58d41195649141c940798b8e17146b180170c8605742e38d2880bf002c030815d00be341c694810104b233cc10785c31a4d017e005806102a2083402f8cc5199209640808cda80bf08341038215002e002c0ab807d00be00746b185c51aa233ec6618d05073e09646b0950f267635041668001126d017e07e820d040e085402f8017001601840a080791a2e33f467881b301c634441cf8d15031a062c6858c9d06060e4c2a486d508561afc687808b010d01e6030820d042a040412c85c319f1005e0af80610e2213ea005c06102a205740ab815f028203a4536800b002e34846698d4d04220d7469d818d1aaa062465280d901f21c446ac84fd082a350c2e083cb1aad005e0ae807b1a520574074807b19e6055c659807900960504030800b01de19b427e83fd082a347c2e0847b1a4e013c00b848f116a062c692407b80f2055c030800b01de01ec66180e708f6007c6a3407b80c219b4063407982a2018400580ef19b605740a88ccb0b82190c66c400b82ae03a4536815102ba050408183cd001603dc665400b82060f34070815d02ae05041cf807900161324046807b1a49040e0af815119a605746908157197603a467a82d106ba34ec10880e114da0504041818d1aaa062407c8ca5079e16245698d571a0215940dd80f1801e0322074c15102ba055c0af814101d203840788d2119a632ec108804b01fa00ec081869b01f21b3c6aa8393031a34ea081c3c7079e16246a18d570a9a22c207cc0fd0096540434d84850d721b3c1a883930a1634ec9268189194903c6074815102ba055c0a083cd01e232b4665803b01ef084407b8cd70a46029a07bc0e1031a062c6678c99009209c434d86b9010d03c60a0815702ba03a407083cd073e01e400584c901e2023469240f181d205040ab815d01c20f3403c839f00161324046807b831a32cc68e818b193e09c404386bd0d8e08ca005c0fd00f61b5435f80f1031a03dc68e818b0016327a07bc04b0422540401d835d196d03c60258d25197e084401d950080f301e442940e980c203a4077c72309f503a603080e3054205440ae815702be336c6ac8cc31a5203a42e580e708f641046a340e982ba01840718d2902a2336c0ab8cc302be356420a8d4708f6039e046804e81c7020c33684fd0b82038c32d93bc81c7102c20a839b04a606d485440c789f60182046c35d090a0d44266848f042203f4025808d01ce063406c8cb7018e2a92046c21101fa012c242848f06a232fc07384cd011a0364063c00f059a2f02030c15102ba055c0a080e3197a348c66a8b9b007603ec025806110da03a423d84c909a2351427082cd05a234d467b80ef1ab60e7c6a78d5f018e087c6ae82152a02171c68981c703120d7469e40ef831a34f419c825906ba344a074c8ab05d6123c1818d5b031a34f2030c157197a03ec0a88cd502ba348c0718141001e0b340308485091e09ec6ad84c9031a048c69e838b0d85018600782cd02ae32f40a88cd500c2038a073c0e70316063465140e79952062469f40e382be354a06fc65b038903764fd850513ed035e6ce80db1f79035641a86a10a124632064c8e311ca52a447340c580aa3f7201bc37b006d02fe32d83a2816f19641df40a580322e22032c5eb00c902662fc81c28123052c064408d809231aa044c6550b2101fe0ed8b9e80df0d8c575406b86da0c9201fc2cf0aa2244201cc55500dd009e8cc80be803300fc0c18bed003200fc0ce8039004e0d440c1938504ae4fec26f8056804f00649c28039001e00fc035929b01224fec09d813d0112009c300807f0151022694d85f50c72015403f81c8804f006401c800f007e009c9c2818304ba00340db82d90dd501ae01f8183004e3b9201fc039000200649c28039004e4fec0d3806b1d0a31747228fdb007e07647e9407f806250340938217064e2dfa035c06701a2009c0d38019270a00e4007929b04ba024407192a1035e4ad40ab8b7f192e17d4a708bad05da31fa033c027034e))) (q (q (ReplayFast.packedGroup 6 0xbbc172816300d6131c47c88f3073a23fa012c1a3267a011c09b81bb00430be414f90d9036a169411d803680130024242851310da008449f84cf0c5a4682004c021001221b424286932816133c47c8fd9062a0584a8e402190da002424284cf004a21b42678009090a008433684df1f59008601486932a5600fc064800d10da133c2368505001212140038659006614840258fd5276a009ca3680590b86008406888f12292090402087791fa634f446a89df0dfe1004117901880b34acc2e684e50dd5012e349848510da002428284cf006614842e3845d1faa002424292b322c61baa019cfd725663b9a014c86d099e002424280d5122a1a4c012c4df1fb10026004886d0a1a18b433e87e10d4251344364009801224fc00388cf06b20ed4152890d25f623e2010c00700e900265988693000e008c43684cf0c4e141424284df07be3fe43ae8009034210ac6d740078042001c01f8101019100860038101001d001e0038021066e003a010c007014e0084019802516861d5425b866a804b001c014800f0066538c01084df014e01647e2802505da012c892834703123eb202cd4e3031a01547d64033800e22640074029814e001c010803f01e2225401484cf260a1d5456284b70d262d0a014c02109be3b5a012c4ed186d001e01f80c929c60ed401088950d2621b4012893f126a001c1a791a2804b008401f80c9112a1a4c23b81bd10da009401f80c9112a1a4c4368021037a0cdc0448b30804b24a4031893280430084012803f019100960078021912a0cdc94d8659016e0714a128237046a1a4c01080a304a201642e6812900c20b24088861d004a4cc4014803d275100a6087805a804b146c0bb4021a5360084012845909f1009605b80210a3622541548659038a08d411b94250d260d6c02a833702ee0b240128ece8043196405b9425112a1a4c1ad8337001a00a401085f50c76009401992432466210c0389249050e47849f285cc80674bc41438b0c804b0cdc9d1810f2366186c8a9939f06f100860148033016e19640e28235046e02a419b800d004a06dc30e803d0162061c010838d1ffa2d12014c0330cb202dc0e28235046e02a4a1288950d260d6c02a8337001a171c050826903a638b401482b1004a06dc11080d918521d5c5b14029912a02dca1284510a061a4c19b85f50c42017c01e886d076a249c2df8b3102f24c1401440338cb202dc0e28235046e509444a869306b60cdc07e85c7014209a471680330bea017c04881a881fb196405b81c5046a509444a8693066e04a4019863b06b6015407e40338cb202dc0e28235046e509444a869306b6015419b80250066206c07ecf371f62021c257952b03d22b6206cc895066e19645608269194e17b202dc69306b64e8c8d980bb02a2016a05bd29b066e03f42fa863901b204041f880730826538c09e91c100aa0d6c05b81030c363b3a081c105273e068a080c4f9253503f694d80fd07ea13e207ec659066e4a6c01283f309f103ee34988990b9e4abc5a340e1a4ce0e92036c353251640443c4403f81c20c5c166803f0d260c84036800f014e23bc2678c41188a1e4c236890c809b01347c2406d859a003c436806d007e0b340078083260a0c5c15f8657059a1834242862708d2137c0f98321187501b618b82bf007e0b3400780e10c4e40243dc87b7201e1c549e683b506b20c8447a834500da43f4a038f95025a078c336803881c300fc166800f0107178c1d7406d868a1f2a034c8a7121d00fe166800f10da03ec311803f15c61edc8008015010647f201fc0fb10f615cc166800f01f600fc2da85bb00d22b648fa892680d30b34007886d01f618340e783af11de133c8e4403f859a003c43680fb01c200fc2678068807f0b3400780fb10da0384982857303ce1834242806d002a23bc0418ad923fa0af42ba87dd0c5e00fc389804f05ad0386311860d200e03843db88f920021fa2036c2cd001e03ec31191f5124219e43ee871901f6188c166800f002a23bc03690fc81f70b340078b3081f333bc3368cea81ef2c6455b94a914c903be19c801281d3053c41d40e7869204d2071c59712e503861a68315024903760d2901d04a9036e35b83f907e2169428d88a5001e4e8c08780e101b627841d883ab090a038c073802324264ef406e80e901de07b49cf876901eb054c2918b2681df53ec08781bb03f6055c018812681d305fc96486e081bb229402a835b035a0a3c08280dd1c8a0e3c382804e81cf146c19b869500ba18e40fe940d1759038e452800f01c2036ca7d83f90b4a146c91c89e107620eac08793a3001e07842e785c915fa161c0ac82f904b2074415c816902fe0a7a070c9e1001a146c10e80c1089503766fa8df30a4637e206dc51b001e12f41d58b79114a036c27c8675089603041fc80dd0d2a008c31c802481bb173c57e949905ed036e28d912481b30b1ca0681cd05ea086c21c40c7837e3382061c23d281d02d6982808881230c6c05a40898c16188c284808908d621f415d8b3f061a0bdc3ad94a6811b2594a0f897481172b9c2838ac2810f299c4538a930a0e29ba041c509172101ee285820a80f3188c98284b480c711b4258406185ea08a421c405f831e186a025d25b01b9012607a9312807703ac13e401f8d2a004a00bc33f00250056222834d02e9002e0058157196a) (ReplayFast.packedGroup 6 0x4ae42c340618136071202fc35923cd017604e843b0141016e002801500cd016676c889303b20382028c0a7002e3072026c65b05f500be2fc8064805700bc015404b8e420012024c20704223cb2010c25905f100760078004803711cc0398098800b001400e80212952006a002c86d0092001400e805d29d6012c1d74049803a54ac0248902800b00741da952f068e001447988f9015a03fc903404b8c0e54bc479822d11f1012603b88f8803b21b40248915009600740028003120a402c3d687ce8097012c31488ee8097241c486801d0a0e23bc18a915b1211012600e89090c0a2472023c0251e11010e0218e51146a394a021c0431fe6124c7f44043946a3fb2020c523023100fe609808102ae139a01bcfcb1e122e0c90980eb04ae02e404b8c8f038900c61ad80c4805b01cc00a401f805a00c40cb4007800e007a019c007033100a60038c96804f001c5bf4025800e1a52011c007067d00860038900803b001c489401b800e24c200bc00709f5005600384fc8017001c8664009802e001e00586930012005400788650bea2bf430d800101f6001c957810f23660be4024805102fe196406185e32566029c08c81d500390056004800b0d2600f46d584ed0bca4bf400a80bf08060d0200ac009000e002c01e84ed06721a4c3479187002a178c785801b221e0c6c0c881950776388c6bf8ef9092610cc07b401b8012002c053803d09da178c349800705ce0bbc26f8ecd1e1a2c4c78183150b8a133c5318960802b010c005c0230016008400a80e90cb209d200ac009014e008c00380210df6003c00680150ce200940058659192a329c284828f0216009c7678195224a038c7ff8aaa802b002c0118033002a0bb40f24015801200cc1a8801b004a002c01180070cb2109c37d828f021604140138029032a449401b866d002a1fb467740379e0a14345d04033803600940058023000e19642428021084e1bec147810b020a009c0148195224a13e45d040299dd219b47724027868623a42794021804a002c00a8069283e021a00dc009004a002c01180a700361424287819f260a008400c8f01034a137c09d83a914f2278428b4021814e009400d80230cda13e401088a6804b001c4b580090016227401280272a5600cc01481cb19dd00ce003865905b500a60058029001219b47ff8a60805300240e58cea804f2a9c0058009002a008c003808b15661bec05580f91ffd0096553800b00120054007800d004a008c0038659004e05940b3808b0df600848b691250e920914a848bf121460bfc3368ca7019e0f4c1f48c2b01da475a013caa70016005401180070cb2009c045802122da449412290a30cda033c42781711cb5009e553800b002a141c011952b0f9a2f148518a6e804b2a9c00d8c372a5622742828a8880370054005c00b154e008c005801b000e002401280272a56043c44e896b010e059c28287cd1512271c851810914c2199c2ca82a106861d9a013c0090a4e1e0c2ae889c804b4c140058c4c8037002c7fe8ad1260a293ca7d8315009a3e82005c0230016029c00d9305033e1424320401b9ffa029c3118007181600944b98ab92862215400d87e50212291420e8ad9062a151a012c50910a9002e00480250016001c0138aad01ce0232005c025283e008c0058009000e484c0718a3314ad002e004941f1516008c007800d0cb2143c00592b3224e3d64072851700fe17d45dd400ba83e2a2c2868a7f0012507c545850f000e0094909802901c6145c20e8a5701a202ac2ca80db00163d8a014d41f15162f14003941f0c4650c44b14025a83e188c0118007004a2a2c0cf93db005222843c885bd295a26643ee85e129ae08c433d8a95203e2612014d0a30b6d009e25b8008804b002425b80a68047002401e818d014e3ff40118025096e0024000819f260a0d247d640258a0618c40048001014e003c28180b50c81008e004803d000202c47fe80a70316061c281802315ce2b4423593050c161c3471e8d9d0a4e1dcc3c28ac30e821d7c22c847f28e2035c08d8548804700247fe81810046059c44e402380120004011819f260a39f2011d52b014e140c3868a7c8043001c85182ff03e90056004803d03c9002600485e30041002600a8009000e2332010c021002a001c5d44021802a001c46a4015802a008449980090bc624a2010c86d002a067c284890900da23d200ac01510da465400383df004601e4598401590da4654a728777210e1d7c3f088df002a51c44814015810600260138009002a00841a18029021e0094347818b16c100a60048021002a0d0c861802905aa3c2c24285cf0b9644e41f184e5045248cc0239166805321b424280070a26008c03d40218d26009a00ac009002a1a4c004886d000e00842e48451004e008c0148345121a1d74483402991f21d744794027802a0022010c009004200961da8347069623ba010c22700120d0c2428021002a430c2c39365274606f47814021801200542c186590b8a48c4159812f000e03bc00980090f16089c1a184850f3e1a3c2f9862100460ee4010818103264b2414781fb020a009c17c816122cd00862e29231090a160c1dc82b3025e00243c58227068600940c5818715fa52640dd81150041009624283b92a2a00243c582270686001c32c8025033a23840668239004e53c42078370804f)) (q (ReplayFast.packedGroup 6 0xc08780650c6e07ec9d1831b0c720edc959817f29f605f40c0817b003a419c8ac800900460cf406380cb137500260018007035e03cc833800100ca18dc2fa94fb021e4e8c32d801d0b9a0a3c2c3810523f1001e001800702be3d640128adc800f001c0348002800f002401280068013000c0c08000800f0004001817b02fa00240bf90cb00aa3f7c6fd8fd9009e391a001c003004a005c7844003802e196c000827500020c6c32d801d001a0a3c04f81110562042c31c800702c2000c08940078cb60004147810b007a3c046e68f05009e3882001c03d02c2009c0254001802e002c0098021002a09140038003001e043c9d18033005e0004132801f01d602ec99881f7256a05443de400180420054003800b0026000c007802f005600a40008061059201cc0e24001800e000c007802f00260054005802b0052043c019801100420064122800d2746098ca2382df0076029c000803f0d0a06240db801b00c63ff402985c102a63764321860e80570b94a8f82628033006400580150066004c0268030803300bc5c1400b80163f2c0058007005e09745c1400b8006003c003802f293200549d18021002600ac2e185c7038a227c1f98be70016044a00ac003001e001c009802f006a0064058826529320bdc00a85f51f9200ec020868a8033005401a80070006003c0878033047e00bc00c80a5000253ec01b87690022511c01f81850082376401684610092071c137808f269a0ab2020c003014e00bc99785c701e900fe001803b29f60004003800f005e1a4453485f500b500ee019802f06b601544a140358006008401d40338042001c1018003005e4e8c087800f00820fd41f980bd006602ec01a815d05ed00ce001800f0042001c101804107ea0fcc05e8013048a0abc022802f04c600cc0e681af0392054408a85f30036005ca70803e8083000c0078013000e0abc9d18021040600bc01d826504c60b940eb93e90066449c0d7814102a20054a23802f153e001c157826b047e00640a98dfd1bb2071c4d08211053100ce00382af00060394079805f00810086001802f0bf60084019801517ae2ee40b98c5100c22e6a019c0330006001c00982af008b062c0c6829a8067196c001800700420abc8518025021e4e8c2e78f590eae021459b40218cb617ec001802f00aa0d6c5d98bd102e631240308b8e8007000c0108092800700bc0198003002a224a001c0130042000c1d28040806700840018013005e00cc449802505f500ce0098021000600941984021800600f4009865b01be029c0108017001e0fd41f980bd000e004c0178ed91126016402b805d004d0086003803d014e196c001802f002a224c02c827d0b9a307403e92828007001c01e802f056e0abc019865b0006005413e88928007004c003800f055e00cc06f865b056a00bc00183f507e6037405e923d00423222019c007190600cc02a800b1d9d00fe1768768805b00bc8d98011008a1182003c023002600bc0038ed90e4222940ff8014800f004c00e802f000e186c32d82c9058e030c423802d038900ce017835b00aa1f0a009c5a50b4600bc0198013007e0144101801d00aa53ec0378047003a16942d182530002092417c4051804600fc028802f008d01460759198807f00cc0178051007e1c8401e9385035100fe0288022806700fc019805180a2005c76c405d96421732028c02f04ae005c4494033807e003c0198359014e16942d1802f030a0624a7d810f031a01bc422805104a6093c17c80171ffa00bc91c81531bb2029423089e704de0112028c5a30b4a00bc007803f29f601bc023403f80660d64007802f004600fc023c017108d00fe0119199012a48cc6154033804a00242d285a30905004e00985a50b4600bc012803300021a4400785f50046095c12987c329f60be2019c0171f5d004e0098fdd005e00542018bd2805f005c017939d007d00be017946d001e00340338ed917da0b8402380a700023c240198023005601ac31c8285050202640a7805d00a101ae99e84df2a0a028460e4047808e019e0ab800f001a019c034865b035e2bf4072822b0d0a18e499e81ac80d3009457e406782ae419c033818f0081019e007800d0cb62bf43418208805f00bc01fced9003200040a781a4805f006401f8157031e043c0179067001e53ec0338f87000e196c31c94eb174e0ccc42081850f39019e007800d05c20a14020c0250b9d00fe24d8019001e4cf40d6803f114a063c1708157001a00cc020835b0d0a08aa01fd33d007e3f0c0c78e7f1f9238fc1cf8fbe806f005401b404f891e4c14027406383ae2f9a01ac10f274602ec0ab8060803f00d400f404195c2029c0208061aa3e009a020c5cf1282301c997804080b7008430d404b8cb6007400680630c6e5384025802300524a2415881a500ce0be41648069015e0184059805a80cf003416f8e2d04a60a241c483748097007402582f680c70074006865b00c60bdc2fa800505621c82025c1110095018e00e80630cb6008c03390ff05f204440d2806904c6026c03593ed01a501ae001805a80d30b8c060825480cf008c00e800d0cb6074c129825903ae4d942e680670d0a0d64158805d80ba0692033c1ab0c9a0172031c7750d16461c2fa801d05ee0be4011825903ae172c2e8806280c3017403080a080cb06040bf869080c7) (q (ReplayFast.packedGroup 1 0x1c032818102fa4e8c08794fb06364b242fa86390c6e05fc95983b703f600240ab82f90c36008c12c90cb002e00e419480431375002600080072592) (ReplayFast.packedGroup 0 0xa0074000800302f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31804 : (runProg 6 (evenMask 217) (s31804,get4 s31804 0) p31804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h79 h91 h93 h96 h106 h109 h112 h118 h119 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31804 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4032 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z5312,Z970,Z970⟩,⟨Z1940,Z6382,Z1940,Z1940⟩,⟨(R u121 Z2944 121),(R Z7154 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4403 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1155,(R (R Z5474 u91 91) u112 112),Z1155,Z1155⟩,⟨(R Z2161 u46 46),(R Z6674 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3237,(R Z7359 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4811 u78 78) u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1346,(R (R Z5665 u106 106) u112 112),Z1346,Z1346⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6813,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3534,(R (R Z7479 u16 16) u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u79 Z735 79),(R Z5131 u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1729,(R Z5845 u112 112),Z1729,Z1729⟩,⟨(R u120 Z2699 120),(R Z6955 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3758,(R Z7689 u30 30),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R Z5356 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u118 118),Z6466,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2999,(R (R Z7198 u16 16) u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z219 65),(R Z4569 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5501 u91 91),Z1182,Z1182⟩,⟨Z2220,(R Z6721 u30 30),Z2220,Z2220⟩,⟨Z3337,(R (R Z7401 u16 16) u30 30),Z3337,Z3337⟩⟩,⟨⟨Z462,(R (R Z4852 u78 78) u112 112),Z462,Z462⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5716 u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6834,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3589,Z7534,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z751 79),(R Z5172 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,(R Z6042 u16 16),Z1788,Z1788⟩,⟨(R u117 Z2748 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3803,(R Z7726 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4287 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R (R (R Z5421 u91 91) u93 93) u106 106),Z1082,Z1082⟩,⟨Z2014,(R Z6529 u64 64),Z2014,Z2014⟩,⟨(R u60 Z3066 60),(R Z7254 u30 30),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z281,Z4706,Z281,Z281⟩,⟨(R u57 Z1248 57),(R Z5540 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z6746,Z2239,Z2239⟩,⟨Z3390,(R Z7429 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z546,(R (R Z4887 u78 78) u112 112),Z546,Z546⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5759 u106 106),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2576,(R Z6855 u64 64),Z2576,Z2576⟩,⟨Z3641,(R Z7601 u46 46),Z3641,Z3641⟩⟩,⟨⟨Z864,(R Z5216 u91 91),Z864,Z864⟩,⟨(R u4 Z1825 4),(R Z6194 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2902 120),(R Z7064 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩,⟨Z3863,(R (R Z7758 u30 30) u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4351 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1124 u118 118),(R Z5453 u91 91),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2068 120),(R Z6598 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7303 u16 16) u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4777 u78 78) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,(R (R Z5560 u93 93) u109 109),Z1320,Z1320⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6781 u16 16),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3456,(R Z7454 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z592 68),(R Z5093 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5788 u106 106),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2647,(R Z6882 u64 64),Z2647,Z2647⟩,⟨Z3713,(R Z7649 u30 30),Z3713,Z3713⟩⟩,⟨⟨Z916,(R Z5260 u109 109),Z916,Z916⟩,⟨(R u68 Z1862 68),(R Z6314 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2928 57),Z7120,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3885,(R Z7799 u46 46),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z980 4),(R Z5318 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,Z6406,Z1951,Z1951⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7163 u46 46),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4474 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,(R Z5480 u91 91),Z1160,Z1160⟩,⟨Z2193,(R Z6690 u46 46),Z2193,Z2193⟩,⟨Z3256,(R Z7373 u46 46),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4816 u78 78) u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,(R Z5671 u106 106),Z1363,Z1363⟩,⟨Z2404,(R Z6819 u30 30),Z2404,Z2404⟩,⟨Z3540,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z739 79),(R Z5148 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1738,(R Z5970 u16 16),Z1738,Z1738⟩,⟨(R u53 Z2721 53),(R Z6970 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3762,(R Z7694 u30 30),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4234,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z5382 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,Z6486,Z1982,Z1982⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7223 u46 46),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z242,(R Z4590 u109 109),Z242,Z242⟩,⟨(R u32 Z1190 32),(R Z5523 u93 93),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2224,Z6728,Z2224,Z2224⟩,⟨Z3352,(R (R Z7410 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4859 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5720,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6838 u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3595,(R Z7562 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z755 79),Z5181,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,(R Z6098 u64 64),Z1799,Z1799⟩,⟨(R u53 Z2758 53),(R Z7018 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3830,(R Z7731 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4310,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z5425 u91 91) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2026 u119 119),(R Z6536 u30 30),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7271 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4754 u78 78) u93 93),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 Z1271 121),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6752,Z2243,Z2243⟩,⟨Z3417,(R Z7439 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z560 4),Z5064,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1557 32),(R (R Z5763 u106 106) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2600,Z6864,Z2600,Z2600⟩,⟨Z3647,(R Z7628 u46 46),Z3647,Z3647⟩⟩,⟨⟨Z888,(R Z5223 u93 93),Z888,Z888⟩,⟨(R u4 Z1833 4),(R Z6218 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z7076 u16 16),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩,⟨Z3873,(R (R Z7763 u30 30) u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4365 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1128 u118 118),(R (R Z5457 u91 91) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u57 Z2086 57),(R Z6614 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3196,(R Z7339 u46 46),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4792 u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R (R Z5566 u93 93) u112 112),Z1328,Z1328⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6787 u16 16),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3493,(R (R Z7460 u16 16) u64 64),Z3493,Z3493⟩⟩,⟨⟨Z618,(R Z5100 u91 91),Z618,Z618⟩,⟨Z1659,(R Z5800 u112 112),Z1659,Z1659⟩,⟨(R Z2660 u119 119),(R Z6902 u16 16),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3722,(R Z7656 u46 46),Z3722,Z3722⟩⟩,⟨⟨Z935,(R (R Z5269 u106 106) u109 109),Z935,Z935⟩,⟨(R u53 Z1874 53),(R Z6330 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2932 121),(R Z7131 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z3982 u78 78),(R Z7823 u46 46),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4186,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),(R Z5322 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z6426,Z1957,Z1957⟩,⟨(R u57 Z2952 57),(R Z7171 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4551,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R (R Z5486 u91 91) u109 109),Z1167,Z1167⟩,⟨Z2198,Z6702,Z2198,Z2198⟩,⟨(R Z3263 u119 119),(R Z7388 u46 46),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4820 u78 78) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,(R Z5691 u112 112),Z1396,Z1396⟩,⟨Z2412,Z6823,Z2412,Z2412⟩,⟨Z3563,(R Z7508 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z743 79),(R Z5157 u109 109),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R u53 Z2726 53),(R Z6981 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3778,(R Z7701 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4258 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),(R Z5396 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1992,(R Z6494 u30 30),Z1992,Z1992⟩,⟨(R u57 Z3013 57),(R Z7238 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z251,(R Z4651 u112 112),Z251,Z251⟩,⟨(R u120 Z1215 120),(R Z5530 u93 93),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2230,Z6736,Z2230,Z2230⟩,⟨Z3359,(R Z7418 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4866 u78 78) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1471 u30 30),(R Z5731 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6842 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3615,(R Z7578 u30 30),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z814 1),(R Z5201 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R Z6130 u30 30),Z1808,Z1808⟩,⟨(R u53 Z2762 53),(R Z7032 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3840,(R Z7738 u30 30),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4327 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z5443 u91 91),Z1105,Z1105⟩,⟨Z2030,(R (R Z6556 u30 30) u46 46),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7283 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4761 u78 78) u112 112),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1302,(R (R Z5550 u93 93) u106 106),Z1302,Z1302⟩,⟨Z2253,Z6758,Z2253,Z2253⟩,⟨Z3424,(R (R Z7445 u16 16) u30 30),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z577 68),(R Z5073 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1564,(R (R Z5769 u106 106) u112 112),Z1564,Z1564⟩,⟨(R Z2608 u118 118),(R Z6873 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3677,(R Z7639 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z899,(R (R Z5227 u93 93) u109 109),Z899,Z899⟩,⟨(R u4 Z1838 4),Z6260,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R Z2911 u118 118) 120),Z7087,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩,⟨Z3877,(R Z7772 u46 46),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4378 u93 93),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R (R Z5464 u91 91) u106 106),Z1137,Z1137⟩,⟨(R u121 Z2123 121),Z6630,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3206 u118 118),Z7348,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4801 u78 78) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1334,(R Z5575 u93 93),Z1334,Z1334⟩,⟨(R Z2319 u46 46),Z6794,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3501,(R (R Z7467 u16 16) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5106 u93 93),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5818 u109 109) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2665 u119 119),(R Z6928 u46 46),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3732,(R Z7677 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z942,(R Z5276 u106 106),Z942,Z942⟩,⟨(R u117 Z1900 117),(R Z6342 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2936 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z3990 u78 78) u91 91),(R Z7838 u46 46),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4198 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),(R (R Z5332 u93 93) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z6450,Z1965,Z1965⟩,⟨(R u121 Z2977 121),(R (R Z7192 u16 16) u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4563 u106 106) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1178 u119 119),(R (R Z5493 u91 91) u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z2213,Z6714,Z2213,Z2213⟩,⟨Z3319,(R Z7396 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z447,(R (R Z4842 u78 78) u112 112),Z447,Z447⟩,⟨(R u60 Z1409 60),(R Z5708 u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2444,(R Z6828 u64 64),Z2444,Z2444⟩,⟨Z3575,Z7517,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5165 u109 109) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,(R Z6014 u46 46),Z1765,Z1765⟩,⟨(R u53 Z2732 53),(R Z6992 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3786,(R Z7708 u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),Z5407,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2005,Z6510,Z2005,Z2005⟩,⟨(R u121 Z3037 121),(R Z7250 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4690,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z5534 u93 93) u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2235,Z6740,Z2235,Z2235⟩,⟨Z3382,(R (R Z7424 u16 16) u30 30),Z3382,Z3382⟩⟩,⟨⟨Z523,(R Z4871 u78 78),Z523,Z523⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z5752,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,(R Z7591 u30 30),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5212 u91 91) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z6156 u46 46),Z1816,Z1816⟩,⟨(R u53 Z2819 53),(R Z7038 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3859,(R Z7751 u30 30),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4342 u91 91) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1113,(R (R Z5447 u91 91) u112 112),Z1113,Z1113⟩,⟨(R u120 Z2059 120),Z6581,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7295 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4770 u78 78) u93 93),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R Z5554 u93 93),Z1315,Z1315⟩,⟨(R u60 Z2259 60),Z6762,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3430,(R (R (R Z7449 u16 16) u30 30) u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z586 68),(R Z5081 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u79 Z1599 79),(R Z5777 u106 106),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2623,(R Z6877 u64 64),Z2623,Z2623⟩,⟨Z3691,(R Z7645 u30 30),Z3691,Z3691⟩⟩,⟨⟨Z911,(R Z5233 u93 93),Z911,Z911⟩,⟨(R u68 Z1854 68),(R Z6294 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2920 57),(R Z7114 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3881,(R Z7790 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4394 u93 93) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1150,(R (R Z5468 u91 91) u106 106),Z1150,Z1150⟩,⟨Z2140,Z6646,Z2140,Z2140⟩,⟨(R Z3232 u64 64),(R Z7353 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,(R Z5586 u93 93),Z1338,Z1338⟩,⟨(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),Z6804,(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u106 106) u109 109) u112 112)⟩,⟨Z3527,(R (R Z7473 u16 16) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5113 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5830 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 Z2680 60),(R Z6940 u16 16),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3738,(R (R Z7684 u46 46) u64 64),Z3738,Z3738⟩⟩,⟨⟨Z966,(R (R Z5285 u109 109) u112 112),Z966,Z966⟩,⟨(R u117 Z1913 117),Z6358,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2940 121),Z7142,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4008 u78 78),(R Z7847 u64 64),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4044 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R Z5313 u91 91) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R Z6386 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2945 121),(R Z7157 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4414 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1156,(R Z5475 u91 91),Z1156,Z1156⟩,⟨(R Z2162 u46 46),Z6678,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3243,(R (R Z7361 u30 30) u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4812 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1347,(R Z5666 u106 106),Z1347,Z1347⟩,⟨Z2401,(R Z6814 u46 46),Z2401,Z2401⟩,⟨Z3536,(R (R Z7482 u16 16) u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z736 79),Z5136,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1734,(R Z5852 u112 112),Z1734,Z1734⟩,⟨(R u120 Z2704 120),(R Z6958 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3759,(R Z7691 u30 30),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4222 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z5373 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1975 u118 118),Z6470,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7201 u16 16) u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z225,(R Z4570 u106 106),Z225,Z225⟩,⟨Z1183,(R Z5502 u91 91),Z1183,Z1183⟩,⟨Z2221,Z6722,Z2221,Z2221⟩,⟨Z3339,(R Z7403 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z464,(R Z4853 u78 78),Z464,Z464⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5717 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2459,(R Z6835 u46 46),Z2459,Z2459⟩,⟨Z3591,(R Z7535 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z752 79),(R Z5176 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u117 Z2750 117),(R Z7005 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3805,(R Z7727 u46 46),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z5422 u91 91) u93 93),Z1088,Z1088⟩,⟨Z2016,(R Z6530 u64 64),Z2016,Z2016⟩,⟨(R u60 Z3072 60),(R (R Z7256 u30 30) u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z302 u15 15),Z4707,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1253 57),(R Z5541 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2240,(R Z6747 u64 64),Z2240,Z2240⟩,⟨Z3412,(R (R Z7430 u16 16) u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4888 u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R Z5760 u106 106),Z1553,Z1553⟩,⟨Z2581,Z6858,Z2581,Z2581⟩,⟨Z3642,(R Z7604 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z882,(R Z5217 u91 91),Z882,Z882⟩,⟨(R u4 Z1827 4),Z6202,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2903 120),(R Z7067 u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3864,(R (R Z7759 u30 30) u46 46),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4361 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1125 u118 118),(R (R Z5454 u91 91) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2072 120),Z6602,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7306 u16 16) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4784 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R (R Z5561 u93 93) u109 109),Z1322,Z1322⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R Z6783 u16 16) u30 30),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3458,(R Z7455 u16 16),Z3458,Z3458⟩⟩,⟨⟨Z595,(R (R Z5094 u91 91) u109 109),Z595,Z595⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z5789 u109 109) u112 112),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2648,(R Z6883 u64 64),Z2648,Z2648⟩,⟨Z3718,(R Z7650 u30 30),Z3718,Z3718⟩⟩,⟨⟨Z917,(R Z5261 u112 112),Z917,Z917⟩,⟨(R u68 Z1863 68),(R Z6318 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2929 57),(R Z7124 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3886,(R Z7802 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4130 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),(R (R Z5319 u91 91) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R Z6410 u30 30),Z1952,Z1952⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7166 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u1 Z176 1),Z4490,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1161,Z1161⟩,⟨Z2194,(R Z6694 u46 46),Z2194,Z2194⟩,⟨(R Z3258 u119 119),(R Z7379 u46 46),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4817 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,(R Z5672 u109 109),Z1364,Z1364⟩,⟨Z2406,Z6820,Z2406,Z2406⟩,⟨Z3545,(R (R Z7487 u16 16) u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z5150 u106 106) u112 112),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1741,Z5986,Z1741,Z1741⟩,⟨(R u53 Z2722 53),(R Z6972 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3763,(R Z7695 u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4246,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5383 u112 112),Z1023,Z1023⟩,⟨Z1984,(R Z6490 u64 64),Z1984,Z1984⟩,⟨(R u57 Z3010 57),(R Z7226 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z248,(R Z4594 u112 112),Z248,Z248⟩,⟨(R u32 Z1193 32),(R (R Z5524 u93 93) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2225,(R Z6730 u64 64),Z2225,Z2225⟩,⟨Z3353,(R Z7411 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1459,Z5724,Z1459,Z1459⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6839 u30 30),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3596,(R Z7568 u30 30),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z756 79),Z5182,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1802,(R Z6100 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2759 53),(R Z7021 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3833,(R Z7732 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4314 u91 91) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1102 u30 30),(R (R Z5426 u91 91) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2027 u119 119),(R Z6538 u30 30),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u60 Z3076 60),(R Z7274 u46 46),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4758 u78 78) u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5545 u93 93) u106 106),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u60 Z2245 60),Z6753,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3418,(R (R Z7440 u16 16) u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z561 4),(R Z5065 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1558 32),(R (R Z5766 u106 106) u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2601,(R Z6865 u46 46),Z2601,Z2601⟩,⟨Z3651,(R (R Z7629 u46 46) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z890,(R Z5224 u93 93),Z890,Z890⟩,⟨(R u4 Z1834 4),Z6222,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z7077 u16 16),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩,⟨Z3874,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4366 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1129,(R Z5458 u91 91),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6618,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3197,(R Z7342 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z371 68),(R Z4793 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,(R (R Z5567 u93 93) u112 112),Z1329,Z1329⟩,⟨Z2310,(R (R Z6789 u16 16) u46 46),Z2310,Z2310⟩,⟨Z3495,(R Z7462 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z619,(R Z5101 u91 91),Z619,Z619⟩,⟨(R u1 Z1663 1),(R Z5801 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u119 119),Z6910,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3725,(R Z7659 u64 64),Z3725,Z3725⟩⟩,⟨⟨Z938,(R (R Z5270 u106 106) u112 112),Z938,Z938⟩,⟨(R u53 Z1877 53),(R (R Z6334 u16 16) u46 46),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2933 121),(R Z7132 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z3986 u78 78),(R Z7826 u64 64),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4190,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z5325 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,Z6430,Z1959,Z1959⟩,⟨(R u57 Z2953 57),(R Z7184 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4554 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R (R Z5487 u91 91) u109 109),Z1169,Z1169⟩,⟨Z2207,(R Z6706 u64 64),Z2207,Z2207⟩,⟨(R u120 Z3292 120),(R Z7391 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4824 u78 78) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u60 Z1398 60),(R Z5692 u112 112),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2413,(R Z6825 u46 46),Z2413,Z2413⟩,⟨Z3566,(R Z7511 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z744 79),Z5159,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),Z6002,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2728 53),(R Z6982 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3780,Z7702,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z5398 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1995,Z6498,Z1995,Z1995⟩,⟨(R u57 Z3014 57),(R Z7244 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z264,(R Z4654 u112 112),Z264,Z264⟩,⟨(R u120 Z1218 120),(R Z5531 u93 93),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2232,Z6737,Z2232,Z2232⟩,⟨Z3373,(R (R Z7419 u16 16) u46 46),Z3373,Z3373⟩⟩,⟨⟨Z517,(R (R Z4867 u78 78) u106 106),Z517,Z517⟩,⟨(R Z1472 u30 30),(R Z5733 u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6843 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3616,(R Z7584 u46 46),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5208 u91 91) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6136,Z1813,Z1813⟩,⟨(R u53 Z2763 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3841,(R (R Z7740 u30 30) u64 64),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4330 u91 91) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R Z5444 u91 91) u106 106),Z1107,Z1107⟩,⟨Z2032,(R Z6562 u30 30),Z2032,Z2032⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7287 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z330,(R Z4763 u78 78),Z330,Z330⟩,⟨(R Z1310 u30 30),(R (R Z5551 u93 93) u109 109),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u60 Z2254 60),Z6759,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3425,(R (R Z7446 u16 16) u30 30),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z580 68),(R Z5074 u93 93),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,(R (R Z5772 u106 106) u112 112),Z1566,Z1566⟩,⟨(R Z2609 u118 118),(R Z6874 u46 46),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3683,(R Z7642 u64 64),Z3683,Z3683⟩⟩,⟨⟨Z901,(R (R Z5228 u93 93) u112 112),Z901,Z901⟩,⟨(R u68 Z1848 68),Z6262,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2914 57),(R Z7103 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3878,(R Z7783 u46 46),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4382 u93 93) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1140,(R (R (R Z5465 u91 91) u106 106) u109 109),Z1140,Z1140⟩,⟨(R u121 Z2125 121),Z6634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3208 u118 118),(R Z7349 u46 46),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4802 u78 78) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1335,(R Z5576 u93 93),Z1335,Z1335⟩,⟨(R Z2320 u46 46),Z6795,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3503,(R Z7468 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z5107 u93 93) u109 109),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5821 u109 109) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,(R Z6934 u16 16),Z2666,Z2666⟩,⟨Z3733,(R Z7678 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z944,(R Z5277 u109 109),Z944,Z944⟩,⟨(R u117 Z1903 117),(R (R Z6346 u16 16) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2937 121),Z7139,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z3992 u78 78) u91 91),(R Z7843 u46 46),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4206,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5333 u93 93) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R Z6454 u30 30),Z1968,Z1968⟩,⟨(R u121 Z2979 121),(R Z7193 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4564 u106 106) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1179 u119 119),(R Z5494 u91 91),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z2216,(R Z6716 u16 16),Z2216,Z2216⟩,⟨Z3323,(R Z7398 u16 16),Z3323,Z3323⟩⟩,⟨⟨Z453,(R (R Z4849 u78 78) u106 106),Z453,Z453⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R Z5709 u106 106) u109 109),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u79 Z2445 79),(R Z6829 u30 30),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3577,(R Z7518 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z748 79),(R Z5166 u109 109),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1771,(R Z6016 u46 46),Z1771,Z1771⟩,⟨(R u53 Z2735 53),(R Z6995 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3787,(R Z7719 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4278,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5417,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,Z6513,Z2007,Z2007⟩,⟨(R u121 Z3039 121),(R Z7251 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z277,Z4692,Z277,Z277⟩,⟨Z1235,(R (R Z5535 u93 93) u112 112),Z1235,Z1235⟩,⟨Z2236,Z6743,Z2236,Z2236⟩,⟨Z3384,(R Z7425 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z526 79),(R Z4875 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1548 u93 93) u96 96),(R (R Z5753 u106 106) u109 109),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6851,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7592 u30 30),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R Z5213 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨(R u53 Z2820 53),(R Z7049 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3860,(R (R Z7753 u30 30) u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4344 u91 91) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1114,(R Z5448 u91 91),Z1114,Z1114⟩,⟨Z2060,(R Z6586 u46 46),Z2060,Z2060⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7297 u16 16) u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4773 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,(R Z5557 u93 93),Z1316,Z1316⟩,⟨(R u60 Z2261 60),(R Z6763 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3445,(R (R Z7450 u16 16) u30 30),Z3445,Z3445⟩⟩,⟨⟨(R u68 Z587 68),Z5087,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5778 u106 106),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2634,(R Z6878 u46 46),Z2634,Z2634⟩,⟨Z3707,(R Z7646 u30 30),Z3707,Z3707⟩⟩,⟨⟨Z913,(R Z5234 u93 93),Z913,Z913⟩,⟨(R u68 Z1857 68),(R Z6298 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2921 57),(R Z7117 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3882,(R Z7791 u46 46),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4396 u93 93) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R (R Z5471 u91 91) u106 106),Z1151,Z1151⟩,⟨Z2151,(R Z6658 u46 46),Z2151,Z2151⟩,⟨(R Z3233 u64 64),(R Z7356 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R Z5653 u106 106),Z1339,Z1339⟩,⟨(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R Z6805 u64 64),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112),(R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112)⟩,⟨Z3528,(R Z7474 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z732 79),(R Z5114 u93 93),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1706,(R Z5831 u109 109),Z1706,Z1706⟩,⟨(R u60 Z2681 60),(R Z6941 u16 16),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3739,(R Z7686 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R Z967 u91 91),(R Z5291 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1919 u109 109),(R Z6362 u30 30),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2941 121),(R Z7144 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4048 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R Z5316 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),Z6394,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2946,(R Z7159 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z172 68),(R Z4416 u93 93),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1157,(R Z5476 u91 91),Z1157,Z1157⟩,⟨Z2189,Z6682,Z2189,Z2189⟩,⟨Z3244,(R Z7366 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4814 u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1349,(R Z5667 u106 106),Z1349,Z1349⟩,⟨Z2402,(R Z6817 u64 64),Z2402,Z2402⟩,⟨Z3538,(R (R Z7483 u16 16) u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z737 79),(R Z5140 u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1735,Z5856,Z1735,Z1735⟩,⟨(R u120 Z2705 120),(R Z6961 u30 30),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3760,(R Z7692 u30 30),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4226 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u118 118),Z6473,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7214 u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z228,(R Z4582 u106 106),Z228,Z228⟩,⟨(R u32 Z1184 32),(R Z5508 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2222,Z6726,Z2222,Z2222⟩,⟨Z3341,(R (R Z7407 u16 16) u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z487 u78 78),(R Z4854 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5718 u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6836,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3593,Z7558,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z753 79),(R Z5177 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1790,Z6070,Z1790,Z1790⟩,⟨(R u117 Z2751 117),(R Z7008 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,(R Z7728 u46 46),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4294,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1097 u30 30),(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2021,(R Z6531 u64 64),Z2021,Z2021⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7261 u46 46),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4730,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1254 57),(R (R Z5542 u93 93) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2241,Z6750,Z2241,Z2241⟩,⟨Z3413,(R (R Z7433 u16 16) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z554 4),(R Z5059 u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1554 32),(R (R (R Z5761 u106 106) u109 109) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2582,(R Z6859 u46 46),Z2582,Z2582⟩,⟨Z3644,(R Z7622 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z885,(R Z5220 u91 91),Z885,Z885⟩,⟨(R u4 Z1828 4),Z6206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2904 120),(R (R Z7072 u16 16) u30 30),(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨Z3866,(R Z7760 u30 30),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4362 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1126 u118 118),(R Z5455 u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2078 u112 112),Z6606,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7328 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4785 u78 78) u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R (R Z5564 u93 93) u109 109),Z1325,Z1325⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6784 u16 16),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3489,(R (R Z7457 u16 16) u46 46),Z3489,Z3489⟩⟩,⟨⟨Z599,(R (R Z5095 u91 91) u112 112),Z599,Z599⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5795 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2649,(R Z6897 u46 46),Z2649,Z2649⟩,⟨Z3719,(R (R Z7651 u30 30) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z926,Z5267,Z926,Z926⟩,⟨(R u68 Z1864 68),(R Z6322 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2930 121),(R Z7127 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z3935 u106 106),(R Z7808 u46 46),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4134 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),(R (R Z5320 u91 91) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,Z6418,Z1954,Z1954⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7167 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4514 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1163,(R (R Z5482 u91 91) u109 109),Z1163,Z1163⟩,⟨Z2195,(R (R Z6698 u46 46) u64 64),Z2195,Z2195⟩,⟨(R Z3259 u119 119),(R Z7384 u46 46),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5680 u109 109) u112 112),Z1394,Z1394⟩,⟨Z2407,Z6821,Z2407,Z2407⟩,⟨Z3547,(R (R Z7488 u16 16) u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z741 79),(R Z5155 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1744,(R Z5990 u30 30),Z1744,Z1744⟩,⟨(R u53 Z2724 53),Z6976,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3775,(R (R Z7696 u30 30) u64 64),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4250,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),Z5389,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1985,(R Z6492 u64 64),Z1985,Z1985⟩,⟨(R u57 Z3011 57),(R Z7228 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z249,Z4619,Z249,Z249⟩,⟨(R Z1205 u56 56),(R (R Z5525 u93 93) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2226,Z6731,Z2226,Z2226⟩,⟨Z3355,(R Z7412 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z493,(R (R (R Z4861 u78 78) u106 106) u112 112),Z493,Z493⟩,⟨(R Z1469 u30 30),(R (R Z5725 u109 109) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6840 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R Z7574 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z757 79),Z5185,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1803,(R Z6110 u16 16),Z1803,Z1803⟩,⟨(R u53 Z2760 53),(R Z7026 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3835,(R Z7736 u30 30),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4322 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,(R (R Z5429 u91 91) u93 93),Z1103,Z1103⟩,⟨(R Z2028 u119 119),(R Z6550 u30 30),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7277 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4759 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1288,(R (R Z5546 u93 93) u106 106),Z1288,Z1288⟩,⟨Z2247,(R Z6754 u30 30),Z2247,Z2247⟩,⟨Z3420,(R (R Z7443 u16 16) u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z566 4),Z5067,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1560 32),(R (R Z5767 u106 106) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2602,Z6869,Z2602,Z2602⟩,⟨Z3671,(R Z7631 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z895,(R (R Z5225 u93 93) u106 106),Z895,Z895⟩,⟨(R u4 Z1836 4),Z6226,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),(R (R Z7078 u16 16) u46 46),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩,⟨Z3875,(R (R Z7767 u30 30) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4367 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R Z5462 u91 91),Z1134,Z1134⟩,⟨(R u57 Z2095 57),Z6622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3200,(R Z7343 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z372 68),(R Z4794 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,(R (R Z5570 u93 93) u112 112),Z1330,Z1330⟩,⟨(R Z2316 u46 46),(R Z6791 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3496,(R Z7463 u16 16),Z3496,Z3496⟩⟩,⟨⟨(R Z620 u15 15),(R Z5103 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1674 1),Z5816,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2662 u119 119),(R Z6913 u46 46),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3726,(R Z7666 u64 64),Z3726,Z3726⟩⟩,⟨⟨Z940,(R Z5271 u106 106),Z940,Z940⟩,⟨(R u53 Z1879 53),(R (R Z6336 u16 16) u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2934 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3987 u78 78),(R Z7827 u46 46),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4194 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R Z5326 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,Z6442,Z1961,Z1961⟩,⟨(R u57 Z2954 57),(R Z7190 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4561 u106 106) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R (R Z5489 u91 91) u112 112),Z1172,Z1172⟩,⟨Z2210,(R Z6708 u64 64),Z2210,Z2210⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7392 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z436,(R (R Z4825 u78 78) u93 93),Z436,Z436⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5701,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2415,Z6826,Z2415,Z2415⟩,⟨Z3572,(R Z7512 u30 30),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z745 79),Z5160,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u106 106),Z6006,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2729 53),(R Z6988 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3782,(R Z7704 u64 64),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4270,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z5401 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,Z6502,Z1998,Z1998⟩,⟨(R u57 Z3015 57),(R Z7247 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z270,Z4674,Z270,Z270⟩,⟨(R u120 Z1221 120),(R (R Z5532 u93 93) u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2233,(R Z6738 u30 30),Z2233,Z2233⟩,⟨Z3375,(R (R Z7422 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4868 u78 78) u109 109),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1473,(R Z5736 u112 112),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6844 u30 30) u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3619,(R Z7587 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),(R Z5210 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6138,Z1814,Z1814⟩,⟨(R u53 Z2817 53),(R Z7035 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3854,(R (R Z7747 u30 30) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4334 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,(R Z5445 u91 91),Z1108,Z1108⟩,⟨Z2052,(R (R Z6568 u30 30) u64 64),Z2052,Z2052⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7289 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z334,(R Z4767 u78 78),Z334,Z334⟩,⟨(R Z1311 u30 30),(R (R Z5552 u93 93) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u60 Z2256 60),(R Z6760 u46 46),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3427,(R (R Z7447 u16 16) u30 30),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z581 68),(R Z5078 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R (R Z5773 u106 106) u112 112),Z1568,Z1568⟩,⟨(R Z2611 u118 118),Z6875,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3689,(R Z7643 u30 30),Z3689,Z3689⟩⟩,⟨⟨Z905,(R Z5229 u93 93),Z905,Z905⟩,⟨(R u68 Z1851 68),(R Z6278 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2917 57),(R Z7106 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3879,(R Z7787 u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4386 u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1146,Z1146⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6638 u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R Z3209 u118 118),Z7350,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,(R Z5579 u93 93),Z1336,Z1336⟩,⟨Z2321,Z6801,Z2321,Z2321⟩,⟨Z3505,(R Z7469 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z5108 u93 93) u112 112),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z5822 u109 109) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2668 60),(R (R Z6936 u16 16) u30 30),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3735,(R Z7681 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z956,(R Z5278 u112 112),Z956,Z956⟩,⟨(R u117 Z1907 117),(R (R Z6348 u16 16) u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2938 121),Z7140,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z3994 u78 78) u93 93),(R Z7844 u46 46),(R (R Z3994 u78 78) u93 93),(R (R Z3994 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4210,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R Z5338 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1971 u118 118),(R Z6456 u30 30),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2981 121),(R Z7196 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4566 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1180 u119 119),(R Z5497 u91 91),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,⟨Z3325,(R Z7399 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4850 u78 78),Z459,Z459⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R Z5710 u106 106) u112 112),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u79 Z2446 79),Z6830,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3578,(R Z7521 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z749 79),(R Z5167 u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1782,Z6022,Z1782,Z1782⟩,⟨(R u53 Z2736 53),(R Z6996 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3789,(R Z7722 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4282 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u93 93),(R (R Z5419 u91 91) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2008,(R Z6518 u46 46),Z2008,Z2008⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7252 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z279 u78 78),Z4702,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5536 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z6744 u46 46),Z2237,Z2237⟩,⟨Z3385,(R Z7427 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z532 79),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R Z5754 u106 106) u112 112),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2560,(R Z6852 u46 46),Z2560,Z2560⟩,⟨Z3635,(R (R Z7593 u30 30) u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5214 u91 91) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R Z6166 u64 64),Z1818,Z1818⟩,⟨(R u53 Z2821 53),(R Z7052 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3861,(R Z7754 u30 30),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4346 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R Z5449 u91 91),Z1116,Z1116⟩,⟨(R u120 Z2062 120),(R Z6588 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3158,(R Z7298 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4774 u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R Z5558 u93 93),Z1317,Z1317⟩,⟨Z2264,(R Z6775 u46 46),Z2264,Z2264⟩,⟨Z3446,(R (R Z7451 u16 16) u30 30),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5088 u91 91) u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),(R Z5781 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,(R Z6879 u46 46),Z2635,Z2635⟩,⟨Z3708,(R Z7647 u30 30),Z3708,Z3708⟩⟩,⟨⟨Z914,(R Z5248 u106 106),Z914,Z914⟩,⟨(R u68 Z1859 68),(R Z6306 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2922 57),(R Z7118 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3883,(R (R Z7793 u46 46) u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4398 u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R (R Z5472 u91 91) u106 106),Z1153,Z1153⟩,⟨(R Z2157 u46 46),Z6662,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7357 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4807 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,(R Z5663 u106 106),Z1340,Z1340⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6806,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3530,(R (R Z7475 u16 16) u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u79 Z733 79),Z5129,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1712,(R Z5837 u109 109),Z1712,Z1712⟩,⟨(R Z2689 u56 56),(R (R Z6942 u16 16) u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3741,(R Z7687 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R Z968 u91 91),(R Z5296 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z6370,Z1924,Z1924⟩,⟨(R u121 Z2942 121),(R Z7148 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4122,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R (R Z5317 u91 91) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R Z6398 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7162 u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4418 u93 93),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R Z5479 u91 91),Z1158,Z1158⟩,⟨Z2190,(R Z6686 u64 64),Z2190,Z2190⟩,⟨Z3247,(R Z7369 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4815 u78 78) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5670 u106 106),Z1358,Z1358⟩,⟨Z2403,Z6818,Z2403,Z2403⟩,⟨Z3539,(R (R Z7484 u16 16) u46 46),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z738 79),Z5142,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1736,Z5868,Z1736,Z1736⟩,⟨(R Z2716 u124 124),(R Z6967 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3761,(R (R Z7693 u30 30) u46 46),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z5375 u106 106) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R Z6478 u46 46),Z1977,Z1977⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7217 u30 30),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z236,(R Z4586 u106 106),Z236,Z236⟩,⟨(R u32 Z1187 32),(R (R Z5522 u93 93) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2223,(R Z6727 u46 46),Z2223,Z2223⟩,⟨Z3351,(R Z7409 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4858 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5719,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6837,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3594,(R Z7560 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z754 79),Z5178,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1796,(R Z6086 u46 46),Z1796,Z1796⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R Z7015 u64 64),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩,⟨Z3823,(R (R Z7729 u46 46) u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4306,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z5424 u91 91) u93 93) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2024 u119 119),(R Z6534 u30 30),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7264 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z304,(R (R Z4753 u78 78) u91 91),Z304,Z304⟩,⟨(R u121 Z1270 121),(R (R (R Z5543 u93 93) u106 106) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,⟨Z3415,(R (R Z7434 u16 16) u30 30),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z555 4),(R Z5063 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1555 32),(R (R Z5762 u106 106) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2585,(R Z6862 u64 64),Z2585,Z2585⟩,⟨Z3645,(R Z7623 u46 46),Z3645,Z3645⟩⟩,⟨⟨Z887,(R Z5221 u91 91),Z887,Z887⟩,⟨(R u4 Z1831 4),Z6214,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2905 120),(R Z7073 u16 16),(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨Z3868,(R (R Z7762 u30 30) u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4363 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1127 u118 118),(R (R Z5456 u91 91) u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,Z6610,Z2083,Z2083⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7333 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4789 u78 78) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R (R Z5565 u93 93) u109 109),Z1326,Z1326⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6786 u16 16),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3491,(R Z7458 u16 16),Z3491,Z3491⟩⟩,⟨⟨Z609,(R Z5096 u91 91),Z609,Z609⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5797 u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2659,(R Z6900 u64 64),Z2659,Z2659⟩,⟨Z3721,Z7655,Z3721,Z3721⟩⟩,⟨⟨Z932,(R Z5268 u106 106),Z932,Z932⟩,⟨Z1871,(R Z6326 u16 16),Z1871,Z1871⟩,⟨(R u121 Z2931 121),(R Z7128 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z3980 u78 78),(R Z7811 u64 64),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4166,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5321 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1955,Z6422,Z1955,Z1955⟩,⟨(R u57 Z2951 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z186 1),Z4518,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1166,(R (R Z5483 u91 91) u109 109),Z1166,Z1166⟩,⟨Z2196,(R (R Z6700 u46 46) u64 64),Z2196,Z2196⟩,⟨(R Z3261 u119 119),(R Z7387 u64 64),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4819 u78 78) u93 93) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),(R Z5686 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2409,Z6822,Z2409,Z2409⟩,⟨Z3550,(R Z7502 u30 30),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z742 79),(R Z5156 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1760 u106 106),Z5996,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2725 53),(R Z6978 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3776,Z7700,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4254 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z5390 u109 109) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,(R Z6493 u30 30),Z1986,Z1986⟩,⟨(R u57 Z3012 57),(R Z7237 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z250,(R Z4629 u109 109),Z250,Z250⟩,⟨(R u120 Z1212 120),(R Z5527 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2228,Z6734,Z2228,Z2228⟩,⟨Z3357,(R (R Z7413 u16 16) u30 30),Z3357,Z3357⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4862 u78 78) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1470 u30 30),(R Z5730 u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6841 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3614,(R Z7577 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5193 u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1805,Z6114,Z1805,Z1805⟩,⟨(R u53 Z2761 53),(R Z7030 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3837,(R (R Z7737 u30 30) u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4326 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,(R (R Z5430 u91 91) u93 93),Z1104,Z1104⟩,⟨(R Z2029 u119 119),(R (R Z6554 u30 30) u46 46),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7282 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4760 u78 78) u109 109),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1291,(R (R Z5549 u93 93) u106 106),Z1291,Z1291⟩,⟨(R u60 Z2248 60),Z6755,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3422,(R (R Z7444 u16 16) u30 30),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z574 68),Z5071,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1562 32),(R (R Z5768 u106 106) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2607 u118 118),(R Z6870 u46 46),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3675,(R Z7633 u30 30),Z3675,Z3675⟩⟩,⟨⟨Z897,(R Z5226 u93 93),Z897,Z897⟩,⟨(R u4 Z1837 4),(R Z6234 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),(R (R Z7081 u16 16) u64 64),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩,⟨Z3876,(R (R Z7768 u30 30) u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4374 u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R Z5463 u91 91),Z1135,Z1135⟩,⟨(R u57 Z2102 57),(R Z6626 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3205 u118 118),Z7344,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,(R (R Z5571 u93 93) u112 112),Z1331,Z1331⟩,⟨(R Z2318 u46 46),(R (R Z6792 u16 16) u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3498,(R (R Z7464 u16 16) u46 46),Z3498,Z3498⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z5105 u93 93) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1689 65),(R (R Z5817 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2663,(R Z6916 u64 64),Z2663,Z2663⟩,⟨Z3729,(R Z7672 u64 64),Z3729,Z3729⟩⟩,⟨⟨Z941,(R Z5275 u106 106),Z941,Z941⟩,⟨(R u53 Z1885 53),(R Z6338 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2935 121),(R Z7134 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z3988 u78 78),(R Z7836 u64 64),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4196 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z5331 u93 93),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z6446 u64 64),Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R Z7191 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4562 u106 106) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1177 u119 119),(R (R Z5492 u91 91) u112 112),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2212,(R Z6710 u64 64),Z2212,Z2212⟩,⟨Z3317,(R (R Z7394 u46 46) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z440,(R (R Z4839 u78 78) u106 106),Z440,Z440⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5707,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2418,Z6827,Z2418,Z2418⟩,⟨Z3574,Z7513,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z746 79),Z5163,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1764 u106 106),Z6010,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2731 53),(R Z6991 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3784,Z7707,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4274 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R Z5402 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2004,Z6506,Z2004,Z2004⟩,⟨(R u121 Z3036 121),(R Z7248 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4686,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u120 Z1224 120),(R Z5533 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2234,Z6739,Z2234,Z2234⟩,⟨Z3376,(R Z7423 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z520 79),(R (R Z4869 u78 78) u112 112),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1544,(R Z5737 u112 112),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6845 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7588 u30 30),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),(R Z5211 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,(R Z6154 u46 46),Z1815,Z1815⟩,⟨(R u53 Z2818 53),(R Z7036 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3858,(R Z7749 u30 30),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4338 u91 91) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,(R (R Z5446 u91 91) u109 109),Z1110,Z1110⟩,⟨(R Z2053 u56 56),Z6570,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7291 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4769 u78 78) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1312,(R Z5553 u93 93),Z1312,Z1312⟩,⟨(R u60 Z2258 60),Z6761,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3428,(R (R Z7448 u16 16) u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z583 68),(R Z5080 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,(R Z5774 u106 106),Z1571,Z1571⟩,⟨Z2613,Z6876,Z2613,Z2613⟩,⟨Z3690,(R Z7644 u30 30),Z3690,Z3690⟩⟩,⟨⟨Z908,(R Z5230 u93 93),Z908,Z908⟩,⟨(R u68 Z1853 68),(R Z6280 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2918 57),(R Z7108 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3880,Z7788,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4390 u93 93) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1147,(R (R Z5467 u91 91) u106 106),Z1147,Z1147⟩,⟨Z2138,Z6642,Z2138,Z2138⟩,⟨Z3211,(R Z7352 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z387,(R (R Z4804 u78 78) u91 91),Z387,Z387⟩,⟨Z1337,(R Z5580 u93 93),Z1337,Z1337⟩,⟨(R (R (R Z2395 u106 106) u109 109) u112 112),(R Z6802 u46 46),(R (R (R Z2395 u106 106) u109 109) u112 112),(R (R (R Z2395 u106 106) u109 109) u112 112)⟩,⟨Z3506,(R (R Z7470 u16 16) u46 46),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5109 u93 93),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5823 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z6937 u16 16),Z2669,Z2669⟩,⟨Z3737,(R Z7682 u46 46),Z3737,Z3737⟩⟩,⟨⟨(R Z964 u91 91),Z5284,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),Z6350,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2939 121),(R Z7141 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R (R Z3996 u78 78) u93 93),(R (R Z7845 u46 46) u64 64),(R (R Z3996 u78 78) u93 93),(R (R Z3996 u78 78) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4214 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R Z5339 u93 93),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1973 u118 118),Z6462,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7197 u16 16),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4567 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1181 u119 119),(R Z5498 u91 91),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2219,Z6720,Z2219,Z2219⟩,⟨Z3331,(R Z7400 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z461,(R (R Z4851 u78 78) u109 109),Z461,Z461⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5711 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u79 Z2447 79),Z6831,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3579,(R (R Z7530 u30 30) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z750 79),(R Z5170 u109 109),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,(R Z6026 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2747 117),(R (R Z6997 u30 30) u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3797,(R Z7723 u46 46),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4285 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R (R Z5420 u91 91) u93 93),Z1076,Z1076⟩,⟨Z2010,Z6526,Z2010,Z2010⟩,⟨(R u60 Z3060 60),(R (R Z7253 u30 30) u46 46),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z280 u78 78),Z4705,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),(R Z5537 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6745,Z2238,Z2238⟩,⟨Z3386,(R Z7428 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4882 u78 78) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z5755 u106 106),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2575,Z6853,Z2575,Z2575⟩,⟨Z3637,(R (R Z7596 u30 30) u64 64),Z3637,Z3637⟩⟩,⟨⟨Z859,(R (R Z5215 u91 91) u112 112),Z859,Z859⟩,⟨(R u4 Z1822 4),(R Z6174 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2822 53),(R Z7053 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3862,(R (R Z7755 u30 30) u46 46),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4350 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,(R Z5452 u91 91),Z1119,Z1119⟩,⟨(R u120 Z2066 120),Z6594,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7302 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4775 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R (R (R Z5559 u93 93) u109 109) u112 112),Z1319,Z1319⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6780 u16 16),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3454,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z590 68),(R Z5090 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5782 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2639,(R (R Z6880 u46 46) u64 64),Z2639,Z2639⟩,⟨Z3710,(R (R Z7648 u30 30) u46 46),Z3710,Z3710⟩⟩,⟨⟨Z915,Z5259,Z915,Z915⟩,⟨(R u68 Z1860 68),(R (R Z6310 u16 16) u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2927 57),Z7119,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3884,(R Z7795 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4401 u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1154,(R (R Z5473 u91 91) u109 109),Z1154,Z1154⟩,⟨(R Z2159 u46 46),Z6666,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3235 u64 64),(R (R Z7358 u30 30) u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4808 u78 78) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1344,(R (R Z5664 u106 106) u109 109),Z1344,Z1344⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6808 u30 30),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3531,(R (R Z7478 u16 16) u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z734 79),(R Z5130 u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1720,(R Z5842 u112 112),Z1720,Z1720⟩,⟨(R u120 Z2693 120),(R (R Z6945 u16 16) u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3756,(R Z7688 u30 30),Z3756,Z3756⟩⟩,⟨⟨(R Z969 u91 91),(R Z5297 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z6374,Z1937,Z1937⟩,⟨(R u121 Z2943 121),(R Z7151 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4029 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31804 ok31804)
