import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 8560081975002093977638) (lf 90117)) (node (lf 11476967587) (lf 1135020364855738446) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 8855446073854818779212) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229124) (lf 140749300326448) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3227975) (lf 120959433932868) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 139646903238776) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 139653412798566) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958115) (lf 1022439175163199568) (lf 1958115) (lf 1958115))) (node (node (lf 3422773267) (lf 3441009) (lf 3422773267) (lf 3422773267)) (node (lf 3959840803) (lf 9372080991117006307372) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 124807187365900) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 990906276760911886) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805797013) (lf 927840484519739399) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 8855355991966666555450) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1576329145255452750) (lf 1022405086678351898) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 25502392428) (lf 1153025968546758682) (lf 25502392428) (lf 25502392428)))) (node (node (node (lf 1335443) (lf 3277089) (lf 855787295105073200) (lf 1335443)) (node (lf 125906229436579) (lf 1106040) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 9372081008709192351820) (lf 5973352521) (lf 5973352521)) (node (lf 8781695141208057757862) (lf 120958628094008) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155085) (lf 3342673) (lf 990900782423916606) (lf 1155085)) (node (lf 130304007577765) (lf 9371756731943835041836) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 9371972930014716657754) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 140752723886174) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147957909) (lf 3506553) (lf 12147957909) (lf 12147957909)) (node (lf 1387139475112755220) (lf 8412634130898297126964) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 186922882973716) (lf 1022408384407977998) (lf 186922882973716) (lf 186922882973716)) (node (lf 2023669) (lf 7969714097152671875092) (lf 2023669) (lf 2023669))) (node (node (lf 12684796045) (lf 1144013269854748677) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 131953878499386) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1022407286104293408) (lf 53332287299617) (lf 53332287299617)) (node (lf 115457101795695841518534718) (lf 846777895753285664) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3522861) (lf 1153049059767681072) (lf 319495)) (node (lf 3288670247) (lf 1144034160575987719) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 8486529207877977800782) (lf 6107537483) (lf 6107537483)) (node (lf 66528037642313) (lf 15235514556) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171595) (lf 3490139) (lf 1153040265016705092) (lf 1171595)) (node (lf 12819243175) (lf 918828890037256236) (lf 12819243175) (lf 12819243175)) (node (lf 8781587041621250719886) (lf 1144037459111116896) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 1153030365653811212) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 3506559) (lf 10268893333) (lf 10268893333)) (node (lf 4228325415) (lf 138550545711156) (lf 4228325415) (lf 4228325415)) (node (lf 1794139) (lf 1022407285298987028) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 1153030366190682132) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966595735) (lf 102263507845178) (lf 14966595735) (lf 14966595735)) (node (lf 175926021652512) (lf 8486529196882861523002) (lf 175926021652512) (lf 175926021652512)) (node (lf 123709890961569) (lf 1022408385884373028) (lf 123709890961569) (lf 123709890961569)) (node (lf 1157564759124345056) (lf 7969849211738563002400) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598057) (lf 3506491) (lf 990899682509619256) (lf 598057)) (node (lf 12416589993) (lf 1135032458745249799) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 138553095848026) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 140752723623998) (lf 909421) (lf 909421))) (node (node (lf 10805715087) (lf 3539301) (lf 1153040265822011472) (lf 10805715087)) (node (lf 3288702993) (lf 8265123224305089069100) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461298454544) (lf 1135039055815180400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 7674638246268285353998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270064576834265106) (lf 1008900883591462956) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8120639529) (lf 9298185932829023305780) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977997) (lf 1022401787874983958) (lf 123709890977997) (lf 123709890977997)) (node (lf 13872496543862660726840) (lf 140750106050582) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 999903581619568790) (lf 112159246712908) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5167980613) (lf 9298086866831360507980) (lf 5167980613) (lf 5167980613)) (node (lf 811043) (lf 1022421580158320678) (lf 811043) (lf 811043)) (node (lf 3293449) (lf 1153018272636338212) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 1153022670817132582) (lf 548875)) (node (lf 8338730055520019054755) (lf 14630838362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 8486529206778466173004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 103366441852984) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2885787659) (lf 3375437) (lf 120960239239248) (lf 2885787659)) (node (lf 26941055082509) (lf 1144052852743716988) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 16912449656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 140751448006736) (lf 1859755) (lf 1859755))) (node (node (lf 14161191059) (lf 3539313) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 8043618184630142189620) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609772716176) (lf 1022431474018287628) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 1153040261392826382) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094669) (lf 981883680853491717) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150619963546) (lf 113262180548666) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202833862863) (lf 828747000475746330) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224653501) (lf 1153043560733065242) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1089541) (lf 3227941) (lf 7969849220534656024624) (lf 1089541)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 131955220676686) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 140749837393976) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017446539126980612) (lf 3473749) (lf 1153035866567475262) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 8043618180232095678508) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 9298239996915272777818) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980517101) (lf 6493974566855176880140) (lf 16980517101) (lf 16980517101))) (node (node (lf 83573018345606) (lf 3375485) (lf 83573018345606) (lf 83573018345606)) (node (lf 103916265447573) (lf 8043708256622689763380) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288969) (lf 124807187382286) (lf 6510288969) (lf 6510288969)) (node (lf 2007219) (lf 7231862348601457147924) (lf 2007219) (lf 2007219))) (node (node (lf 846764701211852940) (lf 918836587491065914) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 8265123232001670463546) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 1022418281220735008) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 9445881521099734106334) (lf 7969822190140798730272) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1368199) (lf 3391797) (lf 936852088934760504) (lf 1368199)) (node (lf 3825541157) (lf 1135030260460388448) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1035941172046774350) (lf 6107521091) (lf 6107521091)) (node (lf 108807751488355205353373736) (lf 127558584074344) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1187857) (lf 3342687) (lf 8560226107782356140102) (lf 1187857)) (node (lf 16040583345) (lf 8265069181109560524844) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 9371981942711529554020) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 140752253452300) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805780629) (lf 810742499852582956) (lf 10805780629) (lf 10805780629)) (node (lf 4228177943) (lf 8486484157588052852788) (lf 4228177943) (lf 4228177943)) (node (lf 12765696389844702937114) (lf 1022418280415428628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8121147495) (lf 8191327227616722354196) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111055) (lf 1144016568389681157) (lf 10403111055) (lf 10403111055)) (node (lf 1597507) (lf 9371972912422530613306) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 1022421580024102948) (lf 141302345441489) (lf 141302345441489)) (node (lf 3187075) (lf 1153029267484344352) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384583) (lf 3408193) (lf 990906279579484216) (lf 1384583)) (node (lf 3020251171) (lf 1080990363466727526) (lf 3020251171) (lf 3020251171)) (node (lf 12249124497688531386436) (lf 131956428636256) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 124809335308356) (lf 909411) (lf 909411))) (node (node (lf 11879456909) (lf 3178857) (lf 1153049061915164752) (lf 11879456909)) (node (lf 11879686313) (lf 981879284820557868) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595533) (lf 16845865059) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488242360368) (lf 990893082621181966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1532059) (lf 1080958476085460999) (lf 1532059) (lf 1532059)) (node (lf 12416614568) (lf 9298194940028278063156) (lf 12416614568) (lf 12416614568)) (node (lf 14832853197) (lf 1022413882503069718) (lf 14832853197) (lf 14832853197)) (node (lf 1007707) (lf 1153029266813255702) (lf 1007707) (lf 1007707))) (node (node (lf 1318945) (lf 1144026464598868044) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 125358016593996) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 1022435873809694758) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 8560118002699601379364) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 1153030367398641702) (lf 1204357)) (node (lf 55528357437477) (lf 15435874309) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8855473095452583051340) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 1022424879901212728) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3490125) (lf 999917877149286488) (lf 10403029131)) (node (lf 97318390292645) (lf 7527082324569524437036) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 8486511200076538052698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 140752723837016) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3473779) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8855274923874838855732) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1044959917515800588) (lf 14698569923) (lf 14698569923)) (node (lf 1007735) (lf 1153049057485979662) (lf 1007735) (lf 1007735))) (node (node (lf 14832328845) (lf 1026919680013271092) (lf 14832328845) (lf 14832328845)) (node (lf 12685107381) (lf 8855364999165921312826) (lf 12685107381) (lf 12685107381)) (node (lf 14967070927) (lf 1022421579353014298) (lf 14967070927) (lf 14967070927)) (node (lf 9445872513900345000124) (lf 7305658338692754096160) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 565253) (lf 3162407) (lf 7969885249331675054128) (lf 565253)) (node (lf 8412526040113757855876) (lf 1080983764853276679) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 8412697195586731589710) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243881) (lf 124807724630084) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11611021453) (lf 3211609) (lf 999920076306759742) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 8855274919476792344620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 9372081016405773746266) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 1153009474932572172) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 3473789) (lf 3825410071) (lf 3825410071)) (node (lf 134702859460773) (lf 8855364995867386429492) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 1022435872199081998) (lf 8120901657) (lf 8120901657)) (node (lf 2023603) (lf 7969822183543728963604) (lf 2023603) (lf 2023603))) (node (node (lf 990895282450497676) (lf 12483338298) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325179) (lf 981886981401952314) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 1022424878290599968) (lf 123710025212065) (lf 123710025212065)) (node (lf 9408965512754617893054) (lf 1153022670414479392) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335879) (lf 3359031) (lf 140750106329144) (lf 335879)) (node (lf 7046897705) (lf 1035953267547095140) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 1135020364117508174) (lf 14698520779) (lf 14698520779)) (node (lf 132506789388489) (lf 17181925564) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957263) (lf 3473761) (lf 1153040265150922822) (lf 5435957263)) (node (lf 1071961176731369638) (lf 119858310889516) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192783) (lf 1135032458745413732) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 1153003977508569102) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 837764097751072812) (lf 14563942553) (lf 14563942553)) (node (lf 11437512784544570687510) (lf 9371927873127721943092) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 122610379350219) (lf 1022425976996937748) (lf 122610379350219) (lf 122610379350219)) (node (lf 974951) (lf 6789122477532624715798) (lf 974951) (lf 974951))) (node (node (lf 14966546575) (lf 927853682484691020) (lf 14966546575) (lf 14966546575)) (node (lf 13624713411) (lf 9372026955618059157562) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 1022435873675477028) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3416479) (lf 1153040262600785952) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 3359043) (lf 8191327247407931654200) (lf 1384581)) (node (lf 1417387) (lf 1144040757645852679) (lf 1417387) (lf 1417387)) (node (lf 114912724082885) (lf 126459138850916) (lf 114912724082885) (lf 114912724082885)) (node (lf 811051) (lf 1022435875957178438) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3342697) (lf 140752388325470) (lf 14027202705)) (node (lf 16174686353) (lf 9298167914032467279916) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 1022401787203895308) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363537) (lf 1153025967741452302) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12550627467) (lf 1135001673158066220) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 1135006070466347060) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980386013) (lf 1022424877619511318) (lf 16980386013) (lf 16980386013)) (node (lf 2056411) (lf 140752253534230) (lf 2056411) (lf 2056411))) (node (node (lf 1319065) (lf 1008919575289135182) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 138552156323916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 1022418282294476848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211535) (lf 120958896865316) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3277083) (lf 7969822198936891752496) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 16107233392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9298239989218691383372) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 1022435875017654328) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624270987) (lf 3178833) (lf 17181671612) (lf 13624270987)) (node (lf 95119232770189) (lf 8412526040109193527340) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 8486529214475047567450) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 17181671523) (lf 7584194605) (lf 7584194605))) (node (node (lf 3556941843) (lf 3408249) (lf 3556941843) (lf 3556941843)) (node (lf 31339638464533) (lf 7600977391653600460852) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973368853) (lf 1022399588314824718) (lf 5973368853) (lf 5973368853)) (node (lf 811091) (lf 1153003977911222292) (lf 811091) (lf 811091))) (node (node (lf 14832378005) (lf 98964972961844) (lf 14832378005) (lf 14832378005)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 1022435873004388378) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 7674638256163890004000) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3375405) (lf 1153040263674527792) (lf 1613957)) (node (lf 15503515811) (lf 1135026961187028997) (lf 15503515811) (lf 15503515811)) (node (lf 15638143177) (lf 9371927887421373104206) (lf 15638143177) (lf 15638143177)) (node (lf 62129454227529) (lf 124808529936464) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3359067) (lf 1153030369411907652) (lf 1171471)) (node (lf 8707709976289488437388) (lf 7600977387255553949740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439694991) (lf 8855473106447699329120) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906480301) (lf 1153022669072302092) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 3383707) (lf 5972893717) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 123157382692916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034163352) (lf 140752723230734) (lf 15034163352) (lf 15034163352)) (node (lf 1859763) (lf 140750106034196) (lf 1859763) (lf 1859763))) (node (node (lf 12819112091) (lf 1026922978548154426) (lf 12819112091) (lf 12819112091)) (node (lf 4228325409) (lf 8855446063959214129210) (lf 4228325409) (lf 4228325409)) (node (lf 123710025113761) (lf 124809335013408) (lf 123710025113761) (lf 123710025113761)) (node (lf 141304224686305) (lf 120958896832544) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 335889) (lf 3359035) (lf 990896383974686776) (lf 335889)) (node (lf 15637749927) (lf 125352379449351) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 125358956118106) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 972881979761164350) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3391845) (lf 1153049061244076102) (lf 3288604689)) (node (lf 1071961176328683662) (lf 131952938975276) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843418129) (lf 9372026979807314968678) (lf 62127843418129) (lf 62127843418129)) (node (lf 2089199) (lf 7674566188674247294990) (lf 2089199) (lf 2089199))) (node (node (lf 50031738707987) (lf 11543814188) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825639465) (lf 9371954894725486215220) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 1022439171136667668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66527500640313) (lf 1153018271696814102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14966841495) (lf 1035940073407561804) (lf 14966841495) (lf 14966841495)) (node (lf 14161633475) (lf 113263388508236) (lf 14161633475) (lf 14161633475)) (node (lf 9445746396616225063072) (lf 1022413883576811558) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178761) (lf 6789194542823244169252) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646737) (lf 3227973) (lf 140752253812792) (lf 1646737)) (node (lf 1400995) (lf 1144046255204073479) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 139653278580836) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 140752723689542) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 3539307) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 9371981911925203976236) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 1022413881831981068) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 1153029266276384782) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14698111123) (lf 837768495663366196) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957909034) (lf 112162668904506) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034767) (lf 124809334931478) (lf 53332690034767) (lf 53332690034767)) (node (lf 208915598884972) (lf 846777895350632474) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 15100813465) (lf 1080977169327194190) (lf 15100813465) (lf 15100813465)) (node (lf 12027628456416746422278) (lf 8855419052257054507084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132933) (lf 1022431476434206768) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326223) (lf 1153035864822644772) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 1153018272770555942) (lf 90119)) (node (lf 12013838499) (lf 1144027563506122757) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1008918474770874444) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074085041039229092) (lf 140752723509296) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3260743) (lf 140750643232836) (lf 1138699)) (node (lf 1417261) (lf 139646433427463) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 16107110512) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 1044959922079203408) (lf 1958091) (lf 1958091))) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 7527109350565335220276) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 1022421578413490188) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419117745) (lf 8560226076996030562318) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805797005) (lf 927840488345157684) (lf 10805797005) (lf 10805797005)) (node (lf 103916399648939) (lf 918836586618650682) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025195727) (lf 1022407285701640218) (lf 123710025195727) (lf 123710025195727)) (node (lf 141304224719069) (lf 1153035864151556122) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597587) (lf 3326241) (lf 936852088397889584) (lf 1597587)) (node (lf 99517413531813) (lf 16912523388) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094345) (lf 119860592590926) (lf 7047094345) (lf 7047094345)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 42334217707533) (lf 3375445) (lf 1153030369009254462) (lf 42334217707533)) (node (lf 103915728511117) (lf 7527109346167288709164) (lf 103915728511117) (lf 103915728511117)) (node (lf 100948774286038799349235726) (lf 9298194960918998990938) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389500973) (lf 140753059471464) (lf 8389500973) (lf 8389500973))) (node (node (lf 810731505810817156) (lf 3539321) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 8855355988668131672116) (lf 101716973740197) (lf 101716973740197)) (node (lf 186922480205844) (lf 1022413881966198798) (lf 186922480205844) (lf 186922480205844)) (node (lf 2056437) (lf 8191075026037589147668) (lf 2056437) (lf 2056437))) (node (node (lf 14832279693) (lf 1144013270325116980) (lf 14832279693) (lf 14832279693)) (node (lf 1135011022429913260) (lf 12483231802) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1585320401457315920) (lf 1022408385615937568) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953199) (lf 7010591498306157215776) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 581639) (lf 3260721) (lf 855787295641944120) (lf 581639)) (node (lf 3825541159) (lf 1144034161180262490) (lf 3825541159) (lf 3825541159)) (node (lf 5302214723) (lf 8855464089352839921742) (lf 5302214723) (lf 5302214723)) (node (lf 66528037642281) (lf 122058407960670) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3539291) (lf 140752253911108) (lf 13892706443)) (node (lf 11879637135) (lf 9371864818334892130348) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297806) (lf 9372081019704308629600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735143) (lf 7969930265536739541004) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 3539327) (lf 10805780631) (lf 10805780631)) (node (lf 4228325399) (lf 139650057355316) (lf 4228325399) (lf 4228325399)) (node (lf 52232909905947) (lf 1022408384810631188) (lf 52232909905947) (lf 52232909905947)) (node (lf 16443547829) (lf 7969930269934786052116) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819112079) (lf 102263642062906) (lf 12819112079) (lf 12819112079)) (node (lf 175926021586976) (lf 8855464078357723643962) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345474257) (lf 1022418281489170468) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304291786976) (lf 990896382364074016) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 1153029269094957112) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1144039658604183652) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 139652607492186) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 1022425980218163268) (lf 893027) (lf 893027))) (node (node (lf 11879456911) (lf 3359079) (lf 999920077514719312) (lf 11879456911)) (node (lf 7583703085) (lf 8412697176895033917484) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 1144046255204139120) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 1153018271159943182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1270064576834265098) (lf 1026915281966759980) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825639449) (lf 9371972909123995729972) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218715) (lf 1022405086409916438) (lf 139103322218715) (lf 139103322218715)) (node (lf 1693419987324829752) (lf 7674701301061115166742) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 999903581619568782) (lf 1135019265209892940) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 6778593349) (lf 9371873843126332932172) (lf 6778593349) (lf 6778593349)) (node (lf 1876195) (lf 1022424878693253158) (lf 1876195) (lf 1876195)) (node (lf 3326217) (lf 846777896021721124) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 140750106181670) (lf 286739)) (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 8855464088253328293964) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 124807187726392) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3391821) (lf 999913479102775376) (lf 1812062219)) (node (lf 11068532859376786292772) (lf 1144052852273938439) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 17046683768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 124809335472216) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8264979113515059462196) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1022435872064864268) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 999920073085534222) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684845205) (lf 981883683739484212) (lf 12684845205) (lf 12684845205)) (node (lf 9224218816401005428890) (lf 8043708259921224646714) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321423) (lf 1022418280818081818) (lf 15101321423) (lf 15101321423)) (node (lf 141304224522429) (lf 1153049058291286042) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 106501) (lf 3260709) (lf 990896383437815856) (lf 106501)) (node (lf 8412490009117514285188) (lf 1026940570734198874) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 13825409102) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 104466221916222) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797121270329483268) (lf 3490133) (lf 8191327250706466537534) (lf 9887797121270329483268)) (node (lf 130304812884133) (lf 8264979109117012951084) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 9372026973210245202010) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 7674566187574735667212) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 8265069185507607035956) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 1022424877082640398) (lf 8120967257) (lf 8120967257)) (node (lf 2056439) (lf 1153018271562596372) (lf 2056439) (lf 2056439))) (node (node (lf 990879889287708812) (lf 918836587625283642) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1040447) (lf 8412697184591615311930) (lf 1040447) (lf 1040447)) (node (lf 123710025212121) (lf 103364831240224) (lf 123710025212121) (lf 123710025212121)) (node (lf 9445881521099734106302) (lf 990893083829141536) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1630343) (lf 3424565) (lf 972880885953790008) (lf 1630343)) (node (lf 7046766629) (lf 1144037459110920197) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 9371981930616901648462) (lf 6107521035) (lf 6107521035)) (node (lf 132506789404901) (lf 17181409379) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1140973581) (lf 3375457) (lf 1153035867104346182) (lf 1140973581)) (node (lf 16040468623) (lf 927836089292013612) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 1080989262948466788) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 1153043559793541132) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416393365) (lf 837764092583575557) (lf 12416393365) (lf 12416393365)) (node (lf 7986274327) (lf 8855419039062914973748) (lf 7986274327) (lf 7986274327)) (node (lf 12765696388194831515674) (lf 103364025933844) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 991351) (lf 1153040261795479572) (lf 991351) (lf 991351))) (node (node (lf 12819062935) (lf 1144016568860000314) (lf 12819062935) (lf 12819062935)) (node (lf 4765294659) (lf 9298194943326812946490) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 1022424878559035428) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 1153030366995988512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646727) (lf 3440961) (lf 8191291218610912624696) (lf 1646727)) (node (lf 3959791659) (lf 126452897874022) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 15033368672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909387) (lf 1044959921273897028) (lf 909387) (lf 909387))) (node (node (lf 14026940557) (lf 3211625) (lf 999920078051590232) (lf 14026940557)) (node (lf 11879686289) (lf 9298140892434703007788) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 1022395190134030348) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 1153022669206519822) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1794203) (lf 94566926450732) (lf 1794203) (lf 1794203)) (node (lf 12416614552) (lf 9371981916323250487348) (lf 12416614552) (lf 12416614552)) (node (lf 16980353243) (lf 1022418280549646358) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 1153030366324899862) (lf 1007675) (lf 1007675))) (node (node (lf 6509830169) (lf 13825515598) (lf 6509830169) (lf 6509830169)) (node (lf 125907840344261) (lf 126457528238156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 124809335062566) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 1153022670682914852) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138823) (lf 3162395) (lf 1153035864956862502) (lf 1138823)) (node (lf 55528894308389) (lf 15436128358) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 1035940072535146572) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798886) (lf 1022425979412856888) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3539277) (lf 140751985410136) (lf 11476770955)) (node (lf 103915728511147) (lf 98967589650476) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 8855446081551400173658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 122060555444318) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3539315) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579237) (lf 837768494790950964) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 140752723214348) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947))) (node (node (lf 14832607387) (lf 1035926879402246196) (lf 14832607387) (lf 14832607387)) (node (lf 139100906021045) (lf 927843785873408058) (lf 139100906021045) (lf 139100906021045)) (node (lf 17114587355) (lf 1022424877887946778) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513899808129212) (lf 8560036935707285307424) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1155205) (lf 3211559) (lf 1153030368069730352) (lf 1155205)) (node (lf 1368103) (lf 1080983766396960858) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 8855419053356566134862) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755017) (lf 108864268427334) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758505101) (lf 3227993) (lf 140752253861950) (lf 13758505101)) (node (lf 8707655931444491223180) (lf 837764096744439852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 8486529217773582450784) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676909) (lf 7969786150348663422988) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 3506557) (lf 5972893719) (lf 5972893719)) (node (lf 6936804533563976614036) (lf 927840487338524724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987383320) (lf 124809334865934) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056419) (lf 990893083023835156) (lf 2056419) (lf 2056419))) (node (node (lf 990895282853150860) (lf 12483354682) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 17114325179) (lf 9298140900131284402234) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 1022425977802244128) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304359002353) (lf 855787294031331360) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 139269) (lf 3408183) (lf 7305766438277950718008) (lf 139269)) (node (lf 11342766245) (lf 1035953267681312868) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1144027563506466894) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 1022424880303865918) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731789) (lf 3490145) (lf 999920076843630662) (lf 2214731789)) (node (lf 1071953479747289230) (lf 123156845821996) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 53331750395977) (lf 1144039658134372452) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911055) (lf 1153006176531857422) (lf 16040911055) (lf 16040911055))) (node (node (lf 14564139161) (lf 918828890909671468) (lf 14564139161) (lf 14564139161)) (node (lf 11437512784544570589206) (lf 8412724202890844700724) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 122610379350171) (lf 1022431474555158548) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783975) (lf 7969714098252183502870) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966841499) (lf 13691314252) (lf 14966841499) (lf 14966841499)) (node (lf 14161584323) (lf 1135009369001230394) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191840) (lf 124809335046180) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3514795) (lf 140752253616160) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 3490115) (lf 1153040264211398712) (lf 1646725)) (node (lf 11611234467) (lf 1144040758250029158) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 131956697071716) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007659) (lf 124809335324742) (lf 1007659) (lf 1007659))) (node (node (lf 7674638256168252850316) (lf 3359083) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1080961228892078224) (lf 9371954890327439704108) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579145) (lf 1022405085738827788) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 7305793436785970806798) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111115) (lf 1144008872278605868) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 1144013269855305780) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1022425977131155478) (lf 16980353229) (lf 16980353229)) (node (lf 2056379) (lf 7969714100451206758426) (lf 2056379) (lf 2056379))) (node (node (lf 1319057) (lf 1026933973798649934) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 139651667968076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13134568226422340206660) (lf 103365904982064) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244303) (lf 140750106165284) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204363) (lf 3178785) (lf 990893084902883376) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 983045) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9372026965513663807564) (lf 5436416069) (lf 5436416069)) (node (lf 135805189808295) (lf 972878682836893752) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11476885643) (lf 3211601) (lf 140752388063326) (lf 11476885643)) (node (lf 103915460059277) (lf 8486313016404165951532) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271347279) (lf 8855464095949909688410) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389501029) (lf 17181728988) (lf 8389501029) (lf 8389501029))) (node (node (lf 3556974613) (lf 3424633) (lf 3556974613) (lf 3556974613)) (node (lf 1387139475112869924) (lf 112162266251316) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5570600981) (lf 1022401787338113038) (lf 5570600981) (lf 5570600981)) (node (lf 811059) (lf 6493974571253223391252) (lf 811059) (lf 811059))) (node (node (lf 12684894349) (lf 98964099989511) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 123157785346106) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 124809334964250) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529086) (lf 7969786161343779700768) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3391789) (lf 999920075367235632) (lf 1105927)) (node (lf 1035920284480454790) (lf 1135026961187028999) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 1008919574282502222) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227497) (lf 118759873077336) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1215980696489771014) (lf 3391835) (lf 990906280384790596) (lf 1215980696489771014)) (node (lf 11879669927) (lf 112161729380396) (lf 11879669927) (lf 11879669927)) (node (lf 122609439662223) (lf 9371981940512506298464) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 140750105968652) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 3408255) (lf 3825475609) (lf 3825475609)) (node (lf 9002857884217955877012) (lf 125356405981236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564262040) (lf 140754333843470) (lf 14564262040) (lf 14564262040)) (node (lf 1728691) (lf 990896381558767636) (lf 1728691) (lf 1728691))) (node (node (lf 14966595739) (lf 1080966172666970117) (lf 14966595739) (lf 14966595739)) (node (lf 4228259873) (lf 1008908579166224442) (lf 4228259873) (lf 4228259873)) (node (lf 141302345490593) (lf 1022439171941974048) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124345056) (lf 999902482107449376) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598033) (lf 3391803) (lf 8191210153817619808312) (lf 598033)) (node (lf 11879653541) (lf 125353386246244) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 126458467762266) (lf 14698504387) (lf 14698504387)) (node (lf 1049465172316979368) (lf 1022435875420307518) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436088337) (lf 3424613) (lf 990910679236673616) (lf 5436088337)) (node (lf 1450033) (lf 11543707692) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1135033558257041510) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958095) (lf 1153009475066789902) (lf 1958095) (lf 1958095))) (node (node (lf 50031738707979) (lf 11543830572) (lf 50031738707979) (lf 50031738707979)) (node (lf 8120639541) (lf 8486529193584326639668) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029609626) (lf 1044959918052671508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1693419988264484952) (lf 7674674279463350894614) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14966841487) (lf 1035940073541779532) (lf 14966841487) (lf 14966841487)) (node (lf 8338874188302428700867) (lf 8412643151291691417676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1022418281623388198) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 7231916400593078714404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384601) (lf 3293509) (lf 1153043562746331192) (lf 1384601)) (node (lf 1532075) (lf 138547391594616) (lf 1532075) (lf 1532075)) (node (lf 121510062301381) (lf 131956831289446) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 1022435876628267088) (lf 1941731) (lf 1941731))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 483379) (lf 9372026947921477763116) (lf 483379) (lf 483379)) (node (lf 132506252353737) (lf 828739303894351884) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 990900779202691086) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627467) (lf 837768495797583924) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 8043699252721969889338) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701915) (lf 1044959918186889238) (lf 69825498701915) (lf 69825498701915)) (node (lf 25502392442) (lf 990893083426488346) (lf 25502392442) (lf 25502392442))) (node (node (lf 2617548835) (lf 113258624122958) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 981896877006602316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644005) (lf 1022435874480783408) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178773) (lf 1153040262869221412) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 7674674288259443916838) (lf 155655)) (node (lf 11476983971) (lf 1144027563506122759) (lf 11476983971) (lf 11476983971)) (node (lf 127007486173379) (lf 9298167931624653324364) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 140749300523056) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3293511) (lf 140750777450566) (lf 1006739467)) (node (lf 26941055131661) (lf 139647037456504) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 138554572243056) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 140751447810128) (lf 1958059) (lf 1958059))) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 7600896326860307644468) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966672) (lf 1022424876948422668) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818464107210014928) (lf 1153035863346249742) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12684894363) (lf 12080685108) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029098) (lf 9298077849736501100602) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862875) (lf 1022408385213284378) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224719037) (lf 1153040262198132762) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597603) (lf 3178789) (lf 120958896963632) (lf 1597603)) (node (lf 125905692598437) (lf 16912539772) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047159881) (lf 123159127523406) (lf 7047159881) (lf 7047159881)) (node (lf 9076870067985174806694) (lf 140749837197368) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 7969930293024530235454) (lf 9887652990688889487364)) (node (lf 130304812916909) (lf 7600896322462261133356) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 9371981937213971415130) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 1152999579327774732) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9371864822732938641460) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922882859028) (lf 1022418280012775438) (lf 186922882859028) (lf 186922882859028)) (node (lf 2007267) (lf 1153009475469443092) (lf 2007267) (lf 2007267))) (node (node (lf 14832607381) (lf 1144013269854748679) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 138550948364346) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315872) (lf 1022413883174158368) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304358953151) (lf 7305739403486046912544) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3309873) (lf 882808893406216248) (lf 1171591)) (node (lf 7046766631) (lf 1135030259721961477) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1026933972792016974) (lf 6107553867) (lf 6107553867)) (node (lf 108807456308923179341512744) (lf 124809469460574) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706443) (lf 3162463) (lf 7969930297422576746566) (lf 13892706443)) (node (lf 16040468647) (lf 113261241024556) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125265038) (lf 1035953266674679908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 1153035863212032012) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 131950455947269) (lf 12416393367) (lf 12416393367)) (node (lf 7986470969) (lf 8265123228703135580212) (lf 7986470969) (lf 7986470969)) (node (lf 12765696389844703002698) (lf 1022413882368851988) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023543) (lf 8191291198819703324692) (lf 2023543) (lf 2023543))) (node (node (lf 14966595727) (lf 1135009369605242938) (lf 14966595727) (lf 14966595727)) (node (lf 1441185969377509408) (lf 1026922977675739194) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123709890896033) (lf 103365099675684) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304157569248) (lf 8191210140623480274976) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1187975) (lf 3350935) (lf 1153030368606601272) (lf 1187975)) (node (lf 15637881001) (lf 1144039658134208519) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 125359358771296) (lf 44535388872717) (lf 44535388872717)) (node (lf 893003) (lf 1022431477776384068) (lf 893003) (lf 893003))) (node (node (lf 14026940559) (lf 3424615) (lf 140752254009424) (lf 14026940559)) (node (lf 7583703057) (lf 8486484153190006341676) (lf 7583703057) (lf 7583703057)) (node (lf 114912858317001) (lf 9372081028500401651824) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992432) (lf 7010591488410552565774) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269907) (lf 1080958476085460997) (lf 1269907) (lf 1269907)) (node (lf 8120639541) (lf 8855473082258443518004) (lf 8120639541) (lf 8120639541)) (node (lf 15101305051) (lf 1022407285433204758) (lf 15101305051) (lf 15101305051)) (node (lf 1024123) (lf 990896381692985366) (lf 1024123) (lf 1024123))) (node (node (lf 999903581619536014) (lf 1135019265344110668) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 6778626117) (lf 119860458373196) (lf 6778626117) (lf 6778626117)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579)) (node (lf 3178765) (lf 7231952429390097743908) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 7674701309857208188966) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177416278150) (lf 1026932873280389196) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 65427989127239) (lf 103366442049592) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 5033385995) (lf 3440973) (lf 140751448539216) (lf 5033385995)) (node (lf 11068532859376786292748) (lf 1144052852877934716) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 139654889193596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 1022439175700070488) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3391859) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 8412553066105004310580) (lf 12550824083) (lf 12550824083)) (node (lf 745555) (lf 124809334849548) (lf 745555) (lf 745555)) (node (lf 9445818464106941382832) (lf 140752253468686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14832328853) (lf 981883680853491719) (lf 14832328853) (lf 14832328853)) (node (lf 9224227823600260169882) (lf 8265069188806141919290) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603743) (lf 103364428587034) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513900345131228) (lf 6493992592248802672672) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 172037) (lf 3309861) (lf 1153025970023153712) (lf 172037)) (node (lf 8412526037914533249156) (lf 1035947770123173978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 138552290541646) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 124807321976894) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11610988683) (lf 3539285) (lf 8560262132181328658494) (lf 11610988683)) (node (lf 130303739076749) (lf 8412553061706957799468) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945543) (lf 1135026961187274842) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 7969714092754625363980) (lf 16175177901) (lf 16175177901))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 8412643138097551884340) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510288921) (lf 1022425976594284558) (lf 6510288921) (lf 6510288921)) (node (lf 2023651) (lf 846777894947979284) (lf 2023651) (lf 2023651))) (node (node (lf 990895282853200020) (lf 927843783054671879) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8523341883) (lf 8486484160886587736122) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212113) (lf 124807187529760) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099733975230) (lf 8191183119025716002848) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 139271) (lf 3473717) (lf 120958897029176) (lf 139271)) (node (lf 3825606697) (lf 1144037459110920199) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 9298239990318203011150) (lf 13893214411) (lf 13893214411)) (node (lf 128108608659657) (lf 17181728956) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731791) (lf 3408225) (lf 8191327255104513048646) (lf 2214731791)) (node (lf 12819161231) (lf 9298086849239174463532) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434573) (lf 9298240002412830916708) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 8191020979543525720078) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563877013) (lf 837764097616855084) (lf 14563877013) (lf 14563877013)) (node (lf 11437260579666500304918) (lf 981883682867068980) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 104576584825607806998102042) (lf 124807187431444) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8523800679) (lf 140752253517844) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966546583) (lf 1144016568389681159) (lf 14966546583) (lf 14966546583)) (node (lf 97322144410151951708749891) (lf 9371981919621785370682) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345375905) (lf 1022425978070679588) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227907) (lf 7969930276531855818784) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1187973) (lf 3522881) (lf 1153035866164822072) (lf 1187973)) (node (lf 3959775267) (lf 1135033558995271782) (lf 3959775267) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 138553498501216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909355) (lf 140752723673156) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3228009) (lf 140752254074968) (lf 11879587985)) (node (lf 16174686381) (lf 9371927868729675431980) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353743) (lf 1022398488668962828) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363561) (lf 140750105985038) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627475) (lf 94567060668460) (lf 12550627475) (lf 12550627475)) (node (lf 101716906541208) (lf 1080962874669400116) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103322218701) (lf 103364160151574) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072827) (lf 1153035863883120662) (lf 2072827) (lf 2072827))) (node (node (lf 6509830161) (lf 13825531982) (lf 6509830161) (lf 6509830161)) (node (lf 918844288368394372) (lf 131955086458956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 59930430971973) (lf 1044959919260631078) (lf 59930430971973) (lf 59930430971973)) (node (lf 3326221) (lf 882808892064038948) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3195163) (lf 846777896827027504) (lf 1204359)) (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 9371981929517390020684) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624254603) (lf 3359055) (lf 122060556173406) (lf 13624254603)) (node (lf 97318390292621) (lf 8043591158634331406380) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9298167939321234718810) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 124809469722718) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 9297996781644673400884) (lf 31339638579221) (lf 31339638579221)) (node (lf 119860928987282) (lf 140754333827084) (lf 119860928987282) (lf 119860928987282)) (node (lf 974931) (lf 6789077440436839301140) (lf 974931) (lf 974931))) (node (node (lf 10805747853) (lf 1080962875541815348) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 9298086856935755857978) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 1022425977399590938) (lf 17114587343) (lf 17114587343)) (node (lf 9335178535360133824700) (lf 846773497706709024) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1220741) (lf 3227943) (lf 990906279042613296) (lf 1220741)) (node (lf 10847144904496058220550) (lf 119855693889626) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 981897976518230094) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 124807858847814) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13758734477) (lf 3277145) (lf 7674737355146901635140) (lf 13758734477)) (node (lf 8707709976289488486540) (lf 9297996777246626889772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 8855464099248444571744) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1153018271025725452) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 3539325) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759972) (lf 9371873829932193398836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034163400) (lf 1022439170734014478) (lf 15034163400) (lf 15034163400)) (node (lf 2056371) (lf 1153022669609173012) (lf 2056371) (lf 2056371))) (node (node (lf 10805797015) (lf 981886982408585274) (lf 10805797015) (lf 10805797015)) (node (lf 2089151) (lf 9371927876426256826426) (lf 2089151) (lf 2089151)) (node (lf 141302345490649) (lf 1022431475360464928) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304359002337) (lf 936852087324147744) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 204805) (lf 3424567) (lf 7674701319752812838968) (lf 204805)) (node (lf 11879653543) (lf 1080989263820882020) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 1080992019110461640) (lf 1022425979815510078) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 3514795) (lf 140752253927494) (lf 3288473613)) (node (lf 1071961176731369614) (lf 125355869110316) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843418185) (lf 9372081021903331885156) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958119) (lf 6493974567954688507918) (lf 1958119) (lf 1958119))) (node (node (lf 7969822190145161576596) (lf 927836090164428844) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 8855446060660679245876) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 1022435872601735188) (lf 122610245066907) (lf 122610245066907)) (node (lf 66528440295513) (lf 1153009475603660822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12819030159) (lf 981896878013235276) (lf 12819030159) (lf 12819030159)) (node (lf 13624729795) (lf 1144016568390189114) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005126304) (lf 1044959919126413348) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3547567) (lf 1153043561135718432) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3178821) (lf 999920075904106552) (lf 1253521)) (node (lf 12550774955) (lf 1135039056419192944) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 15301804132) (lf 114912724082829) (lf 114912724082829)) (node (lf 614443) (lf 1022439174492110918) (lf 614443) (lf 614443))) (node (node (lf 1204243) (lf 3391851) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1022407284762116108) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 7674728318260832927758) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14698373275) (lf 1144008871808172039) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 9372080995515052818484) (lf 34638576050203) (lf 34638576050203)) (node (lf 1135030266232520908) (lf 1022431474689376278) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2072701) (lf 1153009475872096282) (lf 2072701) (lf 2072701))) (node (node (lf 1843361) (lf 1035941173053407310) (lf 1843361) (lf 1843361)) (node (lf 1026932878649892996) (lf 8412697194487219961932) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13134568226422340206628) (lf 124807187660848) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3260687) (lf 1153025969217847332) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335435) (lf 3211553) (lf 8560118009296671146032) (lf 1335435)) (node (lf 99517413499043) (lf 1089656) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 1135019264605880396) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394310) (lf 120958627897400) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13624369291) (lf 3244369) (lf 140753059151976) (lf 13624369291)) (node (lf 103915728511141) (lf 8855247897879028072492) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1026940569861783642) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 17181925596) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1387139475112869908) (lf 8043699249423435006004) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5973254165) (lf 1022405085873045518) (lf 5973254165) (lf 5973254165)) (node (lf 679987) (lf 6789122476433113088020) (lf 679987) (lf 679987))) (node (node (lf 14832377997) (lf 1135006070465789957) (lf 14832377997) (lf 14832377997)) (node (lf 139100905971885) (lf 125356808634426) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018337) (lf 1044959918455324698) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902398014) (lf 990888685782564896) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3440941) (lf 140752253747248) (lf 122887)) (node (lf 1384489) (lf 1135026961925505114) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9298167932724164952142) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 124809066807384) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 8191291225207982391364) (lf 9961593089371192508422)) (node (lf 12819243179) (lf 8043699245025388494892) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297862) (lf 1080987063925211232) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211047) (lf 990896381021896716) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 3441023) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424645268) (lf 131953475846196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866572952) (lf 1022401787740766228) (lf 123159866572952) (lf 123159866572952)) (node (lf 9224480056518695862450) (lf 1153025968144105492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805764239) (lf 1080966174076698682) (lf 10805764239) (lf 10805764239)) (node (lf 3825606689) (lf 9298167921729048674362) (lf 3825606689) (lf 3825606689)) (node (lf 123709890961617) (lf 1044959918857977888) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304291885296) (lf 140750106132512) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 335897) (lf 3440955) (lf 1153025970560024632) (lf 335897)) (node (lf 12416524453) (lf 1135032458745249797) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 131956025983066) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110232232) (lf 1044959920871243838) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219409) (lf 3457381) (lf 8191327260602071187536) (lf 5436219409)) (node (lf 3288703017) (lf 138550008840236) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192721) (lf 1144040757646000230) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 1153011674090078222) (lf 1974385) (lf 1974385))) (node (node (lf 1270046982567772170) (lf 981879285692973100) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 466969) (lf 8855464075059188760628) (lf 466969) (lf 466969)) (node (lf 9224362949183415074970) (lf 140752723279892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1693419988264484920) (lf 7969822184643240591382) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 855771900466610318) (lf 1080976069681348684) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1613893) (lf 8855365009061525962828) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 103365233893414) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 7969786163542802956324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646745) (lf 3342661) (lf 936853188714823742) (lf 1646745)) (node (lf 1400971) (lf 138547525812344) (lf 1400971) (lf 1400971)) (node (lf 130306155323589) (lf 15436021862) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941707) (lf 120960238510160) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3375473) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 1135001672419835948) (lf 417827) (lf 417827)) (node (lf 132506252353681) (lf 1022418279878557708) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 1153030365788028942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698111115) (lf 918833288956182580) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 8265060181606887161914) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701903) (lf 140752723296278) (lf 69825498701903) (lf 69825498701903)) (node (lf 208915598884972) (lf 1153022670011826202) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2885984291) (lf 113258758340686) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 9371927886321861476428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474179749) (lf 124809335144496) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195157) (lf 1153049058962374692) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 8560118003799113007142) (lf 155659)) (node (lf 12013854883) (lf 1144027564110495822) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 9371954907919625748556) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003056068993060733092) (lf 140754334122032) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3342663) (lf 972891881338503248) (lf 1812045835)) (node (lf 24741897609229) (lf 1144052852273938437) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 139654083887216) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 140752723771472) (lf 1859787) (lf 1859787))) (node (node (lf 12013707411) (lf 3506545) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 102266661453876) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609906933904) (lf 1022425976460066828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818464107210014896) (lf 8191327224318187470862) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832378011) (lf 12080701492) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029082) (lf 9371864826031473524794) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321435) (lf 1022413882771505178) (lf 15101321435) (lf 15101321435)) (node (lf 141304224653533) (lf 140752253567002) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 140750106263600) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 125358150811726) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 140752723574840) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3424597) (lf 8191291221909447508030) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1080983765390327898) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 1153003977374351372) (lf 16175177957) (lf 16175177957))) (node (node (lf 1252013892092182534) (lf 3219847) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 103916265447589) (lf 113261777895476) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 103363623280654) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 846766899831537684) (lf 2007251) (lf 2007251))) (node (node (lf 14832607373) (lf 1144013270459334708) (lf 14832607373) (lf 14832607373)) (node (lf 516155) (lf 139650460008506) (lf 516155) (lf 516155)) (node (lf 1585320401457250336) (lf 828750299010629664) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 141304358756543) (lf 7674674284960909033504) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1237127) (lf 3375413) (lf 891816092660973624) (lf 1237127)) (node (lf 3288670245) (lf 1135030259721961479) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 9298185947122674466894) (lf 5302214667) (lf 5302214667)) (node (lf 108807751456828358694338600) (lf 127555966140515) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1695887) (lf 3318163) (lf 990906280519008326) (lf 1695887)) (node (lf 12819243151) (lf 8043708252224643252268) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 9298194966416557129828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 1153040261258608652) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 138547525812229) (lf 14563877015) (lf 14563877015)) (node (lf 3825524759) (lf 8412697181293080428596) (lf 3825524759) (lf 3825524759)) (node (lf 12765696389844703002650) (lf 828743701940862996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8523817079) (lf 1153035863748902932) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966841505) (lf 1135009369739460666) (lf 14966841505) (lf 14966841505)) (node (lf 175925618933792) (lf 9298185936127558189114) (lf 175925618933792) (lf 175925618933792)) (node (lf 141302345474209) (lf 124807187562532) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162371) (lf 1153025968949411872) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253511) (lf 3375425) (lf 7969930289725995352120) (lf 1253511)) (node (lf 1400875) (lf 1144039658738401380) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 126458870415456) (lf 59928551661581) (lf 59928551661581)) (node (lf 892971) (lf 1022435875822960708) (lf 892971) (lf 892971))) (node (node (lf 10805715085) (lf 3457383) (lf 1153043564356943952) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 8855419034664868462636) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1144052852273938552) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577312605488510795824) (lf 7674674275065304383502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269899) (lf 1080958477495304236) (lf 1269899) (lf 1269899)) (node (lf 101716906541208) (lf 1035926878395613236) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 1022408384944848918) (lf 139103053766861) (lf 139103053766861)) (node (lf 1040507) (lf 1153025968278323222) (lf 1040507) (lf 1040507))) (node (node (lf 999903581216882830) (lf 1144026464464650316) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926681079912863791333380) (lf 123158993305676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859779) (lf 1022431475763118118) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 990893084097576996) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 1153025969352065062) (lf 1138821)) (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 9371972922318135263308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273252903) (lf 1022421581366280248) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3457357) (lf 120960776110168) (lf 9597722763)) (node (lf 11068532857727317475340) (lf 6862999537914772619308) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 8412724223781565628506) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 1044959922616074328) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3424627) (lf 14161207443) (lf 14161207443)) (node (lf 837768498751226002) (lf 8486340042399976734772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 679955) (lf 1022439170599796748) (lf 679955) (lf 679955)) (node (lf 9445818463007429755056) (lf 1153043559927758862) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12684845197) (lf 981883683873701940) (lf 12684845197) (lf 12684845197)) (node (lf 103916399665325) (lf 8412643141396086767674) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699612367) (lf 124807187480602) (lf 140202699612367) (lf 140202699612367)) (node (lf 9445872513900345131196) (lf 6789149504627947126816) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 303109) (lf 3326245) (lf 1153029268558086192) (lf 303109)) (node (lf 8412526040113556504708) (lf 1080983764853276677) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 139651802185806) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243913) (lf 107764756799556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758472331) (lf 3178841) (lf 1153040264614051902) (lf 13758472331)) (node (lf 6936768500368374268044) (lf 8486340038001930223660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 1144034160576233562) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 8191075021639542636556) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 3441021) (lf 2214797335) (lf 2214797335)) (node (lf 103915996881045) (lf 8486430114392524308532) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 1022431474152505358) (lf 8120901705) (lf 8120901705)) (node (lf 2023635) (lf 7231952420594004721684) (lf 2023635) (lf 2023635))) (node (node (lf 990895282853200012) (lf 927843786880041018) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1564859) (lf 8855419042361449857082) (lf 1564859) (lf 1564859)) (node (lf 141302345490653) (lf 1022421579755667488) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099197104318) (lf 8560118000500578123808) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 204807) (lf 3522869) (lf 999902483718062136) (lf 204807)) (node (lf 7046832169) (lf 1144037459715145824) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 9372026966613175435342) (lf 13758980291) (lf 13758980291)) (node (lf 128108608659625) (lf 17181409403) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 3288473615) (lf 3440993) (lf 8560262136579375169606) (lf 3288473615)) (node (lf 855780697633505422) (lf 9371873825534146887724) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523155985) (lf 9372026978707803340900) (lf 44535523155985) (lf 44535523155985)) (node (lf 1974511) (lf 1153002877996924942) (lf 1974511) (lf 1974511))) (node (node (lf 12416458905) (lf 837764092583575559) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544570687526) (lf 9298140896832749518900) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 122610379350227) (lf 1022424877485293588) (lf 122610379350227) (lf 122610379350227)) (node (lf 1040503) (lf 1153006177068728342) (lf 1040503) (lf 1040503))) (node (node (lf 12819062927) (lf 1144016568994218042) (lf 12819062927) (lf 12819062927)) (node (lf 13356277955) (lf 9298239979323086733370) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191888) (lf 1022431475628900388) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260675) (lf 1153035864554209312) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1253509) (lf 3547567) (lf 990910677626060856) (lf 1253509)) (node (lf 3959775243) (lf 1144040757645852677) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531337228) (lf 139653010145376) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811083) (lf 1022431477910601798) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 3309929) (lf 1153043564893814872) (lf 14027071633)) (node (lf 16174686377) (lf 8855446056262632734764) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 1022399588180606988) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 990896381156114446) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698111123) (lf 1135001673023848492) (lf 14698111123) (lf 14698111123)) (node (lf 12416516248) (lf 9372026952319524274228) (lf 12416516248) (lf 12416516248)) (node (lf 15101305037) (lf 124807187447830) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 1153040261929697302) (lf 2089211) (lf 2089211))) (node (node (lf 1297089471455625232) (lf 981897977524863054) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 13691191372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 59930430971941) (lf 140752723427366) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162383) (lf 972880884611612708) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 7231952435987167510576) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 16107217008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286983) (lf 1080976068808933452) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 972878681226281016) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403045515) (lf 3457359) (lf 127558114312296) (lf 10403045515)) (node (lf 103915460059301) (lf 8264952087519248678956) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 9371954915616207143002) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584194637) (lf 127558584336488) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 9371783757939645825076) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973368901) (lf 1022398488803180558) (lf 5973368901) (lf 5973368901)) (node (lf 974899) (lf 7969669061156398088212) (lf 974899) (lf 974899))) (node (node (lf 12684894357) (lf 1080962875676033076) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021037) (lf 9371873833230728282170) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144037465621479630) (lf 1022431474957811738) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 2089087) (lf 7305703374689027883040) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3309863) (lf 1153035865627951152) (lf 1351813)) (node (lf 15503532199) (lf 119855828107354) (lf 15503532199) (lf 15503532199)) (node (lf 15638077641) (lf 9298140911126400680014) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642341) (lf 114361826566224) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 8191246189211708604484) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 9371783753541599313964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 113813078204559) (lf 9371972933313251541088) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484269) (lf 7231952416195958210572) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 3359103) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 119858847760436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866572952) (lf 1044959917650018318) (lf 123159866572952) (lf 123159866572952)) (node (lf 1859795) (lf 120958896734228) (lf 1859795) (lf 1859795))) (node (node (lf 10805797007) (lf 1008908580172857402) (lf 10805797007) (lf 10805797007)) (node (lf 4228325425) (lf 8412724206189379584058) (lf 4228325425) (lf 4228325425)) (node (lf 141302345490641) (lf 1022435873407041568) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358904033) (lf 972880884343177248) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 204817) (lf 3522871) (lf 7969849224932702535736) (lf 204817)) (node (lf 12416524455) (lf 125353252028516) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 123159932829786) (lf 14698537163) (lf 14698537163)) (node (lf 1080992019110461608) (lf 1022431477373730878) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5435957261) (lf 3375461) (lf 1153043563685855302) (lf 5435957261)) (node (lf 1071961176731336846) (lf 126455380754476) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192781) (lf 9298240003512342544486) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718415) (lf 6789122473134578204686) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 927836090298646572) (lf 1269787) (lf 1269787)) (node (lf 466997) (lf 9298167918430513791028) (lf 466997) (lf 466997)) (node (lf 9224371956933029675210) (lf 124809334915092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295481) (lf 7674593214670058078230) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14966513807) (lf 1008918475777507404) (lf 14966513807) (lf 14966513807)) (node (lf 14161600707) (lf 9372080998813587701818) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397715736690848) (lf 140752723410980) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3383707) (lf 1153049058693939232) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384593) (lf 3195205) (lf 1044956072177893432) (lf 1384593)) (node (lf 11611234443) (lf 1144046255204073477) (lf 11611234443) (lf 11611234443)) (node (lf 121509793849541) (lf 138553766936676) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133264657432618) (lf 1044959921408114758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 3457387) (lf 1543675923) (lf 1543675923)) (node (lf 434227) (lf 9298194935630231552044) (lf 434227) (lf 434227)) (node (lf 123709085556881) (lf 1022408384273760268) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 8191237152325639897102) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550627475) (lf 1144008872412823596) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 7600977394952135344186) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1022435872735952918) (lf 1826911) (lf 1826911)) (node (lf 208915598884972) (lf 1153018271965249562) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 15100813465) (lf 1080977169192976462) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 8486484170782192386124) (lf 1630279) (lf 1630279)) (node (lf 13134568224772871192612) (lf 1022424879364341808) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3293455) (lf 7674728330355460833316) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597579) (lf 3244321) (lf 1153022671488221232) (lf 1597579)) (node (lf 125905692565667) (lf 983047) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028805) (lf 1144026463994839116) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394278) (lf 124809335210040) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7453250302387237781643) (lf 3260753) (lf 1153029269497610302) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 9297969755648862617644) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271330887) (lf 9298185953719744233562) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315693613) (lf 1044959923018727518) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147925139) (lf 3473785) (lf 12147925139) (lf 12147925139)) (node (lf 1387137825643986964) (lf 8265060178308352278580) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922882973764) (lf 1022407284896333838) (lf 186922882973764) (lf 186922882973764)) (node (lf 13651140118577370775602) (lf 7674566191972782178324) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14832607393) (lf 1135006071070359604) (lf 14832607393) (lf 14832607393)) (node (lf 16980091061) (lf 126456320278586) (lf 16980091061) (lf 16980091061)) (node (lf 53332689952801) (lf 140754333941786) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544365527102) (lf 1153018272367902752) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3457325) (lf 1153043562209460272) (lf 188423)) (node (lf 2751782949) (lf 1144034160575987717) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 9371954909019137376334) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738601) (lf 14765490275) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1216014781417381894) (lf 3473755) (lf 1153035866970128452) (lf 1216014781417381894)) (node (lf 11879669903) (lf 8265060173910305767468) (lf 11879669903) (lf 11879669903)) (node (lf 8191291231262545068174) (lf 9298240000213807661152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523751535) (lf 1153025967607234572) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 3473791) (lf 5973155865) (lf 5973155865)) (node (lf 4228325427) (lf 12080578612) (lf 4228325427) (lf 4228325427)) (node (lf 123159866572952) (lf 1022405086275698708) (lf 123159866572952) (lf 123159866572952)) (node (lf 16980549861) (lf 8191246162823429537812) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819112087) (lf 1080966172666970119) (lf 12819112087) (lf 12819112087)) (node (lf 175926021652528) (lf 9371954898024021098554) (lf 175926021652528) (lf 175926021652528)) (node (lf 141302345474265) (lf 140752723378208) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304291885280) (lf 7674701306558673305632) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 598041) (lf 3473723) (lf 7969876246530466807864) (lf 598041)) (node (lf 15637749925) (lf 1135032459349426276) (lf 15637749925) (lf 15637749925)) (node (lf 8043708269824413548682) (lf 14630715482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992018976014504) (lf 140750239850558) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956877) (lf 3506533) (lf 8560262142076933308496) (lf 9731956877)) (node (lf 62125695672361) (lf 139649520484396) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553310987325458780586000) (lf 9372081023002843512934) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 1153012773601722382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270064574753816586) (lf 981879285827190828) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 991289) (lf 1026919679140855860) (lf 991289) (lf 991289)) (node (lf 9224371956382669815962) (lf 140754333892628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1693419988264353848) (lf 1153022669743390742) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 999887088542466190) (lf 112159112495180) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 5167947843) (lf 927853681478058060) (lf 5167947843) (lf 5167947843)) (node (lf 811075) (lf 124807187578918) (lf 811075) (lf 811075)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646761) (lf 3162439) (lf 140750240579646) (lf 1646761)) (node (lf 12550758563) (lf 139646433427461) (lf 12550758563) (lf 12550758563)) (node (lf 114912724033677) (lf 138553901154406) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941675) (lf 124809335406672) (lf 1941675) (lf 1941675))) (node (node (lf 5570224147) (lf 3408241) (lf 5570224147) (lf 5570224147)) (node (lf 417811) (lf 1144008871808794668) (lf 417811) (lf 417811)) (node (lf 8855446076609906966728) (lf 103363489062924) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 141303419314353) (lf 7969930266636251168782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14698373275) (lf 927840488210939956) (lf 14698373275) (lf 14698373275)) (node (lf 11585104749883086422042) (lf 8412634134196832010298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 140754333909014) (lf 69825364451407) (lf 69825364451407)) (node (lf 208915598884972) (lf 140750106083354) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 11208532131) (lf 1135020364117164037) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 8412724216084984234060) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 134705543946405) (lf 1044959919931719728) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227925) (lf 6789194543922755797030) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p37681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7648a87dd00c5208e45081ef10ca208a91cc4e12472018a91dc0632476085a934c8db123a24ba933c145010149964578807924a201a923c14f248d2436496890d0e3d49360f7924d10151ff649387fca4c7018c0529261a4961f6a92fc0f7024d496e92d925d8af215ec617525b98de15fc61247e78afa308a0b1c1630fcd496627e8080a4af011402482d2a4ab0d4449e8855923a2152929c91d121f243c38f4849925a2122459c9151165494640d87ef924a1fba927c1ef1166493648a881ea46348c4630489b9136492e49387e6a4930544923c0ed010149160778080a4871f9c4938808a48300fc404812698b315ec62c523f8afe309a91ec063043248ee41387daa4731f7448a889ca46f011416c4829922a20a291ac0e50101440688083bea467054c04052318afe30b2917c26b06f948b6176922b8d9e0b523bbc77721f548a61eb8406a4231dc42ad85590d064842913d2050aba1a3c289851104ee48961398026a44705a447ac39511e94886186830b2325468e3b786d92345218e431886f1185487e3b787530da21eaa90ec76b075a234a892d1251171479e8f387aaa43703c4040521990de218a473c90511cd45a63b583ad22d124de49b88590f371d9c3cd871706f1233646685a4a42f44a449452158dca484e16d82d0a4231cbc3d8520f8ed60e9c8b4520d81e21424905c07f05e5482649688cc912b24e444a52078e9a1b0c3cc52058d0e1cdc2ae5203873248060b491ff84f647f63b983af071147ee32b91f984c20dc28fbc4e9098147d62268488a3e710cc04051978ee643dc1c590f906160c348cb51f18d521f0a8f7c1ef02ba206c409c925102547b641087df8fbe018a87bc7730d1a09fc14090f6a3d7186432d47d78fae20e28f4c6ab0e09479e3988384a3cb1afc3cc48f791ee19da8f1c6cb0f51478636782d0a3bf158c3c887270aad47764948780a32b1dcc39d830b061a46542af51d98ee647642ac51db8ee615940ba855b0ab21a348ecc73b07191f463e8892aa3af1334373517f8ed21a848bf51d584f61a3a8e9c15723731dcc13d91b8a3a3110487d51bb84f646ea8e7c44d239b031c26151cb8eea1ef28e4c77304f60ec436c83850e621ec28e3c27b072a471635c80b50569470e49c88b88f3f1d9c3cf51c18d8e1e7a88cc773223146fe36587aea37b24ac496886891a71d3c3ce47d38fa6234a3bbc6650eed46ee0b4877323730ecc1c68731236514e6351917f0f3114d629a807d0a7146de3b983b30f6146d63b983af071946ce3b983b30db21ec28d8c8b90fae23f437351af8d9a1a3a8d6c45908aa009a8d5c7670eee45b48d4c7670e9a1b0c3cd51a78d421e028d2c7b30f55468e1d887aaa3430964129860291e71f5c4798676a33f19dc494893911e5467635682ed056123063e988c0a3371a848ccc57f0ece1ddc49487d7117224dc88948bb925a22ea8cbc45d232b116c013519388a6113c01351918f32141628288baa31f02741ec8113004d463617186e491cb239449e518b8bce17a401351899262223e482888ea30f15b435a8792a30b1b948c1c92b125a23fa3e4c7c90fde02f28c0d0ff11f9452635c9148a2ff1dfc49b517d8ece1e6a8bdc2e30dcd45e6358868ea2c31dcc1d7827b22c145de2f1873f0d5e180a8bac77322c145ce063827b075e0b528b8c5e30d6645228b7c0b5056545b68ae893691cb2474472436b86d619da8b5c0b5056d45a617d83788f331d9c3cc5165a2ca22e28b3c93722cb24e4444516382a60dc28b0c1690719457e45c915d927224a28adc1030245456636a91328fbf23ec3ef5157879e10228aac039012a11e405b433d806e094c0ff822c86670ccc394833ca2a71ff40b1c927103905860b1800702c1041e08481070e7945461828384a29f00d40a58080a28318642169140a29b07fc115514b84aa094c15851498ee609d4347514782a610e48a2513d84e244f2156c033055a121405b5141809245027c6c24f04963e328a2c04904ae02028a1c4510d1d450611d8025081544fe37e8508a27b1b54169513b809610b40404fd79fae1b847e7513985460bca89bc403171144d62f2876f0ea61cf2413c927104d44ce129804903fe08ea001c0090006000403183f90fb221fe492887e89e313c4040477f8fae24a43bf51318eda1abc39f878ea25f10dc040512da25a1dfc49487d710b2242c1bc86710e3d44b633186670e3e0de4487891d10b944ae03a853682fb1b6c263417982f205f4013512992722162893c76705f61d3c1c0910f0f35449649c88ca8a0b1f4449d44ff89fe01e42825123899610fc23550f5a1ea157a890c271018e0b52886c5db0d3e443288fc305067544760f082c703bd446e1ee851e8c03178c3005119870e0e24394867f0f29445e40589150fe5445616d828aa2271d9c36384450f321c542a2486d8eda1ad422887950e4e15723eac7d510d9444687f88ca8efb1df43338378a21f24ec42dc92d10b5443610a85f6a217132c2d1510986fa199c3bc510788661972882c767117222ec3eb87d1125224ec3bb86610f3123d613a838886d724b447a436986d601ec1b4510386ca1d7a87dc76921f5440643390ff927224da87ec6a30ef943ee2868544a1f3157439d838aa1ef157487ac5110a26009a879c3d5081d195e03a807b05e5195632a807f0cad) (ReplayFast.packedGroup 6 0x1802978c27b05b14b5635792d4a2d70f948b552ef8fa22462976c1530a7d4bae1328658a5d318ac3ae52e784ea0e2a466c77711994b961c8838aa5c70b5416b827904754b8613d8384a5474a8c81f51278d3a449a8b5d16b23a14b7e49d88bb23a14b762b785d8a5b714d487752d987ca430a3bbc8bb0fa21dda96bc7cb0fe14b5639f8600a5a71ad43c652d18cfa1e32967c4e7089a12f2966c6d90f5d4b2e2f992c98a3e4b1e45588dea58b457c3bd522788ae489a961d15f0ef149ee22b85630aad49e629585a2a4bf1f4c2d1524788821512917c5610aad489e2b28556a3cf096c11851df84c619628d2c4450a8945ae28f9139914e22f2896c52b0eb5449e1f285f2a227098c32e44bf8d0612fa884c3cf081543e63e387cea1eb00ac93c49398ee2489a29cc7650a7124b63b2912c8efb1d943be47778eca1dda493c77121e924963b29108923b1dc48ef491b8ede479a48ac77321f1244e2bf911292230eb4893490b8ee649ea482c03f24bd1b0e2ee86c29207098492348fb8ed648ba47cc14506cd23de35c916a91db1dbc8d248d38ece234a471c0e922710df63b5837c8be7176c2f9411d805a0472308c5dd0c2108660178218843700bc10d4217805e085a1f3c03107cd02a601580a8814b00ac05240a78056029a055c02b0155049e01f8126817700f405d40bd807a02f211ac04104690fee02183fa87fb010c1fe43f980860fe2200c04308010ffe02183fe8f3b1d9c3ce46138bba184a41dc92d1075222e496888a914b24b445248d9925a23623f1c9390fc51f8649c87e091ab24e4471485192722142006c8fb001920ae47d882a8fd723ec3f5484391f6210a3fac8fb0fe9227e47d889e910723ec44147cd922a1f32440c91511d921e648a8878906b245441a480b922a202a3ffc9150ffd21be48a888090af21bc42b484f90de213a420c86f10810f3646a83cc91572354455489191aa2242478c90511ed23be482890291b7247448d484b923a212a453c91d114d232648e88da90cb2194464487d90ca21f2463c86511e122de43288b691432194450488790ca221a462c8c711dd21164638844906f231c41b482d918e20b23e5c9270f9521de4938876902b249c40a47c7924a1f1a439c925118920c649288308e3f244c38f487192221c7a3f1c90b0e3d19de47c8676879b21cc1e647e190e20f32031c7e300c51f6e3f080628fb31f6c03147cf8fb2018a006c7cf00191f363e6800c8f971f2c00652c187ca1a7423680a1056e082c2fb52bf92861e828e0c76723810de63b5837887031dac1c0437b8ed60dea1bfc76b06fd1e863b387a08a931da42a4454d8ed215322a2c7690a89151e3b485468a971da42a545f58bb617d22fbc5db0bed129e02584a687b7179c1ed52758bca49d249bc6ab126d4a7e355929ea453012c91448f58ee623d2911c773244548b6138922ca37f1dbc8df51e38ede478a8d0c5e32341456e01a915aa2af012c8ab51738db645ca8c3c76d230d45463b99150a29b094c8a6514184b24502156c0eb055908ee024823a8817012c205440f8096103a204c04b0811101e0258406881b012c20650f3809643ca3d6c76f0f591eae3b787aa8f5f1dbc3d747a98ede1ea23d8c76f0f6108ae01b822a8ab71dc42ad45598ee215621c6c7730719157e3b8855e8aaf1dc42ab455d8ee21572436c56710d91e463b68790841317a410446258bca1892094c047025102de01980b6824700d409146038bc6180a303c5e30c0d188e2f286228c431794310461f8bca187a30ec5e50c3908a601b8228846300dc118422d806e08b2117c037045d0fbe01c83ee87db00e41f643f380720fca1f8c03907e10fd601c83f4870b1dcc1c243878ee60e1a1c4c77307110e2e3b9838aa1fb1d9487e46058bc61812304c5e30c111e563b687948f271db43c9478f8eda1e3a3c6c76d0f194ab63b292aca5531d9495452858d5a4a12902c77124091f1e3e3800ca57b018c08e87fd0fb54aee82090390eb2407a1ebc40b0bce0f5c39e52b98e7a045495a52b79f7a42342d09092a56b1a24343809f23154ace7de9051077a409a958c3d908be006c28a52af836606b404880b6894f129c1ea8408a55b1da43b58bb2a5571a7c10a828aa5531da43b38cb0a54f176c2ee8cc6a54b10fc26584a4a54741ec1de8fd4a41331b42be8c2c9e7f1164061809e87b710ac21883da9d9b3d1476684991e7d24de36684e90e151dfe3b2877e9257482449548598eca24da3ebc7d710b1477634d91dca5431a6c3bcc7650ef12136426883f920a20fa94fc033007213d4249529d90aa24ba94dc44521f54a6601a8037252f35346e383191c154a5636684ed09894a4e409815c8ef71d943bd529185261a3a8aec6cd09da1c2a49bc77922ba24da44bc905112d1dfe3bf8858a51f08cc168528b842a4a2a946c2f906350c3e187873ca5171a7c2ed82f706ae17d4944c31b11bb2374482884ca50f09ac9075285806600dc176827105654a0e46d891d10794a06423831aa4ff0bdc1ab834e921f2474285890ea4fb08fc6f65261a4c2018a93dc2bf058e0e3293cc06324c202aa93bc6cf0e0d49d6364861ea4e73fac2f89062a4e344a443348b9917224e446585a2a4df45942344ff58be23fd2936c90511b949ae2c585d68f9300f43e440bf807a02fa361c6c30c21)) (q (ReplayFast.packedGroup 6 0x1c122aad2050d1d153e39d854f0aaa43dc1c654b1a2be152aa57c6d70b2a46daa56c8b9234952ae8929278a9531de4977875aa94f4bbc3af51958abe11748ca54a58c6e1d6aa51d219128645f2a50c7b30f1d515e34f8365042a515aa4fd4530be952761d5917ca9370c24083833aa93345f43368378a92f212c46d9253063a14643af54958eba524e46d8900a9230b8c145548f86ca4a328c6c69923190dde33883771219523623484c90e09522e32586c90e094cde9e982f7266d522693688bea90f520c23654858be611a4a41c89111bd52062c287a8a8ff097c118547d88660fd2a3dc2f70fc551e63dc856ca8ef1afc1d493e0a8eb0f742345473a5864692a38c35f074e4a1ca37d271077d51b64488906a8d70b8c1df546984d60de2a33c62705b61b92a32c6bf0e8e18dca23917ca8c7139c8fa546185b6512aa2fc7310669513ea27893ea8bb089c35982b091b3236447f545ba78624f2a2cc63728af17d4a29875ca8ab18dc2f9545391b224629bcd26d26f15146184811f066d513e47786e4a89b43fc3cc5181a3021e62a25c20b056151260ab8380a6971acc9a55447a3021b8aa22c319042d0436094810f021a1cf2a21c44d0db6507aa20c3f90927221c3fc448b892619f4245543f81b6208c26f543d861609fc1c5543b8c1e08d2a1cc81f03dd50de0a2825706d917e601580d70f9d11f62fc847d07dd50d633f868d091d47ce0a780e123e550ce353865aa86316fc2de870aa85f1d0c30444c5910e204225fc4bf098950b636887b0908b1f6c42282e6904b1684877462f848a010401781fb0c5e08d441888250f9e18e410c542ba80a2092a14c07f275d509e0788508a84b03ac283532b8ad24caaa11c6790d06123aa10c52b15b5507e35c9366a83b054429e541b8c5231f2966c3b5259950667a3941781f24f8a91ec867078118be017862f0c5248f2a0ac07f00ee141a3e4c08b0f91504e34a9184a82310643ee540f8d2a1de2a06c67d0d1a0ac2a05c6b728131d043ca54078db6130aa02c83104694f2e06f93caa7db0fb49f685368223044439e5403840608b2a00c5bd0a6d4ffe2fd822ca7fb047400380a4a7f7008c20553f990521fa405253f7882214fa9fac5fd07e14fce2588406a7e311ec1f653ef895a101a9f6c4e7080d4fae4188824900720b440153e5810a4f929f4d24b0fe14e8e08e93a3024d4f9605e93e50fe14f9e07e815f024e202c40b53e5a496029a9f1c087014a057c40987e48f3743fc894879aa7c31dac9ef88f110be24fc3cd53df8e261c6c9eed17d221e0de29edc4570b22157a9ecc25b045946168c28778a74346b49d053d786764f5612e822aa7a70bdc1ab831aa7a304bc9d980fd279f1fcc4058126a3e700e48f953cd8bfa0fd29e5c08f016d4f2622693c78ade4c1a9e2c51f114a24629e1c8db0eb93ede84890870b3e3eda9e0c66122f94efe3af93bd8fc6245a9ddc2fb12594ee693485f2a76f1c5c1bc4f99819e03347cc53b582960ca41b853b3811602f276ac0db01a23b52794c02d006200bc794538188423a0a473c14b067519263ed88c50c9118463a4875d123e246447387d127021842472c14506dd1b0e3a691a911ca1b0a9d8c115004d4ebe03e836ea213109c88453ad91b624f29d5c1fb042d4ea614f822a98b331e462c8c64a74f1a6c3518ad4a74b179c20553a38ffa20229d0c6d30d1d4e7e425831ca73b19fc1c5539b85ee4d229ccc4cb17d94d761d8935ca6bf09ec9af539784961f7a8d1c3b104f6468c398838ca72b1a749b0539385f20dea9c8c27b07194e3e2ed9252a71b1104236538b8e8e1e7248dc3b112354e262958c82a70f1c543358544a70b0d5c17b8350a6a309ec9a8538384ea0e541c253818cc21de29bfc20b06414df63a39356a6f71d0488f5379841617d29bbc4390cbd4dd610a85f4a6e70bdc92953718e2e1e829b7c7410f1d4db63338778a6d709c415a536984e20b529b3c2710d1d4d9610a831aa6c714342a3536187ca17da990c391060a4c829afc39122a14d1e1c89346a6bb09ec8d1891b0e62064c1c6535b86be1d7a9acd1ad0d1d4d5e3bc916d0f394d563a18600a6a719bc2a25351871a064c1c2534f811e009a99ec2fb26794d363a58c82a697089c30153498bba1d449295347860a0e1a9a2c8db0ebd4d0e3f18928a6831f743f9533f80fe01ec29f533d85ee2c4299dc68d05694ce617d837aa66f213c38f491b8db209ec48d5335829e0dba999c0750a114cc61828336a5cf0e5497342ab85561a3a997c2270d661822996d1a722be4742332c6650ef1465e0ba9196a657114498353298d6e0e843ca532791b62172992c4510ad21572991c3050e794c8613d838a862b229c46d92530a420c543af531f8e8e441298ec7d10ef14c6e2b98794a6330e6488c531784ea454298ac21d05614c4e2869104a45f1144917531187a60fb2983c6b9016a123a882c777220a151449d9306a61f099c1c0530d90de2272985c7790cc21e62984d0ff0a8a4c1e3358798a60b23042a35303a2da1de2980c6d50c394bfe1e78406a4bf469c265925f12654bf63bc921706f54b4e1f2851f08d2223c454456d8ada4b4a97dc6d10ea610ac21c861ca5f31b443a986250c3a096432f52f79f9e3f2c24c8edaa5eb15c42e752f38d5e1cfc3c648d591aa245a1f5c6b107d6) (q (ReplayFast.packedGroup 6 0x1e5434485e30bca179c14185730ae20fcc2338b5f236236c4a8381a3056e0ad4679955f2a9e55146de832b1b6a36a43819427086a36dc3ac941aaa8b119406b80aaaa0f46c41d084670bc61adc39287950ae6179c1f985710a6a541aa92c06b00ce14fa8d8c6b70e4a0e843ca86890e7206740cc82b7056a096caa79335066d2d7e23386b70e4a0e843ca86892aaa1fa43ff91b12a8a0adc15a825b2a9e549499a8b5eaa4b0c446c0818d1a7e059caa4811d025a54946b1554981ea03dc8c580471ac555160c8819d1b0146c623386b70e4a0e843ca91b1033a36b28d8d1b108ce1adc1d08689056e0ad46798b5f04b64cd28d8c1570d6e0e8434480a1056e0ad412d954f16be0cac99a81a896bf1adc34483a1056a0adcaa787250e72119c3ca8337033236b2233c5e30d6e1c941d087950ae6179c1f985710ad61a24aaa878f0bca0a0caab955f16be0adcaa78467031a0cac08f8e491b1e38c46808e0b0062107c0699553027609443f487dd008200ec6ef82c3256932d63f481eb0fb9119e0f487390e4a06a419b815708cd32ce1638d2a88cf17942f1955f1c92353468082ed0bc6179c1f98e3105b617946088467196a302465984650a5638e471e8435284d32d62f185e707e638c4608862d196a302c29584651c7a38e40a98ccb886a14fa233cc110bc617946628c9d181a332c28d86bd0882152c23284672361305e47788be9823179460883e5182e46763148c12982318dc31583e518212d7e2f285e30d6e1c941d0878f2aae557c3ca85730bce0fcc34495550e72064405681a3053e0cec8ce95451c1655247248e3116b617c46e34b5b8bc617945ad8b5f0c5a2d72aa2c7370e7209841b88067028a04548c5519d8742555c14f868923395506aa08e6b08363a0a93ed54524fa3752aafc6ff0ca9555e2f186b70e4a0e843ca85730bce0fcc2b886890e72179415a82b10322068caab950b04be0cdc9d7d3af0cb5556609e81351aa9555eaab9558aabb147470c555ba29608eaaacd5390bca17a47248df51c16363c6a68e31049e036412e94ed026a03e420f8311023a20043ef80410476377aaabc7390bc617a43928355066e08b403f807b0a7e3534718851d1c79555601b8033056d554e0699551810e0292aa7c5e30bd24f62aa6c14d0a7d552e06e80cf1a5d506e2f185e51906506c63a4b6d838a0b625b3cb6d16cd55266a683191b8d551e71c85a11c79239e1b488e706dd551612582451b81550e018802f1b955506211841f1cc948ee0fd923aaa7f034c06d8d08aa7b1f743ec87e927fb1ff49fe553b890e0fcaa9cc02d0062353aa83d5071a7d54de19594ecaa6b3a0c2d08e8eaa67010401e8d209bff1b844224dd99bb237fc1208dec9bb3093c1228dd8aa6310ac9d24dbbaa5e36dc6dd859b1b6954bea978e7b0b3a3a02a97c5a10b3e3a32a96cd550b42354aa95c42b0a7d54a64068126a5d71c04975552780fa01fc1b85525808e042c8c54c7b8bc617946388c7d0c6e31eaa32c69328c92db63148b6caa47034c04380a502c7058c0f755218bc61794132865b00fa0dc2a76c5e30bd253b265cccb5196618dc65c4cb58c5618b465a551fa252211aa8ecd8b1b060c6469e551b8be236c2a8cc12f024d545e7518e910eb2389aa8ac4390cb5544e3d387c2aa230d94590550f9b72543673f85a11d15542e2f185e904be08b2965c69d07ca4b2aa84ce6d0a3a3a42a83cdb10a3a36daa82c5e30bce0fc29d2c5e52749540e7488e870b4236faa80c47b085e0fbaa7fc3471ac553f66ea8d5b0632388aa7dc42f07e153e621780eb08fe1422a7bce23077a37faa7acdc30be23842a79cdb91c3e0ef46fe54f181d61402a77c8310f9d53b612e822ca9d71e5c92d8c56a9d336fc71383bd1c05539e1768706a9cb1ecc8f154e3886e1c04a70c0f10a0d537e1d094dd8e7e1e52938c3a7250e49c41e154db8d7e1d1c8be534b8e864d2a8f5c57b173529662168a58821f00fc0878ed0a28319e433f82d49e230cf4a698ef98d66180276ec1470251296612c91ea93371d642f88a588bff0f3c1f8410f80863bf4a6d8f09021e01f421381291df2040c28e8ece821f536c78480431dfa010476f91411e22043c09481451dd61d6450f410f821e008c0818ecf0bfe1d0c1f8851d1df117fe08780411dbe50dc77587591336147418c8ef91dba17fc1f854db80863bf4778c147085614ea30dc4570985043e0878edb0286010476f80431dfa34ec69c8ef10c360432778c0411dbe010c77e86070046008411d807f0815181e0a18128821f181c0218efd1a7234ec0208edf0c36043c77583bd07723b8c1608ef0a9b33b8c1de8eeaa9af2074506c7fd0239043e0a2943702520c24087873c8c0f010476f80431dfa442477c913322823b743038f110be22832a6ac2570475456e0a0915aa9a707fc11454d1845a0cf412f861ea99f0c2c13f8384a99b182412f8600a9971ac41f48608a9931ae415b54c78df61bcc34754c5808e01140f354c382fe0a068ca8280a98311442b0855a850305fc140838ca32b1cec8ca42818d1a09fc1408926a68b0eac469835f268a24f2a42c3e5290952fe132814f06e14416286857f220952f63a7917ca89b513448b54bb88a2155aa5cc7f5103152de48b875ea96b4c0c3cc470f842a4cda386c70f0cf21c32a59c6ab09ea) (ReplayFast.packedGroup 6 0x854a34951f291d59ce34996730fae51a2b3bc6bf05c65612b3ac357074e410ab39c21504d65242b38c779125244a41d4874f241e19b4981566f84e21ab43474407885a101a9e4c4e72791465e2b29196acdb18dcb2a53d98d7253249ec82b4923b1e4c33e891ca92b5254372566b82d6157ab34c69f0c6e5954a299374a6074c0c8be525989f64962a34c2f928d1599e006881902bd59561ad874b0eb94e862f293a0ac431a54b2a4095886a02529a2c74726894fb621493eca8e715e4a3943d780960f5aa51c74f2945532e1cd94caabaf1094b1051838d2a460a9e8c0fd27a156be07e95aea96b1d1ca5a51eb81fa575a339d1eb17310dde3398376a7bf19a49ef565b85f6596aa5ec6bf297959463549650abef105cafb5245808e49129c1c3a1270555fe09b957eab170344ac5557d81aa55f2ac6c0d12b195996099812681530344054566381964f928f9c26523e550ee122943aa88b0924a2252e98e924ba23f0c5df0fc10f362ef83cc92731ac449c563981d258e2b11c25f2c4511f621b847c881310b42045609873e58229ffc25f27fd59860a8853cab330974acc565f8b66564aac7c4332b1d571e12c95c6ab3b172cace42cb88ae0b2a9d5c23f275551563499454a9bf1abca6f55498cf65522a45c6a729154ea612d93a89f3303447cc4ed581ba3b5293dc58324f52416096890491db1b2c47648e384c2238a087c03d021d17fe21385feacbb10c4a82542d8ea650b2997c743265d4bfe21392fe894f10a42535157884e455a8a6c0372299528e1d694a322d1596e13583ad06f1596632587c2ac2b0c24b0a5657a32648840b6838aacab4c0ca5e522586be1d7223cd41f08f20aca49cc57329bd05ce3d9913082df02d42f1845112721244347816f02e60fa4912565385da4daab28c3a10f661e4ab27c3a10f2559360f981f10101532e3a1822711ee532c13b8273004e0c2408f833aac9715aca6e564988a215a42ad536f873a4dbab23d5bb0c3959162bf8548ac8715cc979564190c60dfa9eec6610cce4f72b1fc4390a7d48ce1309232ac7b1b54310563b87de007c05b563984b60a7c179563784b608a2b1ac2630cbd58ce4868853069d579e1f695e707e158c621a853aac5f00fc09987dcac5b08a49aa822aac5709142f8962983f60862004c3f9001202f2b13c67d0985589636d84c0a79b10cc9e656238bfa08b2b10c2512c3f04fc3ee561d8d5a1c22b0dc6850d1a131ab0cc6790d0a0ac2af7c843104144be07595ee8c2b098c897409b813a026c34744af88c256ea204c615095e1022b0bc47f2b7558561838026ac270f3c9f856118966583e0728500ac1b1a842208468a48b050c92253238ee64c8ab05c6d9076a1eaab04c5732811581e0b8816d2315581621f8468ac0714ac3af87150a3d460e17190fd0e23460c37342d788521022167c2d70d0a0b3a33bc7130e2219dab00c5dd0d7a23caaffc58d1849537635794dca7074e0c35b87290f29437693685f6a19b09dc04f4f079e0e437424c90ccabfb057c40987faabf706e40e3855aabf3106c1e595f7892e0fe2afac7df116a14caaf9d24b2b6557c63538602abdf11fc05b55ed8fba1fcc05d4113880e5654205411182260442af5c0850196029aaf4c07f0a7d579e3588602abcb0f2cad855e38062106c3ef53d18116033409793d127ce15e4ad74011802a00440a68435010157862158080ab17022cac555d78056036c09795d682c7058c05355df903a07ba9f9c42927e557761888368abb710bc23f83ecabb3118405355d7807e1f3c4038126abab1f7cae9c82103dd574636e84feab6b021c06b92612b69573e13882b085731704a0e42af855e19fc15c55cd8046101aae5c08500b6492c1f080a6ab9313141fe55c78c3208eaa6bd4d703dd4fbe21493eea823054ca0855c588660fc2ae1c2291df208b2ae0c4310a7556fe0a984390a7556f604280baab770f3c21383ecab7311fc28055b7886214daadac0d708ca029aad9c087014d56c620a83f8ab5f04bc926d24d024d56b61328080ab57021406580bcab53054c1b755a78856101aad2c3cb07f1568e12f913aa22f445c9d955a18dae1ebaa08c26506e114f621a85cb0a790cb60219410801f003c009808086470cb4191873cab3f105424b84dea7fb492c9fe559d886a03bc280559b87a20fba89fc4370b8644faaccc3230459565e132865aab2b1b4c30f409588fe4f32049c093012a1a3aac9c4352b23051c29b558f8bfa0fbaac6c49d01794fd621993f4a9a7094ca69558b893202f225ac07700fe02dc00f83ec8153021423280a8895712ac25a868eab1310d42e48508ab0f1b5c3d8479b875209ac3cd55858e9e0eac1ab910122f9502e1ce940aab070f4c1f942cb8b22155a15fc2bf05961a3aac0c0eb08ea025405b557f81f20c6408e557d851202a22fdc5fb067955ee03c912aaaf308fc0fd821aaaef099412e86028977109c25d92fea25f03c489753f1885e4fc2abac08b017555ce3a0873f045955c61dc8e2caadf0eec6fa556d9bea0ef47054e9f9d1e167474f556b812e462aab4c0cd27a1559e6cc85a11b2d55263449548a95b1434a5655658182027aab1c3a7177d55862d08e18aaaf03346975549856e553c15a55458dc236d2a83cd3f027236da8d8c2c725692d7e43f83fa88cf1adc39283a10f1e)))) (q (q (ReplayFast.packedGroup 6 0x197ab96c4cd0dc5236646c86e2ae5709c48e257238b0e5c360b594c0ac8359048fe546fa8de51a290ad70d091d0f4690a861307a25c5456f56fba79606aaa49d72310ba152c3379252a45f195cb7352158c261b743de83a1242a0da4309835f0dba1ef42b8904ca42b184c36e96fb0f792da6b9191fc87a3184c1e88ba695ef189c912461387a21ed43db858d0c262bdc1d18b6917a62dc41b48bcb876a59d25b4cc8507460da45e583b5285a4854b3a8b68a4270ed4a164af78b1a2bdc6708afd05c62f4c1358699074e4a1c938885f225207a441f886705160efc10583550db20ed43d887210e62517c19c818b023e048409481e095ef32142c68bcb076a50b490a8af705c6484a90ac62d0d7a524c56e5213a8e22bda5e5cab5076a50b4b578bca8c271ed43098c88a22708cc90983be8c271ed43db8c8507a21ed48898ba50b1a5bfc17d86d904e20ed4a1687b10e5e1d143098c7e86ef21741bb920e8c27177435e862d0c264894119891f12320b4447796ad05b63184372922f0d2e2fc2889c7b5191216343db87b50ede1b6413883b5285a444c90a8c84a2274cbc9a5911308f1485663b835f18fe1af431b869325d2184c48f823311de4852b94c16b2e315c9e2ee87492d595a6e2b7969aacff189c9a54307860e59fab92c6d10ea6187ab8fc3a72e420efc17282f92e490dde1d39721077e0b94b93874b05f21dac33883770e3e4cdc4298919109e5c7ab93c2f9074e5c8499c83bf10ba0b94b92c84b10aa236ca47971f863a046cb8f57238ed622f44619253243219c41c057218e960be41b2876b10d621a4a4b885b0ce2483ab8fc74b244a18bc93f53c788620fb210ed4cb2e2d06c61cd86b90ade02d447b9555035e06c4113821d0b9a047c9e3848b089e464c03583f0ae3b11142a5567f84e659fab8dc67d0d1a0adab8cc5850aca484223cc2712e2e1ae413885e3265e089c23c57178bc61acc99796f115115c561719470ae2709e411c8208ae2300dc01982aeae170f94b4a945328a95bce2ed876b05f65bcaa17c869077d118e23186e691ab50bc46a860299ab236c9124a89a65e4d2c46ac43307d91c3e31b918c87a323543dc87b715122a3467383af05024aa4658850d2e1e2dd41e882ed0df21bfc580874b02d246d4394830b2c6e180c38743d199ce32c495483af0d9e09ec5468a8905aa0b440608169236a0e24394873906160c343a58027072a2dd428686cf04f61dcc58094d32e161a3c1e886090e1f33542ed870eae1f0ebc9af51438d56450ab86c43d0a955c2e34886ab0d4e308466a821507ca5bac2fb53738e964dcab84ce09266d5c1e07480b691ab5aac46a570587a2117ab81c3b124454c5e1c79316a3af1b048eb570180ee01d41b756ff86be0d5c5b84cd78ab2156c39d868d071533366708ccd0c56335a66dc63719b55be61c686850d1a1ec4397855ea7230ec49c848d582d22352b69c3e52da647f628696f891ab5bfc46a827523f95bfe1ca88d4adfb49b444792c0adf715c4a0554598d265162b7cc4410a954e0e2b883af27055bde04280a527d256aab7ac51d20895bce3a593bd2d295b863f188d6ada752242fb56c1889a473246ad6c12406339446a96f319aa2c04b6996e0ade7480c5808ce52d82335446a96d307222dd2b78c3d10d1d5b4e17182152da55bbe33c96ed8d061222b69c35727a65b4c1df56eb91c2213c9e956e987a20fcab73c26106dd5b96704820b266d5b2e34986370a1a0f9422096cb0be55b8e3ea8922ad9752242a556c1ad965b043de56e1adb22dd2b6fc221004d51d6a3a8600adbb5a84b5a83ecadb70f441f656d9875e4542b6bc0631142137ab6ac6270416180ab69c84910d15b3e1af835716e523561d296cf11a95b460a68122ad9f5aacb6556cd8d06157ab65c3990f79406613182f29f3740641db83b91f355b267108e1d0fc533263168cc8a0c301e49054f33a0de3ccc28e9060a03340641dd8fa8ad8f14342a556c5808e01140f254cdab76180421694ccad8703c4179451587b214528ecd1d90d1a156ab60c57129b95afea6986170c055af68d0823aad7700e413d87730d1e0f441f692212d73012491b56b78cba180aa66d4cd0cba1802b5ad6a100fe10cc114860291ab09ec0b483888c271d2435e862d0c2623543ae56b38d320a32b58d6ad12315abe35e862d2927524c91256ad8ed2143448651078c06441c30451138866444ab55c58d23755aa61b78338ad4f0b6407182f2a927524c8c6428182fe161c14056a58b165a8e06381e2ad431824a668228a39b1b6c8e654bd875652f28dac27b23695a7e47988fca6f318dc349944f29b60b6c49f937905615a76356870aa8bf1c84a2f531584e64c528a8c27b22a15a6e05a81f5035d5a663a790ff225245f4336920ea5fb4a84494912921fe1a6c97e837d0e2e19b48be56978d3617d2b4ac63724495a4e2c396918aca05e2b47c74710d2219cb46c7d121fe5a2e9e08778869b0f04ad7834cad131ab42b784f5016a23dc247821d232505e6b4381790ab2156c289845d004d5a1e288845b0aad5a1622880b50d721242912c74b24495a0e01b8071006a01bc1b78332ad03239c19a567f843a0822b3ec16909ef0c1497344f189ee13c2a2dc63728b6536ab3dc6a911da1c843c7567984ca197aa27c6bf0d26536c31b944eaa3f) (q (ReplayFast.packedGroup 6 0x2dcc17b834d0d9e09ec1d7928ea3db03643a5875d0ebe56bc212824f0a620d4c0f7804123d95e16add8600af070f440d887b70b325c3c5ea89cd13922e1c350835f0e961de4497893511b61f54912875f084a14c41e083bf01b2093caea553d8c4e1a8428689c9139a0c4455b934b17920f9431f938d2c1a148c06b953caf0314c4aea577f86be48941df862705b61c22bbed15f254106c61e8877503621ef2bbdc6870e795dce1f09772ad83162cb605779822e06aabbbd6150e795dd609e9522aee71354234471b8ce21c6c1bc577189921742bb7c7c70fc95db69e983bf04160b6c159489b8846226abb4cbf720355d66019803503555ca621195d49137035c44d80a6a5cb0c14972571d8e4e1572b8cc3e52c095c5e31383dd0c015c3621184dead83139cb6056f184164f4a9a6c3af2d491f2606884df0f922262928c3e52eb1329e2e881ad0a4e5d4a237c3bf0786108c12880db027657520d8c3d1036249441d3858d245e1dec494912908de329cba781570aca0bec2ac934d0a1624b2237c50d076a11ba917d22f29df484c3bd54d7876a5ca2421c2e710862032928c3d1036249441d3858d0d2a1de44949129076a535cba781572e32317aa6bc50d08df0bec496874508dd51563ad851728a95306024804b0c4951ae34682b2a7770d7c3a582fb074e5d3c1e083bf06a20b94ad7525183620e9c1e881b124a21a549098778a4a30f440d8922f8a1a476a909c929225224bc46d885506be1d2c17d974f241e1d7c1a8826f0a624f9a8edc74b277506c60d896ab1741474e7ce892f0ef545e6286971c9f3b1d2c7ce5153872a454a815c44108d53e7617b9496836306c4b558ba298b705d427b4bf79f3a40aa44dc89b09bd190e1ca919683630d7c0d84449960a4d2c5c74281975649b4b9d41b183620f44140844917321614b86446f8db21ec2224c58d08de503c49788db0432112462d4641a1fa46f4a35446f82ea5302140c2810b1a0f445fb8b7904325dbc1e886950ef224bc42a874b244a08643af89350faa24c444785310c8619042374bf78d2a4c7448c42818b1a06c43a583d10d2a5d943bc892f126a236c3ea8219244a1d7c32086430a620a0434a8779126a1f5449788551262223c5fb83a5285a476c62d4bf78d2a11be2cc83c1077e0b94370846f13b258bca1c49d986a20d4c17e804129de08d2140c28128d62aea140c3a5285a2fdc4ed89d90501136626c80d30dce19ac23551538aca05d466b446f806200ac23750f985ee5d1a83ac0bd207749440f74e93903607ba0b1c08701a6058a5e0c3b7077a3f0a587c0f902392abe07c813529ad253e8a981ee929700b4018852288931b443a991b6843318b43a4875c83635c5c1e886950ef224bc46d850d06be1d2cb4a92250ebe1904321862d0a622f040d8821923a615bc34a8779126a1f5449491c30eca2abc2a290751d261124225922f0fc640ec17e82ff05c60b944a7894b21f1086634a87791252470c2cc85770b124a6caff41b18d2a1de449491c322f206c42bb858925362e220d8d1790506055c34a8779125e236c912862d0c865a54286827103620da410c9213161d45e60ab874b06be1a543bc89290a1a13dc1b4856f25ce0bd4b644bc18d2a1de449a87d51252470c2a58547087a15dc5e08aaf0db215dc3b783b104f646cca16872d22f231c28a4c58110e622625e0c6d90ede4524a0f85e50bc62f028a4c6d922921cb48d94a898bc62a2499786b30db209c4b78571787a25c5cbb486950ef224d43ea892f11b61dd41af922506d218b4b5583a3209a2abc2d7904eaed715dc8dc5769ae2e1664bb586950ef224d43ea8929238624bc46d850d06be4894316976d155e474494d85450cd65da2557c577155e51acbb7c3a5285a2e7a557c57724262ababb6c157060a4e42bb5c6950ef224a48e1850d23fa152c33584452ed324d43ea892f11b60d7c3a592250ebe19042988abb05c6460ca1f83c6ae2f0a0cb8b97692ed61a543bc892f11b61434b4a922506d2190c58382198e960d7c425876526e60bdc70493d32e8e17840d382190b8e33ec4148da70fd2554abb5c157076223d2bb4c6950ef224a48e1892f0a1a1d948fe854b0a8e19bc2bb976526e62c0abb2c39523915c5e34a87791252470c49788db0ede0e6c36c82712e2e5d940ab84f72d2a2e72bb3c3b50f615d9628691fd0a8e15dc8e4969516fd5d8e22b85830ab50c3e0118025061d5d862648468aebf09f413c8026aebb1334b02575b88ae4732963d2c70bed5d66291938d0c27045c05081a887a3184c1e88c8aaeaf0f942ed84410d2e49b444788f1224e1b7c2345755816a4c1ca1a848b0566113c9fa5753822e14827cec3b91f395d46943932724495a260b29688ae9f0e9c99c45f387ca1a742f99483a9064e32ba6c8730b015d061af874b05f60e9c943885d10c244a442a88c110ce0d44ba091fcae970d941d39721077d5d26352821507ca523c46e85f6ae8f3874a4b574582d6161c2ac44fbae4e24620bcc6ad2c3a16dc27d817907da087c302574383ea17421e8c61307a25d0c3dc8c86ae87184c6465741ab5e0f02145c26b05162134a47437d8a9619d41be572d8d825cb2b9fc67506fd5cf636d84570d1d5cee1f29454ae730fc4245573782ae156ab9ac6b52c115cce06d95aeae63229428f572f80f6) (ReplayFast.packedGroup 6 0x8845cd4b1d807200dc30442218f8a08845f38b1d0732319a58ec52b163a2fe4605874b06be176c3af89192d5a0bdc8a88b22963b0e6488f8abd17ea1d2c31b9457299e2c7288fc35f0a1a1da429583990e961d7c48c891711760ecc0b4838707120bd439886850fc61ec433785770a892356b6f88d484431f141cc8221223e319e39f86af29ba0ecc633461389ae1f14357873f0a5644acb80957706de01f40a98612a237446c3b1888d28e9447e2958399267a447c5738c9b0e960d7c35283e50ebe247c48c926d114a4d84292820b042a045c9bd8b4aa23f0d7c26b852b0e961d7c49087d3223e168a99ec52b267a4d4448c9196a99f0c149dfc3b325c14d4628688a50a3e0f94639533d8a5644d689a9196a2a30ecc9af513589ae1a5c220850d123e2464490888f117622943e9846b23fa14842d480a102ae045c0f481a884434cf41108c5698cf45446334221844231a288fc577239108863e2839929ba1abc39f822118cf178c36c83b1299e4d44b5096b52d7508861af87c507320c14a6e86af0e7e1d2c9c883052d06055c0b68171031a47f4998911f117a55dc11088db06de08643ae80670c4e009c30083d3226a319a99ecc69210f5c2c6324b7b87ca4b24b9d46138a12421a140c7c52e062e6c29583a10d6e0a045c08b7b0ed214343a5835f0ebe246445285210a3e0f743098b7f0e7e2a2430483692dca2c0a309c1170bb65164b56820b05ea0c5cb6542818f8a5c0c5cd852b074206c4544836906be3834704912b09ae2ebc99e850d0e964efa0d8c1b102ae0d7c29596c90d2e135ca9e81e92b12247c3098280ab131d2c3af46138882143448f8919111e229423586130a412a263b78a88a24b44948e8512ba0964124ac4843522555d562bc929aa8eb189ca3a57318db25d9ab65cb030e820ceab64cbc307ca1d2c3af8baf12321434b98511b914e236c3b1875f0c4e1c5488d8600ad0f0abc0d18332aa7b14ac26b85a9119f233c9adc8db232f1d2c9ad516b93ce2ee28a9c50d22d5279eb858bb687a3549c97641b186be1d2c0d8850d175e5c2c5d541b1836214ac3af8919117622948fe851f07ca2eaa0d8cba917725b2c5db40a38362028c3db8c8a82f30bdcb6440a3814606c43db817909ea15843558451091e4a7c3b880af0d9e05ac99292050a22144c8a182791452009a0bcc1b107a21edc0bc91a717e505e605181790a824d522aac451091d05e605181b10f6e159436781790d5611445d3877102ea09ec2aa417987a206c43db80a302f25c5c49789e70aca1d941b496cf168638747ce49e7974e190e0ba932082f306c436780a30aca1edc1e886ad250a09c417681790e1254f431389e70d421de4498892f24da212c46d912722a6190c1b2875d0e2e0c6c10582b1072a2e9a8a9c27124ae1dc41cd8479232e2f220bcc5650b6e5a1c37884ed09ea1bf438184c90f6e454c4f389cb139e2e5c350843f02f21de45e4893107ca223c2345717a1fa469c5614643962e268c4d3864293cf2e1c4f389e90c8554f636786ab05da5d5438440a383621edc63181b10f6e028c6455355874e484a9a3d7170a3d48563158c1481470f4405191db8a1a28fa6a3c8a70eca176c89383e524a61d5428f4a3f874e476a051c1b10f6e318c05181b10f6e2e9a051c0a3036215bc94f87730a1a0f4435584f50f6e5c3c1b496cf1c3e1dec8268929238628fc6a383a50d9e09ec1c6868f05ea4884b64874b1509351e1b496cf075e416251fc157031e48521a6c14523f1028e0d887b701465b3c1b483d10eca16643bd892f1252236c8e1834d183e2ff4592874b1f3a1d7c3378e1d1c1214c40fa96c7034e369c0b18cfa869b0f440d887b701461dec49788db109624c444796cf06d20d343b285990d42351c6578a3f14822d443a592251f3a0bdc9e981f50ebe19bc6d3831d04964a3c28e80d308d9351e1e886a10ef624bc46d884b114e24c444781b10f6e5b3c1b487650b3214344a58d4717aa273458b874b244a3e7417b93d303ea1d7c6d3831d04964a3c28e80d327194a3e29797809a8f06c43db8c8b074a0f443bd8929238647f40ab892f0a1a236c0d887b72d9e0da43b285990e961d7c298928f0b8e09ec9a8838905ea069c0d292531a8e369c67d91ef81f2021c06991eea51f1d2c49496c91b130bd48da40a3869a0e940d887b71b12028c9af8b869b130e949af8bb481470f44350877b126a1f5449491c3125e236c4538931111e0c441d281b10f6e1664286844123a247f42bb8157268e2f541af874b244a07d43af8627084a1b3c0f185270a6254f414193cb1b12170c94783c726aa4e3429180a3155d4d561ee83e517921a9c9aa528f911e49b416d87090d4e2f249b083e505124e326c4c1af0ba206ac264870306520cbc235901b05123f9a1a6c1b10f6e5e0cb6783d10eca16643bd892f125224d442a91c30faa0f041df80d9069a307c5fe8b250e963e7417b866f06a256bcb63434d83621edcb6783d10ef624d43ea83bf078224a48e1892f11b621542cc834d17aa27245da91ed23f90d360d887b72d9e0da41e8877b126a1f541e083bf01b224bc42a81b10f6e1d942cc834d195e2d443a58f9d05ee0d4470e8e092b5e064c6c4434d87a21dec49a87d507820efc06c82db1252470c49788db10aa229c0d887b70b3214348fe894b23da))) (q (ReplayFast.packedGroup 6 0x8845aa976684430884b658399245e5b2c1af83692d7715cc8264221a45e08843a383ab2dbe2c2c5a282fb14971434b574221ad9648bc1af8369044229345258b59177e325c17c876b0e960e9c286953d10a621a448c85732d760d443e1974b0782465c91297470dba0364127812f0a5e21749438844ad975bccbb3922f04421efc1d596caaf0314d48395767844248bc9de576582fe46d2bafc57f25355cee9479196a45f5c3c9175353a4a622ec9a9572f8d9a13a438456af8ece5aba917d735245e2e6c3a383a918da0becb8fd3dd2ce148be1108bbf04420e9cb9a922f198545ee34c917aaa7b1dac42d953ca77b5b946375205a40a4ef42ae56f9889a13a48e656f3844231bab5dc6b50ae65aeab65c747167231b41b2968f077e0b6c8e396cb15a624dc72c86c718495b9659c96dfa92e2e6ab65cc6918da2b4c35f8e58ad9331b487e8ad2ad771e4c97983a1196e547c57956b18a0a4692a4bc3a90e8e1d9c1b282f927be525cb37c85d2cdd5abe9ef871f24a64864b37c93d29314f7e33893deacdb5ab449d56678fde02fa8eac6cf23a94efe84990830a3a3ce272cc6a326052fd62199504976f1b3cb374ba9816a06ba5aac39902ea21b23d5c76f0db24752110d47b0f2e4efc0bc82211cb22d545d48bf50f562edab21d37316ad1eae36c891b07321eaa5dbcbbd2c862eda5aac35f06d21e5c0bc87651c4a2d5434a96670a1a1de449793731671599e3b2835f168a1d2c17b940f2c13525c4974b558eca0d7c8e98b54abff1ad4b044ba9992a1ad45d44bf5a77e2fd465f4e59844245445cd4221a77e57fc8ed82210ae61e5c0bc8e5884430d7c5ab8c95197e14341104e59a5e639645fa55ffae6a476c63647ab977a05a41d987ab0e6246d29dfd3bf2bfe1aac63685730f1a5926390960a98cb3194a8f8ad2975332545d496098ae60e643c94c8f968a2b84a8f8c8eabff51ec3b293bf2bfe4efc8ed8b9b0722246aaffc36906be38948e98b38aaef164c1d9817f2df154f638d890ca77f1ecc9df8c6ca99f192c38453bfa8f6476ca67877b1252470c9df8b9b2eca2b4a8edd1db18ad533ea3d90fd1252470ca5593bf23762e6aa55d0fd1252524e8949286a77f15dc9df8c56a8f7164ca3ac16b2c914f162288569264a48149dec5110a265d7c3474857a77a215c8a88c570a1a4f1451f8aaaa78b43f44949129250e2e6a8e7c6cb0b2a13a48e753bfa5361654aff53bd8f6631b29bdd3c5232d215e1cd933d10ad4d9e2219666a6a313a4226848ca67b0bb4b95532789d21134983485798ae1ecc42b5135885e0fd242bc575073644d471f850d0ed21d2c1af8b9b18ce0e9c51f82fb148a494c3f1871f10d6245c42b9241878247b41df51358736533a88fc35f074e447c8cb512b83ba1e9c0ef511f92461f541e0511b876a1654ac350ad8726533a633c76b0e960e9c17d94932e9d2b8eba79327232d279e4f38b7c82f3028c3e2817915c62fd635a96090ae6319c6344b7b8d6a15cc5bd4ae38f8a1ad4b04857315c624e4a6e839918ce2fd2843cb69232d319e295836918cd2fd61af8bf5210e2ea4b8a8ae0a10f14345cd8221ae2a08825facb0b2e2a2a5a5e5c4d10af252acbaa4ae38f8a1ad4b04857306d22f2c72c852b210e1ad4b0485732e2a465c48c884917ea2d1c571974b27a60e8405a82db04160aba5fac35f0c6e2fd2843c3690a5614348434bf597ea41ba843c35f1c3a2a2272cc36906be5c5472c850d15c20e848264e59ae2a5bcc1108b5297971f1472c8bcaa0ef09c447b4e598a561f1435a960906d215cc633c35f0a6a41ba5fad0772c7e10e4b974bcb8d6a15cc5e58b7b17512f2e35a96090ae62dec5dbcb0b176e2eb6b3682f70bb61d2cb584b7b87321e5439493be96d3245c140c74b28f505e6051828102f12a263b582fb0e964ef48cb417982f22f9c5448be495af1b4430e4a898a5614341da85350ed60e9c17d874b232e39649de48b98d6e119c9b34281814605e43e2828118d222e45444aad88620fd2544c6d90a561dbc8cb891f123249b4447885b250e2b9c35b8467074209c4347843d2582326c544836917962d2a45cc52b074e0bec3a5835f036213ee0ac815b0a1a0e9c17d874b232e246448b88a52d5a21444a585210bbe17841a7835100821f2c09692408503028c0bc8281155a5c5427d461391de234227dc7c502f213ec4678ae3074e0d7c309878b073e0da41da905889f75c5429584d7117215dc1da942d15ae0bec27d9196955b0a04051892102f12a3e357860892435c5456943778b2a50b2140c0a306ee0a02467c52b2e7618dc5bd926d0e2a247c3ad437782f20ddc3e283a1119e0d7c30948cf89ae14ac46785a30aee0ed4a1686550a6a5c2c64c83a70c5a42b21bbc52b0f8a0e8489a42818146315c05181790506421c544835f0a1a2ce4110d71f06ed06c62868b6882f30a041108b79050208845d08bf5050208840bc8aa905c6135c34b852b0e960d7c3af891f1242248c47787d30faa1b9c2d183bf0d7a15dc1d2942d175905e65fa8281044214ac26b88b90aee14345bd81b102f20ed4a1696af173d22e645c91d082f31f14357873f0882143426b86970a561d2c1af861322361e2c1cf891706d205e454741b189ae14ac3e28aad03620b8c3c5839f06be0da480d906f20d2195c6654bf58502) (q (ReplayFast.packedGroup 6 0x1d9c49f893d24da236ca2a9252a427031c36d91cd23ff1a3416a51f18d3a4d84893820b0c4e586438351eda252235a8edc741073e1e3a8e9c64b0e0d32fe36787710d564f1264ac5912d4531b62b494ba8c031a9c3004c5b8d5a0aca61ed0ff22525262602c6852389215e961929a871315a4b42422184525ad4b5b41b18e4a178c8a6833482e708840b981b10712215c1cb8c9490af0e241108c5b02e61efc1b4835f072a414238dcc05187a133465f438982e6088413a81b102ea0e541d8838884432e6c1108c5b2779088662d836906be05cc1108be718b62ce41d3871b08ce1adc0d8877104e25cf461291db18d213fc26683b520a91c6e3b58c6d23a6469c38d8856a3b705cc0d8856b2ca1474e90c89352d9546460679574a2d71acc13886cf05da1c2c38382b50ca253c26d3c78b2091316e0d88c5b177a05ca62dc1730362316c5cd81b10a82369ca778c6ca2335ba4ac1855e9c1b03340f74c93a8fa0fd42178708977b15aca054b8d8f3620e2555c4571555248635487b30f1905ce0b98921073e0e64b728c92955716442ad492198da248455583690f7e0d7c7148e2502e60e8c5c683ab06be0da43df83af20b92e361af82212e2e215c5ac4aab836205ac0b98391155624845c68bbd148a291c66183a906be5a64a388867122e0b8416e973b07812e360b983911556248487e9119075605cc4908391155643f488c87470d4606c498186c7171a4f6c5cd850b1c192e36b388b8ca23306c42a08bbf2ac6484a74cc6c71cb1324e4908c6e98cb1a946324921836224840ba8c9323712d5e7cd905692432e6c5ab81b102e60e8c2b58c9302d606c42ac872f29ca248270ec53f1e652aae0d8854104422aac55f8af126aa469a5abcb9b02e60e7c5ab4e0d947e31b246acb1d11a9335e42d871b06d51eb62ab81930abd1c7e3d6871f0f61324e2c981b082e706c40b98e0d192632562b58c950e5233ea649ce0d02e606c40ba856b2232335c3d387910e4e1ca46494e0d82e606c470687bf0c860da41af90509c1b38741b4835f1c123834b648857167138768a88172992b15ac649872719f5324e0ba856b07162c2e346855c82e705cc585879703623884b724c658d8e10fc9f04b0b973605cc1108c65157e2c2c5784c6584423194352967118d931966028b7d8d4659c20b9c1b1192a38746d381b1044205cc5be835f18ca592c8b54c658f66324caee905082e71b640b98921924231a20b9c2211d3205cc6328c929d332afcb8a975128e2300431382db0d521ecc3834e1d977e2bcc70e8b591c431d042b58cfa9c3b088460381b12e92592c65b4c938d961ecc6494da7874e2e6a64acb571735323e894946896af06c42a093552d911c7e36587c483631c7c0d88399036205a48ff81b092374b7c3ce471f8e3e1e5c3df82210aea246c5aac36915ef0d7c83c491b92362d5238fc1b10e3e0e645ab8af7192e1da438f81b1044215d43df8cc31d32469c497839116b20d947ce4af78e3e06c41cc8af6968b0e3439887b095ef2d5c38f891b044215d40d8836906be38747108af70a1a2d148fe91d102ae5daa5a2c8bd1182590c49991a695ef32545a291a710af3e74497471f83622d546d38857192e1da428683690e3e2bcc3c3c169075e23d23c1c6c9191d1c7e3a58b5906ca088438f97091c124144105821505021e0c3c38cb7122e2bdc301485796aa215c0d84da7adb206c267dc79123e21e5248dc3910361215e42b891a977346448e841b1973606c462b850d07521d1c5dc4c93a2621aa4649878f21061d04648c3e516a5323e32596470c012ffe34e83e50d521db436782ed117209c421e940d056a082c050948726c12ee617d96ae96171a84b3841b1836231ba570c69d2dc24d823b0c2fb074e0d7c3a5953d10a621a448c92408e3f301ca6e904d196e549c1f283f5210106c65cd871f0362215c570876116162d5c1af836920f2064c0cf81a5034e2ee2585c3a116152b8638f839f03611d863b586a9073e0da41af87610a1a2b84979878d0e4253944768577074a2ffc57791d11c3a474a5ffc221163e2ffca8f83a1157d2b863b0850d04420e7c1af83690326067c0d281a707422b845dccf7d1f623cd475c80d3026a5d04a914ae186be0da43b58b1f157e0be43a583a718ce4a1ca9e885d10a64dcc1a88cfb1b4e04bc0b147618d520e7c1af876b168a1d2c1d382fb0742323c570873f250e217442588db291e0c7410586030c4e192c3b08c910a324d2238fc1b117721c7a577c69d07ca110436586a929ca15dc8e888bf24da223c577912697731d045dc51d3917a4dcc5a94c93a8fa0fd4217870497730d7c1b4885720a12d5e1108be695df189ca4649e79182474238fc1b110ae44c4110878f0d521c7c4f38bb88e3f215c3c786a90d6e2c2c17d83a70e9614343b58e4b2a7a1c7c429886924324eec9438aee96172b84b8a8c9290af1ecc0bc41b196aa31bc42b82210aea0d7c1b48e1d255a06c458591d3177906c61af822123b629145ab8c05192a0bec3a583a72e425d2c286953d03620f04429891923d9215e5cd82210aea215c74c92ad23b632543a582fb0a1a494c1cd885d250e2bc25aac2210aea2d54b6fc7bf21312d56110857516aa0da41af904cad97469c636522f9e9a43b428e90c296ab08842ba909910af215c3e24221ad96) (ReplayFast.packedGroup 6 0x158c48e94dd121e1ee4920867d28110e0654d855b243a15dc1d6874b22fa19a433682fb02e65e4429589191512216c285838102ae15ac2ac4a9bae8e2b341d6874b0ab64874a6d82fb188e48c46428c9f14962a6a64fc2fb075a156c90e91a90e9645f43348acd2462311c276835f0d7619842978ca30d5a1d2c13882ed05625874a67820b0c4e489448f891924da5ab42fa8c9e99470eb417d876b1946143413882ed2c6608cc4b24c47959a05ccba78c60959b5d1c93d85650ab648742bb83ad0e9645f436386690cda536c297879705f61efc0b997910a56247c48c8a8924da216c2858381250e055c2af867d08ae11446268be1159a0bb48b591f1188d49ee2ad921d0aee0eb43a5917d0d8e19b448784571859243eb9b890e9537156c90e8577075a1d2c8be86bb29b62bac943885d10aa49ea54cc2ed2c39156e49e8855075a0bec3a5835f069e08cc49d885b250e4a9c2ad88db0a5e5e44a4b922502e6189c2b894dd2de61c843a08a99262a18ac93a8a9aade7156c49e88db2f2205cc2b8852f0f221ee449d885b250e4a9c4a187d510aa5e1298aca9d2d2a2a62953c55b262a502c2b8893d11b64a9a98ac93b0e960bec98a96f3292e5ab42ed8b3aade724f446d855b0a5e53742b892a6a62b4c54a4b8b36a62b24f446d855b0d6e14bc2b587950e4e5d14953d79102e5156eba3893b10b60bec2ad92a7250e24f446d893b0e962b74b5692250bb6189cb7952a7a92e2d02914c3cf07dd156e6309795127a21541d6874b05f605cc1af835124520494297856502d65d14b9181f50b0e5d640d785130a2244742ad81df0cfa117402293cb262a009a914c797075a14bcb8b87bd10aa0bec3a5835f069e08cc1a881250ed61b3c2b2816b2e8a5c8c0fa858715565d640d7850b0e5e144c28881ad223a156c0ef81230cfa1a3422e8045279601f415880272452087c31292a724a55c5e0fa9716af2b24f4bc9c8db2f212db60e38b6ca9cf1ab436794e6af2314ac8cb578f8d9a1302bc6c4d10dcd5e2e26b86970dcd5e2635f86e2af0f134460c54cf8d92533ab46c9192d1a245a9acc6cd26b1519e9a5946728b95dae3418490ae9f1d2c48857418e821e42ab1c5270ba520be45b882ea9771dac135869911e1244617d876b0af61434ab1490f875a0bec3b58381122252ec42e8669121d5c5646d966ead7f1db4b5f52419662490459656ed89da162c2ea56b18d5613d421c84312dda52caa51d7490afe5ac2a15c6c92c954dbe35b936e923b158c48e49658db625929eec4250fb949ee3a582fb19520d7ca3880c709da0d3c16d84c3046627fa5aac35f06a1297613886cf05da0b424ffc68d05a526760fd942b0435259606382d28a5f0eb43a582fb2e8e25941af96992d5e59bca4b88d710ce245c286885507820efc8cb922506a20d3c097824101b214bc29585170c4e00fc4ce89ff14724a3a4cec2fb0e960eb4b37885506a200fc1a7824127ba5d1c141899d0f9e211441886bf0432528c1368234933b00bc4ce85f7269629724ffc3ad2d32245c8cb852b02e60bec3a5835f2cde21541a8803f10ce0f041df80d9069e0904b57850b12ca5d1c2b295af2e825d3c90c894322fa1b1c4ff928e92cb0eb43a582fb12ca5abca4b850d073e2cda4b2c965075a1d2c17d927a92cb2d541d6874b05f62594b5794970a1a5c5459b839d15a125965aa83ad0e960bec1af96992d5e59bca4b8867122e142c42a83c1077e465c1a8834f025e090406c852f0a5600fc0b985632ed60e74b8a97852432250ca6d896510895e168cb852b27762b62b8ad71504d6528c3638c2895ef465c28c8af706523d32bb5c3ad0e965dac49d885b0b0e4ce4bc1c1570ab12d561cf8b54a4f75a64b5789170a16465c93d97718a5605ca885c57d22152d561d6874b05f62d540b9852b26b659ba5aac7b90ae22d52ba0c4572e8252eabb5d4db22fa5d9e3638b30ae931b1c2bf87a0ae8f1d2cb9e52d18ab2156c39392d0ae8309ac56e573d85f65cee1d6971eae2f1594b8b572184e20b4ab8bc58702d60a842e9814d03595c2633e86830e0d5bce9a58c768543174cb1885d485230a44150868eadcb0414b6856e18d921882b42c56f09ea1752653cca7035e1324b4242fd8bc20bf43f156d98eb61b8c2939770ad9702bc229848ead93050409448d58e862352331c50d0cc55afe36d88b8acdb59b43c65499a2da4a823bfc77f06f1474e36491d28cc75264331866926053016119834e82df30140b756b790960c6a5d4c569175143e63a5835b21f15ad633c9423092210bc283531b8d6a4c6ab51c8bb0a1a152c33796aca687176c9a192a0ad171c84b5f564b8d4e192cb25539fa73e24bab42c0a108d559b63938556a9770eb417d85570aba15dc0ab94bb0f39490692094da91db1c84476565184d6528aa24d4490abd592ebc286208efb216c3e8877cac8f05ac55551d38d4e474ab21c4370a01588635f9620ac3344cc1685563a43a4d4c49e866924a5485e13590fd242e0de2a72ce5f2cd952ee8878380a9331d944869253127624bcb45548f8e8e47929a9c7690f3224f49a9893aa91b179432a8ea2a90f4a0c95554558bfe12229dec6370d261d1c49f893d248249b446d83138bea0c4c3ae5361873e50229aac5770f394ab692988bd0a8944e629091390a89490631b85db0e8e))))) (q (q (q (ReplayFast.packedGroup 6 0xf9460f4331af6641fc84f83311fe95f063a097bf19ce5c3ca558bd48e471d0467397b3254224a48e1892f114e24c4447872318a613342688c1f1982558e1cd856f21311c8e26497b30d261c943919563195e1434a218c1f07ca135c8e884410a46147c660857703ea2b92bdfc7212f7e1634b9857bf8e821c843e2960aaf7b1434a3952518a1a4942bdbc58f2f6d5cf63a7973caf671d0cbd98c74af77028c3e257b9876a0b42bdbc4570abd5eceb8787432f655ed6216825f0cbd5ece0298b9caf6347f48af91a6af5f15bc05a86b927755eb635591d4af570d7cb4783c0a44f160c91357a9875245f4bd3d16d0ef55e96bc883ab2d195e8e0298b9eaf431d2434a862d29515e7e363857f0f315e763939598af37014c5e457998f2e028abcbc62d0c523342bcac28708d94ef69de948eaf0b4744a449394af0710ac205575b88ae163c2ab57598d421c549619246aea303b4179574f89323db2ad6c4372b595d2e1b2875cae8f0b8c48750eb8ae643aaba2c7b30a6a43b29edc16b27b524ae4958778ae6f1d1c3cc490d85ee2432b93c79f0eef1ddc49d57118e9e5272b82c0c709815b56384870d0d521efa91dc23f2475596606995d4aacb10c401c804501c648ca9e2d0391e5614748174f9d9096236c9e996d52ca938a61dd905c979b03a41794a4b84f65592424c6ab0e121c1c27a87be8a87014cb888f9d0a860e6458b46ed8a1a147a2a1cf9d2e220da402985430c4e0d7c1cc83a1156e1bb49e9884f12465e44b8281728ddb082c10a91771791150e17b876d06be014c3a59225123222ec42493d304160e641d089cf13962adc9458bc90d5e1cfc30186090866150c97980a30f8659643768bcd2e4e2ed40b59205278a5b6a2a1c73f0d5e0e642b8857303261e2c2b58173170e3df47148e25176a292c2a191d09f3b5c5cb88836900a632345d3835f1c4a1d941ca8b431f3a24bc87e8ade95cb149c28e8ae4ae2f028c3df571180a648045d35705814615c483c486d82d621b2b79c44d09d21222b5bc59b20915a8e006881902b91536b51854ca4431aac8da873924424752b56d0fd042a5adc49756a382ae4b928f4c4e90d9a47a2b4bd69724d24a82b3dc41d08425832b36c1c305a54d1e3559346a8bb09c4176839b28b9593e22088f0ac9745dca69861eac6715c43e15605a32e24649b6c85b0fa24db4907499d847e2672a46c5e3291906c639c81b0a3ab1dcc8ea51438ee2450aa67c6a7299d56662b29744a6a31aac9a848b98eda22e2ab1c5912eb54dd634f9374a3e71eccb3d4c59808a47ca2b1c7b50ac5080e1019598922b15ac1cc817507161ca462c8914a9df01dc28454718c4e18ac30e8cd8a5131a7c9ba82152511514e34f862b26ea514c97445858d3a45aa2b1c5850ac651c43c6966d0e421a0ca4054718b0a19e433e94810e5e155a23cc6cf05da11e204cc0992e094b462b8816b0b0e4b42a24c4350a01502635b964e95af1d4c56b53bb89ea123c2459423089e5714a5953a38d9e52ca9a3c4f50e154ce627484bca62b097c19952a78992123a93dc35b24ef0da48394c4780fa311a26cc0d909b1475e1cf91d6a4831ed48f8c57125e5475e2b89740949714ac4868a4a963b1abc58e516b87ca319a0b7d7110ee215a40b7511f8fae0de2653c0750a01328e063817c98cf132cb024c598cfa1e52623c0750a052ea636084d10dc52d4635e86e284df1abc39f852b114e236c1374af7a3865d52572c4690992175a525c7e31232228c137d3472259014e029826e90a304b427d476182d6077a029c0530b1a1d84029838101460ed48df405380a609ba27dc0f72745014e02983810146161c2b28a4a80a713ec02983a7070253bc65844fb8702028c27d85630b0e292a27dc7610d520e04051885105b613ecba8862724ed13ee029838101460d7c27d485180a60e0405194712e9621423b0c76104dd2b8e2bb85a294970e9c3a582fb1496216ca9e93390a165e0a3b0c38101461d8454dc58d25991d863b0826e921f1a5c8eb477d82d62ea23b0c77d0aca1d843de8381121e32323bec26f0ec20e9c1c082fb0b32014c6588cab0ef61df4494885310d244a49dd4a4b86be21a448c83c1232e07a4ab144fb90a22bb4188836907424142029c4fb00a5243e1d3835f05f628fc3be90792132246457b836880a70e9c1af874b05f6143402947618ec209be137817290a32bb49b78b5084df13ec17d874b074e0d7cbc8891710a20d4448c885b0a56447c5718379025e09bc9f344fbaf222464295835f0e960bec27d96a28ec315c41c080a306be243c1cf852e80a754f4633885310d21d841a883c100a656ba487c7910e8214be1b49078870314bc54d838115120eb43a582fb1496243a566cbed2e6a2cf22adc157194d0e061c08a9b0ab648741d6874b22fa1aec8d4852f0f2e0bec0b9974f159a311c1af94972f22246448b885b10a24a1c1a7823315ca328c98d964b15a231645ff8be499471d0459b4ae595ca031c64fc27105da0b4a623c1732e9e243a566c55b02e65d3c1c083ad0e9645f43638c2295131aa43dc891d8ae21e4a487c381075a156ca6d8c5c87032a6c2ad921d0aee0eb43a5917d0cd219b417d838108ae243c2b181732f2214ac48c8a8910b6142ca244381a92e2a6c2ad921d0aee0eb43a5917d0d8e19b429782fb0702) (ReplayFast.packedGroup 6 0xeec1d78330a93b40bc2f88fe0a90307dc3a097bb2ac54c5e12a82f305824c5c8b55455994a07dc31386c9014652ca652ca410a4a5ecc143862b03ee3294286977d28aa312c8d285771ed15156bd982870c5607dc31b8cd90c4e028c8f4516b80a62f42520c7271979190e0298bd68a4b07dc3a08c8c8a1f5ecc1f284610d3607dc14387430e821c9cb8b92a11262223cb8c916b02e6143c264856528a9143e14397b30d364a84498888f2e3210fc1f2846d01ae49b49ca802f224e18fc31e892f11b6229c0fb83112902149c28f85250e2a1434287864314824af2a40d7b30d360a1c9508931111e5c64264916b02e607dc3a09717293a52042eb549daf6607dc34d857710ae318aa40c287099607d40b95455a1865ba41f983f507b607d42ec4f69850e5ecc0fb87412e2e4a8449788db1ed205cc2b781f50ba64b6e2939196a4bb051cb184f69850e07dc3a097170b3214ac92e92da998307dc5f98f6919825ecc34d94550aee165442b8bd8a8ab1c84b984cc1af663da41438cc102e64ede95092e9af2624ba660c6d103ee1c846608be49ed31d045f84cc181465202321c5310ebe04dc29241f7850e07dc321872719823da414381f70e8e5e74bd281729ed307dc39393db0e8230b2660c57d198113ee1f28525218204dc77884fb1ed144de1c08b8a86a70e045d942ff87524c0a0fbc1f707020a1a0fbc1f72e1e1d045d241f7850e1d1cbd98729276e4a8449491c321fe07dc8da81572d8e19aca4e41f7850e5ecc950892f11b60bfc31581f7173d0bfe912828683ef1c8436a94c1050e5ecc950892f0a1a229c4a589292386236c42a87470ece4d0c321857b02e615fc2bb86270c7a18fc30e861f07560d7c8cb82ff226e08cc11b92e90a620d4c3358125007e049cb63880d02ae2e244d887df018e03240ef81f701014edeb878b98a6af1afc3a38931125e24a447788db21fe1b943ae83b729b54c2693491a6a5fb1aecbbf4e9987563a62974c747293245f2670c91f2db131fe355844d018e13a4a2a96249617037406b828c8c870a1c58582872f661d041d5835f271624f446d92e918fe0a1cbd983ab271624f446d89430faa33849a297710e8e0d7ca2d8741190a1b2432152e587022e5296ed1c32611450ebaa8ff58a0a5e7a670cff519c20a1c3a387410756318448d8bf09feb338414383810e822e94394976499c30a1c585cb0b2f653306acc817296171d1c34d83ab26ad190e14386ab09ea5dfa0bac7270aca05d458592e48a9b0eac46942878a9a5ecc1438643254224a489490ff2e1e2e8c660857b177533063938cc127b6317a660cc5f0a9a0a1cbd992a10e4e05ac992869b185624c4447916b17dd2eee1d4863a8c874b7464542bb8cea5e52143d7b30a9a526414382bb174515861d591a9173d0aee2b082bb0e9e0eacba48c6b0a9a1ca461591b52d82055cbd88bee8ac31584143970f1761158614386432f3a2eea15dd2dd050e5c3c5ea4287a5ba5ecc2a6869b050e0aec6358561014632bc2868779126224bc494888f114e470c66085770b1646946294cc18a1a07d4b428c1f08820f9461d8ae50a3d18ee3cf879d0cda4eda2b0c54d19c25eca15dc54d25ba5ecc34d82bb2ce2330215dc54d2f661c9c15d83a925fa4a840ab892921fe18ec2bb8583238230aa15dc2870d9e4b743a187250e42028c7fa8c1f0d5613d4228856129664d1c8a1848904c60aec2ff84332cd7189432d4ff5a5ba0a1c367854d2f661a6c1f28ff50ef2189c498888f2cd619d4135846915fe132454c566baf66153434d87791252520e894920ea5bb4b743908c5f26e3164cb9852dda5ba1534bd9869b0e42215c2bb9730a5bb30ac937c7212235446627a92dca17f196c3864cbd82d64c92636c0b509ea5a6c2b794352d1130ee28683e50a45300e2c584be8f7748644a191c08e471d9c363843f11e2217c49f937106f118e61f2948327290a1e31c828718bd18e693785770e4e31b464197b318761c8c3cb87410b321eec93786390aee1d0c6018bdf09fe0f9426b90bf02d64462601c727180530ee31c926f0aee1c9cbce8c3b1807115cb3546398e4649bc2be854d0aee1c9cbdf85570c72159465e46398e4e5ecc31c8c6d0e4e300abdfc72324de15f439384512f7e300eacc8c02af7f49bc391857d2f66153439386392b3232f2937c74119125ecc950872319061afc49490ff0e9e1e6231cc69307ca18e48d342878e460a1c937857b18d549be2a687230e9e4c4a8c4c69307ca11048e884d724dd24463a789108a9b1d0464442878e823224bd992a10a9a166418896c119060a1c5f7454d8e821c8c2a683a9231231442bf91c1127622ecbaf5189af661c8c670c69b2ce1153639187672f66176c3a0850d231233846288bd30d261b042bf84452f7e24fc49d88f11176099c2a657bf8e465d761d591c0a3131a6c8cc8c2a905f1afc3cf463b8aca156231cd1892eb90a1e49788a71262223c936850d0d361d941f29757272a449c9c685230a3e07f431d8639050e04e410b882f0a653fd68938ce3a4d21de2391d7b30e825efc67187bd19ce1a4c950893111de5f0457f87231fea33743148b509feb5efc67187410f7a339cb878bd52f822bfc39182712f664a844949129126223bc34987430e421b54907866d0dce1b8c16d86270c3a17fc1cd91c52106)) (q (ReplayFast.packedGroup 6 0x178c2f38573242a0fcc1f28e30afa75f4c6e3878b1ba55f4e23385e315ea5f4c680878b1a195f4e14497d31be95fe66808e3108ca38e2a84c5e30bce54141f9856f2f393576a848d5cafef33cc6d282891b4125ce4bb89732c0d5fd66c18d87051233c29d8c7370d121ce433d85e90bce0acc0d080ad031e4ec2bf9c0ad056d389e37f8e26afe31ce439283a3032e0ce2bf7c38d07455fb66f88dc3051233f2bf5cdc10be2378abf4c59f07855f9eb03838cafcb5df4b8b8e4c99b35f9466c5215a42a307abf2c6272fc319ec34097e0afc72bfc3158af8afc35c5c38357df885e5412beec72d0e721ccc2f2872508520f5abedd6070715546ea8d8da0afb3551c6d657d78d1219ec17682b2a4e71a1c33d9272af8f0c646e84cd9afae336405197c6afaf1f0cbe757d59a8a14746fb57d38f1637f2be8c07300d61cb439b87390e661c940cc818725715f3e2f185e50caa5f0ebe18cd89c07375c70182891a255f366eb8e2706323572be5c72d0e6e1ce43998725037e06e495c57c98bc6179403c80770cb15f1ea4697c18bca5f02be2d4f71b795f0e2f28ea32f83332431b862919b933262f185e51992334abdfc6e11c055d0639c87250672178c2f28ea31bae389c6ae83192e815e4e08192b4aeff55b46d6577d8bc617a414e977b84b608aaaa2cdbd2a8a3692bbcd6330f295dde10a8afa99b3178c2f297770caa3362bbbd7772ef65d8c18885e3199e17a42338afb045e08546e183651905447e13582f9077a0ee488f92aaaeef2dbcbbe977719b20e7cbb14cd98bc6333c2f2977919b15dee2f18ccf0bca3364bbd977f2f255ece17c826b042a4aac426831aaf4b374c2f88e68af3b1a1c2f1867b0bce10bcbcac48f07e55dfe2f18ccf0bca3364641862b2efe119c1cf91faaf27178c66785e519b25df432a8c830c56178c66786890cf65e4ca768b6f1baa085457d82b3034e3a5abc9c39f2eff1ef4a46577d8bc6333c2f28cd92ef7320c31586551c9155ae085956aaef3320c3158ea2aeef178c2f28654aec7028c3e05749886e489aba0cb7316c618ac5b5573b8cfe1a143835235886a48d29e1d3c3125d5cde34a9198adb305cc63556cd9fa643942cf90f0ad533f4c87685a121c9589e81e90b307763f4aa5bc6792c4d4e7e3a3857b2ee24b74a5b50e3aee21d7a869d39f0ef13c2e8718f0b0932434ab51cf050942432a86bc6270c013c3e87390d709323c3ab4dc6d7089a131a92fc57924bd47de366804b008a11348fb56898d8e5cdab37c6d10ea65302b29c06700d614eab24c6cd0cfa12a43825455885610d425e4ca3a39a515465153578d2a4d5c3bc55a3806e568aae6c42b2b9a3b72634cc690af6317293fc74f075649fab22c9f913ee009a308c62b0c21285e5d0817f0aee5914a628a17298559161d78ba0a5af4b5c05e4da79b4e41a2abbc5652ec53efe2cd8fbe944f05fcabb87310e76289a83ac08520e958c61dd907eabc3012caf056038d6e1e52afdc7c328113cde8408f370a3a423aab1c3a928d152ce36b87c50f5d52762c680a3259952060509778a80f1134a035471909659baa2ac42908154ee60ba87710d0e1174bbb53398ee25dec2af47438a22144c33e8742a62f0e7cba053098a1a494a95ec595259949ce05784908cef19dcba452278bca178c32d51e38d4240aa42cc26b075221628b7c6a923b542964608941118648645dd44078c4a187c1ea84069ed3097c115427f861609fc1c64d4782ea0cec19b825d266933560ba8cfa8a8f15242a3866b0e2a1e82660c4452c8932ee0488026994b1b743e14c4b8e3a1c54b9d4c1588a2159cafd4ae3aee2322a538c175006e00d419c4a6fa4b6318a46ac17500e200dc01a806f2d511d0e22e845111a91d062cf90a4850f1edc8f141f7889a4ce20bac17503ee028cbd98741050e4a8449788db2ee2465c1434741850e1d043a18a4180a62e920bad64902e9289eb6687b0923f1ae48b74743a2a205d22d4c6ad2ca51496893926d123e14ac89687152595143e34d93b9254113ee24481a709190cc6984912682eb0a1cbd9852502ea4a8466a892e82eb0a1cbd9863703ee321c0fb83112f660a1c29281750662143c27d8cc085fb0bf4b5144fb8c7e18f428691a7125e229c4a58a2709f5143e31f862b0c7a0c4460a8a7114de13ee1f2850d0d36469cbd88931125e49b444788a71a8e58349c68c3b0a3e040406b8139257905d6bd982870c5607dc64084fb02ea07dc631417582ea14941988cc103ee0a1c393850f244e014c5cb44fb8e861c8436486270c3a17fc1988cc12f66149434d828706220f940b997710ef224bc45388db2c06312c27d433194821b3c14386270662290429297b3254224cc3e98ae30b51312e3a087be8b531aaca59870502e65dc426485a895c707dc3a0971694830a1cbd9863703ee321a198d7b3050e18dc0fb8c8706622904bd985250d360a1c315862703ee1d043df91e9194a2b8c65d97bd18952b8ebd9828703ee14945208331194a189c3a087bf23d21aac364870509922b8a652d3b7192d2b8e14397b302e65dc495089330fa62b8c7b44331994a5ecc14386370c4e07dc3a187410e425154bdd86d528e2187ca4083310bfe4534b80835f24e50cc6bd982870c6e07dca2a87412f76329431387430e4251c430f85ff262e52048a6916b293a) (q (ReplayFast.packedGroup 6 0x5df419b954eabd31044bfe9540aae355c46fb95e91b62581c69580cb236159b61a383411ae206fc7295607858e0d0472955e9877203346598e52aae3036406a93b19b6246c66829185833638c28bac2630dfe196280cc13502393986bbd8283014935be1de8df69a47033406c8d229a8b1a2433d97f295eb55c47054a6384b25d224d1c62b0c52320a296cd69020635121c2c6810d125ae20d8caf5074a1a0434496b915ea268cc0283a5036214b434086890bca0e9c58b83571c160e1453182d105aa37c489983bb276206f46d449a395ea0e94344873922e906c60d88af5074a1a0434485e5134644ccbf282d094c7178c5e481b117ae1a6c2f28b9f05b60bb45e886290d7a46124d1c52d0e721c9419c8a7115ea0e94340868914c60124a7f89a305a9298e29687390e4a0ce45388af5074a1a0434482d9008a268e08f80c1231525ce1a48d6a870b2adc2f18bc90a5a17a411795e9162d06c62338d6f03620e7c6b7852d0e720e144d19237162d0e162f484670bc608bc6b783850d121ce457a83a5071a14b4531977912e5298e2f18a63246d0e1629685e317925de455b41b195ea0e9429686890e72178c2f4838517922adc0d8822f2ef22c5a0d8c6810d121ce439281b1066a5dec1684e279c460d046f64d6f874e2bd266ccd49077a351257cc6ff20312bd66b78af52c0e2be471397cf05da5df429687390e4a0e8c19c818b0342047c5388e6119b246c2b03ce2715f235bcbbe852d2c0e5d0401a9236ac0f2be4bfe8073246d53fe2f285e904aa08ea91bd607009248da94cd4ff1b5148de3408689075e48dcb034e2781462bd43df4cd9951a273ca55897695f32bd46b7852d0d021a2439c925715f2268c66c8e272cda4a6416981c32e2e53a294cc52d0bca44cc94c97c52fe206fc9d8566d95f21a2434092570e7214b44d196078e72603a66ccaf519b1268e53889a295f32be457a96072fc21ef2b03c6810cf61c1cbe14af98c4e389c1d78af8812f00d42f485e7012e04140134e278d021a2416892991cb92be61888af51ade0e8c1ab86890d02495c296867b1c1e388ca85929905660b4c01981d527612bd66b7839f1ade14b4b67960715ea5e4c33d87250f1a067ca744af588ce178c57a85e515f214b42f4822f1b86389cbbb86292032388a713c52d1c4e119c29697e31c45581e2f184670a5a17a411796cf2a02383c6b797792c0e59b4be082db075e51bc5e457c18a5a1a0433d87072f271e2c70f566d8bc6299c53185e908ce08bc29686810e6e1a2439c85e7253259b4bf682d3011e06840c7802703aa0452b36c52d1c4d581e2f184670a5a17a41178dc32eee0b8c6f890190a5a5f0471155018a862dca80cd7c920314a662f285e904b208ea6b7c52d1c1638b46b7872508ce14b434086890e725b3c19a81b12ef659b4bbf4d6f8a5a382ca808d6f2c0e4a64bed56078a5a581c705950113465f6ab03c7390d120e2c705950114e2581a6b7d815303635bc2968e0b2a02072c0df81d51b1e5dfc6d68d2901160b040668ddf01761fcc414979316ea2c5caa78dc729564eaabc9c7390bc617a43928a71066a0cdc9d49792b03760542968e0b0d121ce433d85e50bd21c941a38ddf047644cc8a5833515422dd4a558b16b02b14b41ab8e0aaa03011c0249500b027359c6bd860f1ae553fea7f8da282cf059c8c5577986ae57a610a8dc2aa0335bc1a38dde9cf339e47374cb7996e36ca296c52d285254129c0d381084a108c73d5381a7023a3a90ac5e30bce540273cce830c1e379a664c5e30bce15a41f94cb79b46183c6de4a6588c20fca324ce791d4514b690a852d064e53b2296d215304633249d798150a5a054cc0d95e88a5b60542f1981314ca607c9d7927d2a864854bbc8cc90dba028c65b981d304214b4745878b2e2d14b628e852b0a5a355c32481ed033e34fac10d81d1a9e399c29581391cd219240f6819f1b61607620f84251ccd604e90a9813276a6054c0e9716b0275de4c0f97eb242a33249d786810cf6179413087073042604c30780a306d21efc66e83932f45608e1948368b04301fc9d2581f8bca17a4a6a581da42a19ec3c5936106d16056c0a8d5cb027398c2f88dcca42b33249d786810cf6604c90a981cafa734149ebcd0b0a3a33b290ad81f0e72178c2f4872506d21efc23393d72ef2607c3df83690cf61c943ca814b0656068cb7392152fa5607e664981f0f725c5ac0fd81319924ebc340867b303b1c1cb73814b1ab9604e66493af0d0219ec0a998173026606e0a986810cf61724c0cd6e70e11605e0a995e9abd20dbac0ac15319924ebc340867b30275b9c3834e799bde183c73c577999924ebc340867b1d465de40a9836f2dce01fc38498118b9214fac07d60723695de69d78e49275e39ac7479779034a3a5abbcc51d1ab533262f485e319920974115846729da0c9cbb18e4c9993603c664867b0e4a5de43de8cc8b01f33243de980d873e0da2c05c2612d8560267518e6d0be2375ac03d51b1b7933269d785e31d4639b46eb85f11992333abead7d51bf55dde667977716dd5f6e34487392fb560161d389caa5d7178c2f2843725d54ebe2f282650bc64ebac01cc1f00a62e1a8f6d37523da51a2c00c4392ff95ffe1329748affb098c91357e38bc61794bf18af4aff7543cb6c577b8bc617a4bbd52158bca) (ReplayFast.packedGroup 6 0x147188cc9033638d2664ce311cc61a1c34080b909823322733c5e30bfe39ba729c0051ca639acbef8e671ccb06540cc8e649ccf2fd4bef8e8308320fdc34080b90d12399c8c294ff05b1461605c86810d120b52733cd530d0e1a0405c84c1230a0b0473c85e513ea00e473397caa30b00b4741803d017237e4aa5824f2cba39ec09c87dd0fd2178c2f383f31cfe118424395eb1a111fde41b87f69cd3178c2f28e689ceb105cb0f4e6bafbe36d2734c70123bd394e0028e531b7203442f185e707e6118424393e519e5394e002868707ee1a0405c84c90982178c2f38e6707e6332605c8e65199259742b795052fa211843968681037e07043d896631ca606c2733c19d03363902732c6870bc619ec2f397949cc7178c2f383f29cc33a8cbdf8e869ca7342c6848d0f0b3653aa718c5e30bfd1f9e3f394ea9c233a0424c8e7495f3011c0858af89bff12742508e6e9bef4fa40524de381a656ba6e5c0fd024d36c6034806b244d364e6a78c6a9ae301149a74d6f8e06509a6a7c5e30bca32e2695c1032315341637e8654800b00147344097808a025a65dc14d199500160028d4f034a38c232cd24b2aa1002ebb88532800b00147308e11022e09341248df72a9e372a002c6591cc2384409b80051ae203dc0058d051a5604749d88cba9a57398470885e30bd20c4418c8dcb1c620aa4117400b800a35c407b803f0cb239947308e11026e045c01685e30bd2035c65d811d06220c646e5954f2a1608bc6fb8e6b2a82002a65dc03f1cca39847088137005a17942f388010fbe104420a966c800b39847088db1100200146e5957f2362364a57cc5e90bce00cc65d40058cb2399457c8d6f1cc2384409b80051a5636c440081170e721c946f18311066e047407c97c11b25378e73081172a9e37dc01e8e11026e00b42f185e92a1608bc735800b850637fa002c6591cca2be46d888011ade011c7308e11026e00b42f185e91ca637dc0028dcb006e55ac6c980f9023a0c4419e950b045e38c46f18e6b05060aa46598d0524964a3a002cdb11002394c6fb86591cca2be46b780471cc2384409b802d063255fc08e8d93000a002cab587d90066209c6828289042d394e7308e11022e553c6e5957f0392364a57cce611c2203740688df71a562be47294db18cb24ec46d84e538586378a6d8c6591cca35bc7308e11026e00b4340867b0fbe010c020803d1cc6378c6958db1085610b47338e6b05861d646fb87090dc2320a6d8c02d0cb239946b78e611c2204dc3ef80432c0d35be20884152c0d19667308e11026e045c39c87252476364c07c865906220ce408e954f0ff637dc3f78d6f232234aa6b7ce61022e1ce439286590672553c6fb8e11077a0edc6d881c31ca519667308e11230a36c46b791851b62398470893a50cb234aa9d2c3b9058e394a32cd1851b6248ec6c980f91cc2384409b8659023a1fec3f79341819a55d28c2ce611c22461457c94ff1bc546169a08dcb2476364c07c8e611c2204dc32c811d10021fac6fb91851a0a0a249475341a476364c07c8e611c2204dc32c811d10021fac08b85e30bd2553c1178df705064a3c68282a91c614a3e04380d50149196691d8d931cc2384432c8137022e00b42f185e90632372c718954f2a1608bc19e82a91bee39ac1418de31a0a035402095510fd25d043ee523ba47657b46d8523b9cc238441dc83bd1ca637dc1608af91bc519662f185e5047a09441268e6b1bee1c0421b86589cc339848d8d7c11c6139b62ce928f2be9398691d8e6d1b624d049258d932362341407c8e610ffa1a04343811d00ae04e409695b31cce35c4b2f8461086a56749d280c7098d48ee9a0924b1b2646c468293d5247637da9eac0d527aa554291dce6d1b620c440a791f89cdb364c8d88d051cc24d04925955305064f546fb826101e20bcc3818e6ca36346146c980f926821ff46d881352bba0472730c02d303e378c02093b11cc237dc12091b11b6204d4732923b2a721f743f9884505064f547188d050d0e19ec27d818f2796364caba8d2aa36339846fb93412762492c8d893d52aa2364caf6c1871cd14f562f185e905060a249ea8dca9cc33984bbc8db09cc35e4c69595ed1a0a02149a0981f1bc64ec402095391cca492c01681351cc2372caf5823f0fba207c3f980bd099607baaf6d7931a56607c6f193b1008254e401685e30bd24ea46e5823f1c62063c6c9808b033636c409a95eca03303e480c57c38d0e19ec15181a709124f2abc9d81f2f26378abe0c1931cd15e4e1638e53069245d46b857799c62067c73453b19cca035c06d93b0aa731044a9c5341b03e4d046b88809120959b62058e62aa73178c2f29538a6834d048ba8df6aae31fc4aa1c0cb2b794d069a08e530d021a2416d81d505a554e6acb9540a6830e94340868922ea0b4291dc5e30bca1b7437086551cd545d60a296e69967010412287d895f345d457c80350486010434386890bc617a41a383411ae2394c0238103231659b40ea81cb013e36c46958d93275204ec65995752a864d028bad1751cd932ce0668cb295f359b46d883552a9e353c6e5831903f604dca9c8243008255c41af8e6d22ea1f3c91d8831050608d457c8e6b0c1e398c9d284290856399473385a12be945d62f185e508225d048ba8e6aae83104420c9607a74a398aaa7c7390e4a)))) (q (q (ReplayFast.packedGroup 6 0x342400180a69b6700b4017802b1b6633b26e7d81f1b15370ea9d953e99fb00142f185ff12d2001450692151d06036ca9a813d270239dc0218cc91a2200acaea4cc9800a28345adc5e30bce54ea003c005141a178c2f38b5b000e3324a9d8d10999300145068b5b000e25a490a85e30bce0fcc2438d0b1a1233f43ac85a10ade31aa5adc6890bc619ec2f285e9047a2d6c1278251049609146f88dc31bb608acbbe955a96b708f42f285e91c46090c11d8dec800f2d6c4b48cc9000a283490a9381000e3a3c7418e2312d2034c01580050bc6179ca8283f30bfe01e403f84611cee010c73a90f5113a53dc14184e31b431b741794007800a283490a80071c2a2d6c4b480d3005633249c08e311c26010c196889d0bc6179ca8283f300f201fc23090f509c60a0c17186dd05e637c2003cb5b12d2034c0158cc9000a28342f185e7000e36846aa83f30bfe1184738832d0fd2373a6cbcd53031a365a6d0c75918d600142f185e70ade0fca003cb5b12d202846648005141a48549c08e31000e1d64a848c6a800f001c7384b5b92d233240028a0d242a4e042f195351b4254b45ad8e19000e17fc738400784a225a4069802b000a010c19687e900561f643fe85e30bd2179ca8283f300fe118405390f5000e0a0c08e822b2f8d2d6e4b48005141a4854a9a85e50b4238543ac8e112a0a01fc5ad8e7918f9384671880049bcb25a40028a0d242a034cab38e67010e00ac2f185e7065a1fa49d24da192d2034c0158cc9000a283490a85e30bce0fcc2ff8461031a559c04380a70fd236841968e710b4239ba6d0cda104a255826e7c0a72bd6021c69880971b3136ce67a953719f93686128824b1c2a54dc6e74d2b808e34aa506c0050bc6179cae280052fbe283267cc0d901a633e26cec13d025e35da6c5c043008237925b3ce63000928364b48a0d000a2d9ca82807d1b3a5434b6c867b0d02606433d837126c2353ebcc87bc96cf54340f486810cf6176463587051a9e3a8a506c0051b3a362c5b38a0c9b3b01fca824d8b8d0e178c2f485e704564c1c1f94a0d92d2350466493812a1a00145068d371a4a347c128802f2baa010c7188d2c941b25a45068cc9827a31ce09d8e18941b28344b48d412702543400286870bc619ec2f38cc918e60624bca4cc99b0225a2639c03d1b3a362c6c18251005e5752506c9691a824e04a8680050d0e178c33d85e91cc6556424793072a0a01ac03f822b1a6600f46c08da11b3631cc33d80051cc65b2c01c918b01ea1a1c24789691a82063c6648a0d1a99368694b818f2a39360681d95749a83036caab4cc98fb249f457a82c12ad931ce016802f1a812d9e4b48b6718e654340f496d903ae1742639c045000a00e433d8e632d96462c39c87250bd2178ca82807f0d0e4c1c11583392f3a1cdc08a818f252e31cc4d18e9698e725a4340867b0e120b1c57a4b67800a25a4a8681e90d021a1c2f1867b0bce025c1f9848f260e0684639915b16ce2bd4163870903b617446c94b679b3a3a0cb998d7a96b717942f4823a92e7376c4b98e0e92d300144b48cc916b654145b381952f3934a62e68c7b8e061f12639c7390bc617a439283352a0a01fc1154b6780725414729979c96cb506c63d862d0c5631ca5adc969000a33240cc8d28934717945ad8b67134618dc5b24d29808a00e42f485e71c2203040134cc992d23324699819f1a5125a666480050bc6179c68e95c52fbe36f46d98da1049600bc02280390bca17a46da842312d259746db91df1b4a46c406e8d81105258bc6b181032316023cbfb94d51b464eac188915a9b03025c6c087e91b72178c2f3953b07e633cc23080872af9477e6da85e30bce477c06b923b19e54d3e1d48b9ea3bf36cc1618da312d2025c02280390bd2179c9a78cf3011e009c08191dea69f368c0208d811b7a36d42118da1049600bc2f185e7010e4d3c3ec924b274b57641f9534facba36dc09f81331b52358c8ad83291b5925a66de8db5084634fc9a78cf301ae25a49d28137027236a4ab28db6a74b36cc6d082c31b4601046de824b005e00e42f185e70fb2492c9d28d8114ca56ca9d2c2c31b460114ab591df9ac636be1a482c71b5d25a66da934f19e6035c69f8dbd084636cc6d0824b005e011401c86810d1219ecaa287092fee0acc4b491df2ad6358c09685e30bce299487a51df92d233cc69f8d812aa21fa43ee813923bd4d3e2f385e324770fcc2438db8a3bf59746db51b19b5236f43ac91de9b6736f48d88da904a25f7c6da84230bc617a42f3965d1b6e04fc3ac91df27525dec679828307e617fc06b84611b66489e02190f4a3bf1a0433d95450e12320a8d8cdbd2fbe36d42f185e90bce0974a76953704560c441938d3f2cba36dc09c91b12a7600b414184230d1219ec67982b501ae4ff465982c31b4546c634393071cc53996132914e9ca717a42f38045011e009c39b8739037a06dc08a4e11808a1cdc39c8167037a04525b3c5e516ce2d6a6ffc6810bc619ec2f286552ffa1c2a664c0051992394c0029505085e179424a91571bfe38442f385e300d60fcc05c80051cca00e439687370e721ccc392816703824ae408a80af231546461d681b0a30b0e6c1154e6b892a15f4a754e538bca12548ab8db3093239aa664c0050bc6394c66485ff1b65332600297df1991059e0b281669993) (q (ReplayFast.packedGroup 6 0x46a98852d012e032c06b80111a5e001c6da86810d0e071425e452d8022025c06b80d51bf2032c69780071b6a14b4064888500fe56a404b80d701aa37e40658d2f0586379c4b48d74910b0b0c6f380451aea22149198969868e3852442c72d0d021cdc34487390e4a2db4b9881b71d0206c499c8e6b13d5004629680111109242e00183dd0be25faca7a83471ac9221604b80d50196001c68e8da5009a001c1f982c3196e36f402284350192000c1ee85e30bca31c4509951b2466096caa7814d246914b604b8007110a14b4485800307ba1a1c33d84910b8a170c6df490b81aa032c00380030bc617944858d1d1b4a0fcc1618cb717d60f94638490b8b9a171474d452d812e035c003852c910b025c06b80072fba14b60fa8db4812f34340038cf3033e3402008c1511995001e02d800301a6033400380112a7e33ac1f982c31a2233dc0268d070796183c2968cef012e33c407e83fd098a546204bc003009a341c1e5809719da20deae489048a5b034c00880072a7e0fcc68880cd19d60b0c67b804d1a0e183c41b80452ad614b241bc0030bc6179401b8a510be233d2296c0d30022001c0668ceb058633dca9f83f31a220134683860f0e5a1a0434487390bca0b1c681838d173e075c3d8919089bf221c1fe401181b6004400380031a820f74be18e38802317a400385e32752033400183f3002234dc68f85f109be34c4296981f1a4a20ce3ac8c748a5b033400884df2fba34b4001800707e634dc2f485e32752347c2f88d210c1e14b413085e90bc64ea439c87251a721c0c47188e68a5b34c469b85e30bca3494271c7591989137e06680112fba34b4001800707e634dc2f485e32752347c2f880330192179421a84df1a3253fc690860f14a648cc1a38d2489bf10d400180cd00225f7469683cb000e0fcc69b85e90bc64ea468f85f10066016c0648047028e48cc0408d2504aa34843078165110a0ff20b2c05b00b220b4462957906b6191a026c4b1101d004600880450066023c0b2918a80230114019808f2316001c16183f30bd2178c9d4804d0e5a1ce42f28011018e0b1c48584e3101e137c0eb852d2e6237046e68dc90362183c9a744df81ea000c34387370e7217946b081151aca359c6b99813034607ec1e5943b173e157426f8832901f17942f382d68a5b138c063800703ae5f74396973103621ce439287372672000c2f882c30bc617942968e451bbe38d491f860f193114b600185f1011e0b0c02d80c9034e0a8c05b84610a5a21ec41b8deb1ce607eca1d452d80060f9c1e58e7289c7001c04782c700220114019918b01ea0b0c1f985e90bc64ea402b8d7b1bda375472e8d2b1ab63a8c38184e3023a200441593ab1c4e0a0cc0544e38bd2178c9d494fd11c6392226fc0030062178c2f281fb0be21f2c0ad8c9887e710dc7344011800e023c022803323161cdc39c8125022a0b1c1f980f5000e0b0c02280c900220d241a38e0f2cca09840a592351cb5004607a8de1068659946ed8de904c200421f9c007058e068402282c3101e20dc6ef85e90bc64ea4019805901920d241a38dc91c1e07ec13092eb029608d40408e5d0852183c72a400781b2036c39b87391a4633e46fc8045011e00cc8c58007024a37f40c881a30229001e6b48af90e721c94396873703ae4ce40228033011e462c296811700060f74bea8dfd090616f49e584670ae900162f185e51a09000e002965d000a2fd40028a0d242a25a40f485e30bd2001c001823d09be3a3c1f9824f29da08ac6fd832708ce4ea45b385a90b321f14a8144df800a28342f185e72a76000c26f824509c6001c0028a0d242a25a465a8de70b422d6a65ad81f000d2d9e2f185e904565df42d495091b252d6e02e8059047a178c2f48d4319ee49f4a76822b06220a0c9fe95de89bf001c00184df29da0c9c72444e38006001ca9b84dfb03e49f21f9ce8f04963742001c007000a283490a938112d200e42f185e7000639ec74780db16b6137ca9d95372a0a0fcc685818d00f201fc2308d9923d656cc6bb87ed1a5622840d28d4509c61b7437082f31bf5137e0018e111ce22d6c4b48005141a485473d80db1d1e55646aa802d065a137a5adc0050bc617fc0038355199236cc0018d0b12d2001450692151cf6036c9c08dcf16ce11845ad8d99196a56ca5adc005141a48544b481932a8d000e4b4800303da25a40018007000a283490a93811c22373c67e813d0bc6179c5ad802d0fb2492c1f98005141a48544b485a12a5e04f423084871a123794af581d11a5d2d6e4b480030b42001c0028a0d242a4e047088dcf027a0d542f185e72a760fcc6cb8db31a121184532d5f30fb1000e00285e30bce29940028a0d242a25a42f185e71b86283400292152702001c67e8e110006373c4b4813d06aa37c45ad8db31a1e1f64031924b114256cc68b8d51031a365268bd2151a2e54dca828d97031a01e403f84e30932360c68d86dd0dc2361c17982c3050618bc6c24d179aa634f424c84971a2e07446ac4d0f9b9e25a409e83551b66018c45088b71a1d2d6e5ad80049be3283400292152702001c7088dcf12d204f401687dd09bf207c26f4d0f92d204f400292151a12341cacf8d0f1a2616bc00544df83de25a2001cdcf12d204f41aa8005242a178c2f383f3090e54fc6d987d900c6492c45084df1cde) (ReplayFast.packedGroup 6 0x126405f47aba7f63b72302d2c32d8d114e00f84532d9653ec248451b8b1a1f1228bc19320790ec618c83c6873b221477a8ef7092e3bca1cbc7470ebd0e4e17b938e80670f9401940719e463d142d08f4880df1434a51406d87560b8c88094bc80731afc37240358d7e4632019d0fd24d24432014c39306be0e4c014806d07624a8449788db0ece1d1c01985db006e1d7c01a925305ea00e45388984807301bc038836e806b01bc01a803900e2146428b836f1e5d00de87e835b05ee5822014c3b100da0e4c01990fd126a1f5449788db10aa1a8c3a38029073a0d7c1d59225232e33248d583c1084a04f412782e10c8a2764463803f00c500ce4ac83b100da0e4c3ba879700de00e403892850f7a0e7401986b90d6627741cb83e506de0d7c8314033a50a0e741d8879700da1dd43de827107261d1c3b38033006e0acc16d851b072e4a8449a87d51991146e0378035006e00e40388605265e189c1b8899506ca3cd43ae8e2520c63fac18b897e873b0ec403683930e8e1afc34a83ab26050e5e52a896287270ec4036839312d643f449a87d5125e212c351876700de01c41b7874f2ce20eac4e08e5911aa19a44cc8a1d05ee0c741df925305b6146c67b439380da4a1464186950ef24a1464183b1125201ce87f94bc80db01cc3d58ced00da01cc3d58393073a01c4037837107621d1c57c836512920e5c4b1896f12a601cc4b387ab076200cc01c8a1312ba4d444aa857f2286272c3dc96d892df0d941d8894d8e8e0eaca2d49498f5601b40398393073a2524528894c9293525c1d8439d95f20ec40198037132225244be8271250a1ae41598397132a0b6c4c5897887271eac03983b12d060e4c1ce838112991eae039806d076200cc01b803914f6278c4b78271250a532435c82b314ea0b6c3d5899f265e0e3c52f89c513170ea4a2747ab8f560ec2039c07314f6262c03989a911aa267a4d4c3b100e61eae03689e314f61e5c0378035007201c4188836506e226a479a90630a3638943d549a98f7e2db43de47ab87621d9c28e908680e701b43d5807300e201bc4d4831106e2085401b89df06ca3f8a4efc03706ca3fac3c58fe680e726a410a83b113be01cc6758a13146a00cc01c826b05f20ea41bc96730ae62184641929f11824d44635975513f526a64d489df2e6a2662509c6b5006600e450949a993525a0c511920112f126a61d88a5712fa0e4c1c089a894af288cb9a839912f1288e1c083b08f572be43d54a1388a2159c248407380de00d401b803900e63fb4793851d1fde3fc44dec5710a7d01b65118af900da1eae52b92030f5501b61d88033006e01b44de896b04e24a146418a130d6e0acc1ce86bf05b656144cc49bd80da0f94038806f06de00dc01c89bd143a266410a8fe4937b00d401b8cf080db0f94038806f06de01b467a89bd05060bcc1af8cf7806600dc01c8fe51d6e0a2480b49bd80a65c2c4de839712cd33d61f2807100de0dbc01c807306be418c3dc853f2ee2417a678c39f066533be1d4951e99db29444b54ceb8732270246ac30511a927de88591112d1125564fb928512a933261d5835f077d2d162be968894ab4a1452a4a2b88ca57aa50ec35f06ae266248ac27b1229272e0378035007201cc79a906320f6147483c90730b5614fa4dcc13b1e6126c61b28f3287630ec450e80531361262e02989c48f57014c4dc8af913890e5e1cb8a12876301c403789cb06de0ec401a803900e64d7c90083990f56267c53d8cc905ee262c8d181930a763cca4c5c74b00de00d401c8073014614fcb6c97712f22386c798905f1c2e25fe48b851b0fc51eae4e583b104f605a41c6873126e2272c9008169234609ec36c83b1168a15dc1c687390e520e641ca935f00de00dc01c807319d61edc29f96d90ef624a48e1897f0aea1aac30487ab087a43ec515497fadb21dec49491c300e201bc1b780350072262c79997550b2a25fa4c5c765131628d44ae90f9125e43f2515ca35276e28aa675c7752f7525fe4fd835b12fd33264cf835b14f52a061b2907893972a044e58542996b10f4b5f4c99810a032c6fb95bc93972a0446a8053060a272a638c26b25552fd6977876296db15bc94f4b67a90e4dd25adc27105e52c761f2910c95f31cfc58e4a518742284e13886b72aa9283602480450d1a1a0c16c497381ca25ca4f5c427245105de0bb830d236925ce21484b10a05200e401957e92d315dc966490b8d3a5212442c885217a126485b48858942127485a453d80060f746ae44e3895a203a008c011000e138c0ca81a31b71138e008800709c6060c0c88db889c7004400384e30a7a069c6d6453d800e36e2271c7370e720454442801102a2067427180d10a7a39fa271c4e3033a34ca442c011110a067404bce8b012e355a442c0070a5920ce6db851d1a7d14b66db80971a7d138e01985e90bce35c204bc51d00050046003800307ba025c06a801109c636946fe81992fa9138e04b80cb000e138ca7f852d1ac634746d78da28a5b053cb7344e38a5a004404b80cb000e53fc1f997dd253225a4271977b08ce34a46be83471bdd138e2f185e5106635dc6bd98131216138a419c833110925a6a7f8d25038625ca419c00307ba178c1a38ded2fd620ca442ce19068e37a2296c09701aa032c06b80071b6a34bc6fc82c31bce35d40e183491cad))) (q (ReplayFast.packedGroup 6 0x106cada51258f4e1efa803c67b0d0e1232249c4992b16124c682500181ae1f3c3ee87ef0fd256ac26580a6864b05d4192873c9fff0a7cb834f91808601047c84faf9f5e3ffc1278241200d3ffe7d78fff048a40727d7c24304a209348004f8f848a09447c74f939f26090c7d7511f828e35d2888d665098a0ffa885c50d1a1938462868e1097eb0d945fa877898032f74600975517f143e68728ec908ca430a860cec708ca430287bcee3093240ca77ecf0f093a125c77e4ec19d4a12647604f419d9e12647a04d119a22409a3ebc26b250e1f5c6084e159c2a4d4a036c35f00d942f62178508a177053c077899ea16f178c359868ea16b1b5445c4d83808a360a14ec25b053a0bca843c0fd0842418ebb88e1aa0bf04e409e813f1e39405e075842f2b71080e2fe820314ae1cf27fbc0e5008a054c4cf4ff18b425dd27f7c8870fd90b160788701086e140a148c1ff058a012421985fd229a0a4468f959a9fdb03dca8c4fe7842a4aac941939495c3176c10a8ae09fcb1b6cb824fc9840e08ea7d2c5a11f053bce26b8ef29f1716847a340e381c602027a4cfb120e616848364f458d7e5d9a798c44d0da61302797c8cb0b493c9e10a83e51fed3c8e024825901013bde841913521193bd659c857b166d209641290e69de7133456448dda6ca23748864ed78be22b5275bcf771f061b847c54e8f8b3e16748704e838cfe19e4b5c4e81846629be3a7834e8fcf496c3f38a6f192d39e617b8b089ceb0bdc58b461b8d9a186a737c7472e9539ae17c83789af7116c6bd492b9256169a734c5911add257617c895c9ccf449493c435b86b65622731c69709ae1baa72ec50d08820f949ca97851cb6237c2cd889108d1396e1f292c927291e463c887930e524e72231c6bf04d60b8c1d4879b171a4f8447e84629caf01f49994e559d623f242328fce9ca7097c132833896a31a5c26b8b508c0f078c30381e69c6b53045354e3185f24e3a300c64b0c010f4e1e983f08213157408481229c53098412e82ae9c4f1aa436587b30e09389601580d50fbd386e099853324ca599270cc0d72b6527de2be89f687170e2ca1e8739061a35c270bc56b2651385633586692559384e07e815e9c2337942bd930493cf37942bd89e69c1f15f43cf4dfb8af637943ce879f11824e1a6fcc49d017d37de065903b2a8537c606381de8f431d3c6f288c10af61d9c28685450cd619bc3d0890d1275379e21484b12c1d37962bd894111a50dee38e837a9bc30e642ba4b8d84d61afc1718b8d2d65375622094b1234d374604980b69b9b10dc2844dc98c2e44ca6e1c215223e5ecc94683bb191e211a6dec7692c9d0fae07894e307d6141a4e2c56f138936d621785029b2f00bc0168d969b670eaca5149ff93fe58926d7c1072da1368e2b785d4909b14344a5431f863e21341474d97914e212c4a5871d063d3656286894b1152223c01580310d424e326c3c0fd02b9059e06a824124c24a3a014c02902cd34ae0148d2a9b0700a491a4d81805248da6bec0292f9535ee01493b89aef00a4b264d7580525782636c02918d935ce01492209ae300a49ac4d6f8052530a6b4c029240932fe0148cbe9acb00a4b48421d805208726b0c0292d25357601492589ab700a49224d558052595a6a9c0292995354601496149a8b00a49194615805218522a7c0290a9d350601491949a7f00a49d04d3d80524aba69cc029257134de01492b49a6300a48c74d2580524922481c0291205348e01490f69a4300a48d64d1f8052464a68ec0292315249e01489269a3700a48a24d198052451a68bc0292275009e0148026810300a40404d119d760a247f9409d813a117a5b4cb692ca9343eab9878e896b00a421a921a844b01fc23f84b5044a0fd2686c599273d05e63cb817889b31a5c26c4d0b8ed24c22684c0431ce92d5634e971894df166453742bb8cce0aea525c74b16a9101e341840682f705ec52546398d3a18e2683c69d2da5297e0968a5e9a0b104cad247ab88561eaa513c3b3144d33f60ba933099f305d49914cf782ea514219ac17506690cee0ba833a866f05d419b4cf582ea4ffa577c7b315dd05be358816e99e31aac9dd4ced8eca4d0a675c6832d691e0e353878298231a64a484bf78ed25d5a5e0cbc117ed2db63a3945a96cf0eacb4c4af99822000a53dc175293529d61e793ec94e300a421c826324912996ac6859f2075297e07b811c94af0f4cae245fb82ea17ea52ac46512c5002609680f7001254a2528cfbd0772414251ac0290d125f9a511c4572c4928761cc94dc94271134b1249fb8cf219f426049e387ca42ea4efd17729be08a24eec6af26c1276609e813b0ebd272e8e89489224d271627486ab089a12241ee800323a927060a3952a867305d419c49a9a49e002a4cfc0292b5926660158a64932b03346c040098fea220c0044991883600c406d813b0fb1262e0a695c0930b0534adb497f81a6036c762497d80f201dc32e497980521854380865692df031c36d83af25e125aea1a942309160acc2fe961c92cf10d46b7496381a656ca4aec26b16ce4a241db91ec92b30bdc1ad936492ab25547e383b71f6125561de8e2892a700bc9cb4949aee22e8a116c8612432230449a86650a95080615782b5040208b2278c02909e24c1a46acfa71dae12647d248c78052011c933488581a2) (q (ReplayFast.packedGroup 6 0x1dac71842cb859613e6571908e859721b43be84f929ba33ec39382cb0b0913e643683a919f61c9c0ba82cb27f613e42bb949717de2b6c3898c2aa2cf05ac2ae477da9ba580c39382cb27fa1df42c2cb8916f22e745d18b4522ce16129fec77d0752580c39382cb281653749fd84f90aee525c5f78c75185616148b391c0a7f72c6c59f8b2713ef14ac4fb53ed8f861e4a42cc6950d7e21629f4c6a310b142563e890fc89f3423c7dc859d212913ce27c84f30101329e03e8ca69c2752e470953e59fa643b42ce90f09047108441184e0a76f03ac6e8503b819a40ec9d94e0d9c1a599c40d53a181ca51229cfc6f1276d46be35691aea4b319f4341870a9b27364ca464dd780060f746eb8def2f9a6024abc49378d9a13a49cf8936a2d745ac64150bf8d9242fa548c31905122a425e0cbc124b23eaa85fd3a1217d4f56a888c0c9bff1a0433d8dff0e0949a600183dd016a49a270ac57b1c294eee3a383a905f25c54881510fa8d2443c9c54e158a1a38529dcc15323f14ede37b868ea7631b1ca5a53a58d9a131a1a9ccad06a632c29d0c439086a1c3273bc003083e104c73b46438c86339a9cfc2bf09814e763a783ab05ee198a9cbc045009612fa89cc50d22710e0e18683831ae1429683c83b921650bc617782f1010124ae35084cb125536ce3a78db28ccb312c1d4857b1bf6429449d85450fa2199295fc6ab2e5d244e3bd8929238643fc48948cba5ba232a391c3ab0f411c4e36386a504d651a439192190e264afa247c64914a50b26164848ea70f57ac9f49542a7031b749054f939f263f3a9acc6d904f63c7416c520b8cae55ec905853e980f4d6460384d117c50b262279738857b0af4164868ea6e313ec2ba535989ae301a41bc415106d4d4e2878ad4a69f022c22953438796104c1fe533b8b3e07ba999d14d07360cf2998c57929593f6612582511f5e0cf47ec532381fa54628cec283074529968ce848a88a7036c53240af815e114a6bec1c31af941d609a90749e1f0b6c78749b9826a26e255fc069157d39d617d8e749bf303446fc5251827a372a231c69708c5486e126921a9e2f04d478b423f847e58a20fbc6cd03ed259e2e48966946b1ce451a4a278b26289a4b5c69d24a11ace359896a9333034c4cc507581a641d26aac68d1aa9301e61f84cd180d4a460a6963ea47f03bc28351ff8cf219fc1695005a05a3d641a1901e9de7072c4aac9551de53c4678890049c27022c709519da5e610c49568aac9ad347fc6b448d991b217d28c0c053156d3c3e341868d24ad30266048f0ea19b31d463c923f07022eaa22cc2eb05d20202202c4592199081e0259595080a081a863d1810dcd42de349869915a93c3e8ce8c0c8a0710d42814f019e02431a77ecefd2d463c3a712c4191c493be685b8ef8a4cb499494892cca61307d429a450381ca140a95cd2b920214c1624b95b08e231a54388940ea5e311ec0d952eb8aea06aa949c81b25260e8a780c4a11e014b266a8833aa58703340698ea4a5730d1c7b552b599323c12957c07706cd4a4e1b99292a55b122c35a92f3091e113c1f8529fa53e4102955c7250e721cdc69c529fa006183c8194ed98cf25daa76aced51db14a661a4834720b9463e8eb9409231e048a948c58d0a694a3e36c88b8a50b3c941de8f349faf3f5c7cf4091812202da2a9c5530ae93f268998fc9067149e633d868709113e561db8f94a4d319ec343849084e709cc493526782065b2285bd0b708625b6a930c07f24c14996bcc853480f301e403a853aa4c301ec29d525b828e462a92cd76917820eec82c5233854a4a42802d00524663f64125901ca4a7098c0714a8f951e3ed2927d0491f693c7612a8fc89e2b19f499d4c098c6e18b4604440d9e2a3c72155c42b08190a5e14b82aaa49350b436c9618a48b1ae4247523b8d26527ca52507d8cfa51aa309c6130dcd412683e9048850b0a1464c4cdb83560a8c0d64cc7af2e336c6635237a5aa10e432e5221ab86500c910507d877241f278ecf511e2604c478e522980f654aa806d4152d85401691992289ec7601cbfb8ad49eb70d7c6354f579eae41547b1834720193d5e8028f5b06823d5a802c34306924012187c5e7061d485606d803f025e578cae94a8fa42a4122103c207004d197632e865504be2a3a261c6d708ab130c25f845508153b5606c8ed4a46b50b436c92e29db33b6476a4ee781b603347734f15826a3c5276cc0dd1db148ce1278247049a3c447f452299e22486a910c5e90e793c4611e8f111f5d486e12482511fbd48561de9022a40b05c401351ed8092095404051df8e5e561a747c4d709a22742412ce8f10493e4e83683b9215126e682f89b89ea304dc09a812d1ea13e3e7c78f9281c7011407150e99eee3ad452a902e801f003c05b50d9a1b243a420c90caa1b3108c20a90d89e2b04ec0978f149f330ed40f24ee1808a037c0404ed59f323b5477046eb84b6098419c46e98dd619843744ef3a03e3e7c1dc902c957f019c1b74ab99de62afc2688ab8a36341b41de8fce9ea704d47a94ed9819e3b628d6c65d2cde02028cac47f2b1d464e3f4928ea19f1054867519184ba0cea76bc2891dad463e00d80b69ea704e40968f529e2f04bc09e8f16a317042c09449918ffa26428a3c6ab2de5451607e880b2a313bd677a8b42a28734ec64c8d14a277) (ReplayFast.packedGroup 6 0x19ec246954f032254c46c78dad1a9a382c6e38e491c723c5c696899095eb2bd46d6448f80060f742f185e53012123a58fc0030bc6324458f4e3d80060f7439687370e66178c2f48725230a48826a4c135027635224c8c9912afd377e344867b0566000c1ee85e328a134b669682c31b15374e00183bd2aba3522099cdb7026600447458dd31d2e35e44a9880d2cc9358e76b8df48513098438196c282cf000c0188e3d1b1e358c6808dc71bea377c20e82890082059a193c00307ba1cb439b87330bc61c9412e832724413b5e00185e31a02371c76b8e48a7af000c71e851d1a9938b6ab78e2c9b9f001c00183dd1b9e36dc6d2d0f52fa502ae00180311b9e36dc3ec924b1b4a02ac4cc97f49b4b4f5c00140d5800e369406a8cf2aa0f154c0c890069b53000c1ee86870cf636a28e2d1c50ae93a3600183dd0cf617a412e962c9ce3000c2f189d307ca283a6acc0031d1a14746ac4db79ce2000a6ced15b0266000c1ee8dad2ff234040b18d8e9ac736b409e8e3c826736740994c739ac631cc6db54f19cf6530e00180312ba934b6021803d1a5939ee001841b083a39eaa50d5592a0d36a63c593709ac704fc09e8da8826736dc0998d629acf010401f8d6693ff1b6c4ff548d80d60194284548b8a6a0b2a68bc6a9294103ceb6a80f31a2e5e3aa2dc60f14295146c048e0315a94606340867b23021c1a6b5cd6b1b5204c46b14d6b825e04ec6b55181affe1c2a82fd18115fd332ea45905e9383051c4e08ccb098150ce1d38bd4a73f12cc27f49218d4e5a82254c6cd0d1e12a438548ed91da2482986c4a9273d4a6620a83fb261a13827d2cfa51f0909de00e8013003609dc6b8500f8852433a7b3d00f25323d9a9c4d71d0f194b0e2178500a2b3320c9c48172a19f120ca78505f8e1a50cc3854e718826107473847958f2a30827f1c4230842433a65ccc0909ae32e278dc139027a3c6a5dad4c3176910162a18c828187030c2024f5ba9823d6c2bc8b329fab07644aa406fad9e53040378b329f775234be689a29f6f4b0ca288eb09e0345047804fb59faa3b1a7a9c75918d53c5e128824b1fc53c4e7db8fb51f752d3678b8b4c9e0309c458982b29df73bec7804b3386ae2cca77dc497093a3bea5a6cf5328b604cc7894b13a6d2456416749b99372417ca8d491196e62c4c4888b4c9b0336045cb551b9f5204dc09d8f20952f2a8454b857b152949561d5874f24aa5c42a8cc80f200d544621085329f6b16742cd8fb4aa1b14d47e8550b86be2cfa599c35f166548fe217923e84031ae41005509ad6e412aa82c5930f8a4b32a59c595296553f610a869f051d40762cb901c97731b1c2bf8bb8a97352e4baf54b182fe52c291ec74706ca0be41d48c3d2479184e30985a69e5f4b747975399a7322f6426b8c28a73313449cc4fbba11616847dd54fb89965e1aa7bc577291d09be1378b62a9eb031c91648d98d262362a76d4ed18b92ee63a38bb8a98353041af8b4ca9ab0ebca6a54ed95a259dc59b54eb86d24174a60c365298153562c3949ea99718dc56a54c980a6317aa61c053195d53061ab8b4ca97323044a09688a96b11142208b76a8ef0e04560538f87022f7a972c6a90f721e3291dc20b0c6e48ea953c4631589457ea3b86e7014210f49534ccd94823222436c27910d9331e6638ccc83cb07948c581e2989732b41c08cb094b30bb4b0e9721299e2962492d67f17910dee0a2810c845b312c1d4822d124a457c1bd4b7187022dc2628d2e518a136060298c5286fb0e045f742398daa08e4312431391b61a4c31b8313271d0dee1bd837c9ae736041d797ad141a35caa58cd8102ee0ebc8ea827f294952b631b9374a94b117422d8a0d004d528e12a96c2a93f05fc6b7d4c51add526e1d59620a923082caf844b7896e43caa44c6ad05da09c492482b2a17f42fc38554878d9e0bb4b4e548587763f3a90dd219126a503a528ca5120fd40763f3909a96cf2d9c1ab923c898f1a04bee84c68d0719f434187049fd35924bc74fd9a4363f647f48247203932e665c8c6aa8d714ac615545b9e2e3d4c7905451a586032c76d519d80561f7c3ec880124962c3caa8831123393f661278fd8a00f000c1ee9006a89f153c2ae544d8a563222089c07f00f6044a957d5271cae4abc28454358e725dec19d407580fa01d428354238e0642f2a0dc52b17dd2096412941a9f4b3e947ba4fd59d6216847624825904a3f52a0dc8251fa1194e329865101014c462179310a80710bcb6d4f899eea16747c441139a36044a814c67d0d061c223c9c6a90f251e262198f228df31e2437c87c096af2d5c7cd8fc1077a40a29ffd3ed0f814ff607887011b993f567ea859b1f9d4fee09c811c9f6703e4afe8b0e9f433ffc14f801d2c6d3e567d98f951f4146beb189026a18b1c0c3e0508f81f257f480c42738ee2115c13991ae9ebb105c2994e7985f639e2718c13b025e3d72686c4eb09de453a1f5c3eb09fd335620c90c4983b014c645409181d60242436c23905a51e565c28381183913e63a3944d0eb90b2eb6c92012dbe0b2c27c8ba719aa13e45cc8b0717461c4e28683651a1913e627c83a910da1ad43ca81750e2615ec6f288c10a1a37ec2a2893b0cea216c7358b3f0a56423a436ccd507521c4c2bd8de5118247445f7949716351df617c953c8e272cdca4b8c5e8b0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266c060811301aa000c1ee95e9098e15cc9e597072db22bd404182c1192254cc6d680030062001c6a487cf0fde02ec69a859f1a5d131e4cd80c1009a069c06a819105121ce439287370e5a4ce42ba96d9132236ea144c7390e4a1cdc060872d03224ce40d3804d1336131c24182890ae9131e4cd80c1009a069c2f185e927521ce419d91f902a602aa159c5e30bd24ea406a873906760acc94b89a31c910ace2f185e927521ce419d91fa82271ce4392873701821cb40c89339133601342f185e92752069c344846711ee15d206ad80107e602ae6dd96d8809b1a2433d8a55009a02ac15a80c599b2358a055c04d2efe013452a80c113361cb439b86890e721c940c893390156302c66c40ab809a1ce419d8368809b02ac2f18a552666376471e804d034e064c34380c10e6e1eb44cd80c50f161f142ba933f08c24afc63995191cee362c296800307ba3564b6c97d30b3a26646cc40ab818a266c3c587bf01560134060872d0e720ce46c240ab809a069c34380c10e6e1eb433d8a55133603143c587c500060f7439686890e66178c392828307360acc910833d1e22035400183dd0aea4cfc23092bf18e6546473b8d8b1b4901360d380d5032619ec3408a5513360304062878b0f8a1c2400183dd0e5a1a1c34485e30bce0c9c1598f630f7e1c7c026981f11ca376403f807703aa044c263933f0a02528423080aa809b1cb406087370cf61a0452a899b018a1e2c3e287090326069c39992ab009a1a1c3d685750a6a11846f64a5594aa2c7c2f485e30d1219ec15a8f69152d2c7e52a80c113361cb439b86890e72178c2f4872503224ce458f8f691817119c8e24b1f94aa2a5ebbf87391a01295606280050182266c34387370f5a36a2062ce4d018a069c6ef94e8818b266c06080c50d0e1cdc39c97ff2e92394c12f87ad034e20ce344867b05661a0439687a91d425f347018a96818b1a0433d870b1b263a84743859f1b7d030606280c11336239c605883291cf1c0c63d84670ae64832419c99b0a6a14f2144c67b0e4a0a22060c0c1033a06640c38d8e8183031406084672ef61ce441988e7066a17942f1867b0e4a1e3caaf800307ba57a458f81a3031a456c6d694ff1922359c0088003006235ac3ec924b14a92c7e06280c108ce5dec41988e70ae6266c39c8335252e2c7c29a97d891cf20cc39280c1018a119cbbd873904c2239a696c029035103060608833133639348928af49a27000c1ee87390bc60cd469697f927aa382a060c99b018a20cc68981a3031a0302689c5e30bd2344c9d495070351344e39c833b27724f5a419c0c513361a0433d883308ce1e2c6e396d92a0658fc382920a906703144cd8833034a5df40c98dc10e720ce46e98d1305da1f126e9c73906721a0433d8dd29b83178c2f298012abe540cb6c48338326069c06281a51336607c1b4839b1a7220cc6ed8d0384c21a04344867b0e0a5a9a419c5e30bca6004aaf853c8513119c144878e81e703c421a8d44818b20cc68181a3034a0664062977f08ce37a2062c833034a340c33d87250f1e06640d1856b1336178c2f28655000a345cbbf85e90bce5484079811f0b2e031401340f38bca178c32a86810d0e052c13280f30b2d340e4198199133614d4681977f133620cc68181a31b821a2433d82b51bd354dc6b14dc18d1219ec0d182b5031a178c2f48f691b82298c0b34dc18cf6178c2f286550d021c2c6dbd1251c5a36b26c8c2652769340e0d2883299b31ce42f185e91bea08ba419c833133614d2419d3d7133614f46f48d9109c636dc0d3819f01aa52840c9878b000600c42f1912515f215d42308ded1b824ccc7d78d8b0fb2492c681883300063e6c28e8cd89bdb0354a50800307ba1a242f1867b064e0acc7b180ab303e37626e0c6890e7219ec1598dc09b231e2c340867b0e121f12681cd032b6636426f4c53d0f16266c0028ddb95f236a26e0c3391a271a2439c91252fdd2be62c987be9337266c57c85c3181706947264af9933616f42e1853c933737048038681133616fc00185e30cf617946ed98010e0a3a8c7438d1315f211946054ddb9b821a044cd85bf0b8219eca188e4d29d217942f18e609b83266c2df81a71c99367639c83391f75266e4cd8d378b8e066429e40c18bd2179c0a580c123f1266e4cd81a51bfe06342cc85e90bce3674060c11f004e030469b4d43aa6e5dfa4cdc99b27ad340619d952093373404bbe85710b321ce42f185e50a7a557c6a183391a9e0bb41d18a35058232444cd8e7b0a59266e00185e3008237b46ed8dc1133637a273dc007294253c26c2d1b30745350e2f285e31a02064c29e955f2efa528473d8599303e49f41b483110a5a001c74680411a862abc6c24e8d800e530a69cc2610e5a1cdc39c87330e4a23941638d389ba71c147dd4d019bfe15c4680852d00060f746e997d49a033404340867b275e1c246a74d018d02178c33d85e50e163404730c6551bbf0c9c6ef4dff834e068c9eb4df59d1a0cda6e3c07d1bfe195a605cc091815353613093b49a031a042f1867b0bca1c2c32a8e612a2e320a548c739066e5524803800307ba37d46a68dc71a025fe45488e0a9c47401c2ba4d8f8e5a1ccc0e281c1255534b60018dc70be23922648cc9104a209146ed4c919c46090c6f64a55800638e46808a551b1d264600183dd0d0e) (ReplayFast.packedGroup 6 0x1cf6bcd8cd28e73150c912817521ad1cde5c98b7d15951cce9c78b7684ef09ec3244003800609da396c003261912a600184a886f7000c1bd4273800609ca192c00306491c9600189368e3f000c9db438380060e0a15ec00305791c2e0019232821b000c086429780060a5a148c0030521080e00182028dab000c6e8468f800636ba344c0031ae11a1e00191d48137000c04d46818006510a33dc003176d024e00180928957000c25542bf80060afa088c00302210c8e00183228c93000ca634645800629ea2f4c003283d041e00181068bcf000c34745e580061cf22f1c0b90949158635186a11585155e2bf94b88a7b15fc7fa929a8a5b53245cc44f187960ff2271d14909c1131eb9e8bb0897b0eac97e9710891f1b3c54c4471803e009422d892688cf1b1cb8843f3ae7a15821ebc003169233e45cf438b97aa46645c94385972613345c1434d8e8e1d72193c74727850ae61ab950a856b3fa425f42b3a89e4762144c59915c508be07894228457032cb7b42078b7a32ea0d8c6d510d9059e09e8e30826711c4a014113a2fe5d648f240d5807a4002062d1411ad103062b8918e817f04f44d440378eca00da055c02d2275025e3b9838a809b15bc2784029873631b2008c731040d001e39f9236800b105c8884003800a14d40088003012e065c720400583ea000e0148003000e14d2001c00307ba004402680070bc65b64a8780050bd236e4745859d1d2a138c73980430a3a355c93492731a3a34ac07a811f045e04ca026c011000e178c0018e8b009a5dc41f28c74809b004400396d928363a2a002c011009a001474d404d800e0044bfd4007800e00a66d8804b009200442f28e971bd6516c739400780221c9400392e50181001e01480070b920132003c011005217942f38db9000e02ac062978300223a543438e97000639fc20d85990d0219ec73984bd0796125c06a86dd0e12138494c88990c1e1fbc6f582c3017e34ca06ac0111cfe125c74b800307ba49e429385990bc6179466380d518120f9462297a11881035600183cb0bc6320c94c862b1885031600885b51d3502ae00885e30bca600421c8dfd2b2e0ef470f4029809a02ac3db81b10dba0044001803107ba1a1c39b8db91d16001c20e813d005216dc00284ed0e06155c74a8e97101e37f49188e7329e60eec127877b008639043ed8929064e231487f97a523521912014c0110bca179c2e880290b16103a014c0111b72000c02680ab0b320f74340867b012e00a40a080c50e1210ec17840c58022178c2f2955f1bfa0ef470f8d911c8100a600880071af256bc0148d9a818300442f285e30caa2d9474b40ab9a9e013204bc011012d013674d8011802201ac02682b9002202ac008804d1b6201a434485e30cf617a406a819d033e030469482b50456358a060c04d0e6e000c1ee8187033a035406086870cf612342ba8af90abd030669b804d80220134055c5731ce10136008804d00ce01ac29f804d0156035463d8011009a031406a8db7018103560088db1009601242f2864914290316008804d03260314022804722561efa062c011009236c40348e3d0096123a055c011009a02ac0609125070903066d8804b0092178c2f295251442282c5078a150c563a7c65b40abaa06282a026c56f1ce2004633d872513360304008804d034a0664055878f1b5a239c72296d90b3e38e2055c7390e4a1cdc060872d0022063499c8199034a01344cd80c5197631ec1f9872d0d021ea406a80ab04c234343f38e4481ab0a246c940c58022068c06240abaa2e0a24635404d80220664008804d03460352041c07f29dd013602680110182266c33d8725252206943c780050155013600881990106004402680d5834a350c344867b056a358a041c04d018a001404140c58e721c9439b80c10e5a00440c693391336388a041c04d0d1219ec00881a5056a17a42f18f690bca19540c6899b0d021c2c5318cbb02cd01360d180118182266c39686810022020c02684672ef606742b5819f286a044c94b8d7d0f623bd4722404d8106004406a80c5033e044caa78e4d1a520132089d4291205031606a8083002203044cd872d0e6e1ce439283f3200e061c99c85748107020c344867b01aa0ad406280830d1219ec06a82b500221ce42f185e91ed20cec0898005297e2a42089c0830e721a2433d80d5056a17a42f18f690676179432a80110182266c39687370e4a46040c39339106503560ce80108107067c008404da00e344a008c0831a5a266c060804d01aa000c1ee872d0d021a1c39b87390bc65df408983390f5a00443c587a91d4206c4c0497cd16a615ec5a340118d0e030439b87ad009a5df439c8113067200444cd80d5074628d416082b311ce36a2159c003006236fc7518def1bae001c6a4841f104e32ca089c011009a266c060808301aa064c69c981f301a1cb434087b10f7e340c079853c80230134bbe80831336004408988e72fae3672089c99b08ce1a1c06087370f5a000c1ee867b26e100462338283009a5df404180c113361cb434387370e721ccc2f2872502261eb41cd981f27720d34a93927d294200446b3857507ae118473b90f51b9e33ca144cea11b7e1674748411387365482041c04d0182266c39687370e7219ec39281a703224ce408982b301061c0c241878f0ae9020e02681a70512)) (q (ReplayFast.packedGroup 6 0xeac39b8bf106fa15c439c8bf310461ee45f686bf17de536c49f88ef11ce2c6ca0589dd15761c3c5f448e78e6e2fc41be882317de1ee45f6873917e6536c49e88db109615c43a383652e962db43138be922ee2874105928d16f1208e411873717e20df48eb857107322c6ca048a1d0f262aec5f48bef2cd22fb2411c73917e61cdc5f8837d16f22fbc8eb8571163650249798abb19de2fa239cc73906f91fde1ab9585077e19843c1d31d10d11cde1be873917e61cdcb9e8b788e6f0df439c8bf303ea1d3c1d587871576396436382fd17b105862818c4702c10df639b8bf30d865c3c1be8b788e6f1cdc5bc805317dd1cde8a886c38f061fdc5f986c302d21cdc8d146c397e22de436c83b50d862fba39bc73717dd1fde58d878317e21fdc5bc82f907525c7c3a38bee8fef1e1c5f3878317e22c6c55d90fd125e24a442a90ff0a9a49fc2be823312de2f623c1cbef24061e0a3edc57b1e5d1ce65f78a9b0e6f1ce439b8b79144e2f945f891512e0605a458d8abb06ca43f4351892f1096236c3ed87b717ce46e42ca8bd928e61c5438e93910eba4d9418d87290c4e52445f447db8e722fc439b8b792e062aec87e892f11b6454458d836507662fb43e282190b1a50b45f547398e721e0e0298b788e731ecc51381788e6f2fc436c83b50d851cce222850d08a91b0e1d3835f0e9652ac17d936d1576214c434827122260d3a334c16b2aed14c63a3938b275a44b225ec6c90c96592a22ad2c50a8911263fb95428817014c58843e186ee102a1efc4390d0651521c5d48521510d4e1258ff2841f1b3422a4161821a077a080ccad00a62eca037c1752d0100de3be80370f6e2a6a01bc571006e01bc080970f0c8504062b88037132201be01b806f2e1e15c4666406f8202143401b877d0dba15c42cc836900de170c66683af075636ccb7f8fa320ae415409e80db104501be286874f0aca15c44198161075e0eac1b4806f20b905866d98c50820300dc2b2857106a605a499080370ae215943be8cad06be0d4c0b48c4b07560da45a782f7020216bc2e183af05fa416c82a81e1186e126c092925482030d7c4198f7d1f6230dc0b086c7102e451492a40378ae200dcb8b81010efa15bc107838b2cfa0e6c0ba850d3006110435083df147e1de4bd88931125e055c44788a711b625ac492922487bf600c35086ad28662f5417d91a7125a1dfc49887450ea2099c47396fd0f06334a1c5c8332e1e1584c018d8120be469c42b8931125e24a42bb888f11b644a42eb928709922f54b068b5507ba1ce45e4420f8ae25c5c4198565255215bc1c587872d9e0da42b897170ade158428685990a86307c53f8a8318a62dcc57f844105ee434c87e8857023624c44978577111e229c42585d715ca0c6c264851f1f52083c8f183e12cb10e2eb8b850d3006360435091a710ae24c44978577111e175c2648b55071639d42a1934919a6239c17691d287175b3c1b483a320a1040601b8565176a32bc0b493210a8500de1d58101006e1d3c0b48d890cc500de2b7856502020e2c1d587870e8e23943bc892921fe45f433486c702d20bf4563803726422ca21c5cbfb234e1d3c1d5892921fe45f43638c3505fb05a49a641018efa15942b7852d02020bf41d580530e8e198cb4686ad05ee0e2c27686cd05da031c3848c030c4e0fdc52c86c3173d0e2e3a391050e6652d44d191a7244a0e6c498862704e249b444792c108910bf64d483a5245a031c39986a12e7a0e2a080c56f0aca1df42b892a90a5a166439b810109da1f6c49a87d5125243fc49788db0a1a4c7c2bb80c7296e12f2080c3ab0e661a842ab87db125e229c42689350faa24a487f88db126220fc44787470dba45f4336810100a626b4552922506be465c5858423077e14c416e923882035ec43a3866302021434b0691e307be021c02989ad05f91cde39b84ed0b16031c8e6843d0fb624a48e196c702ae078c1d289a997461d3c17d86628e6f1ccc8cd87368fb743f48d387da93474e74582499b86ae5ab2472c6a30d422af23bec77d0f2b1e5ca4e477d8aca15c44728c6111ca15c4642899b11ca15c42b786430f2a0eac34b850d0d7e2e943a794bd08c624fc49e893b15ba223c47788a711761df413891fd1682055c1cd896b28ce31da4cdc8e50aca15c44cd8cb1195205a43c3932115d659dc5a7499b82d223942b285710ade266c286934d134636cc5f049a3a462474446089410a99266e0b493211323150c67348e58aca23944c88cab13365cf45d7499b8aca15bc5fc8169234e24a487f97110d8e4d34619499191ca15944c8949b176926462b2856f132205a43c3932129d926460b48bfd234e24c447783af0f0e5a945769747187123962b887bd11c9239ebd18cdc91cb239c472916b126f5cf45d048e591ce16641b981691906480499081a5034e0da44dc835f11c9239e2b788e729361a54c018d95265a469cbd88577126224a42eb888f11de44a426491e32c1a0f7c5d38159010e014c943920f150619b413686e70f9a464a473c59906e605a49009321269a06940d3836913722394b6797371665239679a8f7d1d7247bc7d848658b0221943f648c5872233f244cc16d2409030e05680c290db47444608941105d20ce276926a901f0bdc57047338a1a203c2ab8732901f36cc5ef47dba8ee2a8a3d4d46d08d5) (q (ReplayFast.packedGroup 6 0x4cda12ec417017d0356305902681571fc440a87f30ffe2be47cf8e051c023cac09a80f9161e55fc0ae815f0a1a24341d3942e80ff0124167407795f22fac03f8f2b04ba2edc81c813f00ee3ddc0dc81cb03a6073c7cf8f59207e3b8c2ce80cd169101fe03b8f77031a40f203bcbb700ee118412e8355207204fc03f8f5901aa3ad4055903c81ab2be47cf81630b3a2f92055c48703464f1203fc07708c2097481c8af91f3e02ac92589631d6a03541aa8abd068e400c12c92bb18d601fc241903c81572be47cf880924a101fe81b8abd0b4248a481c407781aa097411e807700fe2af457c8f9f027617e475a80ab207e12ec6f390370b3e058c2328b1e89773e7c069808700562af40878ee308a640dc28084952b561fcc3f887dd207a584cae5902e815712ec055903c897717e475a8af91f3e035411e8abd1bce075c81b8f59097647aa055caf91f3e17e475a802b04ba04ec06a8355021e3b8c0558be71faa3d62055cee3021e3e7c95981a51e5602ac24a84ad2cc641d42699036815708f403b807f157a140481b80ab084640bc82089eb0c9e455a2fcc25d15f23e7c5fc903c81ab26645f48f770bf240cc12e8355047a01ec03b807f03d2302c75a80d51dc6194c81b841523d62d947ac465380fe01a403b807b047a097481985f917d23ddc6058eb5207a035477180d30056010c55e85092c2240fc5ec904104be194c7f08b53082e104c81c8aad205d2d4e069802b027607a41aa87df25662004abf8b5297b3010c5ec40d581a600ac09d80d5180640da06ac41501a9300e0218abd0a0212549d987f30fba34246014bf983d22fe2605d03d03d209745fcc355034e4aca5f4d03d17d240cc0c88bf91331300e20990392b6e40ba5fcceb5180640fc0e98bf898073d645fc81cf1dc61284ad587f310163fb40c68f2a97f307a45f5c25d06aa25525f4c25d06aa2be47794be59faa40fa5d9c0430062104caea4b6583aa25522fcd03d0bf2266657c8f9e8bf32ecc75a84612066010c12e823d00f601fc55e813b0bf240dc23d902f082626647bb818d0a7e4f122fcc0d3005640cc0218415133217e47bb87ef17ca5b5cad5859f16ca3b8a5f2d03321ee125c5b24bb3a06609741aa8483090e40dc8178af91f3e04ec06d8bb321ee125c81f81db03ae40125d9c043083600c411e87cf10fe579212ec25d161740f40d39026913306247bb432d957a405ca7c86cd1131097680f8af91f3e09747f0802f00ee01fc03d8d1b2006010413290411d6a0cb45d98be5207e07640e981db1eb23ddc7718be70846107c20c9037161640ba5f3c0d3047a01dc03f8abd0f9e47ac4cc87ef206e1184ad584950a012f9680f8af91f3e3ad4069825d1fc200bc03b807f00f6346c801804104ca41045ecc23d16e640e45dbcabd267d2ece7cf812f026a3d649338f2a96e704f42128e6c96cb074481f432da05a01dc03f807b1a36400c19683491eb10cb657c8f9f1d6a0cb409e813520723cac0818edc8c17069481e432d847a01dc03f807b1a36099412e8fe1200607ec0178af91f3e40b45b28ee303923ddc0eb903f01a6410455e832d103e1fa40f789630b3a167c2309039206e031ca24432d808220d43ee832d046a1094819860b0f5640e25b2c0d320060104820808501761fcc41a82350692182c94f8f590f5640e409e93dc96a706947954af9a04e067c81e4abd957a40f257ac4371e452af655e81f51f3d2af62b88b531eb2166455e81c91eee2bd4795813501f22be40d38eb501a6021ca918aaf03de0a0c188929295f32d4c7ac8abd03aa46ba57acb531eb22af40ea8ae5834a46ba55ec1e91dc62af47bb8af916ca068c75a8b531eb2456c0d2808b15ca16ac81f8453093a04ec1158af5203d2b962648eb503d2166481c877d027a3fc4386816315ca344257ccee3157a3ddc066856f0b323cac09a81ef10361fbc9d98af9206e127487b903f2b7616ac9e24af9892a16b42de903f278a128457c4abd96a63d640c98abc96db04d49a74b5383ea40f45a98b65a06e2d562de803696a72d4c0fa8f9f01b640f42cc95af031a3dda5a9c1f51f3e036c0978599169f3cac5a4c0f724992c7eadd902e963706848d74b0ba06612b497f4af9a5fe40ca57ac32b1a212bb606d80cd206e360c7714ae588c211949e6902e95c30b3480144bb882a106c81984bb205d2af60e591ae913311fc21796db1c0e03ac23f842f0cf61b54353963a87d73e2c7a543e98b4241c20b8c59f0b3a419a026c04d072a05a4a1e416d9d963ac42ce8ec6809b0134186816d25cd01361ca8d55238e1ae43b9804d057a23d2026c0b5072a09d49ec804d1aaa471c35c877302e2009c99e8681057a0fa4970848d0e520faa026c3951aaa45c413a88f7238e096c05a804d0ade07e476c81af07d2226255dc6a90f66476a54cc6a310ad0e761ce8ecd0a3a3c1a54bc0db2e512a46941910c81ab021401e80d300560354aea4a7f88720204132931494f744943d38cfa94c73b7c1a38ed094b300dc2e942d7895a0b5a52ad427086e10a62148ad6947f10d4c084a35806e1742411c4631045283e0d28338935b45945aa49a98c9649d4a6995f093471ed454d499182f24b324b5c399143a2496b19913091cf0e7c71048238d7e1a641358b8d05c623ec60883bf0dce0f0c124842302762662387c73917e6) (ReplayFast.packedGroup 6 0x12c25f89ed2db20fde025806700d614fc022857d07c33c1c1e2d77114410d46033806b0a7615c4ba142d58d8e4fa2107c6c12f1907de2bc91a483cf3bec78541b3835e5b940d941e581060ed4a7a40838106473c1c381e5257a1e2c04186b50b2a113488d83b5018e501c0be875309ca44241f087b7092107961c3860b010707942ca911b259a268c3a987b30106483426141e583ee0e9c2ca838705aa1b5c88d83b5259a031c3a2875303ca07a4938870f03ce0d7c57e89990785079e1d382fb078a21ac434885510b60d441a781250466079c16c8157261d07de0fb8aa70b2a0e1c0fb83f70c222de41af82d50dae43f45078935074a1f54ad08377078e07a40f2c0c703ca01f403d820f0e064b8a507c3bf133346f48d3461183ee2e8a1fbc1f717490b564cc81f705aa283c16a83b5133207dc16d8ba50b2a561c3a282fb250e0e9c42e885519120d7c52b42d594c652ac1da899903ee0b6c1bb8b9f0b2a561c39086d71746031c16a9141059e48d41af961b23420fdc3088b9c94c726640fb8aa7074e0bec2ca83b52b0e1d1416d8adb06be4db44298a57818e30141674a0f956a014c57e499993321ecc95e49998b2a4b341c382db0f6a020e2ca83b5018e48d40419212930b03ac05b44298a12373421444c3818e0ed42ca921320c2130a3dbc023031e181a3d5c3a728dd0086063936904e21adc1d0932905d20b64899823b056e00840c886068c9f1e5cbdd45e582ea35442f244fb808a012c9cb969b2919103e135921b06f10ece36b83b522410e1e2ca87972f764b320fbc40f05fa0ecc0fb8595144e5c0c0b481e103c6499c9e592ea83ef52bc39883b306ee165422689850c9e52cc27481f70d5644240b484fb070d193e1d985952b420ddc36b87b7259e193c3d5816903c126162ca83b32b42473c0fa87c492a716fc01b4927a95e1cc48b0440fa95e1cc42ca91c9030a46d219aca0f066909ce0258471081d000e3568771000609ca48ec45702d61644493490d8b2251d247cc6c1087e133425248998d421b1c2be91a71262223c44b91231047326495248158d5a0bb4b9081ff0561060e7e181831d790806286844125a505be9958389085e02d4a0a94e102de0802329c3991239193e2c484e70a2d18ee42f893f0c75182e937931a8bf31afc34c82e304d61e6c5c688fd22bd145e3be85d089a7093412886e489771db4354868888a71afc1d4882323190d2e2fe8a5706490cb6081812884bb097455f8eea84bb01240238a6282c70caca6940d5866e1cc49808fc8815751049d94077957a2be47cf80ab1dc601dc81c8b0b1d6a034c0b1903701aa3ddc0e8903d207e167412e8de708f640bc20e80be84bb01dc81c80ab1dc603547bb81d1207e2be47cf859d16163ad40698abd04ba40ca06ac0ab1dc6058c81b80e515f23e7c5858eb501a600ac06a924b00ee40e41968f59025e00fc55e80fd12c611846f39033082e59946f1880d0b3a1f7c81f81db096658448d79643085e4104817851d12a609147958fe10696400a0b1c0772072108457c8f9f0b422c2c75a80d3157a02fa06ac32d1eb22be47cf880901aa241499188991e55035657c8f9f1d6a034c40e807720720cb47ac812f01563b8c0f7859d207e07440ed8f7708a640b203bcaf91f3e0cb47ac80ab1dc6058c03b90370b3e40fc0e881db1eee40b406a8eb508a7021c1d38d870976205a06acaf91f3e02ac771816300ee40dc2cf903f03b640f40d391ae80ef2be40558ee300ee360c0a68153203e255479580ab1dc6073c7bb832d1eb22be47cf890510a2202418883192496409c7f080d529a60d1c8014163865a3d640558ee300ee058c81b8d8302a6407c1a1902d068e2b820b1caf91f3e0cb47ac812f01b62d3c57c8f9f01b60cb47ac812f01563b8c55e8163207e07440ed898503de20749258b1b21d1058e0558ee315f23e7c0b18f77039e193a0b1c14d15f23e7c1968f59025e2af42298eb502c611944c2902e88a70cb47ac80ab1dc62be47cf807701be3b846ba8431206640bcafc84c526450cb60558ee315f207541968f2b207a2b947cf432d95f23e7c08b845301b6034c81b8eb5065a4f1457c8f9f00ee051c576445388a602ac7718af91f3e04d40eb903f03aa01dc0f789550b3a167c0a290391b0640da229caf91f3e04d408b80ab1dc6075c81f81c91eee2af440f88b308a640e49e2859d2ee240f47ae90332b76118424381631d69114e0558ee315f23e7c0eb903f00ee2af40a38d83206e167cb6c40ab81563ddc28b8af91f3e02ac7bb860b03963d6409781d3207e17e455e903d03223ad40428453206e10d497684d28c9f062c8d7460b81563ddc57c8f9f0a2e46ba2fcc0ab1eee2be47cf903d0bf240fc0e98193235d17e657c8f9f207204f42ce80ab1eee40f40c88df71d69134e57c92b289772be48a28f9e81572be47cf93410fe6202c05593231eb10d2e19794d301ab0a0c15495531d6902ae06a80ab15f23e7c9a087f30ffe3cac09a8b0f06220d2ca1b895486972be47cf8f2b026a265455e81d9207e2db42ce90372b2640e2055caf91f3e4d043f888150fe61ffc04580b900ee400c16783b501aa3cac09a80f9161e26540af831101563d640ec88f9207e407c2bd96ce81572be47cf8f2b026a1fcc3ff8b0f0fe2205407c815f0a1a3814700834b0156)))) (q (q (ReplayFast.packedGroup 6 0x44f44ff82cf14da28041d291a9099a24fc86588ef09865cb22c1c6bf0b06280448788fd21fe5c422c1d3970b060f842bb8a3d074a21b21f7ca1900ca004c00c806900d60bcc05b807705c61c3c4b8857125e60fbc87c465f940218d69c3860a8c67188ca048a8c8c47019403482f312ee0b8c03b462180ca012c022806905e601dc1718a1312ad182e02580451d823b122ddc56f001e16260fa96530bb1160e2c193968a6f15cc38743e180960114506962483cf003c0f392cd0b2a27b20f3c00f0076079c025804504ba0ed41f041e7874a1dbc0328049008a01a41678a0d1d061b645ad85e6807700ec0f384c100960114346978f13d91396022825d0096011c27241e78076003c0f344e5ae9e3daa0f3c04b008a09741f082b500ce01a41b7834103cd0fde1d489b287c342a424c90a28077003c01d804b008a15dc77e84e4856b011412e804b0092404424c9012807700ec1da8a288077003c01d86dd074a4e5c8fb804500960ad4313978f08ae0fdc1f04505946e27848bf92070f3a1d1471a43e187c229f451b932d13c10f869c58747127a24ec46d88bb0eb614141f097708a0b27948e88a3c87ef0114025978f08ae0ad48fb86cd13f61e5c033804900d201ac8ed85310cb618943a7836d0a761c843c6878f0ae20e640cf96d90a0a3d241ab891080770e94007803b0d52476c1fb89fd13064e2c49d88bb0a6e1e4c1cc9497135d14de2b9856b13a247444f743f7801e1aa48ed853100d600641f8801500ce048c022825d00960fdc24c8f412172147486889bd21a914c68ed8017003244c4979873f074215ccb6e43f7808a0974033804b00d20db429b81e68077003c022825d0092011c01d83f70b12126429845898096012402392b88a6f012402385319eda0d1c80944c38932183c80943f7808a0974033804b00d20dbc0f3d06d0932419201dc3a513fa28049c5893b0fa243f4a438956801f00ec00787750f7e28840f384c30f4e2afc1fb81692cde0124022939126b20b3a1fbc049008e0d7c7ab89ed07ee0e9c4d944c38b2a079a007ca21144a00ec0f384c3001e1ecc033806b0a7e1aa40258049002a005c00c804500d20dbc167922d141a1bfcbc7859702d615ac2ae93610e4e048c11495e706be3cca282c053139e26d448d89aa8983012402286cf05b1003e0f3803b09861ecc2bb83a5001e13042a187470f3a24f446d835f21c513061cc86a900ce01a49b0830506de0cdc0c69320801f00ec0f384c32db21ecc354800f0a0a4d842b58597008a012cbc7843d0d524d842b585770982045c2959139268a290a282c4c303ce00ec007801500ce048c260c0650092004c02286cf038e074c0d681a90ae6327c05b400f874a1ecc354857700ce019400a8017003201a4035839f0f161e141d081230452071c0e981ab001e47dc2cb84510912579c31384c12db1130e0f384c30b2605e2261c03b0f8513062988053139d0d461f889b0844323f4bc541678a0a5d5201dc351098200ec64187b914f900ee0f3858b06a213040b3835f0075059e50087b913f100ee11081e70aee028c903893d11b61d343ae822103ce0d4426084c30b7616d42cc806700d218d4319836f009600ec022804711aa059c77395d48987251c3dc894489830d440f38221014615dc903893d11b61d34510862d09825d2c4c344c18b5e289436e806500920114034940b26c20bcc8ff43e18b06286450491f722fe274a1a8c1e70442028c1a885770eee481a1a8c577240e24ec3e88a0921fa256c99591a713a508860f383510442028c2bb804b00922854b7086270b1627f42a693ad244908861a881e7044259bc51481e70b5e012c02484c3098227f453e8c830da61afc1f08620898300540098017003213042c5964489831d1c2bb804b00920114a47893d11b613047988a010d6a5cd44c1974b0c4e18dc31189f30e423e72260c577291e24fc47785af002e01a42608a0113a21a5c29b86270c6e27cc4ee89de8a6f01240228039006a0b6c89e8956898315dca47893f11de012c02480450da6188426086270e1e1a5c7878038898759bc8e542218b5e15dc025804513ea29a4535858913f629cc3a3948f127a236c11091cb14d9088611093612e96264a1a8c3511429088600b80690f7229a431b8a530d5e1cfc4ee94df04410d460f3857706a2130c31380a30d8e0d7c27c43f7809601141fb44c380960124b1e43f7a0a612647724351acde16bc0258049150a1b1c1a88a7d0f72320c1f086230c421c8433c932926c225b4b3b8b3e87c3320c034806b0c4e197ca6f8a1d12da270c1cec79b11fa00d21a8d66f150a15dc02580490eea1ef4b70864b0a9a526452d41e783ce5e64022804b097e27b40f3839d141205ac1a8439d87c215e45054351876a53120f3ca2909860d441ce8a250c16012c0228a2923361cdc2b781e6873b182c02580450d6216640f3839d07ee290a1cec01900d615a41f6839d0afa28a21cec06b00ce166429b804b008a011c1ce8199031a077a358d6d914121846022804703ea1d822aac6b10aa9182e022804b09cb12fc4f6435186a2139430587b31451182e022804b097e27b43e196d90c160f86033806b0096011429f83e08c17019c032806900d646b43088a1914421344316860a8c2359bc50a460b8096011486484a11e0513961a884c3808a) (q (ReplayFast.packedGroup 6 0x8044bd835720b10806009804900e601a403380bd06ce0e0410083a12cea2cfa100c013070225b400992872432250c90e85772989079e35a85f882270eac00940498092004c3cb83ab14fa044c1c083af138d0126009973d009101fe3a3971e8093004c1d5806900ce01fc1b880130f2e1efc025804903ce2cfc3a382b92c425a3480490650eba265c313860f2dc2264a0f3c013008a1e5c3df825d00d2019c03f837100e6011c3bd8929126a43fc3ea81e713860ebc08941e786ca4e2c7be8f5f27a20f0203fc07f03ce003c0328049008a01ac1d282d9098208020f3c1e70d9e003c032806b04031b6c28341e780fe01cc0098797001e495c16d90c50402079c114973d12e108a63a78045008e4a1c938921903d2250c9aa81de8403011412e800f00ca01ac14182ed1932142428380b51a2a1a020f3c1e7138e004c007806500960124034895105e64254380893b2dc20fca03fc27100fd044e0338049008e01a43df836f1ecd01fe0f38013022601fc4e341138226099c0f3801307e624ec42d909522d22542089c1e70d0a004c3cb804b0092189455f872f0e8a1efc505811312a20e044b6411380260eac346804b008a044c84a893b0f3a15dc2be857b2c361eb461141e780e64c8205ec0bd001d06e649e88db21c5060e007801700d24ca4a0483a10d6e55cc9ff87030de2503445c40bda62e5cd49b086f7291901fe1c08a7c80e7003c039807f0b5a16dc0e981691366004c1d490b280ff282c0398577002615340398577001e13244a087d3078a168a039c07303d206040c3807f0372012c022804703063cec8588f6521423bbc04280cb01ee04b425093cf017901fe009816907ed01ce0b489b32d8a0e940b58157002601fc03985712db238445044073802601cc114407fad8a0e94009807f056a079c1168a0883cf0ad490c893510c22304009800f00960114100929509ea079c51e91a713a9079e66081e68403166415a9219126a004c3cb82cf0f7a0802167ca3d281e28ca15ad2191286004c15a82cf0f722864a6d8a20859f594c2e942b58026282415a857b14150ad690c894310c223042a3407fad8a0e9403f82b4845b0e941168e1114910ad6009939311f6263c4af940b04535cf451e420180260114023825d1fa643c47b880cd0afe04bc70641e7845a280203fc01300e64e4c47d89872816256a039c22d1449004e00980a300e6004c007807f14e61f0c02580490dfa5b8203fc073150a293c009800f009201143df87c30e061bc437e9721002e0064034806b12ee01fc533917725aa08a4b9a83ec80ff1d24315852528ae27a4b9a89a680e7004c0078045008e01cc2db85cd1f3101ce03f800f00ca01ac28384fb0dae1e9c039407f801e1c0c1da804500fd004e0098a9b1451044e02480471ec2402c1a3905080e701240228069059e0b6413896c280770dc41a840398d3a0802009ca2900ca003c03592bd0a02004c2b490cf00ce5b6429f8a0900ca003c035850108c2011412e84c9078a4cc4b318ec6802754941e290ec801f079c51483ef001e00ec50c804b008a13940098a13007201cc08989ef13e219943c389ae8227004c007803b1432139401c8073016a0114230863504b901ce34a806500d20bcc310807705c646644af4039808a012c0098a1309ca0fbc007803b03ce286401c80b50c42165c77e4039808a012c0098a1308c2003c12e806b0a7a197a009c3ef001e00ec50c80130226141401c8073056a1c3a01cc04b008a27ec9cb83e10aee0e94417893f11de1c3c34b82db0d7e012c02486e70072189cb1e8a250a6232e2282c01309ca0fbc007803b14321a542c18073272e1b6c1f08577074a4df4282407380e627422c1c4e500762864b9b82b513a9044e00984e5007628640248045059e44f41d285830d2a46ac0894583801e004c1388049008a5c8433c8583009627fc4f282b51401160e00b80690742343c158453d8ae64ab2272c00f0076012c0228a1909ca14f477e83ef00ca012403485830ad24cac1798077059e549417181c72d5225822c1c00f00762864272853d092a0fbc4eb8e8f21ca15ac39b89e48a7b012c022853d1446274229ed32b0c4113961f7800f00762864025804508c2004c15a8a2300e71a5c35f804b009227c426b90132196139416d80730dcd139635f8049008a44f416789f5074a46a43079446856b00ec50c8073056a243a039c07311f90ad6007803b0096011477e85771432133415a84e508c2004c141869704ba012416d82e5059e0e940e3882f25ee24fc64c812f11de182c846972d0552130e3178ff88027003c01d8a19008a0974032804b0092004c03482f3016e01dc17189ff12ae326430543ef801e00ec0f38a1900ca012c024804500d216ec1f784c305e6188c03b82e30e1e27fc4ab919b0a7a257a261c00f0076079c2dd8a1907de130c2c4453d8b0e1842261c5650986012c02289e914864cb42bb84bf1dfa281a261c5650096012426181132c7a189c9ab8a2089871afc2b2874d2f52130c3c389b489871a548cc9313009601142bb84bf135e07d41d796c48227012c02289db145a044c8cd8577097e27d21f7ca1907de130c2b88565151a279451e853d05b6160a29ec04b0092011489e89ff14da28043a6853c89870fbc50c804504ba012c02486332812279434b858305b6) (ReplayFast.packedGroup 6 0x1adc3b686930762168c1058e5d012e1a4c3b686b7074212a42c483b10b46082c2fa88c912022ea42f582c92e56307c1d98bde8593025c5d4833d0b321b741d086b70eda0b6cb1c86e50dd21aec35e84c90d8615cc98d86810592122c3908c490866187a2d1c271012e0e8435b88f7056e0ac405082db0e1e110426b87a91cc50ec63498b3f04e2189c31485af04160adc15885a301420b6c22084d708d6223444988a70faa135c8c48039187616741d845af8c52189c34985eb0b321b7472e85a3067a16a4604972b0d020b6c62485adaeaa305c10745a9ae4a0da4b67853515c61f0c83945a3967e09c447b82b11706307c60986d90ea6187c1b482c12ce9162625496d90b0715c405194088a9f15c43da94088a1323bc447869708d61424373453f8cb222c2284c0a105b64daa254c4a9174612a4284853f18bd151e1b494c1208914fe59f82f90752143429ec74f2d5d142e5bf9497164114262b58e170e4e025c3cb86dd2b3257ea254c509292e025c35b83a109521e5c2058b9c8a131adc1d0809709521e5c2058b3a895312a458383a904e24de2254c6370d261d1c35f836504e25164a3094948817025c36e83a1124a537a04bc09708f20e842548571281614242b88c8306d2102c1b2904c8a134e0c254c0972db111e61d08a892db111c677f822b1d85096613288c6808b01147d48fa70b363eb20dcca8f16ae16847ca40978a1214f42a7809703720964a8097352cfa2ed4c018c8b2f361664bb8850d07ca4dea12cc53d06225b3c1b481b90742096466984712d76307a238c3a117fd096629e8542837314f41d086b70eda096423c950103720c262a18cae84b31cfc364860111720bb409994ce83730c4428687690a8633743a885dd05da4cdc138944a82cf1d1c0dc938a812f09642cc85090a6a153c1d086b702ce0c2423884a9012e4cf4387409793ee2e6404b8c2289530e8428485990a6a096435b854f02ce0c2462f84718af64242184c5992ee2252462f80970a1a36cca3541678a1216642a7853d075211c43f3830928d65dc48e0816718bd0c262a785090a7a166423887e704b214d418490eb0e1d11c6284854f0a8e1c3c184c3a913ce532212cc5090a9e096204bc16904ea025a12cc53d0b32165c366857707421adc3b6874f04e21e1c45c82ed0b52031c254872d0a7e10f44b2940d0e1248b440a879d04b208ec2fd864b1b9229ec0ec81d308e2534449d81a30612045445d850b0a8a14b22acc5991291153e284853d0b320e8470b856b02d61c9ca458559038a071c91645498ad6591a2a3c573264d14fe1d294f48a7b0e841da91f28a1316641d0850919065dc429a909302f2149670b856b02d6164c39385588a1314fc29e85250ae61664284850d0a8e47442a745478a8e14fc29e85250ae623042c18c1b0a9237922c1c59922b2454a2a3c53f0742151a2a7c545196a30022a4c3a50752488c5c045478b32320c3e1936f22622d743898cce8a7f16642848c5c8a7b166428485318b3231a464345258b3257ea284c56b2bf505bebad816e8247041c0914507988e17621cec6bf073914163a383a905f20d9491e93bb2a3e30f4282813d10ce245c10983bf2e96036431e8844843b09c410e41e583ca0e1a282c2f9075251c494644fb8d424c0a27bc421084a4322279c1470789139626490ff29ee173a260c5af0b86171c2df8516801f003c2f24003801e000a25dc00f123905be007816e896b003c53f404d801e0132238c00f09751166007847081e7003c07943f7801e42ea159c00f05650fce00784f28707003c1c142f1801e0bc21f7c00f08b1031600780c487d3003c96443e1801e39a204bc00f012d0f1600784b4875b003c5384381801e25e21b8c00f133d0d9e0078e6486a3003c6bd4305801e35da167c00f0e8500a60078028856b003c344425d801e32fa116c00f1ac90876007821c8453003c6b04201801e35720c1c00f1aa505f60078d4482e3003c30a4113801e153a05ec00f1a8102060078d3e80e7003c698406b801e3492034c00f1205019e0078d2280cb003c690404b801e347a024c00f229d009e0078026808f003c040404582e20fa4835403b807642ac2d090a6807716743a040199ede3d542d08f6c802f16642a4844106f9005635f90c68027232c2d1400f802e01cc024800f00e6005c00a8a250026011402385770b72161c0ee858b14120e944f686c72e4d005600b8073001e005402280470b9a16dc0ef401580d6019c29d8a210ae2005400c806923ae4bcc091803b130d01260fa8045008e077a00bd6d90026012402585730ad6005c1d6838117de279c51b40178026012402585730ad60eac00b89b71356279c4da40178092003c0258573291a1aa400c806b07da01cc032801700d20e6405e91db060a13dc037913f2c5902f6009804900965b642b583ab057202f48858a08817b2cfc3d08a368097004c024807302261e5c05e83810096060c4b6404b8026012c02292872ca208a490c86bb0d8e0b6c4a19257243a1a342bb817d13d902f61008049017a08b41d7897a845b01a40338049017a0d9c00a8123003201ac1ab822d143a0fc470e422d86ae08040398049022601a403380bd06ce00540918013001e006403589b72ca61e8479989b507da11fc60a81aa840301cc024811300d2019c05e83672632))) (q (ReplayFast.packedGroup 6 0x2c94088812112621a748d380d516e90486313869d07ca1104936888f272a11a49c6824b01ae108c0dc808905764fe409041b987ca1a74447938d088211a406b84c902ea16644d089a50bb636f45fb86bb09362dbc91c816f16ea05e4453892f0ef105e628683e5187604e428f41758d3a0f9422089a1134a176c8e889cb22a65e1445f88bd1182189c1258425111e229c4998469271a30ec26480d702721f6441381211b7a2fdc35d8b6f02de4a845ba416f81461aa4382412183fa0aec10b411182222c942a08ef522a50446bb88b3e81ab0f942208571014607d406a857723a2454c45f8527111e5d842ec40d58ba6175429384c90071030e13582f907ca2c747f388dd11ae0edc64740b18a1a09ac17c837f10c223042a5409d8f1601da04bc097174a030c04e87b31742135c5d1809d0f662e8434b811101620ed4a168b9f0d7a18b4371890111b60d7c06a411f8f6605e200dc01b0105044604b8ba5013a04443d98ba082232e8c36e809d01621f14088858f0dba02c423084ff24ca030c26b856b0ab2436a088c6dd02f20272083c90111b60356bb88762812f02c404b40c3adb202c6bcc809c815b16c42d58036813b02b404e8ba517462e6c29a852b01620e7c93d8b06816344c45ce88cf17421e4c68b856b0e422bbc5cc40ad813a2e945d1874b0ac62e64286876923ae49040038b07173a203c553409d9536025e5d18b9b25d2469a039d4a721f901be3a787671c2a0cfc8854021a58e147a003c01b0d6e001c9b0857123b6329404b401b8d6e001c9b083a100421cc400d822328be0cec0d18e288037001c35b83a100360084039830726c215c4b6c80972e6a1c3c26b853523b61e8c3d28731177a1b74037820b044e195413888b905a20b6421e96e92c7212dc04e8337020e055c0bc8c5f23fa341c45f8cc50d7a142204ec121023e0fbc03284ff0875026e0d1833a80430e8400d80070d6e0084039d13304e20ac48a58f1d00dd008635b83a1012e1b74003801b00e602b4b9a93610ae2027404d8bbd0eda4a3c1da971b04465ba436e865509fe14d487992b108760c8c01040ad82ea4d2c113910704c60aba04ec007060e01cc1d0876d2d7e05d4b8d8f1500ca33dc088810681371adc00393610ae25b64b9a809709ae1c3a039c0970dba01cc14c96390db25ee2039c6b7000e4d840508307003615c41d096d923b62ef4b9a80970dba1db4322807305b61b6445c843d00ca1c3c34b84d708d62244483890f2f161af40bc8c4880e71adc1d095ce80370e8435b800726c25cd404b86dd0ea61b4400d97250c4a56ec216932f2cf258d4bda9686803701cca1686d10d6e001c9b083a1177a5cd404b86dd05061db4138821d216a08dc04e82c3015a0adc05880d50036026c061816f060a07a436e857114aa0b6c2bb96d925f61c3c34b84d70c261b04a35847082df1d4c0d485150649041e195942900d206a206ac59508bd02c636e85712e6a295416d8237285a15dc3a9876d07b20f54192832301aa189c2b896d90e1e135c73189070fa641242d340ad815a068cb1c83e906660f54a1492f8813b42d41388073285a1d4c35b800726c215c41d096d9177a5cd404b86dd0eda4dac1588b13015a06749cf84b908be0f6429a8323037101ce3a986b7000e4d842b891db012e1b74a899730800f1e1c04b86dd0742001c039809d0ad602c4898817918bd02c6003809d0ad615cc1d080730a9e5b6404b80b117f632741f286d911725ba42a340b18ad602c40298baa816315cc467870e813b0e84039854f2db2001c04b940929be027429286dd02f22fec64e84d707ca422489a9080813b0e84b01872700e6153c00380970dba05bc29640738952160c00384a9012e1b74afd856b00e6102c6504073812e1b74afd856b192e15cc5fe88cf195d0086182924e800f150404b86dd0742001c010913102f2102a010c5890b32025c36e8073004214dcafd40218b12001c039809d012e2f2c3b680210d02014c5c74021812e2f2c0108bda813b1b6445c843d000e16242cc97710a1a150404b86dd0c6e02741b28763123222ec2a285771321027600385890b325dc404b8bcb00e612a436e83a100422c6404e90770e9248ea04ec27116322cbc05a907727b21d4c11c833d2f6a16a2039c0070b1212a404b8073119e31e2039c589000e025c26b8021179601ca010c3b50db2446c1bb85950e420082039cc2728d600e2003c2c918ea001c31382710b12150404b86dd07421db439f89392262102c96a86d907ba56ec45c8ef915ae10f4b6d81332a4e1c3c34b84d708d2223c46883b307622a3a003c2c90b12001c03989390e1d01ce2cc809707421db460685732e561a0484b8c4529c6134484440078592162404b846108821a5c26b85a3016223fc483888b0fa611ac23480a107ba31d41d086b726d60bac17485890b3215043b6873f0816087c96a86d927fa22e400387530c9a0fbc0f8810700ca10a4039830f013910a60d48049076a493a083c107022206a2003c59925aa4ff420586d9074244c439f8541012e1b7435b94cd0cba001ca9383b1076707a42d383b50aee15e40108c2a876316649279513058e422c02284bf1eb502c62c4809709ae118416485990dba0e8435b8e6316a20b6c9b580b118ea537c205819d18fa10a41b48a8e8593162425480970742) (q (ReplayFast.packedGroup 6 0xd5c946411b8a1a24a48e18111125e212cbaa8af3023302d417682712de2316a088cb5903ee2cd206ac92f125244a48e1884b0a1a0444baa917916b2055c10a8d7301aa2efa088c92f125244a4425850d166a085401c8b9701ab1614a3483452519029e10a869f014e0a2a044c0d50112008435a83990ae657fc05193ec81130354a80808917a2001c55b966917a903560448ba700420134a8080d5175a322a06ac50d0bb61da457d8ce5190643f49b9892e81132d0c0448adf0042022406a82150fad03562f5846116de2becbbb8a7914ee1a7c053828b1905029e17c80a526ca524c42340a585c20b7434f83b706c651a4053885f07c64372044c02101aa1a6c05280892f7a5b62044c021016a001c06a869b014a1f040448c2e814b1de44949129238624bc45380b50d7207d42b793c90146044408b81ab02ae02948bc82f91669044628685210a46149c1ee85d3092215dc21e90fa81ab001c64640898506125404440a5ae7e1812044c681018e34541158d3a80a30e9c1ab976c807305a46b9402181aa00e428683e500a2044401080890a3e148c1ca8275000e11043b481190c6e1d54052926d2dfa4e54356831719da339208cc111000e339c06a803900a204440108089109a0a0c5418118814b176c17b887081130e5413a800707ca1a74220850d0c4e176c3b488a91146229c936888f2dfa470c4979395271a19e48fe820b0142055c15792e711ea0bd439887e30582187c3a891a719bd008601c80d50222001c0108bd700a2272414189cd023100e6088805101aa00e42f885ed000e308409087788073044402880d50072229c49780a50d3607f201cc00718421a6c01c8ce30bed00e60038c210d361434291851f0bb60c5c3bc892f0372342a010c11100a200842f7803912520224052c0070ef23082044c0391252228c4448051004217c406a82130bde00bc17c8111050611048d3850d271a05e428f846901ae109408d87d92496554405280892c81046e0038a8a8073084406a8051022200840f891c323fa056c0ac82f90bb61da428687e323a211042f8820d0bde00bc141811b0072147c21188a9114e223c497938d234e035caa88a8b0fd221bc3e687e1092e18341ff411b81aa014417c80210bde17c408881f1238647442ed87690a1a1f8c10884410eaa046c234888f1262469c673411b80a2109406a8021042600bc17c8217023605e409f88ad109e0c7210bc59b0a6622bc4398581099e2a0cafa4211800e04420f8c0070bb614342f885ef18421de449788a70a3e0be43b4850d0fc606e63aa8c1e8043035417c811100a2176c3b481f10cce0844010850d0fc6001c6108779125e212c0dc4021842207c433a866701aa0be4088828300a2176c3b4850d07ca397468393950c721f8c01088df0eaa2244455846902f2035c29f951083e3143406a82f90bb61da410881f10fc5084608888d7272a47740fec007184107c606a82f9022244a40f8800718421a6c1bc8779125e0d14425928c83e301442ed876908821a7447983e51cba4e5431c97851cb6237c212889108d2035c36f849b09c506e618d8757183d029e13582f9042a1a7c28687dd0fd2029c147883d1072212c2c29129063602c61a29468814f029c043844b016105d610a869f063e0a3c28e8a90822304442a18c1e824324bc42593d28223044456f411987ca1a7422087792f6224c4497926d111e229c9ca846d2c1a05e410980870846035c931411181aa0854b758b1c80a32fcc02885f31396110448580d709ae449c46b91c323fa133408888652aa1044606a80512cd214344e592cb0882242c26b8421224e237c4558179099a14ccba688ae80a3044402880d50232308434d8121183e1de41b2892f21a6236c38b974a82430354610869b02421474287412197ea307a08cc59918361aa405184790ca62b0c4ae8b868223014428680d50222001c561937511ae307c2ed8769050104460888c210a1a4a84b4b892f114e236c29083190ec6307a088d771183d014628680d50bb61da422083e50d3a17cc4e591272596242c46b88df0842166c8e188ab23fa30ec0bc8087023201445268111116a002a028c0d5224e237c4558c3b023217cc46b91c323fa021c1f2850d02f2232449789cb25961104485859b09921084293857701ae00ac34e85db0ed201440ba90fd03722a2c0889239103204820dcc0a325e905d689388df115617cc46b91c323fa14340bc89cb25961104485859b0842035c01595510fd21f7453c897508f20cc4545405181aa449c46f88ab187604642f988d7238647f404383e50a1a272c96584411216166c21080d700561a742ed876900a2044440c81752aa21fa43f688a109c2126c24b815d11e60f3413687cc82eb1da42ed850d08820f9434e85f313960354485912711ae237c96584210b3622ac8e191fd010e30ec08c80510222206406b81210b3610842714121a38647f422087690371044606b802b113e1fac27080a50936125c47983cd04d2003206ac5eb0bb61da459289a5134211041f2869d0a1a04442cc81750aee03542f991272596242c06b88d711be149c21084c9238622ac8fe8c3b02f2021c07c8b0f0ff62004409889f0fd61f7c052823d05060844118812109c206e624d815d04d623ca090c283047a1b7416f85172ea23f7ca3e8fda81ab) (ReplayFast.packedGroup 6 0x349c0ea8041877638aa000c0410bc2177411a8831106a1f3c3f980010175056e04587c680d710bc6ad80ef036a363411e814300ae37cc2f085dd037a349c06795750fe620d444082351bba095c3c48e0903e2391a02bc057085e03c40358e0902b636ac0a191ed1bba0d040df8e2a82b7015c0358e0924ce352c1068e3b09e6496c11e825b1b1a056c6e2420d80ae01ac0f4820d1c7e149c704847b006e4ff47a98e46841b166471f8e4b08f608ba035c2610419015e0358dab1c6e084c71d85a101b6013c2f085df24ce352c01680571a4e00f410e80f5021636340458216843b015c693803d24ce352c016806b1b5638dc1098e3b0b42108406d91751c12013ca1c804f19d2575c3ee8e470492090c6e282911bb9015e0358dab22ea38241638056843717842ef812901ea085e3e38e928427051cae0415b900607f2035d1751c1217742ed82131c7610c4035815b04b637746e292671a960c644ce421381da050c8ba8e091c6e17842ee821323da011c6ee823d04c6391c0f8940511d1084e2ef8433084e391c71981f111d221fcafb81c11c8508467788e32841b10bc07888c683fb17842ed8319043507c62ee85db0eb20944212864683a7137c03141c79c1256fc72341b9886a50020b9d5c11c5d056e12a806a8263036c06c8e371be609541e2405f848209146f983ad1c8d01762e5941c80af0ee4715405581b64cea027c04f1b5604bc6b681351a9604ac196404f809e06d46b6812d0302352a027c04f1c1204dc0988d4b24ce35b2027cd8d02b6352c0968d6d027238ec07c805700aa013c02f805d025617842ef85dd0bb60da40e081bd03e607d47218d27096a022c72387cb001a1fc447588192766191c0af857902e505e60438175832a33fa0b7c1811b19056e0cc8e3e824317842ee823482371bac179401785da13fc14180070f0e5b6400b87c102b605d408d8bd1172222645e7411b800e0bb4141816f19ca3134363857d09960ea487390a90f3e0b0416381c703a624ec8098f0502363f3c7c1885b053e4d040908ff90fe639ac41493aa82df0bb40b7973d189d05be8d38931111e1a8414184cb2246028408d82c702dd05d60038c1918362f745c083a90d8e15f4bd3879e82b71e1c00382db02b605d44988929126a23bc87f91290faa05e45bb8b850d2a083a0bcc1790d2a083c5f186bf07522eecbf486e682f305646108be10752383a0bac15b0f0e001c176828305b605d4a07815918422f841d4857d29f642a43cf90e705820b1c0e3893f2026046c7e788ef053e07ac0f684c30dd105d6a078b8482b71e1c003817511fe23f43e8889502b605e48d38b9482f31f4444584d70d2e0a0c0bc8f051932448a0bcc787000e02e447c857d234e2f5a0adc00702ea23fc3e8817909ae3a1474486970506056c85481b9087e0dac1ba908d1f060a8c0c9818502360744b6641b98d2e0ea43c08c5482f31a5c3c0815882eb135c3c382db121e5e2c35f8b9702b605be1d390a882b7135c14182c702360a8c84641598d7e1b0462a412185060dd484690a905460b1c08d4017adb2001c176828305b6541400b8bf1185a0b6c64284cb0d2e1b0410788ff11fa222c44a8c610af2208c8154017800e54143c380170e72025c26b940f0e2224a43369482802f2fb46148283234e1a8449889291266223c44b91c30fa6448c64c8c5d0d42319c891843f0996497c2bc80172cf612942d384a32aa61b147f784f082374ad47624119935a5d7a088c43f0d821a5c447889711de23c423592a5050a083a05ec17f0179035635e9494816703f470d40b18a26009a057c3a904d63192053d74b25de469a052ccd325e6339a044c5eb0042022435580a50ade029ca3185ff014613d4355844d2f1e1b348ae91e90e4a0b0c17784330e5659aa053c0b10042029404480d5014e028c2f584f50ade1aac24496ef015e1a0c0598627240239d4a8096cf2512417a059c3a3031e35ca057c44f0d5615bc05784f50f7251e48c3816f24b21c9c394819b0342063c131947f0bb25ac4a8a82f12e26051c08a8026814f17ac0528089004202c406a80b307ba17fc8aa80a70f721aac32980a12a021aac82f876d221a238442094fd04ce1b3c2f340a78ade13d405180a716ea2cd45508a9921ca125c86a40a781461434053851f0a4e07d488c40d5804202942b780890bd6028c67840b1804202242f580a5000e5c5cbd740a79152229c936892f221a4a8458040a58042022405280a70d56113434340a798de02c42f580210112029405384e9089a5be47f285770bfe4d4405a8b43174e323456f8dc3119902c62f58021011202940538021011213a4226850d0bd65be406385772c4a32345a18ba70bfe115417c93510cea028405a817515bd029e2b98c7e814b008423080b10ae65b6406a8111168608542868769014e07dc45f88bd023220fc6cb836515062f540528c70814f28145018c53014e2e5a08cc2150bb622fc45e926d10964434190831b251a147438b831517a904461cc96cf06d2413206ac0070a862bfa058c0890042035405892a118a902c6010808901aa4a84044850d00421da45ba8cc303ee22f4461884b243204441c9803916ea0bdc5808bd701624d92088c11916e90356286892923860444497884b01aa046c56780b50242082c09fc2ed04e2316a090c04d172e))))) (q (q (q (ReplayFast.packedGroup 6 0x6346c680fd0bba12540028e331bce55a46934041808238dc21a805700ba36aa031ce0903fa371202bc0411c6e015c2de8e3e80af010471b843500ae4bb470440579c7e010471b8ce900ae120423983bd077237cc15e8e2a80af010471b83bd00c637ca020c03d0bbe176c20d83e71c7e119467f804103223632020c03d0bbe176c20d83e70082352c71f846519fe06746d580db00ae38240008d6d0a6a166455783592429015e2ef85db007a106c1f3846519fe38fc02b819d1b55015e2ef85db007a106c1f3846519fe01046a58e3f0062036c0a980011ada00fc02781911b1a015c3fe9019062201ac40f87dd047a0db2035c1ef0b320f4202bc03f0fb208f41b74041807a177c2ed814d0082391c20f83e700ae0162031c9671c95017e0c68d8c8083010471b82071c7d015e51f8e4a8083176c2ef803d0082015c1f340599c6e015e2328cff034638fa020c0610836104c71b8e33008202ec6d54041829a05c46f980411a4e3fdc0f84041829a10e40008d6d00ae17842ee80eb19fe01046ee84490469010630c804109de25f2020c619055500f643a887d0fde201401e8411083a106c20f8e3b1c6e391c0208d4b00b203940758d272a8633fa02cc0011ada053402bc3671e4602aa020c0011ada297c18883572822382201ec03d1b5600046b680411c76015c6a5814d00b2036406d81311be638dc6ee80f300d5016602b8d4b006221f40208e3b000235b401f804f00c608f402c8df3049a091c7048dc50656458a02cc0011ada00fc027887d0062018c11e80411c76015c6a5814d10ee0f1471b80591a4e038c21c8e471966017a02cc0411c76015c6a5814d10f21fa443a887f0062016471980cf01d228ac67f40598bbe17740704057806221f40208e3b10ea21fc0008d6d007e013c2f085df0bba03dc3e3805900c602a402b8d271be6021467f80e901ba3824079817d1c6e10ac71980e189320fea06ec0011ada090c1a18ddd058238aa02cc03d1b5621f4402887b105a00046b6805901b2034c06d8df319fe38dc0798a5f1c120c4471f81fd09063e846e240a9800235b401f804f00c6015c6f980a9058e38aa054c0011ada0d2402fc2c31bb9015e126824f038d010602b8875006200046b6803f0bc2177c71f818d1b1a03f43e38087034633fa01ec875006200f471d851d0082352a01ec0bb10f21fa443e8875006200046b6803f009e17842ef96611c6e00f406480ed01c2039c0318df31a4e33fc02f824d048e02a40428ddd1c12371414187c702c603dc6a5403dacc238dc0a880bb10ea21fc01880cf1c6657e401e8e42819f21f443d80011ada00fc02785dd0bb610ac6ba823d00c6034406e8d271be6494c8f6817d04b6391c6ee8e0902ca371205dc0011ada107420d841f1c7638dc723815101de2bd41fb80ab9bba01ae1a38e08808300046b6803f0bc2177c0ca818119fe363404380fd0f8d00f60008d6d007e17842ef81bb038a363469380fd02b500060358041036a36340a180011c5e00c42f085df01f206f4693803d01161f2c3f8851d1c7638fc2e0941d037210ac71b958b1c6501060008e2f006217842ef8dab24ce352c0208e4303ae07346938d8d007a033404580f90f961fc4aba4041808216646d5859f0b3a38dcac98e3a8083000471780411c76499c02bc51d1a9501066d580011c5e00c40278147231636340208e4303ae349c01e80cd0116086a020c147231636346d580011c5e013c0208e332b9a125481d80c71a4d010602785df0bba104c71f81b91c6e015424b8b5f1035009671f85c71c95000602b8df3000206d40e580248003015c6f980011c8607040ec8025808236aa000cd8d000238dc0128e3b0842166c0558e33017606f4693849d095e1f2205dcd8d000238dc02b8dab017607546938b6d00d502ee0208df28157000471b80251c76166c2bb842100ae37cc06e804f0bbe57dc24b887f015622bc693800b037a28d2012c14724b63634012832d1a9500960128dab00ae37cc05d808b037d02ee07c80251b5600b40008e37009e17842ef80bb1a4e075c721805510361f1c02182108177000471b80571be62db410e4025800238dc2f085df036a07040de8d8d1c86349c01e808b1bf23b743f880f502061f2c0168d4a8003015c6f9842f000236ac6ad81b5047a36340de8d27019e022c05d87f3105220d40908ddd04ae094c7048dc503fa01aa000c0011c7610bc01285992b210096012806ba4ce352a012c0251c66010c02b8df301b2000471d8147009e00b4094918b0436008c6c695db010e33fa012c0011c76051c53a4001885e0834000802d0056352c67f814101d6011a000c0011c8e109402b8df3049e01ac6d580d903a638cc1e793ef1c86167402793f31a4e00f4aea400180d636ac02b8df319d2084c0008ddd040a38cc01281d3049a091c7048dc503fe33d46e48202804b33a42ee802d005e284410b8d4b1b8a185c012834b2c45074e02180d9009e177c2ee81d2843b390c0ec8040842f00bc0158dc5232a33fa102c3cf081211f4102400184820002109c0571be601ac6d580d9009e33a403084171c660f3c9f7840908fa390c2ce82051bba04844188e92840b571c30c8205094e179a106c0571be601ac6d5820d1c8e09940f8420d847a10940008ddd04ae07c61de8e08800303640278001037f) (ReplayFast.packedGroup 6 0x4272042c06100d74974849405581b601548464061804a016c293806080d3051c0128fbd026a0cb479c405780d2009402d909b00ae0724776849d211a29642de909880af01a40129267092a016c84d806b010a16f49df81a90ade4bfc02b908509423bb2042c025035901ae012806900b6426c84685d7092e3bc48424069a4ce1254012805b213601a40d481ad00d6423424b849d210a3bb497f80df277e4cfc88f406ba02e433c21a93be80d3125402d909b0396042c0e4816b1dda407424e91bf211a01d409440559ca2036406980cd204e3aec776805500ad018e06d8421017d018652c96d880bb167c2ce908d2132081c8494025836a3dfc012909300b6426c0de810f1dda012479c802d027242640fa805d211a017e07793bf026610bc23d90bd0a0256ec9d2405d8b361084068849d276606743f987f91d761f74450822b047a138414182df0dba5d44813402583ea050c09481b51efe017475d81031e72050c0de810f1dda032c02f93b30fe60094c0b905080bf016c84d849509425734842405d833a4262012c02d06aa04dc01293f70fb9016e0e0805a804b4144121824d04a20924017900b204e42747f980252105016e7de805b03b241fc0a283bb2dce409a017d051049200bc7f9405b83b22942018c41d084a105c018859d21064274842909b08f627ac25682d727fa474c27f404f80ae3aec2589085007e03f4093880d00b6414424a84b1210a03f4093880d1106341484181c320fe01749fe909d08320fe41e4804e80bb0edc03b405b87ee01a484e8077049e389202cc77d0ba5015e02c80c727961ab44b9908500ae01dc04782ad1fe6091c06f8db50a0613fc02e908280b34f2c138805700ee037c72882b109560164841805b213a539c12789730a0613fc842805da12616640fa8fbd01b204f45d9405b80ae01dc21b825f060a3b847de83bd20a2054c0a593be80b310bc6da94e70cf617f4acd4057a7960a0c04780df1ca23ffc14a82a71fe612ac16282ed058642746da89732016420c84281fb2c564faca1d405588ea121415f402fa0a23944121824d04a2402c813802f2139013e21783ec8093066484c4041830e3dfa01ec1b71dd900de1c093fd0d02538a018c417083a42141e79082804b0f741d693bf01da052408295a302e23dfc842908d0586124c776400d8dba395a005c68505361b52000c00d0b3200dc71d80011ada00f46a580f72cca201c40d8811009e07d46d58e3f03de016c005400d800235b401e8d4b01ee00dc71d9665101200c4717800d0bba009424a80051c660104b0b8cfe804b177c2f080011ada00f46a580f7004a00fc3e580311c5e0034217901719fe021471f8d2708f6583a01bc049007a352c0358dab006e33fc06980011ada013c2cc8b48809300f4006806b0092015c6938037006238bc97893a08093015471980011ada00f46a585df0bba1254024840080af177c2f080011ada00f46a580f7004a00fc01b8cff010a017202ac03719fe00c471783cf2b4e01060008d6d007a352c07b8025001a00fc24a84b11a4e032c0428040806f00f46a580011ada00dc024c8871022241201bc0311c5e0034b0b8e332bb6007c0248e47083200da024c00d006238bc897828301d600f46a580011ada02546e280491056200452f83191c12054c1b84049807a352c2f085db047e51146ee8d191c1100f601e814d00b100f600680311c5e00046b68e3b1c7e584c7198417006e06644438dab10224c8c02f402fa7ea008c1484025806238bc006802d1a9600bc6e2802b19fe009471d80eb08fe10bc11293cd0092391c704875914350096075842f029a0894023400d806238bc0128e3b08620034016803d1a95003671b80a91b56036c0128e3b006238bc02785df001a390c2cf80571a9607bc40d881d104221fc413889f260a015202bc0311c5e00944c58e3a807b053429d400d807a074400640559c660f3c97f95bb092a1184a1f970d00c2391c9fa95bf00c500f60068e37000235b4693803d1a9603dc02b808519fe064471f403d831a38fa006cd8d001a021c67f80011ada38dc0188e2f1c7e121c0d195bb1a9600f4719400d800235b407e803f0bc2177c3e5800d103a20640548dab000235b407e8e37009e19bc38c867100aa05740af920f10c61512054c0251c7601ae0a88059806205ca01ec5df0bba20da012c03d1b5638dc0128d4b000235b402c80fd02dd016671b803d1b5600946a58059030205e46c64059800235b401f85e10bbe599440487cb005605d202bc0d1006238bc0008d6d007e010424a849925fe38ca020c5e10bbe4b5a012c0251c8600046b680f7005a00fc2f085df120a20243e58e3f033a33fc04280871a4e07446c64025800235b407b84210b36386c0129770801700c4717804f110e22dc01b800b1c6615bcadd403d9c6e168406d8421006238bc02781ef103621fc01b8e332b761184a1f849525fd00de2ef85dd07f900c62ef85db007a010471d841d0a3a0f9c6a58059008238ec71f851d1a9600046b685dd031a363407e819900ae38cc01b803080af599426293428063015c01e80411c7614746a585df0bb610741f384611c7e00046b6818d1b1a03f4018803f0bc2379c8078d2719fe022c02ec7cb2ae1015e01e80411c7614746a585df0bb610741f384611c7e06646d580011ada)) (q (ReplayFast.packedGroup 6 0x44d405d812d218502ee264802100ba04c485b80e70252172c5c18b0301762a8a098cc831702525c591412d8a820f940988061190604b45ae413195aa0b8c03b91fb057241e2073c02100ba04a4073412da92e2f0a094c3a900ba519459f96731581039e5818aa301ce2e0a093c6272745048635490be8217053428340e3961a02bc596408d80da4b44046806d23ae0c22046c08d00da15c41cc81690f21023603692d1020a023436386bf0206038c09081291696326c5188a2f0a09038e036857103ea5bb461a8b8b292e2ca2046c06d23ae049c1d48103011a04a43a3917d127a24ec46d885b0216001c0718b4716962a5431b839c81c71d1cba5956301c504a6081806d25a20ea40038b3f19063274b398ae8811b049c081806d011a042c0038ae9167e32744ae80c30c4e4e8c5fd408d80da4b441d4874722fa24ec42d810300da525c0038b47152a26344c4857103ea09ac34f88fb2dda0de49f08b2906020c0c0469366824f040c036810502162c245d580070ae22aa409086a925ca2ec4390874706ca515ca298627173e1b3c383861f05820eaca754121821604845848bab175e59a40038aa882432ec4085c06d25a1041603691d6820701b48f840d58c5a0352036c06d014500d617186bf127e250c47787d522f611bc01a406d80da0e6408140f787860efc37286e70276134c54b406d8f7213040368c8301ee480435f9677167e4d84b9a94bd127e24ec477885b22f64a1c26483850b16031ca5b41038f7201b464180f709822e8c23181e70e1d03de03680f5800e2b6a036c00701ea1ee40368ad881eb001c3dc84c101ea53740368ad506be253207ac39f000e03d40369497152503d61cc800700da2a9a079c007156101b60368399240201b602987b900da2e82077c3ab06be26fc4dd8b112516256431f88471096213c87f886b1246153466483c106b60b845b940ed815e30a2075c36509f1039e3a386bf0c6e52b49de88c924da15dc4808ce081cb44043ce40e395ce532c57440e18c9e1ef206ec4410ab65ec2068c26b088a1d9ca348cd7243224ec33b40cf8eca10fc8cf91a68197110428686050ef2055c498892f111e229c23594810a410326360917a818b3e5482183bb202902febb887470af600ac286910b05ea4b741aa833711465d4a05dc6370d7e52b410a88d709ca236201fc215007d02ce7f58ffb0eb23ff2055c7c3000902a690f851b2859025626480710b3e166c7904085ad525b6203ac575015a0a1a035c6270d8e15fc27c40698dba01d2031c703053901866558089199d00ee01d8fc11f7e3f1202fc77d0bb101762858c0c80430084607405b8bb202b42eb40578746001202ac74f1d31013e39a8382801719fc005404987561fda020c1f505f900fe34e8e5c807b105c27b40318b8e254a017c6dd070d00b6464831280571da470a40258ee20312011c3ab0c8500260d58329035d00160028025000a032402780231ec200ac79c812d21324efc0c3819d1efe3aec06b80cb211a3bb42e2842f00910016027909300463d840158f3901ee00140168eed0012423495b9099030e06747bf8ebb2cca2024406924b0fea386426595aa801300b40028599009e424c0158031001200142cc84c9009e424c0158f39277e14742179017213211ec2808ef701de44c42a981a8801300b477680231ec200ac79c8495005e00f40049084807b00b40028599009e424c01584ad0063426c2ce8fbd00be4262017c03d000900b60279093000a00c484d859b211a03942ce8fbd00463d840158f3901ee04b4016803f2cca203401e87df277e10bc017403d809e14a48494031800a013c01e8030805f08f4017814f008d00f607284b30b32013c0159099277e11ec9614031838a4ada002c04f2126008c7b0802b1e7203dc096802d1c9e000428c803d210a105c00287ff116658bc9fd853305ee2da4140836104964a02002c02b1e72008c7b0812d103e227400281ef1f7900160279093007a421420b802b1e7242640118f6101ee001484685c520c5001684c8041009e424c84c80231ec200142d89086800b013c849803d210a105c01593bf00463d8479c80f7025a00b401f909b0062125c0598eed09c25994002880d0c5a1f7c84e8c59005d00f6027909300563ce484c93bf00463d84add846108f6121c8468ebb0842015c02d8f7f00aa1fa401e4055809e424c0118f6100563ce4096802d116658bc02a853280b703dcad992432cc9015e015804f277e424c84c95bb08f642347de856f00c5015611e8361266a4142027c0231ec200ac79c812d0a6a16649848fbd00aa2d2201ed5eb0079012623d804f0a0100c684980231ec203f484d849d222e5992015c04900b600ac056909880573ef402e80571efe42640118f61212604bc01f81a31d7600ac06980872db24adc018932327ce2024406854124961f7c4b19553047a118414182dd0aea409c89896c327fa45bc84e91e706a5017602d85350b56426202dcfbd213601740118f611f7a0154ad78f7f00af063484c402580aa3ef2011c0251f7a016c84d80230b3e1674035908c804701848498ef1004a3ef402a80612126051c02b908500860214846841524ce496c09480691e723dfc01181ef287e00b481d881b10421184aea8eed10fe227c9e3823d09c2420c1e5846507f63aec3188ee10872) (q (ReplayFast.packedGroup 6 0x29402e8c5e807f024c01f8061157601b4031870f0d4a11043b4839f0192320c63e8ba305c609ac0614093807e42b4030c70f00c600fc030970f013901b63878063007e0184003806d0126027455d839f01922e8c50d8a1f190603c4076c08300590326052811f0009027660e8ba681274c84856815723fa22f4037c8db2f22322a036c70f00c600fc03083a526be0e94036806f074e2e9a037c0a5023e487a036d433074e025a030c3ab13cd00fe031803f0e46018c01f870f167e01bc4f3403f814a005401f950106d22cfcbb8811f05725e0201fc70f00c600fc02e850d0ed201840498c750f66001400a805d0a1a1da400380a500da4bcc6f08c7d27362174943809681271aa402e800719a61cfc0368cdd0bba4e6c3a8885d266e4a1c10580c902061a1a030c05d1906018c00a870f000e1b7426b806105c6024c07a8b3f010613fc04e80ed23ce0fd47938c74813b40d404e902281270b8c044810b0126480c5e4406180c61c3c0868061167e03d626b80a51cce047c4b4406186d20b8c26b86dd000e00541ab80f500c2044490680971b4e4d72088c09d20290186834806120350436031870f021a03d49018b16821b1b7402e896b01ea2f52085c08916c5041e044826e81eb09ac171920f0fae217c10588ef22ee189c73140f3810e423a076c00720c103461dd8076818b3e5406283b9077a4082060c57918bd029608380a501ea018c0608549002a13fc1be9399000e15ac076936113ba19f48b3958313c6034456a40ed8a920304052801506fa001c48a80ed254e2e22076c91501e600541be80c100c615f4052854901ea4e643b383a927be044431d40a5922a029407a8ba0814b03b407a80a481db03d40608549021603b4387410b81820ea407a80630a9211845668c292ac615f43dd4107802a03d406087970f861ad42b3845102d64e2207ac0c10f2e005447380f50a92041c02e8c2a820f152459340f5821603041d480630afa470449d885b01ea27dc083870e81eb2cfcab180f4821724540608797002a239c079410782d60972079cb0700ba2e8a060c01501825b62064cb1700ba2f52060c16b019209740b5856b01921ad42289389018203ca064c0c10a9230bc2b58915000e03042a4801515be2e9c1be826b0d4a1dac265843f01921aa49b08105991601745a140c989fe321c73e86c12d3e0322081c6030c121944b6d406d8e7e1abc03640f3802a1f0a078c26b0ed61b0426882e322f61a6447f890910b620ec66b87d511f60de4b59843f0886111c1e1830306025dbc4b140ef828e0432073c3a9051102f605e976481c73ee41de904c81a3038c06886dd01c20012071c0d10f2e1b7400a80aa81ab135cb6c40d18d7e526c06896772ca22d841cc8b0c81a30e7c06a949b01a2536c66840d5a9360ea41c88bc681a3250c3ea893b10b624fc477883f29360e7c1c88a6108a62f1a061c6bd2c020882049c3570f550046008861c80db12f4b45942a80bb480c04980531742001c0298aa700a659a45ce800700da014c17183650d3201745cf86d106221d4cb2586270106030c00a8b8905c60d9434c8107041d030e02980151735024e1b2831100da0054bb880928183164c0b5856b01770ed490840a5800e2b62049c0150f660da4bc0406d80f2525c901807900da0054339807906ca00541d58166811b5dc437640798622150a036c91500c60054003854900da014c5d3406d80da48f49dd83a90b3a443ca10406d8e8e5dc4881891721fe2d145c44063802a5b62030c0f10eda005401b92f329ba018c8bb405d8e920352025c0150e7e4bcc4d487c2802b268c00a402d9856007e0298b88802b007c544806d230e15c40038015020a07d42ec85d50366162c03c8d3d0216030200fc571000e0054082810300da16640fa85d90baa00b4556858b00f24984387823122c643e40d093cb009602dc7949377179a007c0878fd91daa01dc4aa95a723624a140ec90d91ea21f3caea87ef1db622147e5404b8eda1aa409097070d9e024a016c06d002a15c40fa85d9005a29940c781a100da15b439487270e421ad400a85710baa17640038105020616643b6858b24c208c48b18061081a012c090895526ee320c0ed8fd71d6e2654a6c404ba4c201e417996b12746196c02e9713080e0af40254061a4c201e40ec814712aa14ecb5882f280bb0b0416181dc805b01b400a857103ea0174016404b822a077402582be80bb17642ea85770a4e4d12016c08d020a02240818c78802b480c0038105011a040c00a808918f1005600a84ed09ea1324046810300ba01840168b7f17722e3a016c103002a13d4016406197062f1408c8b9280bb005427684f50992041404681030752017459f8061014a2b045ef869f0d8e0342052c0c302322b2a030cc0d15aa02bc622405d820a005427684f50206018456a949701c60172030c103005b44d42b8806d25b21c3a00ac10500da040c04685710176139c2a0801500c2320c0738bc301de03ca00ac08d0a1a041403681030ae202ec27384c90eea42dc0528129025a1d1c0168ad5171e0b8c2bf8014805b1d1c28687690c6e5e2448088ff005a22ecbaf8b04825b2cfcb3b8ab28253040c35a81050ae213241d485f915aa519459f82f90a790296044979b0149039e1d494971e8a2cc45ae8a9d088a1a7c13593e08177) (ReplayFast.packedGroup 6 0x1c3c2a68b4315be00cc63c4099944e074a027c7310e520ebc367827b124226a435396bd29621a1c027809905b1074e086816902ee09ec8da9321075e0bd406483570756071c46997110aee1b1c30380c70265071e1d5893d128621543ea8a6f077e08cc16d91e0817f135c26880be83871b3427583df1049019e0bf8066836f05c4b6c40cb8d42032a0c8c5652e465bea0aec57f2d1102ce87e806a815309e413e80a880bf0384002805f080a0e448b5405f80be01e6a8080790025017e07080050736017c0708005038219041c8943280bf0c44a0789350faa24bc46d80e1000a086491291972d2a189c293815d03820b8c03b83c703d2017cb61825b04aa02cc4ce900882bb0e3c9a5873c824f4fc423d8459018101ae03580a3024d01ae56d83ab2d1e332416d879500a60d7c0e381b70d9e064401c96c102ba01ac5524191838606448d3870e838f014ca6a8aa6836f1dec49490ff0322119c56341918b1613b449a87d5125e236c1af919707560f0429381e91469049e0db858b158a06dc2bb85870b160704093891315d22b1c47293b0824f07d40e081b70b0e15dc88c8527038e2ba43a3819111b6049c3ad41c7838206dc2c5801303872b143a3910483831e5456f41b780261e5436781b703825b8c0e141b78f2a1d2c1af83ab20be071c49788db036e1d7a0e3c779007215820e1c74b06be07041df8919122e0b6c3e890ff268e1de49e0856083831d2c1af875f0eba149c3138a5903d2070427a97ab078215843c141c18e1a0b6c1e391bd0ef506fe0f684dd0b4d06de0fa852714b103762bb86a10a1a03720d9c0c119323b2200ccfd121c2036cb548825032606940d38fa51e963b1c0db89630fca06cc3f780192aea075c78441b788c256ec86041b3826a1fa44058dca834727040ee412d8d2e5dca030c35f00c1004e0098c8b03462e8cb9e812c8353163c8ef97b680271dbc0d18ba3025a06a4bcc80e118d6004c62f947b0b261c3c3bd86a103020bec1d3893118561dfc90b888f04ce2b6c89180170cf60ed4050924920f9004e0d4812d2f3231ac0c08c2b0a82004c39941a9800a06a41cd8adb03462e8ca55812c835325a40d98c5f0b2606a20d9c12d257a30ac0d98c6b0ef606d657b8928836716340d4c369057241ea0d1c1b318be06d409681a90db2068a0d9ca27036615dc05e41b3836a06cc49490ff0a9a322a0dacc6b0f2a322c09680410f0e30ac02a8ada836704b42cc81b321fa469c56d804d0e1d06ce1c880b0835306a4494877a8353322c87f83ab1bf501860309604834703fc0ce91b70aee249c5139703034630ac62f8a9915b5068e3ca96d925d21dea07fc175124e04b43ca80ff144e05d207fd6d902665e4448c88bb2eaa0452030c74b074e0bec9b694ab125a214c4348a4b069e0f041df80ff2cca07b41208842807b3f8c030803d21bd0676398816927210656477883f05c619d4335844508965acc8bd889b231906463a3892f127a4c2a058c14b000900260b5800881531dc4058800e813f09f404f4007800e02a203ac00700e905660038158830f001cbb14181800e07920bec007070d00be003802e82f3001c6284101800e04020bac007199905ce0038b7082e3001ca26416f800e46720b3c0070c850596003871a82c7001c520415d800e21220adc0072e2d054600396fe829f001c918414b800e1efa070c00701c1052600387c08287001c545413b800e28ea09cc007147104de0038a868267001c6164131800e2bf2096c007191104a60038bd28243001c523411f800e291208ec007174904660038b14822b001c6304111800e330a086c0071919042e0038bd6820f001c6424105800e3152081c007184103ee0038b0081eb001c1d140ed800e2dd2064c0071681030e0038a9e8183001c2ba40bf800e2f82052c00715d5024e0038adc811b001c578406780ce09fc159838d08b61174186802680db12049574063800e5412030c423084a335202ec0072412323202bcb3f00a62c1a025c6c709f5008e0038022807f04d44ca402b800e015a00dc00720be36043218a991769005693381dc8027030461540078036004c00380a5002a2b44569803f15b200ac54997350e1e03d456d402b8026001c015403f8026001c00d87b322de2a4c015c05d15b5006e003801500262b4c0528ad100362b6c02e8a93073e02fa00dc013000e2b7a009c061002a5b6401f80070ae65cd40098b3f0036012c0158c830d320b8c04185ad185500ae1b988ed00560e94baa886328d1012e0318c830d320b8c5bd85ad0095018e3d995ff1745012e0038083172500ae00380ec8037018401f8013002a5b64b9a8b3f0e460412009c03f2e6a15cc03080152db21ad4003805d002600ac3a287490036042c0258b6a8037006c01f80152db201842b9973500ba5dc40318b3d17962c9a031c0152e8900ae02e80150056246445d88a52eaa02341ee80632e6a001c041805d164d018eb9a8573002a042c59a92f3228e1f0a015d735002a438c0158105000e020c599402ba25a189c00a977100ba5cd42868bcb2eaa4cc445e84c9020e389c59e4013aee2143488585570e8e15ec01587db25ba004c09d88a3122e132406d808d1296148489683dd083603ec08e825123ea20044c087de80c300fcb9a8060807f00fc052852d007e5c3c030c0a5166e)))) (q (q (ReplayFast.packedGroup 6 0x1dec13586a3126220fc88a82d0801f000c041400182d602ec0cf800103321cec6a3816b0a6a040a000c00102d6116429a876f0abe11740cc80cf001e040eb6c83690572413c8258f2d2a12049cb7a40cf8f4a0012000c16b2db214d40da87b1285a06a46b792110e621cbc13993250332067c6a3836905720004821904f1ef2412c823817128d61564a0d849f06ea1a8406740f781ea34f2078c1ab19b65c1a030c7af01c20184009408580b60212049c3b51e0101e60498283005601d41d5807881270a0c171807702fa47e401583af0572417200cc09300320ed41d283af2c422adc320835f17a9024e1d7811d00330ed41d2824d01ee3294096807702fa0b1c08781590992024c07d8137022203c400284d724e2041408181e90b42284ca95801881270954049415982ce0564098416786e6059a0acc6bf0d321b9c3cd88fc8287384c9a0412d849a0b8c09840f784a20b8c128826b0d32166412683b5074a095c0a18137250e1f5c938885f2252223c41f88ef10ce0a341df80d306ba092407b81032baa1354373866b025903de2cc97232d82318c09b814302b2041413586990ed6111466b886911fe03da12bc25104ab1afcb284251849a04c60298130849f07d40b585872e46077c9e58565035d09361b983b5049a417c1d282fb081d09361d296208247048c0d5407f85f20ea403f424787360262076c11702ae028406081aa804f03b401340758dba01d204cc6dd0131020636e808080d701ac013405f8dba017a0e1c1c3004d02ce05980268043008401340118022009a036c6dd00d90916247802681571b7405540078dba001a08dc6dd0235061e36e8186827f04fc01340038006009a121c277004d03a60748026847f20cc013423d9996009a031c6dd00c508e6a448026846f5be401342358c36009a119d029004d08c69158026845f0fcc01341658dba0592115c6dd2849089e36e900c844b1acc0134223ae12009a110d73b004d087ea738026843b47a401340298052009a10dd119004d0866a2e8026842f533c01342158dba33aa109ca5d004d0846b588026841b5a1401342079926009a102c25d004d080e33d80268403080401341fd8c92009a0fdd22d004d07de8df802683e31b7447141ef8c96009a070c6dd01c107b637f802683cf1bec01341e58de6009a0eac6ef004d074e3678026838f1b3401341b58d96009a0d1c6ad004d0676355802682ff1a9c013417d8dba195a0bdc2ed004d05de381802682e713d4013416189de009a0a8c4ed004d052627e8026828b0bbc01341078e1a009a076c9c5264e00aa074c6cd07bd018e3ca806280171a2c00540c587562d9a04cc0e1000901563638538804f041c02a802700c2320a013c099004e01542cc80628133009c083805501322ebc0be877b036a2e4204cc075004f009c0ab81070ef624a404c8ba100aa14c487f93210a9a101204cca17190e041c02cc77b125243fc2a6402780b201542cc8063029200145d080550b32018c0a4976502ee0ebc18594a502fe3e0403380bd0226164402a8599033e32f40d38f7509fe05ec1dc8fa5004e3df41ed92ec80b3041c02a859900b22ebc3bd892921fe01d46558c690a9a32aa02cc1072f62143402a8ba10ee61dec49491c326c607dcb6385770af610f48dd8c1b189e45cc8e6896f0d02528a02ad6d90f2a07d402a87710aca161c334816b2e465664393872f0132028c02c81610ba90266083877b125243fc2338c2880ab01548b58937020d01560b4810700aa46d4b8782f5080a0eac3a7866280ab041c655973d175e01543c38ae680ab041cb9e8baf00aa0104619409581d206aa040c6b9248a48fc2484075833a0384b05407185ce57bc0f7406580e202547a1859d1e3d011e02380e12599011e0f087950d961ec49338731008e0194b6c4047828a5c041b494292322011a032c7950a6a46fc06287031e2500560c68014809f03b40b981188093075478c403981ea06ba019ceaf1d56166c756401180661e5400881d280670044b87815106d200cc01c80c10a6a06dc8374011a4021e1cb87803902d246d41d7827f009e1cc4367827b02ee1dcc01087970092010415a9173018e25bc03286fb0dea1be417796251e3a004420189eb1e7e0c140d081a7034648ba024c075004200cc90087872e1e00e40b491b5075e09fc02782f504f6020404c80491652015454a4099838e2d1a040c0810132071e2a68357038d0266590919b16590206a4c854c80eb008403a939d010101261d5835700924a8416d892f23c22154740408182d20ebc13f85770102008401992010f0e5c3c01c91b5009e026456a8055186102661d78075004209ec04c91e1046649fc94e92a081330b6c024408184f605dc3b98099056901d62bb80210f0e4804b87803902d246d41d7827f009e4e9c019873b0e6209ec0bb877306e601d454a83ab235601541eb8b29010202668b980650df6473203ac57700425c3c0b483af02ee15fc30380c7164d00863c380210d9e05a48da87310aee46dc1d7827f2e1e00e417a9201009e01d2010c03324021e1cb87803902d246d41d7827f009e1cc4010407596862b7c4cd8c7880430084b55807500260da415c85352ee241ba010cc63265a0082019d2010f0e5c3c01c8169236a0ebc13f804f144e527ca5885770d2202643c0892921fe) (q (ReplayFast.packedGroup 6 0x440ba400d8022001e003800d0f0e05d2006c0e1005e00f4a5e83a9001a001c00c811f024200d40464019927e00641d48e5f0d7e00340038047007e04c42318195297500fe1d4800d000e04e409d8035014900f6003800d023a00f41d7916105ea01e40468047297a1d3c1d594e5014900be003802f01f600fc085803d00f100fe003803e801b001c006803f86e605d2006c007023a00bc2cc8ca5000e00f41d791610f0e003439d807901f60eac3d080a5197a0f84041402f800e01d40ba4017829e0432006c1190f0e01e40614007a81e24a487f94bd005e503c49888ef002e1b04003800d0d2a318c0c397bd10ae00142bb839b007e460cba384c90e1e5b640fa8da2805f001ca4d800d18c6503c49491c3002e1a540c397bd22f2001403c803f072a010473a803f18c612545ac8bbf04e20d5c1d3802e80835b3c1b4805e807f07045794017801a001c00b949b18c5005e00b949b007e001c020809c807f001ca4d8c2e807b59f404040178d2a1e0449490ff000e02ac65280170f0e0e4403c94bd15bd005e00b800729362e9a00bc007015632940068373002e00f403c802b0086031c0228049034e063c0cd81a11e1a3e1c7e9803f1e9901260d980c11e19010e01e8017000e0dcc652802b00f2031c13880430e1e011605a91430d01010e34a87810cca0dcc49a87d5125e212c498888f194a00ac03c84d723c62d0c0508c9906ae01447868f0500da3baa01ec00701560e6cb6c866515be1a540038ca5002e5b643c08931107e1994171826b00ee0a340038ca501560e6c063800d27020a248768f0901821184b314017800e02ac01e839b002e30fc42c8ac8802f001c00b403d800e00f45958665166900f6a07892922520be40038ca506e600ac0068271074e4e4c1ab802fa81e24d43ea892f109624c4447831d06360efc1e0820b05b607a448f870f01da478cb108c06802f19946174007805e001c00b87951849005e003800d002e1e5462b40178d2a1e0400b807501ae24c4021870f016a00f2021c283112e223c22286c10d2a13342358c99094a15dc024403d8f2a005c003803d0d7224d43ea892f109601d45cd827100a100f63ca8b38800f005c03a8695007a1c3c04c80f5016a001c36084d1281e24c444b88ef041e0b6c0218579088a129405c80928087001c26886c1007a1c3c00b8075013203d405a800d1732503c388893105b6225c36c83b50176024c030843d0089001e017800d18461b640248577007a005c03a809901ea001c932802f0ede010a024c0e12599010e34a878112661f4c49491c30e1e1ae405a81bf21f610f433594130e22132426d9307091a067c0d2870f016a0a0c23b92ff052e1c2c02185a11e363e5c7548f8d244d010e2d28eb320623f740f58043049643d2003c2db007a1c3c00b8075013203d405a86d9076a02ec138907d05a2094c0ff8007047500f603a803d012d005e03a824700321e540098007007a5dc4bd08b9e801b018c006804702d63294055839b0032005c55580490992021403b80690336589a042c16b017a0e6c0238095032e033c6d0933f0109033e023957b0109025608d81f3012902f6398873b06a21572034c4c90dc20b8c55c848b0aaa0f749a94049802e05ac5558047194a0034055839b0032033c65e94750e7601240e281f3032e066c10a811b004901260b58aab073600640238049001207c403b838b285208aa024c955044e3e4a00bc047194a0034055839b00320c440b585410ad2067c0d381a5002e012464a95d080933e0c7e78ec501e63d1a00bc5690e1e011c06a400d808e02f4034870f01aa011c03180ab194a02f4034828302d6150400b82e5019e067c0d381a5001a3e0ca0c8ec4801b0b940238ca500d20a0c0b595d1001a16440dc812701de040cb6c816b0a8205b464c810527c6505c07e80491d9d04167c48f84820742bc84f851d1e7903be0b583a51929033e023816b1556033a00bc07705260a943888069008e1dc435d85e708ae005a05ec0bd01af038401540bd808e05ac2a08075194a02ac03c80bd075e16440898067197a067c0d381a50e1e1decae88ab912623b147e78f471f06223c47784d9282d020600c935e80d34cac1c4842f016a11442b4877102d6011c65e890d0e4e1cbc1e9808100d2060c09140cfaba24392041d5d1010642a205fc0ad018102ee3b786d90bd1020e05f816480cb16d400e40478b0e00760fa822d04f2159400e86690ee251d4a6b816b2b3202f40f081df0e4e1cec39783a5059a082402380830d1e01942e94083860e0cbc127406582b61c3c3a7802d009605d2023c16b0aca06ac0d682a9032100763b894750aca5664393872f00ca007407785d0803b5664397873b0e4e08a400e816b0aca1dc498885c924ce0dec023833905723cca032c5d524ba174a023c1ab035a0aa44c240458aee178a01ec053002500ee38e8e791baa1c3a01cd3cb00710006a6b8000806705ecb9040018b260002007d6d928d624aca0d4001800205ac29a81b52376003c1da87b1285a48440f0872f04e6157c992868d00665c04a148259118e14040a282328067011c0d396d9285a06d43d8873103ee00cc11c80f48067078493389b9034e0cd41cd820b2266020c5ab81ed02ee00f4022803b00ca0ee47c88fcd00663dcc7c780d702dd020e0b894210ab2) (ReplayFast.packedGroup 6 0xa013c019062200bc00180070e1e15bc01381ed000e000c2b7819d28c610cc0a881c70b164b3c88483cf042e0fc2017c62700261a843c0892f11b65952010c0130d422fd200ac59900070104001400f80920052001c013000e0044001800980a600fa001c009092a5b6401e805f0af6000c0cb819b030a067c7a68ec91f0e021c07c815f102e206440587f5120a56ac7b881bd1e19000e00380032db20024010821d0e1e469c498888f0d42017c2bb803d0e8e00bc7e996cd1d3a167c0b0800f1d9211ac005843d0cd607f40689302801f001c00196d90012008410e870f234e24bc46d805f005e3f4c2ce83970aee4f943a381c32a9a3f4c05081ab22060ee400781cb216500be00380032db20024010821d0e1e469c49788db00be15ec2bb803d0e8e064c0d281a72ee20e5ca8689d90a6a04140b68f4b010e0d947d9402180be15dc3a380090006189c017870f2ee2008202fc7470006017c33097a70f31017e0018779125243fc1d5938a80bb0d3427c89190cc24c7201ac2b90a5d000e01a8003004a5b640648723022901460038011004500d6b878174800700240038003001a00ac00393db0a221cbc39d859102d62aac22b8003038e1dc406382350152328c0fe803503620b4c25d914d00be027a027c043005243f449490ff009e05745938007008600a43a381f502a2162c15c8a350a4e01ca027c0070022010c01490fd125244a4b2d8b088087001c01280290b320ae400681010046013c021874f0a9a24f449d885510b64e1493f816302524a1c06280e5025e036412080708087001c01285770afe05e40fa8151146a149c012801327760472014c019008600b400680290a4e131c3bd935b125d00a600380430ef624a487f800d005a0eac03681f512a600a4031805d271601a42bb81510ba100a600381d303ea068c014817b043209c481282070562038c1958f368087010c00381f500da01bc03580290ef61c3c4948441238601d487d80510aee16fc51a407583ea170c028406f800e004403a90fd00de24a203ac2d500ea004a037c74f21fe5e7c009806f171101b60218013000e0e6c035806d072243f449490ff02ba01d600f806f800e43f40fa892f11b605442c592db146901b61cd8063005a0e445be8b9880d300b45cc82d5226d019e016968927160ea45c54063800e01aa030c327234d017e0d3809a80bb2ec45be8ae880ab07d410d4051a34e24a48e1892f114e24c444780dd23a100ce0d18271229600ca00bc007048900060008016809f0004027401b8002006a011c001004501260008088808b000486640438002056a020c001029500fe0008ba6806f0004640402d8002318a012c001021900560008c78801314d4000814b002a0024b6c803721dd00560008009000e5b643f3805d002a15f4008802c802b0004a3a870f234e01bc497400f9ee221447a640098002009400a8001004a165c0b58541001204940078535169a15dc0a596d90162069c01b8f851e963b1c0438fb306220d5c93b4037800205c4144946b0ef645b4bae40258002165c0008025001e052cb6c816b035614d4b549017245d0096000800f004a052c7e94025800200940d0800f29150096000814b004a003c0d79823006e3c340ed90a4806f000401280090296165c2a081431f0d0096000818b01610026000814b004a00240e68f19031a3dc2004c001004a052c0048f191ee200560d280b080130004007814b03b200dc00a803f035605042cb90a5035e06ac00380091b2235341118108807f000400a814b03b214d4b6c803d034a3cf46af8f4b00aa0faa01ec00101610056000814b001e3c9401e81d903ae003c00a403d8002052c00781d90a6a3f447e396d90b2e019c01e40378002052c0078535006e00fc0d08f4c807f000416540378002010a012c0010296009401b803f03ae3c340208043834e02c2020c0010296075c00785351e123b4c07c8fb700863a9201fc0010296009401b800f000e3d547688f4f01f200fc0208ea70a6a034c02240419afe045c04780df008208140d680b70aa2080a01bc1cd03a23b42012c001029600940e68f71032602c2012c001022e003c058804900a214d42cb8001034e5b640a596a9000e00941028ca6804b00043b896d902965aa405c800700be00dc0ea802480bf000403387712db2052cb5480b9000e017c8b3873b00c208841184061800e336c0f281e70e3e00ac375822e80bf117422880f10445014629a8001001e052c05c8fb700a23dd47588fd101f2010a028c001022e003c0d5814b2db201447c08d9f1f4a01547c240518002052c05c800f1f6e5b640288d151d7e3b1c7da8055877601dc2cb80072db21544121803c80a3000407c808b026a052c00380510a824f8c7d98283062200440154051817e11849c34049800202c4007814b03b23d547a780cd01f201047538535008b3dbc021c0010aee5b642cb854127c605c4144946b0e9e0152020c1a71ee1003e000800f033e02c201fc0010b2d003e0008597037615dc007403d8002039c2ac400f800214d40f4814b000e0814876800f036d00d63b8817f059e179a019c1d30065000e0b585910005008635094a8800303fc3ca96d903020004003879700410006016800700021dec49491c3006a4a6c2964035800e00042bc852c805f001c11b4019800e))) (q (ReplayFast.packedGroup 5 0x7d40a8823f01d214ea007c003000e002c2b7802f042214ea006c0090afe1b1c17f8b088017000c02380070006003c01281f900160034014970f14b2016c10d8023020215dc0a8870f02f24b7c8e0400f8006003400581f90006003c0238028801f000c0078a590aee0162007c007000600f4014970f14b2016c002857702a20e6c00d400d8012003402b400b800e0024005801100ad002e001800b00ca00a2005c003000e05340a988c5028e07e403d807d000a002c2b2856f015a064c2de870f1be2074c88e823d2546041c02280010c4e0cc2005c00303f205340a988c50016000c0048015029a051c0fc812b1e9a43947e98f7101b6253c52f400b800e000c29384c902e616cc387801d0032032c2964009800e0044003800b00120c4415c8369001e091407a904c8017001c0088003062200c4004800f002e00aa004c003001217145aa40098006001c0048173001e0c441b48021001602440d18189031e00cc0e781c9043e084c13885c92296009a019c00700060c441b48009001e0084005818f02e602440c48033039607ea019c003000e087c01985c9004f0554100400b8006002418882b906d2002c2db85b303a23ec475c90731dd604f400a8df680170c4415c836920f2000c003801d008600240ab831102e605a401d870f0d42052415c8779125e212c18e831b022e082c09f80f68013002418880348013000c00a800900420c4415c83690b6e17240ef926713723eac7bd89951dd100260018007008e002c1d28173001e009c1d793cb043e000c0218007000605cc3878151002600243a3804b003d009e0018007004206ac08b804702e61c3c18882b906d241e4021800d0d421de401c892f027e212c9bf402183ea000a005c00303ea001c0058021062205dc1b48bc08043000c00381e302e6003c188821f004d002e001800702e6052418883690b6e00dc93381ad0356002c01f80f72b021dcc010403f86220da466d8954806f000c00385b7001e087c0018007062207740b98027a79606bc00880f4804307f44aa400f8006011c0138627001e009400081330d8e03ac009400f8026000c01081f50aee003c001800706ca189c1888e6f00c201fc48c870f0fa215bc0b9820d01664a840f6804d016a08945ce400f800607d42bb8311005a003c00380030c4e07bc01b8749014e1c3c051820c8043000c313802100260d9402e80a28043000c0fa800306220084056803f005e004ca088a80807f189c38786a10ef224bc49488db2386004c0538e6f0e2a491c01640218006001c013862706220834387803f058a016c2938020807f0da4951403d808e000a017c00700aa) (q (ReplayFast.packedGroup 3 0x1c3c0078029166d00160048003000e0004009800b002200142c5801b002d001600491a7125243fc350802d0e9e001459f8b29001a019a002c007000600b40148005073601ac61180af1731004e08a80018006004c021800f0e1e0094005874f00a2246c2bb80170001004e0018009002a004c051800500321c3c99685772f621dec49788a70a1a002c0fa82a1034e007402d85272b82148472a897f155d0076001932d0aee16f452c4013800e0064387919b265a15dc00580130022007400f80178006001c00b401d800e000c0048011003700a402b40198012001c001800f0052028c59f8913009e2c9c9e4806a802f) (ReplayFast.packedGroup 0 0x3008e000c0048001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37681 : (runProg 6 (evenMask 217) (s37681,get4 s37681 0) p37681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h91 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,Z7576,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z5689,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2607,(R Z6489 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3645,(R (R Z7744 u30 30) u46 46),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z4726 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1964,(R (R Z5810 u43 43) u107 107),Z1964,Z1964⟩,⟨(R u117 Z2742 117),Z6662,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3828,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1253 57),Z5192,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,(R Z5990 u30 30),Z2078,Z2078⟩,⟨Z2904,(R Z7023 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z679 78),Z4271,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1473,Z5528,Z1473,Z1473⟩,⟨(R (R Z2426 u15 15) u43 43),Z6234,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z7369 u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R Z7643 u30 30),(R u65 Z31 65)⟩,⟨Z899,(R (R (R Z4612 u43 43) u107 107) u124 124),Z899,Z899⟩,⟨(R u4 Z1836 4),Z5707,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2662,(R Z6519 u46 46),Z2662,Z2662⟩⟩,⟨⟨Z228,Z3696,(R Z7778 u46 46),Z228⟩,⟨Z1115,Z5087,Z1115,Z1115⟩,⟨Z1995,Z5827,Z1995,Z1995⟩,⟨(R u53 Z2761 53),(R Z6706 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3863,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5357,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6050,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u121 Z2930 121),Z7077,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4309,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1546 78),(R (R Z5555 u43 43) u107 107),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2472,Z6294,Z2472,Z2472⟩,⟨Z3237,(R Z7434 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,(R Z7687 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),Z4647,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z5738,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2683,(R (R Z6554 u30 30) u46 46),Z2683,Z2683⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3739,(R Z7811 u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1160 87),(R Z5135 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2026,(R Z5851 u124 124),Z2026,Z2026⟩,⟨(R u53 Z2809 53),(R Z6868 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u27 Z1346 27),(R (R Z5388 u43 43) u107 107),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨(R u121 Z2979 121),(R Z7157 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4410 u124 124),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5572,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2493,Z6350,Z2493,Z2493⟩,⟨(R Z3314 u96 96),Z7456,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R Z7708 u46 46),(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z4687,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,(R (R Z5794 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R Z6598 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3783,(R Z7836 u64 64),(R u68 Z365 68)⟩,⟨(R u32 Z1196 32),Z5165,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2055,(R Z5869 u124 124),Z2055,Z2055⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4164,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u27 Z1403 27),Z5406,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,Z6170,Z2376,Z2376⟩,⟨(R Z3076 u58 58),(R (R Z7256 u30 30) u64 64),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4504 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z1723 42),Z5661,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6414,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3357,(R Z7511 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,(R Z7587 u64 64),(R u1 Z14 1)⟩,⟨Z859,(R (R Z4592 u43 43) u107 107),Z859,Z859⟩,⟨Z1814,Z5693,Z1814,Z1814⟩,⟨Z2611,(R Z6493 u30 30),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z181 1),Z3671,(R (R Z7755 u30 30) u46 46),(R u1 Z181 1)⟩,⟨Z1088,Z4730,Z1088,Z1088⟩,⟨Z1971,(R (R (R Z5814 u43 43) u107 107) u124 124),Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R Z6671 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3832,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5332,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2082,Z6006,Z2082,Z2082⟩,⟨Z2908,(R Z7030 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z683 78),Z4281,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1497,(R (R Z5533 u43 43) u107 107),Z1497,Z1497⟩,⟨Z2435,Z6249,Z2435,Z2435⟩,⟨Z3199,(R Z7396 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7655,Z35⟩,⟨Z911,(R (R Z4620 u43 43) u107 107),Z911,Z911⟩,⟨(R u68 Z1851 68),(R (R Z5721 u43 43) u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2667,(R Z6531 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z251,Z3712,(R Z7786 u64 64),Z251⟩,⟨Z1119,Z5107,Z1119,Z1119⟩,⟨Z2005,Z5833,Z2005,Z2005⟩,⟨(R u117 Z2781 117),Z6781,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z3873,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1326,Z5365,Z1326,Z1326⟩,⟨(R u42 Z2253 42),(R Z6062 u30 30),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u121 Z2934 121),Z7087,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4374,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1557 32),Z5559,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6306,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3258,Z7439,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,(R Z7691 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),Z4668,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),(R Z5744 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2692,(R Z6562 u30 30),Z2692,Z2692⟩⟩,⟨⟨Z334,Z3757,Z7821,Z334⟩,⟨(R u87 Z1164 87),Z5141,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2030,Z5856,Z2030,Z2030⟩,⟨(R u117 Z2833 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4126,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u27 Z1358 27),Z5392,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2319 u46 46),Z6126,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 Z3001 57),Z7164,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4417,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z5576,Z1659,Z1659⟩,⟨Z2497,Z6366,Z2497,Z2497⟩,⟨Z3318,(R Z7467 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,(R Z7719 u46 46),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),Z4696,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1945 u46 46),(R (R Z5798 u43 43) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),(R Z6614 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3793,(R Z7842 u64 64),(R u68 Z372 68)⟩,⟨(R u87 Z1209 87),(R Z5169 u124 124),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2059,(R Z5914 u30 30),Z2059,Z2059⟩,⟨(R Z2884 u64 64),(R Z6988 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4175,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5410,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u78 Z2383 78),Z6186,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7271 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨Z1744,(R (R Z5674 u43 43) u107 107),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6430,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,Z7520,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,(R Z7617 u64 64),(R u65 Z21 65)⟩,⟨Z877,(R (R Z4601 u43 43) u107 107),Z877,Z877⟩,⟨Z1818,Z5698,Z1818,Z1818⟩,⟨Z2634,Z6502,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3677,(R Z7760 u30 30),(R u65 Z206 65)⟩,⟨Z1103,Z5076,Z1103,Z1103⟩,⟨Z1975,Z5818,Z1975,Z1975⟩,⟨Z2753,(R Z6686 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3839,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5336,Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z6022,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2919 57),(R Z7036 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4290,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1532 78),Z5538,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u79 Z2442 79),Z6258,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3207,Z7416,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,Z7668,(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,Z4635,Z916,Z916⟩,⟨(R u68 Z1859 68),Z5726,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2673,(R Z6538 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z268 78),Z3726,(R Z7791 u46 46),(R u78 Z268 78)⟩,⟨Z1124,Z5111,Z1124,Z1124⟩,⟨Z2010,Z5837,Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R Z6792 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1332,Z5369,Z1332,Z1332⟩,⟨(R u42 Z2258 42),Z6082,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2938 121),Z7123,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4386 u43 43) u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1594 87),(R Z5563 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2484,Z6318,Z2484,Z2484⟩,⟨Z3263,(R Z7443 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3572,(R (R Z7696 u30 30) u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),Z4674,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),(R Z5750 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2704,(R (R Z6568 u30 30) u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z341 4),Z3761,(R Z7826 u64 64),(R u4 Z341 4)⟩,⟨(R u87 Z1177 87),(R (R Z5157 u43 43) u107 107),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2038,(R Z5860 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2843 117),(R Z6916 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4136,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1364 27),Z5396,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2323,Z6142,Z2323,Z2323⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7191,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4472,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1692 65),Z5583,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z6382,Z2502,Z2502⟩,⟨Z3331,(R Z7482 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3621,Z7724,(R u68 Z166 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4707,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1951,(R (R Z5802 u43 43) u107 107),Z1951,Z1951⟩,⟨(R u53 Z2732 53),Z6634,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3800,(R (R Z7850 u46 46) u64 64),(R u68 Z379 68)⟩,⟨(R u87 Z1218 87),Z5176,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2067,Z5966,Z2067,Z2067⟩,⟨Z2893,(R Z7008 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z633 78),Z4184,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5415 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u78 Z2390 78),Z6202,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7289 u46 46) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4528,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1762 u106 106),(R (R Z5678 u43 43) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,Z6450,Z2576,Z2576⟩,⟨Z3384,(R (R Z7527 u30 30) u46 46),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3446,Z7638,(R u65 Z27 65)⟩,⟨Z887,(R (R Z4608 u43 43) u107 107),Z887,Z887⟩,⟨(R u4 Z1828 4),Z5703,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z6514,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z214 65),Z3689,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u65 Z214 65)⟩,⟨Z1108,Z5082,Z1108,Z1108⟩,⟨Z1984,Z5823,Z1984,Z1984⟩,⟨(R u53 Z2757 53),(R (R Z6697 u46 46) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3859,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1302,Z5352,Z1302,Z1302⟩,⟨(R u42 Z2140 42),Z6034,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2926 57),(R Z7052 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4302 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1536 78),(R (R Z5551 u43 43) u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2454,Z6274,Z2454,Z2454⟩,⟨(R Z3232 u64 64),Z7428,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3527,(R Z7681 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z956 87),Z4641,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1864 68),Z5731,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2678,(R Z6546 u30 30),Z2678,Z2678⟩⟩,⟨⟨Z281,Z3733,(R Z7802 u64 64),Z281⟩,⟨Z1128,Z5127,Z1128,Z1128⟩,⟨Z2018,Z5843,Z2018,Z2018⟩,⟨(R u117 Z2789 117),(R Z6838 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1338,(R (R Z5383 u43 43) u107 107),Z1338,Z1338⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z6098 u64 64),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2943 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z734 79),Z4398,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1612 32),Z5568,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2489,(R Z6334 u46 46),Z2489,Z2489⟩,⟨Z3304,(R (R Z7449 u30 30) u46 46),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,(R Z7701 u46 46),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z4683 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),(R (R Z5790 u43 43) u107 107),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2715,Z6581,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3776,(R Z7832 u64 64),(R u4 Z351 4)⟩,⟨(R u87 Z1181 87),(R (R Z5161 u43 43) u107 107),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2046,Z5865,Z2046,Z2046⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6940,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z618,(R (R Z4154 u43 43) u107 107),Z618,Z618⟩,⟨(R u27 Z1396 27),Z5402,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2344,Z6158,Z2344,Z2344⟩,⟨Z3072,(R Z7237 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z750 79),Z4494,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1703 65),(R (R Z5654 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2506,Z6402,Z2506,Z2506⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,(R (R Z7729 u46 46) u64 64),(R u68 Z170 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4719,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1957,(R (R Z5806 u43 43) u107 107),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R Z6650 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3809,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5186,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,Z5982,Z2072,Z2072⟩,⟨Z2900,(R Z7015 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u79 Z638 79),Z4258,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1469 u30 30),(R (R Z5523 u43 43) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2403,(R Z6218 u46 46),Z2403,Z2403⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z7343 u30 30),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4540,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1787 u43 43),Z5683,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2598,Z6470,Z2598,Z2598⟩,⟨Z3390,(R Z7556 u64 64),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z7577 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),Z4549,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5690 u124 124),Z1797,Z1797⟩,⟨Z2608,(R Z6490 u64 64),Z2608,Z2608⟩⟩,⟨⟨Z175,Z3647,(R (R Z7747 u30 30) u64 64),Z175⟩,⟨Z1076,(R Z4727 u124 124),Z1076,Z1076⟩,⟨Z1965,(R (R (R Z5811 u43 43) u107 107) u124 124),Z1965,Z1965⟩,⟨(R u117 Z2744 117),Z6666,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3829,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5328,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨Z2905,Z7025,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z680 78),Z4272,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1478,(R Z5529 u124 124),Z1478,Z1478⟩,⟨Z2429,Z6238,Z2429,Z2429⟩,⟨Z3196,(R Z7387 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3475,(R Z7646 u30 30),(R u65 Z32 65)⟩,⟨Z901,(R (R Z4614 u43 43) u107 107),Z901,Z901⟩,⟨(R u4 Z1837 4),(R (R Z5717 u43 43) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩⟩,⟨⟨Z244,Z3707,(R Z7781 u64 64),Z244⟩,⟨Z1116,Z5103,Z1116,Z1116⟩,⟨Z1999,Z5830,Z1999,Z1999⟩,⟨(R u53 Z2762 53),(R Z6710 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3864,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,Z5359,Z1316,Z1316⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6054,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u121 Z2931 121),Z7079,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4310,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1548 u96 96),(R (R (R Z5556 u43 43) u107 107) u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6298,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3242,Z7435,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3548,(R Z7688 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),Z4648,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1883 53),Z5739,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2684,(R Z6557 u30 30),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z322 79),Z3741,(R (R Z7814 u46 46) u64 64),(R u79 Z322 79)⟩,⟨(R u87 Z1161 87),Z5137,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2027,Z5852,Z2027,Z2027⟩,⟨(R u53 Z2817 53),Z6869,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3886,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u27 Z1347 27),(R (R Z5389 u43 43) u107 107),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2308,Z6118,Z2308,Z2308⟩,⟨(R u121 Z2981 121),Z7158,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4412 u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5573,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2494,Z6358,Z2494,Z2494⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7457 u46 46),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R Z7711 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z4690,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,(R (R Z5795 u43 43) u107 107),Z1928,Z1928⟩,⟨(R u53 Z2722 53),Z6602,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3784,(R Z7837 u46 46),(R u68 Z366 68)⟩,⟨(R u32 Z1197 32),Z5166,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,(R Z5870 u124 124),Z2056,Z2056⟩,⟨(R Z2880 u64 64),(R Z6981 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4166,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),Z5407,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2377,Z6174,Z2377,Z2377⟩,⟨(R (R Z3078 u58 58) u64 64),Z7259,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z755 79),Z4506,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u42 Z1726 42),Z5662,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3359,(R Z7512 u30 30),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R (R Z7596 u30 30) u64 64),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4596 u43 43) u107 107),Z864,Z864⟩,⟨(R Z1815 u107 107),Z5694,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2613,(R Z6494 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3672,(R Z7756 u30 30),(R u1 Z186 1)⟩,⟨(R Z1098 u30 30),Z4731,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,(R (R (R Z5815 u43 43) u107 107) u124 124),Z1972,Z1972⟩,⟨(R u117 Z2750 117),(R Z6674 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3833,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5333,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6010,Z2083,Z2083⟩,⟨Z2909,(R Z7031 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u78 Z684 78),Z4282,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1498,Z5534,Z1498,Z1498⟩,⟨(R u79 Z2436 79),Z6250,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3200,(R Z7397 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,(R Z7656 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,Z4626,Z913,Z913⟩,⟨(R u68 Z1853 68),(R (R (R Z5722 u43 43) u107 107) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,(R Z6533 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R Z254 u14 14),Z3713,Z7788,(R Z254 u14 14)⟩,⟨Z1120,Z5108,Z1120,Z1120⟩,⟨Z2007,Z5834,Z2007,Z2007⟩,⟨(R u117 Z2782 117),Z6787,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,⟨Z1328,Z5366,Z1328,Z1328⟩,⟨(R u42 Z2254 42),Z6070,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2935 121),(R Z7117 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4376,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5560,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2481,(R Z6309 u30 30),Z2481,Z2481⟩,⟨Z3259,(R Z7440 u46 46),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R Z7692 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z4669,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),Z5746,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2693,(R (R Z6565 u30 30) u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z335 4),Z3758,(R Z7822 u64 64),(R u4 Z335 4)⟩,⟨(R u87 Z1165 87),(R Z5145 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2032,(R Z5857 u124 124),Z2032,Z2032⟩,⟨(R u117 Z2834 117),(R Z6882 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4133,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u27 Z1361 27),Z5393,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R Z2320 u46 46),(R Z6129 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7166 u64 64),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4418,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z6370,Z2498,Z2498⟩,⟨Z3319,(R Z7473 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3616,Z7720,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4700 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R (R (R Z5799 u43 43) u107 107) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2728 53),Z6622,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3794,(R Z7843 u46 46),(R u68 Z373 68)⟩,⟨(R u87 Z1211 87),Z5170,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2062,Z5954,Z2062,Z2062⟩,⟨(R Z2885 u64 64),(R Z6991 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4178 u124 124),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5411,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u78 Z2384 78),Z6190,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4518 u43 43) u107 107),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1750,(R (R Z5675 u43 43) u107 107),Z1750,Z1750⟩,⟨Z2560,(R Z6434 u46 46),Z2560,Z2560⟩,⟨Z3376,(R Z7521 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3441,(R Z7622 u64 64),(R u65 Z24 65)⟩,⟨Z879,(R (R Z4602 u43 43) u107 107),Z879,Z879⟩,⟨(R u4 Z1822 4),(R Z5699 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2635,Z6506,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3679,(R (R Z7762 u30 30) u64 64),(R u65 Z207 65)⟩,⟨Z1104,(R (R Z5079 u43 43) u107 107),Z1104,Z1104⟩,⟨Z1976,Z5819,Z1976,Z1976⟩,⟨(R u53 Z2754 53),(R Z6689 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3841,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1290,(R Z5337 u124 124),Z1290,Z1290⟩,⟨(R u121 Z2128 121),(R Z6026 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2920 57),Z7038,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4296,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1533,(R Z5539 u124 124),Z1533,Z1533⟩,⟨(R u79 Z2443 79),Z6262,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3208,Z7421,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,(R Z7672 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,Z4636,Z917,Z917⟩,⟨(R u68 Z1860 68),Z5728,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2674,(R Z6541 u30 30),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z269 78),Z3727,(R (R Z7793 u46 46) u64 64),(R u78 Z269 78)⟩,⟨Z1125,(R Z5112 u124 124),Z1125,Z1125⟩,⟨Z2012,Z5838,Z2012,Z2012⟩,⟨(R u117 Z2786 117),Z6824,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1335,(R Z5370 u124 124),Z1335,Z1335⟩,⟨(R Z2267 u43 43),(R Z6086 u46 46),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u121 Z2939 121),(R Z7124 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4388 u43 43) u107 107),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u79 Z1595 79),Z5564,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2485,Z6322,Z2485,Z2485⟩,⟨Z3292,(R Z7444 u30 30),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3574,Z7698,(R u4 Z148 4)⟩,⟨(R u68 Z999 68),Z4676,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R Z5751 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2705,Z6570,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z345 4),Z3762,(R Z7827 u46 46),(R u4 Z345 4)⟩,⟨(R u87 Z1178 87),(R (R Z5158 u43 43) u107 107),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2041,(R Z5861 u124 124),Z2041,Z2041⟩,⟨(R u117 Z2844 117),(R Z6931 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4142,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1366 27),Z5397,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2325,Z6146,Z2325,Z2325⟩,⟨(R u121 Z3036 121),Z7197,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4480 u43 43) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1694 65),(R Z5584 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2503,(R Z6386 u46 46),Z2503,Z2503⟩,⟨Z3337,(R (R Z7485 u46 46) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3629,(R Z7726 u64 64),(R u68 Z167 68)⟩,⟨(R u117 Z1056 117),Z4708,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R (R Z5803 u43 43) u107 107),Z1952,Z1952⟩,⟨(R u53 Z2734 53),(R Z6638 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z384,Z3801,Z384,Z384⟩,⟨(R Z1234 u96 96),Z5177,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2068,Z5970,Z2068,Z2068⟩,⟨Z2895,Z7009,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z634 78),Z4186,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,(R Z5416 u124 124),Z1447,Z1447⟩,⟨(R u78 Z2394 78),Z6206,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7302,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4532,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1763 u106 106),(R (R Z5679 u43 43) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2581 u58 58),(R Z6453 u30 30),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3385,(R (R Z7530 u30 30) u64 64),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3469,(R Z7639 u46 46),(R u65 Z28 65)⟩,⟨Z888,(R (R (R Z4609 u43 43) u107 107) u124 124),Z888,Z888⟩,⟨(R u4 Z1831 4),Z5704,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2659,Z6515,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z218 65),Z3690,(R (R Z7767 u30 30) u64 64),(R u65 Z218 65)⟩,⟨Z1110,Z5083,Z1110,Z1110⟩,⟨Z1985,Z5824,Z1985,Z1985⟩,⟨(R u53 Z2758 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3860,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5354 u43 43) u107 107),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u42 Z2145 42),Z6038,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2927 57),Z7070,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4303 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1543 78),(R (R Z5552 u43 43) u107 107),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2459,(R Z6278 u46 46),Z2459,Z2459⟩,⟨(R Z3233 u64 64),Z7429,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R Z7682 u46 46),Z88⟩,⟨(R Z967 u91 91),Z4643,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1865,(R Z5735 u124 124),Z1865,Z1865⟩,⟨Z2679,(R Z6549 u30 30),Z2679,Z2679⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3735,(R Z7804 u46 46),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1156 87),(R (R Z5129 u43 43) u107 107),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2021,Z5846,Z2021,Z2021⟩,⟨Z2806,(R (R Z6847 u30 30) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z3882,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1339,(R (R Z5384 u43 43) u107 107),Z1339,Z1339⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6100 u64 64),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2944 121),(R Z7141 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4405,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1614 32),(R Z5569 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2490,Z6338,Z2490,Z2490⟩,⟨(R Z3311 u124 124),(R Z7450 u30 30),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,Z7702,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4684 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),(R (R Z5791 u43 43) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2716 u124 124),Z6582,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3778,(R Z7833 u46 46),(R u4 Z352 4)⟩,⟨Z1182,(R (R (R Z5162 u43 43) u107 107) u124 124),Z1182,Z1182⟩,⟨Z2047,(R Z5866 u124 124),Z2047,Z2047⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6945 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z619,(R (R Z4156 u43 43) u107 107),Z619,Z619⟩,⟨(R u27 Z1398 27),Z5403,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6162,Z2345,Z2345⟩,⟨(R (R Z3073 u58 58) u64 64),Z7242,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z751 79),Z4496,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1706,Z5657,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,Z7504,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3639,(R Z7731 u64 64),(R u68 Z171 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4722 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1961,(R (R Z5807 u43 43) u107 107),Z1961,Z1961⟩,⟨(R u117 Z2738 117),Z6654,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3823,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5189,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2073,Z5985,Z2073,Z2073⟩,⟨Z2901,(R Z7018 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u79 Z639 79),Z4260,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1470 u30 30),Z5524,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2404,Z6226,Z2404,Z2404⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R Z7349 u46 46),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4542 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5684 u124 124),Z1788,Z1788⟩,⟨Z2601,Z6474,Z2601,Z2601⟩,⟨Z3412,(R Z7560 u64 64),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z7582,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),Z4551,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1803,Z5691,Z1803,Z1803⟩,⟨Z2609,(R Z6491 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3649,(R (R Z7753 u30 30) u64 64),(R u1 Z176 1)⟩,⟨Z1079,(R Z4728 u124 124),Z1079,Z1079⟩,⟨Z1966,(R (R Z5812 u43 43) u107 107),Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R Z6669 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3830,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5329,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2080,Z5998,Z2080,Z2080⟩,⟨Z2906,(R Z7026 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4278 u43 43) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1495,Z5530,Z1495,Z1495⟩,⟨Z2430,Z6242,Z2430,Z2430⟩,⟨Z3197,(R Z7391 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R (R Z7648 u30 30) u46 46),(R u65 Z33 65)⟩,⟨Z903,(R (R Z4616 u43 43) u107 107),Z903,Z903⟩,⟨(R u4 Z1838 4),(R (R Z5718 u43 43) u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2665,(R Z6529 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R Z249 u14 14),Z3708,Z7782,(R Z249 u14 14)⟩,⟨Z1117,Z5104,Z1117,Z1117⟩,⟨Z2001,Z5831,Z2001,Z2001⟩,⟨(R u53 Z2763 53),(R Z6730 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨Z1322,Z5362,Z1322,Z1322⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z6058,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u121 Z2932 121),(R Z7081 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4311,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,(R (R Z5557 u43 43) u107 107),Z1553,Z1553⟩,⟨(R (R Z2477 u46 46) u64 64),Z6302,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3244,Z7437,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R Z7689 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),Z4665,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R Z5740 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2689,(R Z6558 u30 30),Z2689,Z2689⟩⟩,⟨⟨(R u87 Z323 87),Z3750,Z7818,(R u87 Z323 87)⟩,⟨(R u87 Z1162 87),(R (R Z5139 u43 43) u107 107),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2028,(R Z5854 u124 124),Z2028,Z2028⟩,⟨(R u53 Z2818 53),(R Z6873 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3958,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u27 Z1348 27),Z5390,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R Z2316 u46 46),Z6122,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z2999,Z7160,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z740 79),Z4414,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5574 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2495,(R Z6361 u30 30),Z2495,Z2495⟩,⟨(R (R Z3316 u96 96) u124 124),Z7458,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7717 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),Z4691,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R (R Z5796 u43 43) u107 107),Z1937,Z1937⟩,⟨(R u53 Z2724 53),Z6606,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3787,(R (R Z7839 u46 46) u64 64),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),Z5167,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2057,Z5871,Z2057,Z2057⟩,⟨(R Z2881 u64 64),Z6983,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4173,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1407 32),Z5408,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u78 Z2378 78),Z6178,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7261 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4508,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u42 Z1729 42),(R (R Z5672 u43 43) u107 107),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3372,Z7514,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z7599,(R u1 Z18 1)⟩,⟨Z873,(R (R Z4599 u43 43) u107 107),Z873,Z873⟩,⟨(R Z1816 u107 107),(R Z5695 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2621,(R Z6495 u30 30),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z193 1),Z3674,(R (R Z7758 u30 30) u64 64),(R u1 Z193 1)⟩,⟨(R Z1100 u30 30),Z4732,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,(R (R Z5816 u43 43) u107 107),Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z6678,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3835,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5334,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6014 u46 46),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2910,(R (R Z7033 u46 46) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z685 78),Z4283,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1499,Z5535,Z1499,Z1499⟩,⟨(R u79 Z2437 79),(R Z6253 u30 30),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3205,Z7399,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z7659 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,Z4632,Z914,Z914⟩,⟨(R u68 Z1854 68),(R (R Z5723 u43 43) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,(R Z6534 u30 30),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z262 78),Z3715,Z7789,(R u78 Z262 78)⟩,⟨Z1121,Z5109,Z1121,Z1121⟩,⟨Z2008,(R Z5835 u124 124),Z2008,Z2008⟩,⟨(R u117 Z2783 117),Z6788,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,Z5367,Z1329,Z1329⟩,⟨(R u42 Z2255 42),Z6074,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u121 Z2936 121),(R Z7118 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4379,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u27 Z1566 27),Z5561,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2482,(R Z6310 u30 30),Z2482,Z2482⟩,⟨Z3260,Z7441,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3568,(R (R Z7693 u30 30) u46 46),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),Z4671,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z5748,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2695,(R (R Z6566 u30 30) u64 64),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z339 4),Z3759,Z7824,(R u4 Z339 4)⟩,⟨(R u87 Z1172 87),Z5146,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2033,Z5858,Z2033,Z2033⟩,⟨(R u117 Z2835 117),Z6898,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4134,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u27 Z1362 27),(R Z5394 u124 124),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2321,(R Z6130 u30 30),Z2321,Z2321⟩,⟨(R u57 Z3010 57),(R (R Z7169 u46 46) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4419,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1680,Z5580,Z1680,Z1680⟩,⟨Z2500,Z6374,Z2500,Z2500⟩,⟨Z3321,Z7474,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3619,(R Z7722 u64 64),(R u68 Z164 68)⟩,⟨(R u53 Z1041 53),Z4704,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),(R (R Z5800 u43 43) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2729 53),(R Z6626 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3795,(R (R Z7845 u46 46) u64 64),(R u68 Z377 68)⟩,⟨(R u87 Z1212 87),Z5171,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2064,Z5958,Z2064,Z2064⟩,⟨Z2890,(R (R Z7000 u30 30) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u78 Z631 78),(R Z4180 u124 124),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5412 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2388,(R Z6193 u30 30),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4520 u43 43) u107 107),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1760 u106 106),(R (R Z5676 u43 43) u107 107),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2572,Z6442,Z2572,Z2572⟩,⟨Z3380,(R Z7523 u30 30),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R Z7633 u30 30),(R u65 Z25 65)⟩,⟨Z882,(R (R Z4604 u43 43) u107 107),Z882,Z882⟩,⟨(R u4 Z1825 4),Z5701,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z208 65),Z3680,(R (R Z7763 u30 30) u46 46),(R u65 Z208 65)⟩,⟨Z1105,Z5080,Z1105,Z1105⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u53 Z2755 53),(R Z6690 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,Z3854,Z436,Z436⟩,⟨Z1291,Z5338,Z1291,Z1291⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6028 u64 64),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z2921 57),Z7042,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4298,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1534 78),Z5540,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u79 Z2447 79),Z6266,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3209,(R Z7424 u30 30),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3501,(R Z7674 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z940 u23 23),(R Z4638 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1862 68),(R Z5729 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6542 u30 30),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z274 78),Z3729,Z7797,(R u78 Z274 78)⟩,⟨Z1126,Z5113,Z1126,Z1126⟩,⟨Z2013,Z5839,Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R Z6828 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3879,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1336,Z5372,Z1336,Z1336⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6090,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,⟨(R u121 Z2941 121),(R Z7127 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4392,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5565,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2486,Z6326,Z2486,Z2486⟩,⟨Z3293,(R Z7447 u30 30),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3575,Z7699,(R u4 Z149 4)⟩,⟨(R u68 Z1002 68),Z4678,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2713 u124 124),Z6574,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3763,(R (R Z7829 u46 46) u64 64),(R u4 Z346 4)⟩,⟨(R u87 Z1179 87),(R (R Z5159 u43 43) u107 107),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2042,Z5862,Z2042,Z2042⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6934,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z595,Z4146,Z595,Z595⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨Z2334,Z6150,Z2334,Z2334⟩,⟨Z3060,(R Z7201 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u79 Z748 79),Z4484,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1698 65),(R Z5585 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2504,Z6394,Z2504,Z2504⟩,⟨Z3339,(R Z7487 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R Z7727 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1058 117),Z4714,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R (R (R Z5804 u43 43) u107 107) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2735 53),Z6642,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z387,Z3803,Z387,Z387⟩,⟨Z1235,Z5182,Z1235,Z1235⟩,⟨Z2070,Z5974,Z2070,Z2070⟩,⟨Z2898,Z7010,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z635 78),Z4187,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,Z5417,Z1461,Z1461⟩,⟨(R Z2395 u106 106),Z6210,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3158,(R Z7306 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4536,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1764 u106 106),Z5681,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2582 u58 58),(R Z6454 u30 30),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3386,(R Z7538 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3470,Z7641,(R u65 Z29 65)⟩,⟨Z895,(R (R (R Z4610 u43 43) u107 107) u124 124),Z895,Z895⟩,⟨(R u4 Z1833 4),(R Z5705 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2660,(R Z6517 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z219 65),Z3691,(R (R Z7768 u30 30) u64 64),(R u65 Z219 65)⟩,⟨Z1113,Z5084,Z1113,Z1113⟩,⟨Z1986,(R Z5825 u124 124),Z1986,Z1986⟩,⟨(R u53 Z2759 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3861,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5355,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u42 Z2151 42),Z6042,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2928 57),Z7071,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4305,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1544,(R (R Z5553 u43 43) u107 107),Z1544,Z1544⟩,⟨Z2461,Z6286,Z2461,Z2461⟩,⟨(R Z3234 u64 64),(R Z7430 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,Z4644,Z970,Z970⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨Z2680,(R Z6550 u30 30),Z2680,Z2680⟩⟩,⟨⟨(R Z303 u15 15),Z3737,Z7805,(R Z303 u15 15)⟩,⟨(R u87 Z1157 87),Z5130,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2024,(R Z5847 u124 124),Z2024,Z2024⟩,⟨(R u53 Z2807 53),(R Z6852 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1340,(R (R Z5386 u43 43) u107 107),Z1340,Z1340⟩,⟨(R (R Z2293 u107 107) u124 124),Z6106,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R u121 Z2945 121),(R Z7144 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4406,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1623 32),Z5570,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2491,Z6342,Z2491,Z2491⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7452 u30 30) u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,(R Z7704 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),Z4685,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),(R (R Z5792 u43 43) u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2717 u124 124),Z6594,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3780,Z7834,(R u4 Z353 4)⟩,⟨(R u32 Z1193 32),(R (R Z5163 u43 43) u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2050,(R Z5867 u124 124),Z2050,Z2050⟩,⟨Z2859,(R Z6958 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4158,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5404,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2346,(R Z6166 u64 64),Z2346,Z2346⟩,⟨(R (R Z3074 u58 58) u64 64),Z7243,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z752 79),Z4498,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6409 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,Z7507,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3641,(R Z7735 u30 30),(R u68 Z172 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4724 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1962,(R (R (R Z5808 u43 43) u107 107) u124 124),Z1962,Z1962⟩,⟨(R u117 Z2740 117),(R Z6657 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3826,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2076,Z5986,Z2076,Z2076⟩,⟨Z2902,(R Z7021 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z640 79),Z4266,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1471 u30 30),Z5525,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2409,(R Z6230 u64 64),Z2409,Z2409⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7352 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4544 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z5686,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2602,(R Z6478 u46 46),Z2602,Z2602⟩,⟨Z3413,(R Z7566 u64 64),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7586,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),Z4552,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z5692,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2610,(R Z6492 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3651,(R Z7754 u30 30),(R u1 Z180 1)⟩,⟨Z1082,Z4729,Z1082,Z1082⟩,⟨Z1968,(R (R Z5813 u43 43) u107 107),Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R Z6670 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3831,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5331 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2081,Z6002,Z2081,Z2081⟩,⟨Z2907,Z7028,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4280 u43 43) u107 107),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1496,Z5531,Z1496,Z1496⟩,⟨(R u79 Z2431 79),Z6246,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3198,(R (R Z7394 u46 46) u64 64),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R (R Z7651 u30 30) u64 64),(R u65 Z34 65)⟩,⟨Z908,(R (R Z4619 u43 43) u107 107),Z908,Z908⟩,⟨(R u68 Z1848 68),(R (R Z5719 u43 43) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2666,(R Z6530 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z250 u14 14),Z3710,Z7784,(R Z250 u14 14)⟩,⟨Z1118,(R (R Z5106 u43 43) u107 107),Z1118,Z1118⟩,⟨Z2004,(R Z5832 u124 124),Z2004,Z2004⟩,⟨(R u117 Z2780 117),(R Z6763 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3868,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1325,(R (R Z5364 u43 43) u107 107),Z1325,Z1325⟩,⟨Z2242,(R Z6061 u30 30),Z2242,Z2242⟩,⟨(R u121 Z2933 121),(R Z7085 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4312,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5558 u43 43) u107 107),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6305,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3247,Z7438,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R Z7690 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),Z4667,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),Z5741,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2690,(R Z6561 u30 30),Z2690,Z2690⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3756,(R Z7819 u46 46),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1163 87),Z5140,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2029,Z5855,Z2029,Z2029⟩,⟨(R u53 Z2820 53),(R Z6877 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3966,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u27 Z1349 27),Z5391,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R Z2318 u46 46),Z6125,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7162 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z741 79),Z4416,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5575,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2496,(R Z6362 u30 30),Z2496,Z2496⟩,⟨Z3317,(R Z7460 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3614,Z7718,(R u68 Z161 68)⟩,⟨Z1023,Z4692,Z1023,Z1023⟩,⟨Z1943,(R (R Z5797 u43 43) u107 107),Z1943,Z1943⟩,⟨(R u53 Z2725 53),Z6610,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3789,(R Z7841 u64 64),(R u68 Z371 68)⟩,⟨(R Z1205 u23 23),Z5168,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2058,(R Z5872 u124 124),Z2058,Z2058⟩,⟨(R Z2883 u64 64),Z6986,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4174,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5409 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2382,Z6182,Z2382,Z2382⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4510,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1735,(R (R Z5673 u43 43) u107 107),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6426,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R Z7518 u46 46),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,(R Z7604 u64 64),(R u65 Z20 65)⟩,⟨Z875,(R (R Z4600 u43 43) u107 107),Z875,Z875⟩,⟨(R Z1817 u107 107),Z5697,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2623,Z6498,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3675,(R (R Z7759 u30 30) u46 46),(R u65 Z202 65)⟩,⟨(R Z1101 u30 30),Z5074,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,Z5817,Z1974,Z1974⟩,⟨(R u117 Z2752 117),Z6682,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3837,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),Z5335,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6018,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2911,(R Z7035 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z686 78),Z4284,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1531,Z5536,Z1531,Z1531⟩,⟨Z2441,(R Z6254 u30 30),Z2441,Z2441⟩,⟨Z3206,Z7412,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3496,(R Z7666 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,Z4633,Z915,Z915⟩,⟨(R u68 Z1857 68),(R (R Z5724 u43 43) u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2672,(R Z6537 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u78 Z263 78),Z3725,(R Z7790 u64 64),(R u78 Z263 78)⟩,⟨Z1123,Z5110,Z1123,Z1123⟩,⟨Z2009,(R Z5836 u124 124),Z2009,Z2009⟩,⟨(R u117 Z2784 117),Z6790,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1331,Z5368,Z1331,Z1331⟩,⟨(R u42 Z2256 42),Z6078,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z2937 121),Z7120,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4380,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5562,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2483,Z6314,Z2483,Z2483⟩,⟨Z3261,Z7442,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3570,(R Z7694 u30 30),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),Z4672,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z5749,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2696,(R (R Z6567 u30 30) u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z340 4),Z3760,Z7825,(R u4 Z340 4)⟩,⟨(R u87 Z1176 87),Z5147,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2034,Z5859,Z2034,Z2034⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6900 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4135,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u27 Z1363 27),Z5395,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2322,Z6138,Z2322,Z2322⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7187 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4420,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1689 65),Z5582,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2501,Z6378,Z2501,Z2501⟩,⟨Z3323,(R Z7478 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7723 u46 46),(R u68 Z165 68)⟩,⟨(R u53 Z1043 53),Z4705,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1950 u46 46),(R (R Z5801 u43 43) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2731 53),Z6630,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3799,(R Z7847 u64 64),(R u68 Z378 68)⟩,⟨(R u87 Z1215 87),Z5174,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2066,Z5962,Z2066,Z2066⟩,⟨Z2891,(R Z7005 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R u78 Z632 78),Z4182,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5414,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u78 Z2389 78),(R Z6194 u30 30),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7286 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4524,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1761,(R (R (R Z5677 u43 43) u107 107) u124 124),Z1761,Z1761⟩,⟨Z2573,(R Z6446 u64 64),Z2573,Z2573⟩,⟨Z3382,(R Z7526 u30 30),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,Z7635,(R u65 Z26 65)⟩,⟨Z885,(R (R Z4606 u43 43) u107 107),Z885,Z885⟩,⟨(R u4 Z1827 4),(R Z5702 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z6513,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z212 65),Z3684,(R (R Z7764 u30 30) u46 46),(R u65 Z212 65)⟩,⟨Z1107,Z5081,Z1107,Z1107⟩,⟨Z1982,Z5822,Z1982,Z1982⟩,⟨(R u53 Z2756 53),(R Z6694 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,⟨Z1296,Z5339,Z1296,Z1296⟩,⟨(R u42 Z2138 42),Z6030,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2922 57),Z7048,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4300,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1535,Z5541,Z1535,Z1535⟩,⟨(R Z2448 u107 107),Z6270,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3211,Z7427,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,(R Z7677 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z950 87),(R Z4640 u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1863 68),Z5730,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2677,(R Z6545 u30 30),Z2677,Z2677⟩⟩,⟨⟨Z277,Z3732,Z7800,Z277⟩,⟨Z1127,Z5114,Z1127,Z1127⟩,⟨Z2016,Z5842,Z2016,Z2016⟩,⟨(R u117 Z2788 117),Z6831,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1337,(R (R Z5382 u43 43) u107 107),Z1337,Z1337⟩,⟨(R (R Z2290 u106 106) u107 107),Z6094,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨(R u121 Z2942 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4396,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1611 32),Z5566,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2488,Z6330,Z2488,Z2488⟩,⟨Z3298,(R Z7448 u30 30),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3579,Z7700,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z4682 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),(R (R Z5789 u43 43) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2714 u124 124),Z6578,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3775,(R Z7831 u64 64),(R u4 Z347 4)⟩,⟨(R u87 Z1180 87),(R (R Z5160 u43 43) u107 107),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2044,Z5864,Z2044,Z2044⟩,⟨(R u117 Z2846 117),Z6935,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5401,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2342,(R Z6154 u46 46),Z2342,Z2342⟩,⟨Z3061,Z7221,Z3061,Z3061⟩⟩,⟨⟨(R u79 Z749 79),Z4488,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1700 65),Z5586,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2505,(R Z6398 u64 64),Z2505,Z2505⟩,⟨Z3341,(R Z7488 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,(R Z7728 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1059 117),Z4717,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1955,(R (R Z5805 u43 43) u107 107),Z1955,Z1955⟩,⟨(R u53 Z2736 53),Z6646,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3806,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5185,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2071,Z5978,Z2071,Z2071⟩,⟨Z2899,Z7013,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z637 79),Z4188,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1464,Z5521,Z1464,Z1464⟩,⟨Z2401,Z6214,Z2401,Z2401⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7342 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z791 79),Z4538,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,Z5682,Z1765,Z1765⟩,⟨(R Z2585 u58 58),Z6462,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3388,Z7540,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3471,(R Z7642 u64 64),(R u65 Z30 65)⟩,⟨Z897,(R (R (R Z4611 u43 43) u107 107) u124 124),Z897,Z897⟩,⟨(R u4 Z1834 4),(R Z5706 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2661,(R Z6518 u46 46),Z2661,Z2661⟩⟩,⟨⟨Z225,Z3692,(R Z7775 u64 64),Z225⟩,⟨Z1114,Z5086,Z1114,Z1114⟩,⟨Z1994,Z5826,Z1994,Z1994⟩,⟨(R u53 Z2760 53),Z6702,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3862,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5356,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6046,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R u57 Z2929 57) u58 58),Z7076,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u78 Z694 78),Z4306,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1545 78),(R (R Z5554 u43 43) u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2463,(R Z6292 u64 64),Z2463,Z2463⟩,⟨(R Z3235 u64 64),(R Z7433 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,(R Z7686 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4645,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5737,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2681,(R (R Z6553 u30 30) u46 46),Z2681,Z2681⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3738,(R Z7807 u64 64),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1158 87),Z5131,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2025,Z5848,Z2025,Z2025⟩,⟨(R u53 Z2808 53),(R Z6855 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u27 Z1342 27),(R (R (R Z5387 u43 43) u107 107) u124 124),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6110,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z2977 121),Z7155,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z737 79),Z4407,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5571,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2492,(R Z6346 u64 64),Z2492,Z2492⟩,⟨(R (R Z3313 u96 96) u124 124),Z7455,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,Z7707,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),Z4686,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1919,(R (R (R Z5793 u43 43) u107 107) u124 124),Z1919,Z1919⟩,⟨(R Z2718 u124 124),(R Z6597 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3782,Z7835,(R u68 Z361 68)⟩,⟨Z1195,(R (R Z5164 u43 43) u107 107),Z1195,Z1195⟩,⟨Z2052,Z5868,Z2052,Z2052⟩,⟨Z2865,(R Z6970 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4160,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R Z5405 u124 124),(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2347,(R Z6168 u64 64),Z2347,Z2347⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7247 u64 64),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4502 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z1717 42),(R Z5660 u124 124),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6410 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3355,Z7510,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3642,(R (R Z7740 u30 30) u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z4725 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1963,(R (R Z5809 u43 43) u107 107),Z1963,Z1963⟩,⟨(R u117 Z2741 117),(R Z6658 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3827,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5191 u124 124),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2077,(R Z5989 u30 30),Z2077,Z2077⟩,⟨Z2903,Z7022,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z641 79),Z4270,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1472 u30 30),Z5526,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,(R Z6232 u64 64),Z2415,Z2415⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R Z7361 u30 30) u64 64),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩,⟨⟨(R u65 Z840 65),Z4545,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z5687,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2606,Z6486,Z2606,Z2606⟩,⟨Z3415,Z7567,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37681 ok37681)
