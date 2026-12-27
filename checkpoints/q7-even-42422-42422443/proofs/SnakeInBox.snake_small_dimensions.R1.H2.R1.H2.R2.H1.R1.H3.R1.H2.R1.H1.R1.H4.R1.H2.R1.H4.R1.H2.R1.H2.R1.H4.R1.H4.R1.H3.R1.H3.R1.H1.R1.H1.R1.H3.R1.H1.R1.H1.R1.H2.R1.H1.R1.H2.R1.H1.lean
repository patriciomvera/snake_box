import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 855785095008075832) (lf 90117)) (node (lf 12416524453) (lf 139648580960300) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1008908577555562554) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1044959920468590648) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 138549069389948) (lf 140748629196838) (lf 9597722763)) (node (lf 11879694504) (lf 1008901980485435436) (lf 11879694504) (lf 11879694504)) (node (lf 14430150867) (lf 123159127523406) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1153011673955860492) (lf 16980549813) (lf 16980549813))) (node (node (lf 83417800140907063963435012) (lf 14227767303) (lf 104459913527358) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1144052852273938476) (lf 1531963) (lf 1531963)) (node (lf 8265118743802991411352) (lf 15033303136) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3383707) (lf 1153030365788028942) (lf 3383707) (lf 3383707))) (node (node (lf 105014031999119) (lf 1144013269854748700) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969646010416) (lf 112162266251316) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1892455) (lf 1022408384944848918) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 6936768487716607623190) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3473779) (lf 140750240350270) (lf 1335435)) (node (lf 12550758563) (lf 1135009371282964538) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162573) (lf 7822347340931912024140) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 1044959921273897028) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 139646903238700) (lf 7969849220534656024624) (lf 918813498284261508)) (node (lf 33538930286629) (lf 102260621656108) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295916741) (lf 9371909876321398472788) (lf 14295916741) (lf 14295916741)) (node (lf 1040507) (lf 1153024868095590412) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 15301910628) (lf 108857960038470) (lf 7895918115861830975622)) (node (lf 9224227823600260169882) (lf 8265060175009817395246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913268948) (lf 1144052852273938544) (lf 16913268948) (lf 16913268948)) (node (lf 3178773) (lf 855771900063236116) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 954876376337989660) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 963869282344288308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 124804905287706) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440973) (lf 140747555454998) (lf 3440973) (lf 3440973)))) (node (node (node (lf 319495) (lf 3441023) (lf 6936768495413189017636) (lf 319495)) (node (lf 34637904994343) (lf 963886879093735508) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232238784527) (lf 13690945612) (lf 52232238784527) (lf 52232238784527)) (node (lf 958515) (lf 1044959922616074328) (lf 958515) (lf 958515))) (node (node (lf 7600842271574581174406) (lf 918833285130780679) (lf 8560136028093227171896) (lf 7600842271574581174406)) (node (lf 134702591025301) (lf 13825065004) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 117655261102166) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549821) (lf 6124994650483552600078) (lf 16980549821) (lf 16980549821))) (node (node (lf 14563877013) (lf 102265185058844) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 117659421818926) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 1022435872064864268) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 792714903646765076) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682161262724) (lf 14362001436) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 9371972909123995729972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411)) (node (lf 3178841) (lf 792718202181648410) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1646727) (lf 8926396444) (lf 792724799251415078) (lf 1646727)) (node (lf 105015105872015) (lf 139648580960346) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 9298113889528636407886) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056419) (lf 720660612170072076) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 13690830853) (lf 7969876248729490063420) (lf 1543675923)) (node (lf 4228276263) (lf 737324) (lf 4228276263) (lf 4228276263)) (node (lf 1108004270018969750) (lf 9372081014206750490710) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1148555360443678910) (lf 1153012773601722382) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15944730714125) (lf 123151745122332) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341807) (lf 138550143057966) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 124804099981326) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 1153030366190682132) (lf 3522863) (lf 3522863))) (node (node (lf 1384489) (lf 1144040757645852700) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 927843783860142138) (lf 4899528773) (lf 4899528773)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787)) (node (lf 3440993) (lf 1153049058291286042) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 101165807943736) (lf 548875)) (node (lf 15637881001) (lf 954862087652933684) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 1144016568389943354) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 1022435875286089788) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403045515) (lf 95666437472300) (lf 828759093828583472) (lf 10403045515)) (node (lf 11879645328) (lf 927840484519739436) (lf 11879645328) (lf 11879645328)) (node (lf 14430134419) (lf 126457662455886) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 7231916387398939181068) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 14362001415) (lf 140750239809598) (lf 117110136283283)) (node (lf 94905178115550791936065562) (lf 810743596478529582) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627771322520) (lf 126459138850916) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260681) (lf 140747018584078) (lf 3260681) (lf 3260681))) (node (node (lf 855771900802187406) (lf 102260621656092) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 175925887434800) (lf 927840485325258804) (lf 175925887434800) (lf 175925887434800)) (node (lf 108203214782563297027211302) (lf 1022425977131155478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 828744800177422358) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3187075) (lf 108862389223494) (lf 1597603)) (node (lf 24741897609229) (lf 112160789971020) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124496039062568972) (lf 113263388508236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856913489) (lf 1022435875957178438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961448974183116652550) (lf 927837189810274350) (lf 1153029268558086192) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1144016568389681196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368533) (lf 1135023662652145748) (lf 14564368533) (lf 14564368533)) (node (lf 2089211) (lf 882782498147827724) (lf 2089211) (lf 2089211))) (node (node (lf 1677910037) (lf 15435874311) (lf 140750776680518) (lf 1677910037)) (node (lf 4094124061) (lf 927837186790375470) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 1022398488668962828) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326229) (lf 1044923084413141012) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 1035941170838618140) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 9298122882434240004148) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 124806382223408) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440975) (lf 828750302701617178) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1368199) (lf 1089543) (lf 7231952429390097743908) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 1144030864188883028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 1026932872743518284) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 811091) (lf 17181925470) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 12080021511) (lf 1153029269094957112) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 116555749425196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1008923971792142422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 1153003977508569102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 10603937820) (lf 1269787) (lf 1269787)) (node (lf 12685099188) (lf 11677679662) (lf 12685099188) (lf 12685099188)) (node (lf 17248821465) (lf 1022398488803180558) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 8560117993903508357140) (lf 3162407) (lf 3162407))) (node (node (lf 3154436131) (lf 737308) (lf 3154436131) (lf 3154436131)) (node (lf 127007486189767) (lf 1144013269855240244) (lf 127007486189767) (lf 127007486189767)) (node (lf 811051) (lf 1022424878559035428) (lf 811051) (lf 811051)) (node (lf 3342681) (lf 7010609509406131847194) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1646725) (lf 1105948) (lf 7010591501604692099110) (lf 1646725)) (node (lf 8781442908838841073806) (lf 15436333158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 8412679181188222074958) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 747685508469276684) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1035941173053407310) (lf 7969885255928744820796) (lf 10403094675)) (node (lf 1515577) (lf 1144037459110920236) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 15301640282) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304291885280) (lf 792711606051405838) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1279055281468424212) (lf 139646432804892) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 140200551866543) (lf 7822257255745224917044) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 124805308383252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424567) (lf 140747421237268) (lf 3424567) (lf 3424567))) (node (node (lf 7046766631) (lf 16912449564) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 9298086856935755857978) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 1022424879364341808) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539297) (lf 140748495519780) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 882808891795603516) (lf 1138821)) (node (lf 3959791659) (lf 927843788423544890) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 125356808634426) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 1022424880303865918) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 113258757996588) (lf 7231970450385677025328) (lf 7453250302387237781643)) (node (lf 483379) (lf 98963563118636) (lf 483379) (lf 483379)) (node (lf 48933972254741) (lf 1144027563506401358) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7010591487311040937996) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087049461892) (lf 737285) (lf 8560181070686570725444) (lf 954862087049461892)) (node (lf 103916399648923) (lf 9371756733043346669614) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 139653278580836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 1153003977911222292) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954577) (lf 1144016568389681180) (lf 123705863954577) (lf 123705863954577)) (node (lf 13624713411) (lf 9298086853637220974644) (lf 13624713411) (lf 13624713411)) (node (lf 135805324288167) (lf 124804636852246) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342661) (lf 846759199626461206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 303109) (lf 3416479) (lf 127554087092304) (lf 303109)) (node (lf 33538124849165) (lf 1144026466142371916) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906480325) (lf 9298113888429124780108) (lf 15906480325) (lf 15906480325)) (node (lf 13577312605488510992464) (lf 140754334302278) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124972175) (lf 95666572230702) (lf 140749300170800) (lf 113810124972175)) (node (lf 101716973740181) (lf 13690830892) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443416773) (lf 1035944470044786772) (lf 16443416773) (lf 16443416773)) (node (lf 14020088513050675347516) (lf 1153040261258608652) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5972893717) (lf 917511) (lf 140753058463824) (lf 5972893717)) (node (lf 68723570860061) (lf 113261375242286) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 1022407284762116108) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 738671708118220820) (lf 3277079) (lf 3277079))) (node (node (lf 55528894341157) (lf 963886874261880860) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 98963563429940) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 124807724400708) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3260753) (lf 972865490777735194) (lf 3260753) (lf 3260753)))) (node (node (node (lf 598023) (lf 102258473926661) (lf 846766895268331556) (lf 598023)) (node (lf 105015240155307) (lf 117658348290134) (lf 105015240155307) (lf 105015240155307)) (node (lf 130855776895174) (lf 13691125836) (lf 130855776895174) (lf 130855776895174)) (node (lf 2023669) (lf 7010402336126691033100) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 1135006070465789959) (lf 140749837156408) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 1008923970718318636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 9371972927815693402198) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 846764700405825550) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10404224881745549475850) (lf 138549069316124) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 16912982196) (lf 123156980039726) (lf 16912982196) (lf 16912982196)) (node (lf 140752589619360) (lf 1022408384407977998) (lf 140752589619360) (lf 140752589619360)) (node (lf 3391789) (lf 846758099175309332) (lf 3391789) (lf 3391789))) (node (node (lf 127004935774371) (lf 15033171996) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023044291) (lf 7600977394952135344186) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 855768596964950042) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1384601) (lf 116558836850772) (lf 7010609516003201613862) (lf 1384601)) (node (lf 1450033) (lf 139648580960368) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 9298122896727891165262) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566565) (lf 855771899526365196) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 13825064967) (lf 1044938474622943292) (lf 12013723795)) (node (lf 3825639465) (lf 126451354222636) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210438467608) (lf 917594) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162371) (lf 1153024868229808142) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 11677319196) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044462) (lf 102266661453876) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 1022424877485293588) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 828750302433181718) (lf 3440955) (lf 3440955))) (node (node (lf 3825606697) (lf 102265185058860) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 116560715481146) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1044959919931719728) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 855780696961564720) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204359) (lf 3539313) (lf 1044938478381236284) (lf 1204359)) (node (lf 3959775243) (lf 1026922980225876026) (lf 3959775243) (lf 3959775243)) (node (lf 1679437) (lf 1144016568390123578) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 1022425980218163268) (lf 8523735087) (lf 8523735087))) (node (node (lf 80999653353768227677749252) (lf 9060614188) (lf 846773493277622320) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 918836583665713196) (lf 12550824099) (lf 12550824099)) (node (lf 12544308434414017740820) (lf 963886874530332756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783959) (lf 846753701128798220) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 15033475168) (lf 8560262135479863541828) (lf 118207768879251)) (node (lf 9224227824150620029098) (lf 837765195719196718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980385997) (lf 138553901154406) (lf 16980385997) (lf 16980385997)) (node (lf 3211535) (lf 747685509006147604) (lf 3211535) (lf 3211535))) (node (node (lf 123156108132496) (lf 1008918473160097820) (lf 123156108132496) (lf 123156108132496)) (node (lf 8338874188302428700867) (lf 954862084565925940) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1022425977399590938) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 891795194960723990) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1351813) (lf 3539325) (lf 17181179998) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 1008919576832639054) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1695823) (lf 117661435084876) (lf 1695823) (lf 1695823)) (node (lf 13577312604388730732592) (lf 127558583386192) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113811198828687) (lf 1135002772535476270) (lf 7231970454783723536440) (lf 113811198828687)) (node (lf 103916265447589) (lf 963883575726948396) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 138552693194836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249050869) (lf 6124985643284297842702) (lf 17249050869) (lf 17249050869))) (node (node (lf 12416393367) (lf 16912523388) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 116559910174766) (lf 4094009373) (lf 4094009373)) (node (lf 69825364451407) (lf 1022421578413490188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 7010510426915794632724) (lf 3277083) (lf 3277083))) (node (node (lf 125906229469349) (lf 14227767324) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1008905280094470196) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 15235022942) (lf 909421) (lf 909421)) (node (lf 3473749) (lf 6936714446720102334490) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 116557292929052) (lf 140748494979108) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 123155906297946) (lf 105015240155279) (lf 105015240155279)) (node (lf 130855776862350) (lf 139651667968076) (lf 130855776862350) (lf 130855776862350)) (node (lf 2056439) (lf 6936642381429482881036) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 12483338298) (lf 7969849227131725791292) (lf 11879456909)) (node (lf 4228325415) (lf 1135024762163740716) (lf 4228325415) (lf 4228325415)) (node (lf 1108004270019068102) (lf 1135024762163953750) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118619886) (lf 140748226936846) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 86871821664394) (lf 112155286667292) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341883) (lf 9298194936729743179822) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 1022424877082640398) (lf 1876195) (lf 1876195)) (node (lf 3359023) (lf 855765299369590804) (lf 3359023) (lf 3359023))) (node (node (lf 8486285992611741450374) (lf 15301640220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 112162668904506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958115) (lf 124805710479398) (lf 1958115) (lf 1958115)) (node (lf 3277151) (lf 84668704227354) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138699) (lf 10604306544) (lf 855775194974240806) (lf 1138699)) (node (lf 7583703087) (lf 927837185984806956) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 113257214591054) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 1044923083876270092) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 1144027563506122759) (lf 140750105591868) (lf 7748434236364146507923)) (node (lf 12416614552) (lf 138546787516460) (lf 12416614552) (lf 12416614552)) (node (lf 119311441764505) (lf 17046683738) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 882783597659455502) (lf 3449251) (lf 3449251))) (node (node (lf 105014166282383) (lf 1026919677798285340) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228358201) (lf 7896125296833490157620) (lf 4228358201) (lf 4228358201)) (node (lf 9003074085041039229092) (lf 124804502634516) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 6789149499130388987926) (lf 3350935) (lf 3350935))) (node (node (lf 11879653543) (lf 117658348077100) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 963872582355566650) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 1022420481854636088) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 96767761432624) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 882806692772347960) (lf 90119)) (node (lf 15637749925) (lf 927837191353778222) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 1026922976333479994) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 1022421581634715708) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 138549069406332) (lf 6936804530807277813808) (lf 10403029131)) (node (lf 97318457376912) (lf 11677319212) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 9371954909019137376334) (lf 14295916739) (lf 14295916739)) (node (lf 16443547861) (lf 7010510422517748121612) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980732527781374738436) (lf 1035945571099918422) (lf 1044939574134571070) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 7527082325669036064814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905638552) (lf 1144037459111051360) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178761) (lf 140747018469390) (lf 3178761) (lf 3178761))) (node (node (lf 7010483411371519295630) (lf 918836583665713180) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 175926021685304) (lf 9298077846437966217268) (lf 175926021685304) (lf 175926021685304)) (node (lf 57731273252903) (lf 1022413882503069718) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 7010555464011580047382) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3506547) (lf 107762877595716) (lf 1597579)) (node (lf 12550758539) (lf 1144016570537721914) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 7896134317226884448332) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718415) (lf 140752723673156) (lf 17114718415) (lf 17114718415))) (node (node (lf 112159649513604) (lf 139647037456428) (lf 855780692532379696) (lf 112159649513604)) (node (lf 33538930286613) (lf 1008908577555300396) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916693) (lf 1035944469373599828) (lf 14295916693) (lf 14295916693)) (node (lf 1007707) (lf 855760900383555596) (lf 1007707) (lf 1007707))) (node (node (lf 963853893275631750) (lf 15301640199) (lf 1044943972181082182) (lf 963853893275631750)) (node (lf 1548349) (lf 918829989012013102) (lf 1548349) (lf 1548349)) (node (lf 16913268940) (lf 139654889193596) (lf 16913268940) (lf 16913268940)) (node (lf 3195157) (lf 87970862989332) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 963883575726948380) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115941660810297348) (lf 8265105214304626065460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243913) (lf 1044959918455324698) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457357) (lf 1153049058022850582) (lf 3457357) (lf 3457357)))) (node (node (node (lf 581639) (lf 3473791) (lf 7010555471708161441828) (lf 581639)) (node (lf 26941189316623) (lf 1026937273877037140) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 1144026463994593356) (lf 43435743043599) (lf 43435743043599)) (node (lf 974947) (lf 140752723837016) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 954862082686615559) (lf 1153024871048380472) (lf 1187857)) (node (lf 103915996881045) (lf 1135020364117164076) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641372183) (lf 14362034262) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484285) (lf 6936651389728249266190) (lf 16980484285) (lf 16980484285))) (node (node (lf 12416458905) (lf 112160789856284) (lf 12416458905) (lf 12416458905)) (node (lf 68723570810909) (lf 9298122879135705120814) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457315920) (lf 124803965763596) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195173) (lf 1153018271562596372) (lf 3195173) (lf 3195173))) (node (node (lf 1026919682362613892) (lf 1144031961552699420) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821735768226848774) (lf 1035926877858742324) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 1022413883442593828) (lf 909387) (lf 909387)) (node (lf 3211609) (lf 1153018271965249562) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1187973) (lf 229381) (lf 792724800190939174) (lf 1187973)) (node (lf 131404458746023) (lf 15033679968) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192783) (lf 9371900865823608832078) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056403) (lf 6789095450437302304780) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 13691297868) (lf 882808887366418492) (lf 1812111379)) (node (lf 4228177943) (lf 139646433181740) (lf 4228177943) (lf 4228177943)) (node (lf 1108003719927611542) (lf 123152819290202) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304359002337) (lf 6936768483318561112078) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 33537051025429) (lf 7516553244) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341883) (lf 139649654702126) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 1044959917650018318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 81370169344020) (lf 3424565) (lf 3424565))) (node (node (lf 2751782949) (lf 917532) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 8265069188806141919290) (lf 5436416071) (lf 5436416071)) (node (lf 1859755) (lf 1022420481317765168) (lf 1859755) (lf 1859755)) (node (lf 3473761) (lf 828752502127525924) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 1044936279357980728) (lf 286739)) (node (lf 8560118009301034123428) (lf 12080889908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521035) (lf 1008908578629353530) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 1044959920737026108) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476787339) (lf 95666571690028) (lf 8560118009296671146032) (lf 11476787339)) (node (lf 1466419) (lf 954862082686615596) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9298194954321929224270) (lf 1744981) (lf 1744981)) (node (lf 8523800679) (lf 792710505600253964) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136316053) (lf 14362402902) (lf 1153049060707205182) (lf 117110136316053)) (node (lf 94905178124557991190806554) (lf 810743597954924590) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844703002698) (lf 15301738596) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 1153049057485979662) (lf 3293449) (lf 3293449))) (node (node (lf 855771900802154638) (lf 102262098051100) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1597507) (lf 8265069185507607035956) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 124804636737558) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 1153022669743390742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 108862389338182) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1008918477321011276) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531337228) (lf 9298086866831360507980) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856716849) (lf 124807858077766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9961593089371192508422) (lf 963865986829303854) (lf 891809489551409200) (lf 9961593089371192508422)) (node (lf 93091568025198314593337364) (lf 927853678659469356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 1144030862041104468) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 8560172032700990390284) (lf 2056379) (lf 2056379))) (node (node (lf 3825410071) (lf 1144040758115811430) (lf 118753564754000) (lf 3825410071)) (node (lf 8389107771) (lf 8265069182209072152622) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034767) (lf 1022399588180606988) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 140748226986004) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 113257214492700) (lf 12013854883) (lf 12013854883)) (node (lf 117111747322053) (lf 9371909858729212428340) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 124806919094328) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457359) (lf 846764701211131930) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 10604306460) (lf 828752496758816804) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 117658348109910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 125358016593996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811059) (lf 140753059471464) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 12080701492) (lf 891813887597920312) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 14227767340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 123159664394326) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 6125012664882062114830) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50029725442067) (lf 123155906297884) (lf 50029725442067) (lf 50029725442067)) (node (lf 138551150198964) (lf 1135002771931217966) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101272225) (lf 1022399588314824718) (lf 15101272225) (lf 15101272225)) (node (lf 3309863) (lf 1153022669609173012) (lf 3309863) (lf 3309863))) (node (node (lf 6912598055) (lf 138546787336220) (lf 6912598055) (lf 6912598055)) (node (lf 127008023060679) (lf 138550545711156) (lf 127008023060679) (lf 127008023060679)) (node (lf 614443) (lf 124805576376356) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 846761397710192666) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253521) (lf 139646903238684) (lf 828753596270444582) (lf 1253521)) (node (lf 8781505959783715651726) (lf 1135033560538775654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418129) (lf 8486466157483194499150) (lf 62127843418129) (lf 62127843418129)) (node (lf 1728691) (lf 792721504743063564) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 113258624057422) (lf 891816086621175868) (lf 12013707411)) (node (lf 466997) (lf 125351842578476) (lf 466997) (lf 466997)) (node (lf 53332287348761) (lf 1144039658134208602) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304291885280) (lf 1153018271159943182) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1279055281468424204) (lf 927837185984806940) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140200551866527) (lf 7896044232040197341236) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307766132933) (lf 1022407285298987028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522871) (lf 1153049057888632852) (lf 3522871) (lf 3522871))) (node (node (lf 3288670245) (lf 17046683676) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 9371873833230728282170) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 124806381568048) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 140748629737510) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 103364831084604) (lf 1204357)) (node (lf 3154468899) (lf 954865386187817018) (lf 3154468899) (lf 3154468899)) (node (lf 13893198019) (lf 9371972912422530613306) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 124807321092158) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 117656804573228) (lf 7305757426680649449520) (lf 1155085)) (node (lf 12550840499) (lf 12080021548) (lf 12550840499) (lf 12550840499)) (node (lf 64327403610133) (lf 138552290541646) (lf 64327403610133) (lf 64327403610133)) (node (lf 974951) (lf 7231952416195958210572) (lf 974951) (lf 974951))) (node (node (lf 954862087250813060) (lf 1089626) (lf 107758448410692) (lf 954862087250813060)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825607806998102042) (lf 9372081021903331885156) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 720660612706942996) (lf 3260685) (lf 3260685))) (node (node (lf 88521290481808) (lf 927853678659469340) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 9371873829932193398836) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 124805308432410) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 1153024868766679062) (lf 3162439) (lf 3162439)))) (node (node (node (lf 565253) (lf 3441021) (lf 17181179984) (lf 565253)) (node (lf 90671650296583557193433100) (lf 954876381304094798) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758931085) (lf 9371900864724097204300) (lf 13758931085) (lf 13758931085)) (node (lf 13577312605488510992432) (lf 124809065988176) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113811198713999) (lf 11678031918) (lf 1153040263674527792) (lf 113811198713999)) (node (lf 103915996995749) (lf 1135019264605519916) (lf 103915996995749) (lf 103915996995749)) (node (lf 14295802005) (lf 126458065109076) (lf 14295802005) (lf 14295802005)) (node (lf 1711436586065756220) (lf 140746884366348) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5973155865) (lf 138547391594608) (lf 140751984640088) (lf 5973155865)) (node (lf 4094074925) (lf 9298086850338686091310) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701903) (lf 1022408384273760268) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 1153011674492731412) (lf 3326231) (lf 3326231))) (node (node (lf 88253503491431971867082756) (lf 1026937269984591900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 12080332852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1049465172316979368) (lf 124807858618438) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342673) (lf 87971265757210) (lf 3342673) (lf 3342673)))) (node (node (node (lf 204817) (lf 102263507337244) (lf 1153024869706203172) (lf 204817)) (node (lf 97318524510351) (lf 14362591318) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813011087502) (lf 1135019264605814860) (lf 113813011087502) (lf 113813011087502)) (node (lf 2007267) (lf 639588119208902668) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 927843786880041018) (lf 1153049060304551992) (lf 10805715087)) (node (lf 4228325427) (lf 1026938369496236076) (lf 4228325427) (lf 4228325427)) (node (lf 135804250415255) (lf 1035945569556414550) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 882793497424855054) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10404368996933625331722) (lf 139648580960284) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1564735) (lf 125356003328046) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1022413881966198798) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 846758100114833428) (lf 3440941) (lf 3440941))) (node (node (lf 127005338443943) (lf 1144037459110920220) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 918836584605384762) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056429) (lf 1022420480646676518) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 855768597904474138) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1646745) (lf 117658348478550) (lf 846767995719483430) (lf 1646745)) (node (lf 3288719405) (lf 16912728188) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461298454544) (lf 9371909873022863589454) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566549) (lf 87970326118412) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 13825531982) (lf 140750105477180) (lf 14161207443)) (node (lf 3825639449) (lf 15435874348) (lf 3825639449) (lf 3825639449)) (node (lf 12691792317210304249880) (lf 138546787516506) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 855762000834707470) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282395) (lf 837768490630152220) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796044446) (lf 9297996781644673400884) (lf 139650796044446) (lf 139650796044446)) (node (lf 130307497435301) (lf 1022425976996937748) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 87970997321750) (lf 3473723) (lf 3473723))) (node (node (lf 7046832169) (lf 112160789856300) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 9371900854828492554298) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 140749300326448) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 882802294725836848) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335431) (lf 3359091) (lf 140750106132540) (lf 1335431)) (node (lf 11745452195) (lf 1035930179480633402) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 138550948364346) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449731119) (lf 124807723745348) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000833945388945089052676) (lf 360453) (lf 8560136023695180660784) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 927843783054671916) (lf 12550824083) (lf 12550824083)) (node (lf 14564368595) (lf 963886876006727764) (lf 14564368595) (lf 14564368595)) (node (lf 16577781975) (lf 7969840193544191967244) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 15033171975) (lf 140750642462788) (lf 118208171548823)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980287693) (lf 139653412798566) (lf 16980287693) (lf 16980287693)) (node (lf 3244303) (lf 792721505279934484) (lf 3244303) (lf 3244303))) (node (node (lf 1008894837821472912) (lf 112157702848540) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 116560312827956) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 124804905173018) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 891795195900248086) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1613957) (lf 3359103) (lf 140753058922600) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 13825720398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523139599) (lf 9298122895628379537484) (lf 44535523139599) (lf 44535523139599)) (node (lf 974965) (lf 17180680272) (lf 974965) (lf 974965))) (node (node (lf 6420178585566483398790) (lf 1144009971790233646) (lf 846777890384609336) (lf 6420178585566483398790)) (node (lf 103916265447573) (lf 113255738097708) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 139652204838996) (lf 1761367) (lf 1761367)) (node (lf 17249050861) (lf 7010429358823966933006) (lf 17249050861) (lf 17249050861))) (node (node (lf 14563877015) (lf 17046741118) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 9298113871936450363438) (lf 8389107757) (lf 8389107757)) (node (lf 69825364418639) (lf 1022424876948422668) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375389) (lf 6789194534027151147028) (lf 3375389) (lf 3375389))) (node (node (lf 810740302977712260) (lf 1144030862041055260) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630687948871) (lf 123157382692916) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 127558583844968) (lf 893027) (lf 893027)) (node (lf 3490133) (lf 7010510430214329516058) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1187975) (lf 125353251864604) (lf 6789194543922755797030) (lf 1187975)) (node (lf 131404458762415) (lf 10604118106) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071970524325265550) (lf 7896161339924160348238) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 12482723847) (lf 855787289602146364) (lf 11879587985)) (node (lf 4228325399) (lf 1144031961552699436) (lf 4228325399) (lf 4228325399)) (node (lf 972895731106496662) (lf 1144031961552912470) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445881521099734106302) (lf 1153011674090078222) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102265185853586) (lf 113254932512796) (lf 102265185853586) (lf 102265185853586)) (node (lf 516143) (lf 11677859886) (lf 516143) (lf 516143)) (node (lf 1892579) (lf 1022425976594284558) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 1153025968144105492) (lf 3408175) (lf 3408175))) (node (node (lf 1035920284480454790) (lf 1144039658134208540) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 9371864826031473524794) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056431) (lf 137999850012710) (lf 2056431) (lf 2056431)) (node (lf 3318163) (lf 140747823775770) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006739467) (lf 1294469) (lf 1153025969352065062) (lf 1006739467)) (node (lf 3288703017) (lf 954858784151683116) (lf 3288703017) (lf 3288703017)) (node (lf 6107619411) (lf 13825163342) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 140748226920460) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 1144027564110495822) (lf 1153049060572987452) (lf 1220629)) (node (lf 101716906541208) (lf 139646433361964) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509769) (lf 1144052852273938522) (lf 123709622509769) (lf 123709622509769)) (node (lf 3482023) (lf 882783598598979598) (lf 3482023) (lf 3482023))) (node (node (lf 87421577519247) (lf 98963563118620) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228358193) (lf 918833286070501428) (lf 4228358193) (lf 4228358193)) (node (lf 8707908163813707907236) (lf 1044959918052671508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375425) (lf 7305658333195195957270) (lf 3375425) (lf 3375425))) (node (node (lf 12416524455) (lf 10603937836) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 117660227125306) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 1022424879901212728) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 1044931881311469616) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155655) (lf 3391851) (lf 101165807829048) (lf 155655)) (node (lf 12416589993) (lf 95668115734574) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 102262098313274) (lf 6107537483) (lf 6107537483)) (node (lf 16980484301) (lf 1022424880169648188) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 139648581017726) (lf 7010591507102250238000) (lf 11476770955)) (node (lf 11879694480) (lf 1144009971319816236) (lf 11879694480) (lf 11879694480)) (node (lf 14295916691) (lf 125358150811726) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 6936768482219049484300) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 117656804786262) (lf 140750239694910) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665754) (lf 7822230230848925761582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 977398781112287384) (lf 138553498501216) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211529) (lf 972855591146553358) (lf 3211529) (lf 3211529))) (node (node (lf 720663361889681550) (lf 927843783054671900) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 175926021685296) (lf 9371864822732938641460) (lf 175926021685296) (lf 175926021685296)) (node (lf 108203214782563847118798918) (lf 1022420479572934678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 1153018271696814102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1044942876427747396) (lf 1335443)) (node (lf 837765199679471754) (lf 927853684028194892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12248998395249496195084) (lf 927853679464792140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718383) (lf 140754334285892) (lf 17114718383) (lf 17114718383))) (node (node (lf 112159850864772) (lf 810743599364210734) (lf 1153025970023153712) (lf 112159850864772)) (node (lf 31339638464533) (lf 102262098051116) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368581) (lf 116555749474388) (lf 14564368581) (lf 14564368581)) (node (lf 1007675) (lf 855760901323079692) (lf 1007675) (lf 1007675))) (node (node (lf 963857191877664902) (lf 126452897808486) (lf 140750776565830) (lf 963857191877664902)) (node (lf 4094124085) (lf 112161863598126) (lf 4094124085) (lf 4094124085)) (node (lf 16913170636) (lf 127558583541864) (lf 16913170636) (lf 16913170636)) (node (lf 3227925) (lf 972865490375082004) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 113255738097692) (lf 11208532131) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 963869283820683316) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454243881) (lf 124805576917028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490125) (lf 747685509408800794) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 3506559) (lf 8560081973902582349860) (lf 1171591)) (node (lf 34637904994319) (lf 116558836662356) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232104501263) (lf 123158993305676) (lf 52232104501263) (lf 52232104501263)) (node (lf 974931) (lf 140754334449752) (lf 974931) (lf 974931))) (node (node (lf 1140973581) (lf 98964972896308) (lf 855785089639366712) (lf 1140973581)) (node (lf 134702322458773) (lf 1144027563506122796) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1135024762163773526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345131196) (lf 7305586271203111387150) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14563942553) (lf 113260301500444) (lf 14563942553) (lf 14563942553)) (node (lf 68723570745373) (lf 9371909855430677545006) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556818520) (lf 1044959917515800588) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260709) (lf 6936804515414115024916) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 123151745499164) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 126455917625396) (lf 113812943986883) (lf 113812943986883)) (node (lf 909355) (lf 1022418281489170468) (lf 909355) (lf 909355)) (node (lf 3227993) (lf 6936804518712649908250) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1253509) (lf 1089564) (lf 8560081975002093977638) (lf 1253509)) (node (lf 7010555477762724118670) (lf 1144037461258649696) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434513) (lf 963883575995449422) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056371) (lf 6936669403027247153164) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 963883579015348302) (lf 8560172059089269456956) (lf 1812127763)) (node (lf 11437512784544570687526) (lf 123152819290156) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1777753) (lf 15033172058) (lf 1777753) (lf 1777753)) (node (lf 141304291885280) (lf 7010555459613533536270) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 33537051025421) (lf 360476) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 140752723230734) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359031) (lf 140747421122580) (lf 3359031) (lf 3359031))) (node (node (lf 3288670247) (lf 138546787516444) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 927843785336537146) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 1130506872374657072) (lf 2056395) (lf 2056395)) (node (lf 3490145) (lf 846766900637040676) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 140749837697080) (lf 548899)) (node (lf 1400875) (lf 1135006072748081204) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 123157785346106) (lf 13893214411) (lf 13893214411)) (node (lf 7584211023) (lf 140752723607612) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 98964972404780) (lf 1153022671488221232) (lf 11476885643)) (node (lf 434227) (lf 963869282075574316) (lf 434227) (lf 434227)) (node (lf 48933972369429) (lf 13825343566) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800663) (lf 1153018271025725452) (lf 8523800663) (lf 8523800663))) (node (node (lf 810731505810817156) (lf 1144031962157006934) (lf 891820483728162884) (lf 810731505810817156)) (node (lf 105016045559987) (lf 98967723868206) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696389844703002650) (lf 1144039658134306916) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 720658413683654676) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 12482723868) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4765294659) (lf 927840486801653812) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 137998776270870) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 7305757412386998288406) (lf 3227973) (lf 3227973)))) (node (node (node (lf 106501) (lf 3375485) (lf 140750777221190) (lf 106501)) (node (lf 26941055082509) (lf 112160790151244) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 9371873843126332932172) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 1044959921408114758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9961593105863934074886) (lf 95665028186117) (lf 1153030368069730352) (lf 9961593105863934074886)) (node (lf 103916265447603) (lf 112156226453548) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 76972122832908) (lf 2072701) (lf 2072701))) (node (node (lf 5972893719) (lf 1144040758250029158) (lf 140751984590928) (lf 5972893719)) (node (lf 33539064438813) (lf 8486430111093989425198) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701915) (lf 1022401787203895308) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 6493992585651732906004) (lf 3211543) (lf 3211543))) (node (node (lf 12013887651) (lf 13825064988) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 1008905279020679220) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542600) (lf 124807187529788) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178833) (lf 855771900465889306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 204807) (lf 95666437472284) (lf 8560118002699601379364) (lf 204807)) (node (lf 91277957943850287122137102) (lf 1008923974879150166) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 126457528238156) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 720654015100207116) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 1135006070465789957) (lf 140749837041720) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1144030862041055276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 9371954913417183887446) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 7010456380421731205134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50029725442059) (lf 126454441230364) (lf 50029725442059) (lf 50029725442059)) (node (lf 138551150198964) (lf 1144009971320176686) (lf 138551150198964) (lf 138551150198964)) (node (lf 17248821409) (lf 1022401787338113038) (lf 17248821409) (lf 17248821409)) (node (lf 3326247) (lf 7010609506107596963860) (lf 3326247) (lf 3326247))) (node (node (lf 88859811084653856798556166) (lf 139646433181724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 139650057355316) (lf 118211393151171) (lf 118211393151171)) (node (lf 109412288176133264657432618) (lf 1044959919126413348) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391835) (lf 846761398649716762) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384593) (lf 112160790339660) (lf 8560118003799113007142) (lf 1384593)) (node (lf 8781505959783715618958) (lf 1294448) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192721) (lf 963883577471844430) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 828750301762093068) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 113258758275150) (lf 1153030368875036732) (lf 14161191059)) (node (lf 466985) (lf 15301640236) (lf 466985) (lf 466985)) (node (lf 103971162662587912732344344) (lf 126451354222682) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249059040) (lf 1153022669206519822) (lf 17249059040) (lf 17249059040))) (node (node (lf 1279055281468375052) (lf 954858784151683100) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 140200551768223) (lf 837768492777685044) (lf 140200551768223) (lf 140200551768223)) (node (lf 134705812644037) (lf 1022418280415428628) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359035) (lf 747685509140365334) (lf 3359035) (lf 3359035))) (node (node (lf 3825541157) (lf 1144052852273938460) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 954865381624414266) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 96763667791920) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 828759099197292592) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 972880884343177276) (lf 1335429)) (node (lf 3959808043) (lf 963872585442574394) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 126456320278586) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 138001460625470) (lf 7449927727) (lf 7449927727))) (node (node (lf 24740957921293) (lf 125353251864620) (lf 846773492338098224) (lf 24740957921293)) (node (lf 12148170915) (lf 1135006070465789996) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623812) (lf 139651802185806) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974935) (lf 1153022669072302092) (lf 974935) (lf 974935))) (node (node (lf 1237015) (lf 1106010) (lf 1044942872669454404) (lf 1237015)) (node (lf 105015911276699) (lf 7896044228741662457902) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101239501) (lf 15435956326) (lf 15101239501) (lf 15101239501)) (node (lf 3326221) (lf 6789095454835348815892) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821472912) (lf 954875276826345500) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161600707) (lf 954862083089530932) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1022420479841370138) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 855766397941694486) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155205) (lf 3473789) (lf 118757993988184) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 963883580558852174) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15906480269) (lf 963882476483821644) (lf 15906480269) (lf 15906480269)) (node (lf 111225344864161882050265136) (lf 15234482256) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 113810124955787) (lf 11677319175) (lf 140749300285488) (lf 113810124955787)) (node (lf 103915996995733) (lf 1144026463994478636) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443416725) (lf 14227996756) (lf 16443416725) (lf 16443416725)) (node (lf 1711436586065690684) (lf 1153049057351761932) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10268893333) (lf 139647037456496) (lf 1153049062452035672) (lf 10268893333)) (node (lf 4094074909) (lf 954858784554647598) (lf 4094074909) (lf 4094074909)) (node (lf 52232909938767) (lf 1022413881831981068) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 6494001592850987663380) (lf 3195163) (lf 3195163))) (node (node (lf 88255274414891845003001860) (lf 1035944469373550620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 1135006070466101300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541313192) (lf 15235022928) (lf 128108541313192) (lf 128108541313192)) (node (lf 3375445) (lf 1044923084815794202) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598033) (lf 112159246352412) (lf 855774094523088932) (lf 598033)) (node (lf 105015240155303) (lf 1135024764445753430) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 1144026463994773580) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007251) (lf 720657313635139596) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 102262098051077) (lf 7231979464182001549372) (lf 11879456911)) (node (lf 3825623079) (lf 117655261069356) (lf 3825623079) (lf 3825623079)) (node (lf 118211661586583) (lf 126458199326806) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953151) (lf 87970460336142) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 102815008776339) (lf 98959536521244) (lf 102815008776339) (lf 102815008776339)) (node (lf 516155) (lf 1035923579323858990) (lf 516155) (lf 516155)) (node (lf 827491) (lf 1022418280012775438) (lf 827491) (lf 827491)) (node (lf 3457325) (lf 8560136008302017871892) (lf 3457325) (lf 3457325))) (node (node (lf 127005338427555) (lf 1035953265466703900) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 8265060181606887161914) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941707) (lf 1022421580158320678) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 1153025968546758682) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646761) (lf 10604306522) (lf 1153024869840420902) (lf 1646761)) (node (lf 62125695688749) (lf 17046945918) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1008919572671840334) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 972865489838211084) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 1135020364855738446) (lf 972880879913992252) (lf 12013756563)) (node (lf 101716906541208) (lf 1144040757645852716) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509781) (lf 139646433362010) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260675) (lf 1153025967741452302) (lf 3260675) (lf 3260675))) (node (node (lf 88521357582479) (lf 954862082686615580) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 9371783757939645825076) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 134705543946405) (lf 124804502519828) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506491) (lf 1044923084547358742) (lf 3506491) (lf 3506491))) (node (node (lf 7046897705) (lf 113260301500460) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 963872580879171642) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 140752723509296) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 96767761317936) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597575) (lf 3391859) (lf 104464342712382) (lf 1597575)) (node (lf 12550791339) (lf 102265185501242) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 139650460008506) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1022435875822960708) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 1089580) (lf 1153024870511509552) (lf 81000834017446539126980612)) (node (lf 837768498751226002) (lf 954865381221548076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311307530437) (lf 117661971955796) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654554501334) (lf 846753702068322316) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 118208171532435) (lf 15033491552) (lf 1153049061109858372) (lf 118208171532435)) (node (lf 9224227824150619963546) (lf 9371783754641110941742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499222220) (lf 16912449648) (lf 138553499222220) (lf 138553499222220)) (node (lf 3260687) (lf 828750302298963988) (lf 3260687) (lf 3260687))) (node (node (lf 123156108083344) (lf 13690830876) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042086981) (lf 9298113875234985246772) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 137999044706330) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 82469680971798) (lf 3342663) (lf 3342663)))) (node (node (node (lf 122887) (lf 3383707) (lf 8560036937906308562980) (lf 122887)) (node (lf 90673421238059478307602444) (lf 1135020366399242318) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232238784583) (lf 9371909871923351961676) (lf 52232238784583) (lf 52232238784583)) (node (lf 958563) (lf 17181728848) (lf 958563) (lf 958563))) (node (node (lf 7600770206283894702214) (lf 1144009971924451374) (lf 7969840217733447778360) (lf 7600770206283894702214)) (node (lf 101716973625493) (lf 1035941170838618156) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 1008923970718351446) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304224653501) (lf 666610816484802574) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805780629) (lf 17046683655) (lf 10805780629) (lf 10805780629)) (node (lf 8389107741) (lf 963865983809404974) (lf 8389107741) (lf 8389107741)) (node (lf 12913288357932668993614) (lf 1022425976460066828) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3473693) (lf 6936768486617095995412) (lf 3473693) (lf 3473693))) (node (node (lf 1026913085091496068) (lf 117653784674332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 17181728928) (lf 893003) (lf 893003)) (node (lf 3424599) (lf 6936768489915630878746) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253511) (lf 125353386082332) (lf 6936768496512700645414) (lf 1253511)) (node (lf 131403519221903) (lf 1294426) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 954876378217087054) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 1153002877862707212) (lf 2023635) (lf 2023635))) (node (node (lf 792721505079378060) (lf 12483354682) (lf 8560145037491505184828) (lf 792721505079378060)) (node (lf 7986470969) (lf 123151745499180) (lf 7986470969) (lf 7986470969)) (node (lf 1108004270019068054) (lf 138552827412566) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619838) (lf 6494001589552452780046) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102265185853578) (lf 116553870049308) (lf 102265185853578) (lf 102265185853578)) (node (lf 1040447) (lf 1135002771931398190) (lf 1040447) (lf 1040447)) (node (lf 1859779) (lf 124804099866638) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 1153029266679037972) (lf 3440943) (lf 3440943))) (node (node (lf 1035923583082487942) (lf 126451354222620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 7822347331036307374138) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 1044959919260631078) (lf 1958091) (lf 1958091)) (node (lf 3375457) (lf 1153040262198132762) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1812045835) (lf 1294471) (lf 891803991993270310) (lf 1812045835)) (node (lf 7583703085) (lf 963865983540641836) (lf 7583703085) (lf 7583703085)) (node (lf 6107586627) (lf 1135020364117262414) (lf 6107586627) (lf 6107586627)) (node (lf 16980549861) (lf 6936714439023520940044) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 14227767301) (lf 882809985938522174) (lf 46731190542357)) (node (lf 12416516248) (lf 16912449580) (lf 12416516248) (lf 12416516248)) (node (lf 123709622509721) (lf 125359358771296) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 1153029266276384782) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031895) (lf 12080021532) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325425) (lf 8265060178308352278580) (lf 4228325425) (lf 4228325425)) (node (lf 9003056068993060733092) (lf 140752723279892) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408193) (lf 747680006884605974) (lf 3408193) (lf 3408193))) (node (node (lf 15637749927) (lf 10604118060) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 124806918438968) (lf 8389500973) (lf 8389500973)) (node (lf 3539303) (lf 140749300826160) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 548871) (lf 3457387) (lf 972878685319921720) (lf 548871)) (node (lf 15637815465) (lf 11678236718) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 12482986042) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 124807186874428) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 139648581034110) (lf 7231952435987167510576) (lf 13624254603)) (node (lf 97318457376912) (lf 837768490630152236) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 9371972923417646891086) (lf 14430134467) (lf 14430134467)) (node (lf 16443416757) (lf 7010555458514021908492) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190675) (lf 14362386518) (lf 1153040264614051902) (lf 99516071190675)) (node (lf 94905178124558541550600218) (lf 7896017207143898185774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 139653010145376) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 1153040261392826382) (lf 3227913) (lf 3227913))) (node (node (lf 855771900802187414) (lf 954865381221548060) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 175926021652528) (lf 7896134304032744914996) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798886) (lf 1022424877619511318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 6936804516513626652694) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3449251) (lf 140750643003460) (lf 1597587)) (node (lf 33538124898341) (lf 963882481047224396) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124497688531386380) (lf 927853680941187148) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040714415) (lf 124807857963078) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 837765197128482862) (lf 7969876242132420296752) (lf 1171471)) (node (lf 33538661720085) (lf 12482723884) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443449557) (lf 14227816532) (lf 16443449557) (lf 16443449557)) (node (lf 2072827) (lf 1153025967607234572) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 15436128358) (lf 972886377472131142) (lf 1253401)) (node (lf 4094124077) (lf 7896134300734210031662) (lf 4094124077) (lf 4094124077)) (node (lf 138553499222220) (lf 1022395190134030348) (lf 138553499222220) (lf 138553499222220)) (node (lf 3277077) (lf 87970863104020) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 1008919572671741980) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 117659824472116) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454227529) (lf 124805711134758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539277) (lf 792721505682587674) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1237127) (lf 3539327) (lf 1153018272636338212) (lf 1237127)) (node (lf 34637770711055) (lf 14228373588) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 9371954907919625748556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974899) (lf 17181728862) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 12080685108) (lf 1153025970560024632) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 116554273030188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1144031961552732246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 675618015739559950) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 117658348077084) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 95665028546606) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556818512) (lf 140752723214348) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326245) (lf 828743700665794580) (lf 3326245) (lf 3326245))) (node (node (lf 3154452519) (lf 7516930076) (lf 3154452519) (lf 3154452519)) (node (lf 118211393167559) (lf 12080513076) (lf 118211393167559) (lf 118211393167559)) (node (lf 811083) (lf 1022420480512458788) (lf 811083) (lf 811083)) (node (lf 3277145) (lf 1153022670011826202) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1384581) (lf 229383) (lf 1153018272770555942) (lf 1384581)) (node (lf 8781505959783715651750) (lf 15302115428) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 8265105228598277226574) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859795) (lf 738678309214519308) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 113258758094926) (lf 1153029269363392572) (lf 10134659219)) (node (lf 11437512784544167936022) (lf 15033172012) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 53332287348821) (lf 1144037459110920282) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249059068) (lf 792711605111881742) (lf 17249059068) (lf 17249059068))) (node (node (lf 33537050976269) (lf 138546786959388) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911243935) (lf 7527109350565335220276) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280612) (lf 140754333843470) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408183) (lf 1153040261795479572) (lf 3408183) (lf 3408183))) (node (node (lf 3825541159) (lf 139646433361948) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 113262180548666) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1022421580829409328) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 855774099891798052) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 855787294031331388) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 918836589168787514) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1026922977138868282) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 140754334220348) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 102263507337260) (lf 7010609521500759752752) (lf 13624369291)) (node (lf 3959857203) (lf 98962086723628) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1135020364117442638) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040503) (lf 6936804511016068513804) (lf 1040503) (lf 1040503))) (node (node (lf 954846693886673028) (lf 9060614234) (lf 891820484667686980) (lf 954846693886673028)) (node (lf 105016045559963) (lf 9297969756748374245422) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844702937114) (lf 138553766936676) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195149) (lf 6936651393026784149524) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954585) (lf 1135009369000722460) (lf 123705863954585) (lf 123705863954585)) (node (lf 13356277955) (lf 113261777895476) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288199) (lf 1022435872735952918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260741) (lf 7969840199041750106134) (lf 3260741) (lf 3260741)))) (node (node (node (lf 172037) (lf 3391869) (lf 10738188368) (lf 172037)) (node (lf 33538393350157) (lf 13691502668) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980237) (lf 116561923440716) (lf 13758980237) (lf 13758980237)) (node (lf 62129454063665) (lf 140752723689542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938927759) (lf 95666438012974) (lf 96763332132912) (lf 96217938927759)) (node (lf 101716973740197) (lf 112157702848556) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 125358553464916) (lf 134704738771093) (lf 134704738771093)) (node (lf 1711436586065756268) (lf 140746884251660) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 917509) (lf 17180639312) (lf 3825410069)) (node (lf 68723570860077) (lf 927837188266770478) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 124805308317708) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 6936714443421567451156) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1144027563506122780) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1035926877187555380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542568) (lf 124807321747518) (lf 128108541542568) (lf 128108541542568)) (node (lf 3244369) (lf 87971265642522) (lf 3244369) (lf 3244369)))) (node (node (node (lf 335879) (lf 98959536390151) (lf 7010609514903689986084) (lf 335879)) (node (lf 91277957943849737030778894) (lf 1026938373388664918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 9298194953222417596492) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 6124958620587021942796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1135006071070359604) (lf 1153040264211398712) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 117653784674348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 125358687682646) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 738678309348737038) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 1294364) (lf 50031738724379) (lf 50031738724379)) (node (lf 16912982202) (lf 1008901981559586862) (lf 16912982202) (lf 16912982202)) (node (lf 141302345441441) (lf 124805308334094) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375405) (lf 7231970434992514236436) (lf 3375405) (lf 3375405))) (node (node (lf 96218610196643) (lf 123152819290140) (lf 96218610196643) (lf 96218610196643)) (node (lf 127007486173379) (lf 9372080995515052818484) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958125) (lf 140752723410980) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 1153024869035114522) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646737) (lf 113260301967438) (lf 1153022670817132582) (lf 1646737)) (node (lf 8781505959233624260750) (lf 138549069316208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553310987325458780586000) (lf 117661569302606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 846764700271607820) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 13825515598) (lf 103360401899580) (lf 10403111059)) (node (lf 466969) (lf 1144039658134208556) (lf 466969) (lf 466969)) (node (lf 12691760790363645214744) (lf 15435874394) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249042656) (lf 846754801579950094) (lf 17249042656) (lf 17249042656))) (node (node (lf 88521357615255) (lf 95665028186140) (lf 88521357615255) (lf 88521357615255)) (node (lf 105015844126878) (lf 837768494254080052) (lf 105015844126878) (lf 105015844126878)) (node (lf 134705812644005) (lf 1022420479438716948) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391803) (lf 792721505414152214) (lf 3391803) (lf 3391803))) (node (node (lf 7046766629) (lf 95668115193900) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 954865383100809274) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 124806381682736) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 846773497706807344) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138823) (lf 3506545) (lf 103364831199292) (lf 1138823)) (node (lf 3154468875) (lf 102265185321018) (lf 3154468875) (lf 3154468875)) (node (lf 927853687049044106) (lf 12483166266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523735119) (lf 1044959920871243838) (lf 8523735119) (lf 8523735119))) (node (node (lf 42334217805837) (lf 8926396460) (lf 7969840213335401267248) (lf 42334217805837)) (node (lf 12148170899) (lf 1144013269854748716) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 9372081009808703979598) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 7010609501709550452748) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777027746147745798) (lf 1026943867054456839) (lf 140750642348100) (lf 10256777027746147745798)) (node (lf 105015911211163) (lf 837765194242801710) (lf 105015911211163) (lf 105015911211163)) (node (lf 16980386005) (lf 1135033558256975974) (lf 16980386005) (lf 16980386005)) (node (lf 3162383) (lf 738678309751390228) (lf 3162383) (lf 3162383))) (node (node (lf 123156108132504) (lf 112156226453532) (lf 123156108132504) (lf 123156108132504)) (node (lf 14161633475) (lf 8412670159695316156468) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022424877887946778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 1153025968278323222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 3506557) (lf 140751985180760) (lf 1220741)) (node (lf 90673421184014633310388236) (lf 113260301598798) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062962225558880396) (lf 963882477960216652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510795824) (lf 16845094992) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198697611) (lf 1135002771930857477) (lf 7010609525898806263864) (lf 113811198697611)) (node (lf 99517816152213) (lf 954876376337989676) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 1144030862041284692) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050675347516) (lf 720657313769357326) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780631) (lf 16912449541) (lf 140753058463838) (lf 10805780631)) (node (lf 8389107765) (lf 954858786031042606) (lf 8389107765) (lf 8389107765)) (node (lf 69825364451415) (lf 1022420478901846028) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 6789149498030877360148) (lf 3244315) (lf 3244315))) (node (node (lf 125906229436579) (lf 116555749425180) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172896167501956) (lf 1144013269855060020) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108407095464) (lf 124809066578008) (lf 128108407095464) (lf 128108407095464)) (node (lf 3424597) (lf 140748227035162) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598041) (lf 113258757996572) (lf 140748494864420) (lf 598041)) (node (lf 97318524477583) (lf 1144031963700510806) (lf 97318524477583) (lf 97318524477583)) (node (lf 130855776895118) (lf 138552156323916) (lf 130855776895118) (lf 130855776895118)) (node (lf 2007219) (lf 6789068428839538032652) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 102262098051079) (lf 855787288662622268) (lf 10805715085)) (node (lf 3825623063) (lf 14362001452) (lf 3825623063) (lf 3825623063)) (node (lf 135804116066455) (lf 14362214486) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358887615) (lf 87970460450830) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 102815008776331) (lf 102258474057756) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 126455514972206) (lf 4228341807) (lf 4228341807)) (node (lf 843875) (lf 1022421578547707918) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 1153024868632461332) (lf 3522861) (lf 3522861))) (node (node (lf 783718705347707014) (lf 125351842578460) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 918836586081779770) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 1022424878693253158) (lf 1941675) (lf 1941675)) (node (lf 3244383) (lf 891797394923503642) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7379454317793767374980) (lf 126454441500774) (lf 855775194034716710) (lf 7379454317793767374980)) (node (lf 3288719401) (lf 918829986595848236) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 1035941170838716494) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 87970326233100) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 1144027563506122757) (lf 1153040264479834172) (lf 14161240211)) (node (lf 12416614568) (lf 917548) (lf 12416614568) (lf 12416614568)) (node (lf 119311441764553) (lf 16912449626) (lf 119311441764553) (lf 119311441764553)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479))) (node (node (lf 105014166282391) (lf 963869282075574300) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650795946142) (lf 7600977391653600460852) (lf 139650795946142) (lf 139650795946142)) (node (lf 9003074085041039229124) (lf 1022435872601735188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522875) (lf 140748227002390) (lf 3522875) (lf 3522875))) (node (node (lf 11342766245) (lf 116558836432940) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 8265105217603160948794) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 140754334122032) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 972874287273410608) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204363) (lf 3424627) (lf 972881983854805054) (lf 1204363)) (node (lf 11745452171) (lf 12483543098) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9372080998813587701818) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 124807723860036) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 138547391594540) (lf 7305766433879904206896) (lf 79174300680324)) (node (lf 1482805) (lf 963872580610506796) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 9298122900026426048596) (lf 119311307530389) (lf 119311307530389)) (node (lf 1024123) (lf 8560136003903971360780) (lf 1024123) (lf 1024123))) (node (node (lf 711652314142883974) (lf 15301640197) (lf 972886377069412422) (lf 711652314142883974)) (node (lf 9224218816401005428890) (lf 7600977388355065577518) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15034122444) (lf 17046683760) (lf 15034122444) (lf 15034122444)) (node (lf 3326223) (lf 846764700808478740) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 1144026463994478620) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 9371900851529957670964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 1022435873004388378) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375437) (lf 140747555340310) (lf 3375437) (lf 3375437)))) (node (node (node (lf 188423) (lf 3408255) (lf 6789194542823244169252) (lf 188423)) (node (lf 1433647) (lf 1144027565653999694) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 112157702963276) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 124809066037336) (lf 958547) (lf 958547))) (node (node (lf 7600842263877932630150) (lf 918833285130780677) (lf 846777891324133432) (lf 7600842263877932630150)) (node (lf 134702591025317) (lf 113257214492716) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 1035945568885227606) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249050813) (lf 1153002877996924942) (lf 17249050813) (lf 17249050813))) (node (node (lf 12416393365) (lf 98966650126364) (lf 12416393365) (lf 12416393365)) (node (lf 33538661785629) (lf 963865985285799982) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 124803965648908) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7010555462912068419604) (lf 3490077) (lf 3490077))) (node (node (lf 8412526037914533249156) (lf 1008923970718318620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 125356405981236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 17181925536) (lf 892971) (lf 892971)) (node (lf 3490135) (lf 7010555466210603302938) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384583) (lf 126452763508764) (lf 7010555472807673069606) (lf 1384583)) (node (lf 105015105904807) (lf 138549069316186) (lf 105015105904807) (lf 105015105904807)) (node (lf 62127843434573) (lf 116562057658446) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 6936651388628737638412) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1135009369605242938) (lf 1153025970828460092) (lf 1204243)) (node (lf 3825524759) (lf 7516930092) (lf 3825524759) (lf 3825524759)) (node (lf 9076770979996205891734) (lf 139652339056726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118554302) (lf 747675609777618958) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 102264984453258) (lf 6040158236) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341871) (lf 1144009971320356910) (lf 8523341871) (lf 8523341871)) (node (lf 1859747) (lf 1022435872199081998) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 891794096388620308) (lf 3457327) (lf 3457327))) (node (node (lf 1035923583015338118) (lf 15435874332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 7896134307331279798330) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 140752723427366) (lf 1958059) (lf 1958059)) (node (lf 3408225) (lf 140747823890458) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1812062219) (lf 138549069316101) (lf 140748629082150) (lf 1812062219)) (node (lf 97318457376912) (lf 95663551791148) (lf 97318457376912) (lf 97318457376912)) (node (lf 6107586579) (lf 1144027563506221134) (lf 6107586579) (lf 6107586579)) (node (lf 16980549845) (lf 7231862344203410636812) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801187861) (lf 14228168788) (lf 891817186132803646) (lf 46732801187861)) (node (lf 101716906541208) (lf 17046683692) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905638600) (lf 126458870415456) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3547567) (lf 7969885230639977381902) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 1135006070465789980) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094107697) (lf 918833287546896436) (lf 4094107697) (lf 4094107697)) (node (lf 9003074083391570215076) (lf 124805308399638) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 1153012774138593302) (lf 3440961) (lf 3440961))) (node (node (lf 11879653541) (lf 1294380) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 9371909862027747311674) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 138001057972280) (lf 7315497005) (lf 7315497005)) (node (lf 3260777) (lf 846777895753318456) (lf 3260777) (lf 3260777)))))))
set_option maxRecDepth 524288 in
private def p35178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad291cc3690db515ee2f0807503fa07dc2bd52378ab6157c0ec5235a2961b22919c70110061732402c5cd04922014418875aa4631bf43e9522f905a1aba916c5fb245714e435092290d5e20b438087cb107645ba914c539080e185c350863b0c7e1b248be850aa44f20c43e644118822103c015522588021a840a48bb30a72143c911c6c922fb45f43e65221804e05621cbc08f072e03dc015521f84fa18ca90ec59f0b0d486e8fc8840a433191436452178aba157c01552098c0a180c5e59209177d4856346853b0d91484e41a87a3902a1e8a908c68f0d91483e2f9845f0806025c213520d8c16482e350868f0d95482633886b0a40f18cc902c82f1062203a901d13f1019480628b86eca3e3182c8f5c6a10d9515ee2ea840d082615e42bd8683075d476613e8636a39747ac365476f8ab219f430085788ec31a841ae86ca83a702e410e836704d507463b08bcd23e207441b28b0c83a3472c3b08bcd0d1e07445e581f703fa181c0e281d30c4e2f145c78bc723f6476436486f7108220bc37c87f90edd47c60e88bcb23e217f454951d1a3a220ea8f8c5cf0bb2472c0fe81f703a22f2c8f88761179a1a3c34f86070d9620ec380882d0d6247fe549834512f947c633786710af22efa3b7c5ef0d3e181c2ec85cf0aae161c2cf8bbf0af219bc357476183a22f2c8e581f900ea01b430381c51196188c312861d171e2f1c5868bc50bde077c0108029017e0f5c1ad876116e21dbc84fc36b14151dbe5e38625161a188c5c782791dca427c22290a28ec31a4c34f82150522093c1818443865e2a4a127c5570ede1dcc37b86fb0eb61fdc403824f0b12110c2e646ff8dfe1d820e8c8cb03a247c45e686250c3a077a8f8d1ff0d1e0d740e888cb23e2077c8fd8627171d47fe347835d0c3e47c48fbd1fb171d47c635091cb03ee07f48ef8bbf0aaa181c0e286d11082210c37c86fb0ff21d7c8f88b0d03a62f145e391f70b0d47c68f88bc683a307445e351fd86fe0b928fdc539176507468e581cf161a0d6c0e88bc50d2607dc0fe91df177e155430381c523ee47c42c3875d8eba47e641387f8a3e3181c0e291f0a3db085412451e1841e09d412451cb838a472c0d28bb323da2c340ea86270c4a2e3c5e684070a7247828fbc59d0b3e477c5df51e1978e2f148ec86f70f9a1a2c2ab86070d92451c4208b9b0df21fe42c3859f177e1a0c8f051ed919608fc8f68bcd0c3a077217cc2f90b9947ce1dd8588a3db08fc5d988cb23da14e48f951f58aae181c2ee86cb1082210c37c86fb0ff21d7c2c4824d0772029c22951f3971e187c0ee51ed97661a3c8f651f1a3de09241078a92a3df09d454951ed8d46181c0e28a93041e2f1c13c83650da247ae8e68248a3d317343e88815100d479e351850b0c7e1aca8f2c2910605478e10a8291061547862ec85cf23c1477e2ec85cf23bd1b2635086c8a3c315e48aa857ea397232c8e551d98d161a8430391d8a3bf19f42bc51dd8a16109c8edc7cb107a1e7a8ecc83f0d91475e10a82790491475628686b523a71f2c8e8c83d1059473e40a875ea39b1d7c40a8842a397075c31081da8e13202c38451c9871e0f5a168c03903ee06940df42c7858e195c16851c781b606728e2c04903f209540eb51c381da03ac33651c185260c628dfc65f0cd613628dec3e507de40a28ddc037027e01da8dcc685059546de0d281bca36b0b2c1638685040616ca8d9c2cb0d0e15b41d951b180960e4c20683d4a35f15642ae83b0a047408c81283e9206146b66d983e31b69408e1f883ed204546ae30f840d0bd1468e02491a2a35303a408651a786de18941b951a580de01b402d91a383b600a41ec51a18286064a8cfc04b07f201da8ced03b0c5e40ca8cdc55b0d521a5c336519981d20af4086409f806a027a3a1c82b0e85464e0249192a32b07dc8ca51978286066a8cac049034a076a8c9c1db002a01da000c0090006000402c83bd0e061e4e41487928d6f1c0441686b6a3231a7c3b687750e021bf441687d30a1a143c31f85bd0d6d463e184864d0a210cfe0d8833f0475463635386010cfa1b128c5d18b0d6e20b4380876d10360c0c2e4864ea31716ec2df864f0606462640f88270ee11d4e073811084770e7433b80970aaa15a43f786f90ea61e8411d85cb0851461e0358500a30b11dc27384c4a307189c22d5181907a1db28bfc83d0fb945f637b883ea2f7191c365419984e6066211dc5ff047545e61758382a2ef0a4c16751758f9611e41ce87010f6a12528b9c18704b206122bbc5590aed45c639788250e3545be3508617080e1b24322850aa2db03fc797516b908e0e143c2c6ff0f0945a689f87dca2cf1ad42df8302a2cb0e9c01551638ab20eb42bf51618cea17f41a086b0a2bf1a8434786cca2af0c143209156a2bb20fc8adc8310edd08ee04b823aa2b30a3c1815157860e16fc358515587fa16d28a9c6a10f961f3438086f7105a20fc35785b90d91454638b88290f59453e35086cd107e1bdc3e684050bfe4534324850aa29b1a8430c820f0d96452e2e6883f05f320c440242f785f201c417b514985220c228a3c6a3228b11e4285514384e618641af83810d9645063bd913f907a20ea0ccc3390709065e0cb806b033144f61c983dca27714bc20183bb088d44e60358071051116be10a8211150516b62d680750b5d) (ReplayFast.packedGroup 6 0x146428b8b81173610148a2522f843a0a0290dc21d0bd1472e0e891cb0dc605248fb8bcb050a0d4490d51f78d5608741b486250dc2197c19051cb8d46074414291cb064647dc5e686e3178e2f2c2f786b5105a1c043e5850f0a1a101423c923ca3ef1b1c8fb52258172115a8ffc6a309fe47fc8ea51cb92fa282c14291cb23ee2f2c904836b067a2c341ad90daa4372f1c586827915260a0419d9098a433120426e52098d5608741b486250632197c37051ff8f961b24380863b245d47ee41e87caa3ef0a148e58bcb09fe1a8c5e691d50f961c0441690710b7247fc35a51d58d46143c28685c32431472e35181d1050a1b8c5e68bc70c1641c441f86f70f9a143c2028519170141c6142907083a3074450551c58d421b3a8a7c06f00e60652465c7df0a8d1f9630b86ce8e771a7c2fe833b04e61ad437ec3850b1320bc418877c89ff1a7c41d883f0e021bdc41687cd09fd140e37e87e489ff143c28685bd0c7e1aba0e8cbbb050a074420085dd0bce13fc28188cb17961ba434f858909c20524328865d0d322ecc4be8ba7067a143c3e587010e761f7441681690a8a1ad407d84e509ce17d42fd8b9b177e2e041d684b891971afc465509f971e118c5e348cb8bce177435588cb118e0c7418c81550cbe0a64270924b179a2e3c34786172449140e27f81d10bba1aac36f91ca89ff0a141a9836b179a1a8434786cd10761c043bd8367161a25f40cc8a9283a313fc111815703a113fe28184ff03a3074484f8589179a2ecc14286ab23aa0d4c1b382f7161a1a3c8688e470bd2453c18f90f905320dfc85a9039238a05dc84091f585be3e828a7c2850d461b3441d8701105a17ac19192091702453c54951d58b12472e5e68285239507462c48bcd050a427c0e891cb86ba44220e8c1d1050a0bdc868908105be3e840bb9038a13f1bb42c4c2850d560dac190865f09c20744312861d161a16245e244ff8a062eec5d986a3050a1aac46588c70292055490b84ff179a0dac84f85e909c21b7c2f5865f0d320c645d383230d7a11ec8ea8bcaa13f1a8c1428623171e2f1c20384630a1e1d7e3e587010df71f742a344ff976625f40a482850df62f2c3af84ff15251bee37d875f8c162f1a37dc97d02922ecc35182850ebe0c8c54986fb20e30d7436746fb8d4620ec41f87010dee1cec3e6816b0a1a025c23c86fa8ebf2ecc3af8b0d06ce052435182850d56232c18c868f0d9220fc37b87cd0a1a143c23d8407174e2e3c05c921a8ebf052435182850d1e0d94368883f0dee1f34286850f08f2101437dcb9b0a362e0227fc6a30bfa0d1435a84ff105a191438087cb0a191be627384c68a0708745868a9317661a8c14286f9179a186434783650da220ec380877b0a051be610e8b0d0442177c14288cb06d6138434b8bc503be16260e5835b20f1140e0cc897c89ff17f491d86c8890b13fc03985028907120c242802a89c31aac1b586e0850b2ecc1428bcd0a6e2e9c29c8b8f09c22a4c10e8b0d04e60d7c30c86a10bc6177c106868f0ebe472a142c4e1043a08842ef86ab213e2c3454988cb0dc21a5c5e281df039609cc1ad905f05030a14036828089c31be42c48ba709c22f343558bb30a522eec505836b0dc21b7c32f86e306a20c6237cc589174e13845e68623171e14d45d94589941613845e686990d560dac37086dd0c0e074431186250c3a2e3c5e38b0d178a16240e58bb30a562eec3718bcb06b617bc34f84e1179a0dac35586f9063a0c8c13c8bb30d6a14ac4168bbb0a9a1c040c48759014e093237cc36b062247fc838458989c22f3434c86ab06d61b8430e8bc50c4a2c345e38623171e1b740e8860706320c8c13c8bb303961a8c2958bbb0dc62f2c2f786b506b620b438090770eb2110412644e18d4247ec5c784e10c3e189c5e28bc7161a1a2c13c81cb06ca47d2270ca0b23f62e3c27084510d561bec8fb832124922e9c8fd8b8f09c2055c0aa88c71196485c1dc83d3178a115c05c8b0d0c221a2c2ab86a106ca1d7c2c444e18df61aac8fb832123f62e3c9248ba7063217842068bb3170214b45058bbb09c21be426892448df31bec8fb91fb171e49245d38bb3141614b45dd84e1089a062c37d85dd118e232c35591f7064247ec5c78bb3141605549259249174e14b45dd84e1089a0f1c0c7819100ee073c58685e106ba1be20e7c1cf04dd49161e98bc50d5605bc26b84d50aa219b435f866f179617ec1ae924689c31aac19085dd249e491426dc4e10cba136a927cbb30d560c842ee840102921a8427a8b9b08f214443e686f7107e116405c8b0d249b1864350868f06ca1b2a922c17b08b147de46588c705320a6c922924b23ed49168fb9249174e1a3c14d82990d42232c4638a0b249a00ac1e6845301722c341b2924508a1493637d8a0b24922e9c33488cb016a0d7490d86f91619486e14c862703a6116c13781f907a6076a2c4c58924361b2a925c415082600aa924c5371765491e35086af23a2490e350868b0c221b2a37cc68f0c321a8436588410df21fe492192458c3e2f1c5e28279039647d2921c75f08b20ee41e98bc5247f155c2c4475f838a072c91f8bc48df7282c1a98367161a186434791fb171e1a8436588430df61d7c5d98537174e2a4c1078273049207140e58bc52483156c30f923f87a61a6c2cd523d973614545c0523ba3a2)) (q (ReplayFast.packedGroup 6 0x46a296fc083013d075e02481d683b301240ec41db8092076a0efc04903bd0f6602583d887bb012c1ee43d780960f5a1eac04b07a90f6e02583daa27b012c89e46dd8d521b7236dc6a90db51b7e35486de8db31aa436c46e18d521b820eec04903b906f601c81bc86431aac19040a3806a028a1ccc55d0731044601b8110821f00dc087410d806e043205fc045017d166e2ad859a8ea700dc3a94121808e0482091c0470245049602381248183011406040bb808a02ea05ec0450179028601a80a0814b00d4052411f808e047a089c037022515e62ac85788afb15642be45998ab616622cbc55b0b2d06ee01c81ba838700e40e141bf807206fa0e0c03903810ec601d83b0875f00ec1d743b580760ed21d9c03b07650ede01d83b686331aac18c431b8d560c6a18ec6ab06390c7e355831ea2c31a7c8b0457f8ab215fa362c6a70d8948de0249236a35f00ec8d74e81845e08ac74046f18de2003a96ec1cb14d14b6e5b082791a394b661ec855d072a19b296bc66d01f24b4296ac5e30446088433692d3890e122401552d18bc617840489216a59f417484182df1f014b362fc81b104694b2e02584daa59305e42a852c7890212e2962c415016a0242961c14503394b060a382f49ebf103422b4ebd9ec63af421f8f5ea1ff3bcc880843f21fd1ade34f86b68edb155c30a86930396161a380c7010ed94afe3ae8248a57b19c42fa86b18d3e1ac23aac8150ea94aee8298f57054a430a95cc407228d49460b08d928eb349443ac51599f4e3c6c0b08e6aa28345041c14fa5842a4992359c69f0d653c6610a91589cd33e9473481611e314ade79581611cf54ad67958e7b02c23eda86ec47b0a6e143286ad0d521b91eae40a87aaa5670d7c1ac88a6a1ab158c86a52b18a6e1b22957ce6f02c23eaa35bc6b70ed94ab641c87850701132e265866ca5570a74336506985d641a2954c211064e49923fcc2730ff14a9e14682eb05c94a9612592a3a39e1dca8c4d1890c9d4a860f18ddca51f4a3c02c529f84a60964190529da3021dea2a1c037007612e427285428ff3083c12447f18ff2209c3d44717902a1fc2055c03d10521c5c055529b807a02aa383c8250e0e016294cc47324ef49dc02c527d80b249f40d947ef8fde209c419529789a2062a94ac7c10e5720a439552938ff61f4240ec831103a193a948c4c111c91f0e3e1872390561c8a947c70f0e0933360708116997b32f4294852b0a5a31ca65eccbd190614d46664cbd8a6e14e46334c7598ea14ec65e528d998e14bc63f528b8a6214cc63252898276047a943c8410ed3209c3b45285866a2a5619c8a94903f209c40f864e8f8b20943e2527190521c5a63ecc7d24e2331263ec5370a7631f2387c82b0e1d4a0e0a2928181b601da93fc70f10561cb293ec7430e091d9e8ad8766a4f713cc384c0590e121f1a93bd2770e0d49e63e29277904a1eba93ac04504dd49ce8a083808fa7051c03b415d8d1a14dc23d850d0fa61f9c3ba8845060e1714368415b82ba007c0ad52718a7231c2937c12b0266131a936d1470ce616f43575239860e446c28952358bfa0cec35a517f85360a64208517b8d52189491c511b8eee1e1c3ea50598d521a5c30e86da8f9745fc3e546cf86b245ec18244438d4614b41ac86ce83a3110c0e88b70905f036c0cd47bd904e1ef2221c4431765200e88b856320ad110e2218bcb0c0a2e042028a93042218045df8555178e1a9441785eb0ba6173c401859f178a41645d39235179a1a5c36c505988862f2c5e38601177e200c2cf8bc50b3a181441785d30ba2173c46391e70d362f342cc859705a20f4c1e883cb171e0ec429c911b0ac64162401c443179618145c08405152608443008bbf0aaa2f1c352882f0bd617542e985cf24da2e9c8f38bcd0c161734401883d101a18c4319845f04ea2e3c58684570172282a936c443179618145c08405152608443008bbf0aaa2f1c352882f0bd6174c2e79235179a1b6493686970ee62f1440a8609100d48d630585370d1a48d2936ca9304221a9441785d30b9e1b7c1a98291064e0c0a8c7c6a5029e463a935c7870eed1fee40a87faa3cb1a941b191e4a4d309cc125526786ba4832365c6a10d96191c1815263a30220b2417c82f16e21aec5e58443888620b441e876d0656498c932c6a506aa4792931c2111525498629f86ee88871a942f584430d69497e23d85290a15497603a8288a4b71aac3628657063149662f991d8a3e7155c8f951d58776161227fc4ff23a9495e2cf8632a4ab081417f5253812e0e742145251907a1dea927c3fd00ed49263848058a433080c2da428589ea48620e8c28503a20d42922c6ab06d21b7a91ec5930b651c06380874ea4771f343644285850a25f28a2c60b0d910a160e88bcb105e0a1419e90f883a32ecc41781d1050a146428b914512fa2e045cd87cb080a1c043cf923b231a2efc2fb839d0852025c549523b850a07445d991450f961c043cf874f0a2e2e6c28c8b81080a25f419186c10d862a4c04b85ff08520e6c1ce8bbf0ab215fc0d7823d04fa2f1a403c8070b99479e34c86d890771a7c34686cc905f20ec5d946f78dee20ba8e5c45f0c6d41c610e8b0c907741c48e586e68f9b1a8c41d883f0e021bdc41687cd23ce16f435a5071a3962f3435181d1050a2f1c3059071107e1bdc3e691458d46) (q (ReplayFast.packedGroup 6 0xa4c18f927706354fb61a286f18bfa1ad20e4c1c90de14fae0a08112a7d332dc62a8bc91a1a0cfc57d53e7a3a21ad29f2c09702d94f8e14d831e892f139c07f8477092d47568ea826aa7c3035c05253df826e04929eec7230e594f6e30f85e8a7b302240ac53d781a202929e9c33527a54f56340834705261b142eb831ea7a71d8c9e8c67b05d60a349e7c0ff055530de22e8c36a79b0a9473653cb86d208748bd865f064115a62fb8568a7930ca419c8aa4a78f01ac14353c5843a0c829e1c40508511f863f08544a783335c2738cb4a77f17ec35a53ad867a4eb29dec0ef02414eee32285c30a154ee65f2845d17ad4ede0cb815b1f6d4ed62ef8320a7671a1c33653b180d6043a9d7c61f0d360f4c2cb467987fe16da2b3c1b10cf2159a9d6c6730d654eae34086c4a75316fc35853878bf64e1a9d3c4790a194e9631283690dc115a61ce8568a7472dfc22e8b8ca7430a4c96a91c0a73f0c44336539da2fa143a9cdc6af23a21b329b7c331029e4dba9ccd2d5063d4d9636e86df0cbe4d9299ac40d0c3e4cd29cbc6850aed4dde416840526ed4e562e3850aa727020401553918d2634525aac61916a94e3e198938d829e0572986c67526194e2e09a811ea713072c12453878bfa2aba9c2c5570d26207a9c1c2930635462e30d918aa703088c18e537f8b3a16629bec3430cea1aca9bdc67319694de6385882ca6ef47ec28753758e0e1c6a37cc4770df14dce23d847919354dc61488304a6df4644182536d827604929b5c0d7086d4da60fd81dca6cf01b40388194a6cb177c18c536380de0ec29b0c06f03354d7e0a182fca6bb0cf435a535b85260b2a9acc30f02b54d5e34c86e0a6ab1a6426e5353826e047a9a8c7230e054d3e0358508a69b0a3c184534b864e4d261088306a68f189c2f453458d1a139c36691690a894d0e149866ca4ef08741bb4471a4ee11c29a0d231108a1b3299fc83f0dee1aba99ec5f50ce21aba99dc2210446120a99cc085013d3c6623c8f18a66f1cfc0b5533587a61142999c6970c3a1b62998c14906414cbe2fe833b0d61454e8a9850b0b7a170c35791d10d914cae33d881e9e3319cc78c91530a1620fc995532da27e142c995c5c30d914ca6010829ca64f48c42865325a3a21ac2991c6210b2d4c860d381baa63f0e3c1ea531da4c60c1298dc7a30f714c6630e869707ee0ffc2cb53178c3a1a5c2cd859703fa16da98ac5f524554c4e0fe81d6a623489c285530f83261542986c3430d614c2e1cf877900b14c2610e826ea5df18049775307811202ea982c0ef0272047a981c02707ad4c0610485b0a5ff09ac136821b03b54bf60f48706a5f704fc08652f9843a0c6297bd1c3021946ce2fb91b2a5eb20fc9139146a5e7474c3584f19a44e1bdc78c52f18d0615da977c67d0aed4bb604480bca5d7103422852e9880a206a973c62523cd4b9631286de8f971f2c2a247bb8aca12543dd87f2a5c717ec357529f8c061a0c1d6857690531174414526d8f561f4292fc6050d8948e631191e6a46b101428551e38a360eca8f0c4070a154776077811ea3ab034c03b51b3873a15928ccc2070b69463e31186d88f531ea43de84c4a317083c40044538bba114a8b7c38f07b11bc637886f4a28f10148a3424f8c36093a367c6a50d9d459e3529238a2af1a8c8ee5149807646ca8a1c69f231544ee34f9166a1bb10148c7415d8d4a057278cc69f24d9333634f9156907b1a848a148318d22475211dc5ff047520ae29c916e9053184c89d48278d564a7a412c6a51e31208e01f8ccc90431a8486e481b8d46497a40ac69f2469204e09c82f49017183c8f041cf8436073a404c36123c5201e09f91988fff036414443078d4a0c1a2b2c5550ac9040601781008b0b155c2c241b5806206d20d9c03103650e8601983a0873f00cc1cf43a380660e8a04ec02d013902660168098813700b404d4117807e045a082c02f020902a601e80a8815b00f405641cd808207321d2c0330749040e01781028feb1a948a443bf80860efa1e0c04307810ef602183bc8787010c1e146cd8d421b322c3c5570b0d1d4641887508fdb20c43f6470b907a1c2a3f3c83d0fe91d9641e8764801f202c007478f90161e3a3a2c80b0e891c4e40587128f63202c3ff471d90161c723ccc80b0f611e5e40587988de72094379478d904a1e32397c8250e5d1c9641287248f0f20943cb476b8f0e1daa3abc7870ead1d063c387408f7f1f9c3df47bb8fce1eea3d2c7e70f491cfe3f3873e9003205440347b7902a204a3b1c8270ec51e4641387b68ef31de43c847c98ef21f223d9c7790f651e763bc879c8fb71f6c400474b8fb61d2a3c5c82b0f151cd641587348de320a4378474990521d22327c8230c9d1c36410864e8e17206c32745cd9012173202cc70d00b11c1638580588e071c1402c46f58e060162007c6f5001d1bce379800e8eef1ddc3c388470da14876304855724391f9635087e486071a94181430b8d4a0c2a182c6a506090c2635283088d5f1a7c35746b58d3e1ad2368c6a10da1143e351850e8a271a8c289450b8d46142a286c6a30a19144635185108acf15542b345698aaa15a219fc5ff067d4a260239288a48b189492251e78d52479a970c0d9013d15ee033857aa393012c8e441d38c4e074a90ac6172429470635591c0a36f07dc8db51a9806e) (ReplayFast.packedGroup 6 0x3afc2938efd071e245c34285748a4f0b1475f80431e0224042688f071e1212ec94080411dc2124429388c32a2e246c2b082d11db60a94a478eecaa2f15047814527892212ec0038005009a014414f8681020a1c9c394878f0f920e7c27684190a7e149a162c3cb00863c0494080411dc21d4c16286851db6245c77e89231e1648f60fe923c922f0e3c1d943cb80863c0448084d11e0e3c2425d928100823b8403a83cb07f20fd48ca81db1e163c0c77e8edb004a15042b1891b09223afc3a994930d0a154448b491b800e013402884ed074624263c787c69203010c78095171e0e240403983f502463bf407395191d7d2406a8b8f072a36048c09b89011212139c2a8891aaa374a0401380e71d7e15d434283b31dfa546624889008aeb4a040208ee1291e3bb448088c909220a9477e8edb0aea0ecaa8bc0431e0204eca8ac3f70a09544e0918027295616541ec5511826e05dc092811f01e25432424c0411dc2010c7808d671aca21240ed80250356543ea8681229093010477080431e02011c6b38d650b2a52ac0918849079601da940ced9026e010477080431e02011c6b38d652a221654a558123023e0f2c0bb8ef52a1e4d7c776837d1dd62124940551180823b840218f011ace3594a888027004a03c40ed950d00ea0f62a88c13700823b840218f011ace3594091811f2a1a05dc0d58ef503b6543e0fc81fb1dd60df4776550d89aa135c33649238ac6248a8d1c07300e2468aa85c1fb03b5542607381350245541e09a81391d7e0a947765505834a06eaa81c29904420c62a80c13d021953fe2cd93130b2d53f62bf82030aed2c7e2348463163d3ee67dc8e7d02c23cbaa7dc0d3260d53e60238045031953de06d92c28fe70e743f954f582860bfaa79c55b0d364ecaa78c433097153be38e8738a9db0d1c9d553b389024ecaa75c5132462211490a515388f61a348a948318aae20c2a74c2eb2019539e8e98510a9cb1abc8e991e0a9c7188c27054e187a64ebca6d84e30b364a240fe94df804a075aa6ecff5203a0df480254db87a61a6c26c52b18d1a4ac28d5c55b23555366935884723d5458e3419162a9af167c304921ea9ab188c22854d384fa08d290fc5f3243d53460c784fd0aa1533e919874e8e1b200438654cd832215423f9c56508461e963d287f2a9974784a64d231106e1ad2a63d29d0701205e3d28816a98b09f41c054c38272082417e54c18cbe0b22a5fc29322ee0b2409f810ea97b17bc9ae54bb8cbe0c7a3f6c7ed101d52e689f91eaa96f0cc435a54b5a4061b22a59c32b0d694e8635593a0a96319cc3574119804a007c08c93faa95f470ca4954ad824652ae07980f10cd952a604080d1013d529e1de871f8f3a1c7aa52c0c901361c443c3843f0779528e0ea862104cd528606981710325527e2549492a93b1244a4dc0e1020952662e785dd086d525e21a842f0bd1525614c8221063d518e1f0838d0206518c1cf5493827a043aa48c5830399523e09c81fb05f51d362c181cd07861e743a6548d805a033437a548b8b1e133c1ec5489804a00840af54878286034c92754858f160e942b081c2a9071a142bf445989220e341cf445388a61162a40c54d032d51fe30e86e0a8fb08fc1405469a8d216d2a28d45104fa51f4a3589fea8fb51b4a284feba01a3fac7bb547980ea51a60388506a8a351a4a28947928f651f480653c780e24f1aa3ec28122721894a3581250dbe3ddc12a8feb85be3faaa3dc20522720bf2a3cd4691ff951de0a1819ca8eb05e422b54738c463d7aa34d4510a7e51a4a38c14528c251be037819ca8d314fc0cb946b050251a4a36c27904fa2a0aa35c62506da1b7aa34d0b52166150485854679596139c56b54658a7e0672a31c7790e5151860a28506a8a3514413e827925ce48e4a30912f14f214ac53f5461a8a209f413c92e72472118c53c545fa3021dec1c1545d8c5e44daa2dc3ff0b6951660a382fca8a34b9c1409450815701fc055545781b60a1c038819ca8a34ccc91c92e70d321b7429f90b521623ff4231854121665144a2ac0d7258551460a28e8d28a206740cb806f02e63f0c0b08f4328a712a42845451828a26a40ce896b00da07740e59066a82f17bca0b544f87ce1c1aa26c075050d512e2f78675066e1ac2a24c7b70f0112ae1048678893b1274255866ca88f0a5c17d54458ae20ecaa21c0f50cd951060708102a87f069c0df543d8ade06faa1dc1f703ad50e62b885b6a86f134409154358b1e16caa19c0e9021d50c60718161020550be04180a0a85b15b42db542b811a0562a14c07b2536026ca13c70f0e315096254810ea84701ac28354218ada12ac1d9541f8102034405e46cba27e4604365541d8efa1dec8ad913f0d95506e352941b10021dcc42186caa837190c3259419a3d645741815417a40e1aba9edd24b27b5505610081bca49f00ec927541386e202e41b9541188f611dc654540f8d0e120c25c47ef8fde1592a06c6470605502e03f929aa14f0fbc1f490a6a81304fc167540784b20ddaa02cd8b097e38d2a01c07300ea0bf29fbc06d27ed5006036806b05fd4ffe09c82fca7fb4ff457e832b154d4ff619d832718354fee96984dca7f3197c33584dca7ef01ac17e53f580e60bf28b7c3f522dd4fce0d081b2a7e30c94199833512ad4fbe12c80d504fd45a68b48546a4ef)))) (q (q (ReplayFast.packedGroup 6 0x5147f742618ac20e34094803f022a00bcaee80250dea01643c987790746122c13083c103b60bf496743c187fe16041e084bb0a09098608a814721064b3c16d81db03ae423c2c08261077e3b8caf6c43f2129511e1f283e1212e42448a4c3ff004a009ca228571037e0a5ca239148abd70a7c0825571825200fcaee801f07fa4254848948d2ae23a12aeed5dd05da420aaf4c1452af1579e2c685b4a88f0ff40138de5028e5744a1092c1288e0b3ca7985710b6557962c081daabc741742c881daabc3050c7f75151803e027a484c90909d911ce8a88472abbf164c0ed55dd83c24d7c7f755db897e4262aecc4331d0a575e0b095b8abab0ff41d955d387f20f62ae8c14707fe5686ad08506ab9f058474280d72b9b10cc05055cb9d0a572620c95c781ae0282ae2c4bd2131570e06b809eab830284742543d81e60094a5582af287956fe2458491075e4242adec38f07ea0ebaaddc0cd083e026aadcc07d013556de34c9574ab6b0f8c1de55b3828a56c6069819aab5f107c2529090ab5b031420f844128514ef60b793bcab5701ec062929aab5352a477155a781de048aad2c4c30779568e101919e8f5f11bc3d787ad0f1a49c41cf800925355686ace8fee910f45c4a054885910e221403b559f8c461b7aacec54f2139566e0749424a89f010ca2755998026006403b5597834e0a72acac011002e01da15fd1c3021d0abe15f82af0cd9564e035806f0a0e12042845591894a0eba985c043071a4c2aac7c61f0b31021604280870bd156362b883b0ab17110494d544587fa5112ac4c1f72a09561e21f929aab0b090c0545551805e5542ac1c02f02620fbcaa85581871a160c1df557f82fe4c1aabec07b083e0272abdc48109c555e601a80d700ed55de1f0838d077a0e7c3c58794aaeb188c3705573864a0d5c41246cb86b2084436552738d1e0d74175927323d5113e226844f0bd10976129825d0bd155c61ef806f0f12116420c80a0aadf130408b423d81c60a940804233846616fc11e543987fa50e2ab6c56f05a155ae08187c309d955a635f86e8aacf0f6c1ee806f004602faa12c1412849461e0379186a6c305149b09460aacb078c0d081b4aac701ac03785048117022c12980beaac300cc1f5924885830b0425a8ed8aabf0814409555d8112485a6b6c26f050d35ae6b58dc51bf20a9c6b6555b8c5e36d24d9c6670ca60e6c24884b9136555662549548aaaf35a40988db6aaab1edc3e855538b3e3132a9ec559177d54eea9d8e2107d238e2950d53d25423732aa8d2490e4e040aaa7c0d1010202eaaa6c07d0131514e0a09452a8df01cca37554b819e031c6ae51e3a3c60ec2aa4c13501ce043aaa3c0db2a8b04f40ce551786da1b825e2d517178935aeaa28d6f054235aaaa2c2a3054a371aaa1c54d2a8304f406b819caa7f36ac6d6837f1b514fd62ad855904124fd42d9540985ee502417e553d83de07a46e0553b87e20fb470d527d834249f2a9cc4b308660ed2a9bc4911939549e00b805b0141364632d866709b217642f084511ad236d46d98db72502549c6dc42bd857a3642a9ac20505f954ce020803d1aa154c604080beaa5f0b3c17b552d9b6e36e42a08db4aa571cc408b55299dea392aa93c43d097a316aa92c1372a4705dc0c95521827a044aa8fccaf0b3e32caa8ec12d097e546e08b929509d954660748110aa2f167c5e34849826a21226c8c5590abe3642a8ac01f0141544e2b18db0aa23010c01f8d88aa0f02c422b548f8ab6157c0ed54378ab2156c2d647bb8bee0e743dd52879c46124472152819b6212446db523d8a5211ec28651af8ab215741d9851b235d468e2ac855d094a0eca4eec5830c5e2772785c7db0e093c1e16f8d7e9dfb0bac5d9493d806e24f277ac5590ab63b6e4ec89e30b3e277a76cc13f022526ce2ac855b136e26d42cf89b29d7f20fc71fd15b0609364610081be98eb1b1c65e8c749acf36ac6d282a51ad130067158e3f098236425fbc20905e924f60748083242d24a62ac855b00e601c42d8492380da0672464c4a927d5230e3ea926b06091ec6203850e8e130d549548595a53a0e122bac5370a5a2fda293cbf50a623002162c3f92479013601f804d1d91014638484ec809f173c2eb826a809b149c2b080411dc235946b380431e02230c2ca82c52956164c785858100a2013c2d587b10f8e01342ba81228a4f149c0208ee1291e3bb46b28d6700863c044618595058a52ac1688edb1192541c152810d1d7d12de0d5829c858b010c78080411dc2230c2c98f0b0a4e0b14341948f05a23bb425b8eda9187010477080431e02359c6b288c303b600940d589232a1a468c091492380863c040208ee11186465476d8527058a1a0ca478eed096e3c2c1fc85b2896f1a0c4918efd119212dc1528ebe920304eca1b48c380823b848ca8edb00823b840fd8eed00e2149c46482a51d7e2126073810c8a4f0b140208ee100863c0408a8d671aca1a1c293950d051606ac149884903be4b9c46d893d12521a3c1b182e7250e490a424c0431e024ccc6b28d67058a1a1c76c95111dea0d7449e45278aea149c162868700823b840218f011ace3594a894575826e3b62026c2c50916010c780804d00a212ec26884ef1e0d149e162807500e601bc3438848879704ec2689514858b4a040218f011202134478383cb058a) (ReplayFast.packedGroup 6 0xf49ba940a80034264162909301363e0407a909b212a0fc40a282af1e7a130c21e800107f642441c683bd0f3a1ccc4114001887a130c01f95dd0032004cabc80771d0a030c069948d00023b8c9389586858b026c7c0803f01ea426c84a83f1028a0abcaee801900260fdcabc80771d0a030c069948d1dc649c403d958b2131026e0a2809b21260fdc268959d0a0d026e0778fbd01ea426c84a83f1028a0abc79e802f2bba037c00c8013004e010c07e909107f61de4abc80771d0a030c03e944f2aa21c44245809b08320eba07ec04301de3ef41f8802f2bba03f4742816100fa033494795ba81fb03bc7de802f2bba03f4a548ee30192513c38d940a855f03d484d8f3d004a049c02b8129026204bc7f78f81212e420c07780f31f7a0b14742816100fa0bec84883a121260e34157909487430fdc2c942fb81e2009c6f18de507f60e84a55849d07661a1417d43a189a65682157cde31bca107cadd87110f1a0e841cf85610ac6122c82081bf0a960abc2698484858b3cf409890971fde015c09380f52136007c00c80252af20fdc1fd9093212242541c680fd2b920b143ca878b074215842b181bd20810b161c69581077e579482e40fd887a426207acf3d003203d407e8131058903f607a801901fa0b1684b943d1fdd03f607a91b901fa3cf406f8013004e098408187270f1e0e8c1e08419086642441f58459074a424c2b0919f058a3fbc09b8143259d0f0679e80fd237203d401382612a2a0e8eaee80df018615ba130c48b092242441fe8433075d03d679e80fd23723a1413080f50746425c0988bf701be040c39395dd0f120f025fbd5dd01be0f7c3c4955087835584a169090874746e4aee80df0032004c01383ff284242441d18f8102520f0403b80c3236a55421d1c3ff2372577406f8019002604ec03b80c3074655441f090930b271344ad043a381de3ef403e801307fe006409d807700ae04bc7f790830b26034cae890951dc612ec2689093071a529207acf3d1bc6379407a8129026204bc7c090972106493ca5540f59d0a1e24742826101fa037c79e91b92bba15bc79e80fd1d0a098407a84192372037caee955107be009c84b91b52b22424207ad1b901be5774aa883df02061c9c38980271bc6379404d807d1f7a03dc07a866d17ee425ca4583a297ef037caee856fab064252130d1b901fa09848208f3d005e577406f8019004e122c2b790970262124484883fd075e106484a80cd07de492438187270e1e040404d82a500f6420c77194871fdd15be24583ff288e3fba2b6c14717ed0e8e84983e3212903f613090411e7a0e8c24580fd01fe3fbc9858e8502c23ef407780f701ea3e042b7856d212e511e2a59445828a14222b6c56f007e122c01795dd004a009c6f18de5092242441d990950ac215b406683ef0cda1c0c3a195652bc54c2e00f801901ae0284a1e909709224c2aa1ec3ff2bd14fce24895bf261710cc84843a387463fba8a4c2f721050e8e79e83a30ef23e040948261208200bcaee8de31bca50f47de80f701ea511474291492b32030c84a93f3212e152c2848507094e56bc252866d2122133c1f4930b21254fce84a80c3025200fc01795dd01be0fbc9248727020a0a7c15294f52105452679e826107461de47c094451d0a04a401f9041005e577406f8025028a050c84b9083054a04143938745288e4fcc82e91492bbe424aa23d5dd012a49241f79094a88b007cae1543d803e0584ae18e848ef300640778fbd02c23fbc74281372af10e8e03783df07f20ffc1fe9093212a425c84881310ade0e8c7c0456f87fe425c09883f921260f7c06f87792ae10e8e01795dd003e03bc7de81611d0a52a40508ee30832511a130cf3d005e577400f801904c23e040778fbd0ade3fbc09b943d288a0e8c0b08e852af2035ca5480a12b9e0fe47718419212a4244849944781924c2aa22c137004e122ca2290910922425c1ff854b0a110e8e79e82611f0250f48dc8fef026e15bcaee80df003e004c1d195512122030c8cf9093212a518c06684192b8150f66f18de5026204bc84b9083287a493e26995d0a37300948dc43a384c23e047f781370ade3cf4aee80df0032378c6f283a3249e424c06180432aa150d6ad48e84a373010c02090932bbe41722b7cde31bca511c84983a3236a4242130cde31bca098484983a3212215bc8dac3e9212915be130909307f20094013856f291646d40359435037606f414b91b8a86b007c00c8013004a378c6f295d125a60abc17d51b580260f048cf456f804a425c2b781ba8b2701acabc8e85083e42522b7c5930ade3cf46f28de304c2424c1d19091025200fc01795dd00260a7c14b949d05961c9ca1a92488b2737946f1826121260e8c84883f91e7a04a401f8115005e577401281bf053e0a5ca4e8727249255bc8da8593259d55be0099435818657848cf540f803e00640098025281d0e8e1fc801f0032004c0128027288a15c424181bf052e1a1ca1a866c84c33cf4094803f005e577406f801f0032004c0128027288e098484b83a321220ff4a2285712b1a122c24181bf053e1a1c08294f10e4e3a149248789819a42521d1c12901be00941c684912292527414f81bf0ac20e8c3bc8788a293037c39087798e5655ba130d4471e7a0ffc8a490910ef209842db47798032004c06180770783)) (q (ReplayFast.packedGroup 6 0x426c1018209017a41048419097054a03f417d810481fb0004079909b03fa4174020800d212602f484b800300ae03ac7c080e71e7a00bc0778fbd00ea577401383c104c256fc3818e8508321c3caeb40f3801a424c001805701d63e040738f3d005e03bc7de800100ea577406f802701fa425c079909104160efc0fb905d00820e8c1e095bf0e06106438795d8877f03cc848820b01fa425c00690930006015c0758f8101ce3cf401780ef1f7a000403a95dd004e41041df83c12b7e10642198e852bae1c443928707047a010484181fb20b90efe0799091041603f484b800300ae03ac7c080e71e7a037c08182fb8e521f2427690990a824252105c0eb1f02039c79e80ef1f7a0004036801f02c20bea079c0f301d63e0407e909701ce3cf4248800300ae00bc00095dd01be07dc10540f381d63e046f2800d212603c46f180f32a1a03f484b80e71e7a124400090410ac60efc0fd9083058e0a945df868317350efe0758f8101fa425c0738f3d0922000c02b802f2bba037c105d05d00820e8c27783a10f8e3b8c1df924881e703f484b80eb1f02039c79e849107361674006909301e6000403a80270416248c32884b91939082e0758f8101ce3cf400081fb03ee420c82082c7054a2e9a07ec00d017a424a001c02701d63e0407980f10006425205ec0eb1f02000403880750b2500360758f81000201c403a80271bc6379400683e507c20f9c84b909121365084ad084d32955003602b80eb1f02039c79e80ef1f7a000400f820b20ba07f484d800d1fde573c84880fd212900360758f8101ce3cf4000820b20ba07ec84181f720820a940218057005e03bc7de80f100e201d4aee80271bc6379411e87210e4e1ca43c9874524921f2484c80bd077a00341c681b5212215841df83b31dc6122c3e184ef024a425c269849c817b0004036801f0872111477187c301790e860758f8101ce3cf407787791f79082e3a6908307423b8c02b80eb1f02039c79e80ef1f7a00041058203208216ac11e877982c21e2a2d5c0010416080c82080eb1f02039c79e874d21060a941d08ee300da007c3e180bd0176189c21c83b900ea009c39087270f261d141de9565071a158484892eb0761082e3a683a11dc60004036801f0f8602f421c81c500ae03ac7c080e71e7a577406f80252136082c2c183c30f2a1e6c39187db0ef2040414f85ab0ac207023bcc0eb1f02039c79e80ef1f7a05843bc8e848e9b0e84771801f000201b43e180bb047e02f421c95dd04020824820909b03421d323e1c0eb1f0205d47f743a1abda010c02b80eb1f02039c79e802f01de3ef4000806d2bba007c1d083c30b06426c10182092082420c1df92490e4e08f404f81611d090e860758f810086015c0738f3d005e57743c983bf0de9015e0758f8101ce3cf40778fbd000201c403680752bba007c02b8053026204bc84b908303f60e84100820920ba424c820909b0b060684ad084bb023a42643e18ee300fe111494d871f07851f0e05e80bb087208fc3a640eb81d6000403a84bb00e21f0c785d5a1212d2fde78585aa92470f54ac783d8902703dca2147c3abb603aa3c7c5ad0f1b180c8b1445980e2248a075cfef212a03ac094812b025a3cf48419097000201d403882f70212567428440ed8c0615e2075c03f000201b4aee80df003e009c22c8f3d01d603b4001878d022e1cc439582c5291a0bec848478d800201b400f80cd013e3a122b7c38d2b691166017803f0002577406f80270ade1d1422c8823058a4924396909107e21c8c84d81fd0406082482e90412106068415281b5020a158424595d48f1752a47424779800201b48a8471380e201b40c9456f8e62208a162c03307d24922157c43907a900060008fee837f0fdc03b40f580fe561a001c3df07e20f8c84d90931bc637941f483ef212206fc84b4001800203b40758019004e378c6f2813d212a000cacc95791d0a03d41f883e907de0f8c84d9091212e424c0dfd421291619b207ac0e91f7a039c7c080d31dc601f401680c3007e577407a90932b0e1c6c383812d000e425a07ac0e91f7a039c7c0802d007e577406f8027000e425c09686f524e21caca058117087212ec1ea40078a96514a001c00300de551400040038006567484b400387be425400080e71f02576c0738f81025a00fcaee80df022e1caca468e852a864272000d095058a3fbc09b8001212e3cf400184912122001c021803d21263b8c1fa80d32b31001e79e80df003e0b140778fbd1fde000484b800309224244ae782af01ea426c1f995dd0ade00bc924872702020a7c01281bb20820a94409908280073fbc2b782c501de3ef407a909b0002425c1f982af1e7a00bcaee80df003e0094001877902c201bc74295c72952573420c8ee3212200f492487030e4e1e2c0df810480070b147f781370ade03d484d8001212e0fcc1578f3d2bba037c00f8019002655440818043007a000c003872721263b8c389878f01a601dc1fa90912b76572c1cf4789ab8a424a2b7d09508b3033406494348783124484883f527e61e2474243bf819242521d2d2490f8e13c21d1c1030f8613ba17dd5cd1d0906fe1d2829f0ac2158c0df9040858b3e0416280f52136000484b82af0e661f2484c84bf212a0fcc2a084f0858b3e040009097055e037caed8116800300047f7409b9dc6) (q (ReplayFast.packedGroup 6 0x1b9aad0c0590f6611baab0c06f259f01cc0c94a85abc22a1457d51df8d7e0d425fbc3f117ed45b61758bcc9a27568468986e32b7d344e1a995a12a06477c24592cf1a262c04ab0821d29960c745e781c103620ccc4f6951922d955861ad8b64a59f0d4c28c848b2ac24b3aafacbc915f6279c686833f18a957ce02583d1005502f619980bcabe307ec0ec55a1a3be1afcaf6835106a65684539959d843a1894af782930642122c0aa92ad274a1944344865b2a1e324c68c959d038a34743098d0f0b3e48748fc8811243e2bf2af7d1b704ce09bc0ff958aabdb1afc37345678bda167ca6b87ed0acd1f9e3f3880cabcf44e4af2c0db0325578e1038288abc309f41398b5eab53204c0ac52cf979a2bfc68889eb067e31628efd5a90dc6477c35f92ceabbf11e428855d9808e01140c552cf86a64b3ca6595d8abbb56f42bb942987f25712967c3532a06180433e855909165614ae095d925f2087417b95cf063a18843c5942904c205ec5e68d1f15fe0ccc13e92ceabb70df484b55d986b62d8aae8ccf9192a14d466f4a8584f22a128efc6e314e91e2e33e86012b8246643c591deab9f00ec10e86ab0bd20e441d7917f2b97012493a55c9875e5716a7e85b50aed50a6ac4942923bd5706ac2807507fa06ec2bc55a9ab5256fe37392092b4156a6ad48a72ab77167490f55b58be608e240ec6a308f22072ad7c57922aa15faad4c6e706a20a4cad495812b4156a61a9814902aa0c4c07695a186b62d82076c2930d0a4ab42ac848b0c4a543c9d2868919265644ace8d190c2633dc2458479080e03b2acec26704de44e406a810f0512081416640ed8d0a0714ace81db005256848aa80ed00e6043cad2c2fd05995686342857d0b3a161c9498510ab3b01c40fd810f059956460dc919504ce5636137958b81aa0a22ac3c0b9031145960db9164aa1f56040aa821d0d56074c05c924f227207e414480db0316543c22955858afe53f40dd55838d1a3272912c6272449560610e83670641173620285cd100249ac3e890dca6234ac423d8537262220faabed4432a6155c604180a2aadf487cab5d23310195596193832912b954c61499530aac31a04a818293063654c6a7a80e922ee505416554f5852652fc0de80710402043c16554c18ca25302a6cc35506ba2fcaa65c21d2381531e30a8279257d529605884528243039c090549d8d1e44fc8c091eb0b8a4992a48c9b9185e025c565548d8072019c01b806505fa0b1aa45d4090591521e015804b23610e560148395236151fea219494a57f072c95f943c994b2fbc4db814f194951a6305833304fa49ca966c33304e6083c966546385d60d5485b545b85d60d6c85b544f8656085495e926324c9511e19586b1105a46041ac868f24ca1714992525784f2495aa21c021004a0562a20c61904f245ac8e25325a64a47aaa1ec59f0ed926ce27289b2a7b7156c9ed53998d564e628a5c6a1229544ae2f7912aa24f17bc893439f87d60e7aa1dc52b29954d162989344a5ab1aac96a52d980964b628abc40522ad46e634791b88e2b0fbc38a46cb864e1b2a2bac07f2b09149e2ba85268233019408c538b81ce4e2aa1cc20928b550d61ff9468a36b0a448da51b18c3a46c2279c3f309e508f6097823c81eb032407a542d8192562aa14c1fd2bcd508e064957ca8430314a14541983d252421d9c13b0765503e084940ea7e7080ca1c539783fa577a9c3c699274920c63098830a6f30ffca45534383fe06f299fc5ef270d208e094882290131a944044807806e201a98fc2050ffd4c5e09e943281170354045404d807a013248bc3f5122d4c2e0689530a3470fec8d152ad8d2e51fa947c3f5263d47261fa91c8a36f00e48db524f8c4e02e413751b986c653648f251b584220d8c18151b18d2e53fa8a5c5572296490a782c32504f23c128b1c33704f24ab4a25512ba67e482a1f2c29707c9449e992920aa1231b1c3764f0b826255aa782c357298e55ca6f2c14f0a1d2efe29c850e921316f428747dba2360c223e9d17d0da11f0e2dc85bf28311e6e1ff85088f2b08143e9478b83fe06ea1d9c4d3024503b61d780ed07651e26341857c8ef3189c05d4767807e04b4383474d83764e5c0de474580ea01bc14447298baa115a38ac541088211ba279c13309e51b6e06c92de8b57177c2f3845a8b274c5c2d644ef835a08921f3c08f011a17a21f2c29500550f0610385b6877f0694a1d42e785220b9c3b38302873f24241cf43a38d564d0a1d0c62506da1b6a17dc295052e492a157c403084509b6986828d26f10996037942284c309b42ef82648417155c3049232824b15742ac83b281fb034c97640f381ae4b7a075cf05225610fc89340bd8362410204dc3e9071a10f4ad2405782525102006c45322de56f48d8861f08ad000e1d795bd07221142000c00100ea01c400684bb1e16003425d805701d63e040738f3d005e03bc7de800100ea57740138003013656fc273909508324fcc74280cd2bae1c4438a87070f66010c23782af2125026e0068789001a12ec02b80eb1f02039c79e802f01de3ef400080752bba009c1ea8439017a026c02b80eb1f02039c79e80df212a42642a083a102061ca43e484f2817b000400684bb01d63e04038909501923fbc77181750249003602b80eb1f02039c79e800101be0034849800301e6) (ReplayFast.packedGroup 6 0x11e435788351066473c3fd82d7255a30543048693270a2a9c16e8b1b0c4a287c370869917f610c491f82e105aa1622218c3b907762f9c05c845285bb0d6ca8742d783a21b5c36a83530ce617bc3578835154e0b5c8e7880b26fe072c60a42d796360db450f42d38d0a0e8a0e8c1d125ba567417585ef296220d43db87fb105a20cc356848b255a0b4c5a48bb315c233bc312821d274a09f430494d70ca218cc674859d2b2215e42be84310a490b4e95682eb23f617bc339869f08f2487416b82dd05a64e1440f8b570b8e47dc0a4851085af11e48fd82e90bde19cc34f86ad09165784312821d23ee482483893a502920c441a886510d121444b2e96050b8e180c38595ef05ae0b34aa48f82abc311e495682eb0f220ba42f786730d3e0a045418b0d16ae0a4cb2e94d7270a2d4c16a86850c0658d41df905ea43b11e495691fb04e209f45418a9315e6189410e91f720e2099cb2e86090d2605242ea8603038a587490e559d847e0a041ad82792bed543e0e5880aa5bb1b5436b836906d60d4c50385ef0ce61abc41a91cf13fe202c9bf92dca0e3189435491f7274a052432d95e083a319cc356848b03a22b849978589106a1fec1a9835b14ba2d24312821d23ee4ab490493a519de0c441a886510d12196c34c86092a1e58146618c7b04ce0eec0e2923e83a319ccb2c86730bde1abc419876308f21a7c95681d1066e0a349c282ab01fe277a0e8c673255a567483885ef0d5e20b48fd88350ff611e4354848b2cb6189410e93a523ee1a2432d81490a2210042e184070bd20744301960504ce071490e8c8903a629a290ed21d247e32141dc8450acb719cc2f786af10721e14541833b04fa0e22838c6730bde1abc41691fb106611e434f965b255a41c4ace828d270a31345ab95f5298b05248fb5071acb619cc2f786af10721e1441691fb0d3e4ab4ace965d20e25312b2ed2ad23f611e424582932cba08748fb81492c0a57d428884071852074c517565da3f62c945ab84052bea082c0a4820d0641567611f827906b60a042c4908515e64da4ace565b8ce659661a9836b0b1227faa62cb812bea05248fb8b0d04f20d6c1c0832314160dac18e4589a65e1624a62565781c60402b25c02f00661262a62c33b2989589e0a783292c8d518e2ab962681db518c07685191a454aae0138029255503b60769463183a31644f583292c9633e2b2ac45f055d1fb633b85f10fda46cab29c6a505224aa434a91888c530e7433b8555080a17c438b87a3100246cc3148422aca30d5c10a8306ac9f306462a89e719ea5936194964b829e58ec3ea926b2c8d5926194809702d5591e1aa93708f4b1e949e1564586520d5c10a9643829e58ec88d8306ac83489c8ad963f8a2258f62e58306ac77053cafa5639803e043ab1bc173032558d6a4182cd073603ec24c563386fe4062812c39d204958c63138450ac5f204c0af562d80e658ae03885b6ac3f47ec28854c182c21262a31c0ed0dc6587ca60834b183634745e5832505ee57e4782946306da2d82b14c32528c5530668e8afd04fa306c10885f3064e0d54954877323021d543bd8235070206bc174962916c218941b686e1069e5302b14d1cf1016072c68c861d0d2e4dfe30791cf0f6e202c9bf921eac4f1a4440f458784921d742c35625a39e1edc124863326ff07149bf56238c3a1a5c2cc562187f60ebab0fc6e314e5587623c84070a21459e2039166ac3709f41c2545fa8be4dc2b0cc41b0c6d5856a4196150af1585e194832712cd58561fe83aeac27192c4005611a9520622b07c0970bfe08e279fc35b0709344e79f8fbf02c23a1a3c5c20504fd03b668980ed0f150e461c88416ac1b04fca194a0d866a2832b05c1631f5158262038512a39718348e555f985d62f2a076c6e301da57e490492daabf31b8cafc80ed24120a04afb560780da4ffa2bbc6850aed57fe32f86e081db122c37183512bfe0c3c1899605255a0a4cb0392db0c4a4e9413582670ca202240765605a55a0a4c14091390c4a4e94a1986512c09581eaff830f2bed56760e5905e81db4654076944302b2076c07481fb059903b60a4815501da5672b02d535059a5644af755ff8dc615341a88293278a4b6c1408ff12bf30dac53953c586d24f12afac4792b7f1014288557d810a02823f6c7ed0c651e2e3c586e6a9eb10349124ff381b202923c5c78b1a261aac24586bf1fe60a0410e85490a321ae435d94f505265804abe831ea9eb44e4a9a8281091645b40898aff29ea42dc6fc90bd1e8a096c24885e921720e441da4ff38d7e122c7f985190d72153457f95bf13ce3434afa8c55067254c411d8025035e52faadfc27d2bfd53d6adf95f89fe71afca4a848b0a321ae42a69605052653d418f8027043a0ed454280011fe60ce44f54ff395de2ad41ce8ff2ac0b57d4afd8aff04fa3fbaafdd5fb2b7f0ce419a8a96a2cb183c319478b9a2656fc3c586e68aef180c2bb91650af1580e0db802a8f171e2c53a55c1ab0a57041d75221804648823c5c54d0f16580454282812bff57fc4f5560186ce532aaffcfef06722bfaafecfef2b9f3e9c0b28e6a8f171534245878b05ee45b47f68a8506ce40023c5c6010cfa1564140821d06ce0c64a8195852b82573c310878aabf726041998968abf30ccc4c055f78a9a3fc2af0c511080217a2adfd1df068e))))) (q (q (q (ReplayFast.packedGroup 6 0x84ae05741a3660e743d2573f814655c4111831e8e73007c035810c8683150485d400f801e1ce40a842a9a2c20d040d882a910654d1e10e9346ae7b11ec29a91e0ae77053c3d8c52b0f615ce62ce876eae6f1afc7ff573582f209a2b99c7b70ee55c7e194971ea7530cac9d45731880a20029d4d15b0dee4ea49324b8b8cd22e2ab65c6732d95597619c965cac2f0cacb0b471581921c522bac0c70ae9454e29691528233017408c42d38ab20b4a2b4c6770ad15b3e34596ceae5f1a6436e51b38cee46cab96c54f29ed5cae8cf8077008a114a136c67504d95ca6b4e80d503150b9614882e51f4959ee34b967a8b931f3c3ea881f24d6172418441a98352077ab93c47908ee331ab35c6012cd55c9604b8ac4a69f01bc9a751838172460ab91d4ab023d5c861cd859d25dd0c0e10a8302a39717c48e5571f864e25a298ec32b263a1acab8ec329065627b2b7dc69b2df55c6e376918ca6e30ca49b8571986520c944bf5717871e0ec2b8ac64924695c4e2318636ae2311a42f88636ae1f17c4559539b8a5a4e6aa8dc12d2a3511962328446a96317eca5847478f921d1ab7ac46916ed4bd697a86d0ad475bd429c96a2a73b5bd429c939cae07189cb81570da4d6211c3ba923108f614dc36885c30a255c2e24084f509b61374328869b2e13472425c5707a6a20412b82c52d24695c062409700a6e3053c9b85703817209a2b80c4f529b55bfe56f814f12c55bf60a795beadf70f4c27156f9a4863452b7bc61717195bd630b85390da15bb630c96ecade70a44b55c3632d554cde99b8774ade31a6c3108598addf059473d56ed8c2e2cca50dca11275e286ab69d2d308225b4c01556eb8d361372b01c20f04ea583aa5fc6852c0508de1078275046d449e305912685531d8c15446af8bde1abaa15c5e30bbe1aacb468699102650aa3bbc293059e03a4a5f4771879a0e623b4c21123710b960e587710ed20b92057c06d015e4bfa185c77706155ba61989070adcf04e4091512b8c1644aa919c21524655b961a391c10bae53b2b71c6192dc320848be92b0adbf1a041a393a0adbb182c95856db87ce057ab09c32d042217ccb0956d98106571ab6bc0b90c4e48942f3826a8e1b1a842ab86110e195b56053826ea467186c2019232a70b101c9c256d3abe65b461d38398ad9f184491f4a4d8a6e2932b66d18b10695b2e19886b29717194c2ac91b705912df65c58b7cad931afc85d4bb9812e3a325c5cbb908be2e2ab63c6990cd95b16365874ead8745c494d5603acd6580ab60c2b30cd95afe37786dca713083c1399388ad7b44fc3a756bb807200dc1674121826a0482b5cc35f2d51452e308914aad6f4bd436655ffabfe0c82911c69b273120162ab861503962012572d223228d2a065408ae504e62d3ab5ad17d2d5d5ace35f90c6ad630ee40e5923ead5f14e495c56ada2ba591a9cad22727295aae3e194469e3314dc78c53418a6e4d0441056a98c3247aab53c60b0bde4c92a5cd4b910595a9619e86b29e671afc79956a3a2fa4782b50c33910795a7e35f8faaad3b062c0c38089017d5a6e5328a590a7228e2b4cd0f721ce12447ab56978bfa0cec992409d80f6031404e569587f61422b49c4dd09b6121c1eb5691a616061290dc6a90c4a486aa26c06f28995a3e1b586dcad1b1a6427047cb829e1f2ab45c36d2ae959a61a39668ad1344e48e3568787ce58bab42c1671cc11d963b2877aad074fdca3b4a8184fa09e4540568185023fbab3fd2c3028a01bc28456498faa1d04b2447cb8f964e9ab3ec145033558ae3cd83ff2c5559ee30e8596acf309e48b243b787f60edab3bc2730d7e423ab3ac6992a2d59ce3db87e2ace319f4b37c6010afd59b613c860f0c6d59ae01d80390afd580eb019614acd30da4a6556678666516ab32c69909b1598e29592b8aa2f1894a8b56619cde404c20f9010acbf155c30984071001597610782732c1d596e04280a2a98320b48fd95f508f220cc3c888350f4653049e15071852219cc838565987e60e92b09d613061158d623c814f0a2158162e4864b060541c623b9070abef153480b55ef86420c741498350abc30d6c4b8559d8c0610daac8c35b169948761ce82aea287189c22b480b843a0d9c18e41d185265602076c0ed0d5a0744373424d808200f412641d181da074490e8355065619cc3598833105a46044058b5b0c4a29b41b686e122861a6423b8cd6a963100c40053858c36200290ec0ed03a20d5490e52dd887a161290ec673065617bc358882d2302202c90e92dd065619cc2f786b1105a15f4419914308ee2d2431286e10d32330a96ec32b0ce617bc358882d0afa46044058b4906da297290ec673065617bc358882d2302202c419869f12e21894148894f06da4ab437089df0d324e1423b89c0a2874ab434f8291270a450c5ab86890c4a1b82838c6952285202e1958fa48e17053cb0e457da30247ec23c814f2c7d10c6024804b0b35074607681d1182e33c423c8af70ce64cbc4f18431105a47ec2fe869f09164ab468a93910aae09b45e3870b06b615f4536470b95ee19cc99789e308624ab49c8869f0bfa11e468a855704da2f1c41691fb091629b439d857d96b608748fb81492c0a58740e98c8c88630dac53642e186b6281216ecb0b04e62a4216bcadf04e62d1a0e8c0ed03a217bc339869f180e) (ReplayFast.packedGroup 6 0x15ea27fc6a315ce13fc29b8a631996274435e8cad188a55c428f85ff012e101433f848113a2246448e815502ae485c2b38ae7067233fc18a83111d2d33fe2b38ae70d5619b434d8cff19fa2d441b392f9068e2eec17b82eb1d2133f61078273100932b6302851b13a22b9c19c8cad0d8e159c37694ed1776546407f8f57061e3d6a35ec4ff14c614dc6658539190234142b385230a42103424091e519fe184434594b913a24fb457344ff8ace457c41f9227029213fc28793a71a0a1014656851b1889159e1ae8d0706b62d4431283530ace2eecb34857b8dde1b7a2b3c91d14c624641ae8d0719ca0d6c5a896752d5608741a98ae7053e0bac17b83512d6a4f140aa8157242e4ab4a358cff0d7a340490d856719fa432c92781d30af60a248d294a4a19733fc6658c81227a14d41dd90caa3e7184c8f956b586ba341c1ad8b510cbe4e92b55c35b16a20d749048d06977f101c5df53e3822254649f1564386d61bb2893c367224d587637695a58d8a19fc28f54ff86d6298a8b1c35b22c55306041802aa73b0524203939ca89f18641af86d0a8931934322863f06565aaaa0bcd0709ce337aa06c1870112062a9d4d71d13220cf460f5391834600e401b82cca51b32f494653858346019c01c803700ca5692996c1b7236e166cbb7859893df09f44f75315a8920e1296ec2112c854afe3779450a4cb193428952338d4a48ca3f7c5f50fde4cf2902d0a90ac6411a07ec17101f9479630f83d32df605ec22d5189967a14ec594517da3f64cb20e4d17d1041071e0e381c8a2570d748af5127a49a2d4286ac36316353c662e597689a17083c17c4a69a38a1b342e2940c889b179c226826e8fcb08549c247bba5e64ae23d2c479073a1262343d0d5209d0e861ce87a50ad1093e3508291231247920d1c1a319e20e84127866f0fc91a062cf8a688743068c3408cf68347068c34086870a41068e12786810d0e19441d081a31972347430587bb19ba1a3429b92b115ca210c62b87b71a16346430f8f1916c20d7c9bf8afc9e331a04a7a8a729a17342c34094d715f91eee6858681034634742f6824f0d0e32e436386e707423c643dd8c57266a34643458a7329ea2d84b3c92032d711eee23c8d0b0d0a1a1c33786550ca20e743dd84e529b613642d6891722393c662ce859f275e34620d1c24f1a1619bc2fa9127267a20b489f81a324ce31441ce94c113c5068e0d183a1266a093c685933d105a44fc78c8a6d1a2a53d434596b916b53c6668587472679068e12791271e32342c99e88350f6e17d41d0853f053e19bc3288cd70346182c52994f516820d7c92b8cd50c3e4dfc56b4f198d1a3c620d1ccd7034630e2893c24f0d0e19bc65a87e586ba44aa1d0c24f1a161a0434383a1049e342c3409127192614e4b5a824f06ba1f92893c5f524564cf46468747905a15f689f9266874332e498a8c5e849f15f41d0824f14761a1c52386810ca25db48c743a1849e29741278687148e1d1c2be83a1140e189434086512eda1b621d0cd0b0bea0e8410789fe8e8f093c3408a728b53481497141a390661e4441a87a30e2e11e42fa869f073a18a42b491b32786126424a81a30b52169c114813103661d1c278457d94ea093e12786811a46449c5b19265183a0cac68592bd105a0d544f58687197615f467c52658d02348c3438cbb1a16195cb009581064633e40a492bd105a47ecb0e95df192a44de2009224a24f093c68f82790d02348c337912706a627acb5288390f0a0cf41c25127849e347c13c823f0d021b9c838c28106b64292127cd0b0d0a1a04343866f0ca241c4127951701da32e465a8b390c1e09e4a278bf106d64ab4a8f941687431a7c2aa9385106a4cf2127cd0b0d0a1a0433786510742463cb4786dd26661b641a985ad0c0e093c6498c8d224e2cc2127c24f226e2d8496d8c1b1a32085495f51378bda449c58d8b570d264ea42cf87f7101e44dc96e8630a24f449ca278c14a24f17b492b881123f250f2127cd1d16b6305c68a869f0bea0cac10a93910396093c93250719a161a04343866f0ca21bbc838918f224e323465a8d1d1a0214ac23c85f529c9449e32883a11a161a0433794511a0a2d443078279282e167c9998cfea0e31bbc678945119c9343e1e794fe9a171a146878d0b067a2762685d0710d0e1a146578d0f0d02194489396cb106a1edcb798cfd0dde342c8bd85ef16a659b42318c8529c6299ab79c6c701da5a3c53351278d0a343c3378d1106ba449c68550719a1e1a143378c11065641c4688868f2de541c63428d0f18221a1c657907113b15b2e687866f0d6541c619583552d9641c44168ccf2302299c7d2967516a55dce8e996a4aee303b4999576f87f2080c2db54e18c3e5382bb6c0ed0ddd16569a5832704e61652687c6850d02343a410c6170a721b223e9c5370fa62082bb5c59f1a1d5da61148428aecf0fdc1ec576584f2472abb1c0db05114816902966caec3101498851578bfe025c8ab575f84fa472abaec5310d1a4512a20c35f28815d6e203861726215d6634185788ec31a3c3b05757a4ce5d5619e93e6aea71bdc35a575185d6458aba7c3d32bb949f60f1927cae9b01ec054574b87f600ec02280d50f295d268598f43092242a2ba3c4050bfe025c21383e9278546a609e91a8ae0f04c40719706ae8b133c22957438046)) (q (ReplayFast.packedGroup 6 0x173c39448af84e609f4457482987fa000a3f8c8290fe220c2664cf03088a449265ad12f225210fc7844c8d9d5e3f6c0b08f6498a301740308506982f187434b8430978f101c9884b5b87ee114257bc279262a59b2536c34314c5278e9748c052eba3022498c5fd1a1524be01c95a292332464298853719c52466664852d198123ae10792688ffb0cec2fe835f27ce5aa23fbc0470096138a3bec8ed11d600aa3b5c6bf0ddd191e2209420837f012c0df45c58c360a441aa8695039632043fb87fd22b61bfc3b58fa523fa47b22caca5d0a5a29d21d9c32d012e4cdc1d9427784ee33c21d9c32d269109de08a89e30a7e09dc68f86ed0a5a171441f8847244e1bdc3c2913d1a3a31440a4814f182e4f5457b8bc706ba0ce48bc427793c6045413b852b0a5232345368cd70c4659d4adb968d16b60d4c60b814f0b2a2bda13bc9e3123209dc60b814f05224dc49b78cb50ee909de1d9827716b60da482c8d150c8e29b21d9c27716b6246408a853f0dde0ecc60b9669178e24bc3be9227298a3142497c9e3066a45e21d9c1150a7e1bbc48c89e3029e31443ea926b26962bda13bc91913c60454498892f0766305c0a783292ca21dd48c092310a061cfc3bd973b0a1e15142a3816902d60e1420283ef0262033413b84708767045429f83b30dde08fc48c89e31a02065ca2b836b15ee0ce4b3b4d0193c629b41b586bf201e0ce457b43b39a02305c1d98a6c9a03278c0a783292ca21dd48c88cb5a4623474628c50f274e101465a851b18a1246648c8355182d24661a9835b16b629b432392ad1a29191eb3a8cd7043a189408a93a51d22323430983bb0c8e432c0e296d490135004a3b4647880e206c9498c808b8b0454296912a87670dac68386dc822b045453642e78c2a246208ac4ff13c60ecc60b8cf1029e0ca408a835905ce1dd49359231108e2b9c66b8cf1029e2efc64685c518a258ec65a97012df1171699a96f885cf0d6418383050b8a193432391eb2c8220fa08ac3b3182e0ca4678814f1a3e045468086992c8e335c3ba926b08f648c441c95bf18a2146468241158766305c678835306da2d6c08a8c5105ce146468e42e786da2d6c0a7880924d620e41948f82822b33c40a7880924d620e43ba9231042a0ca4b2296fd196a191423d8cd70d320a1408a82e70396345499986e31a0b3e0c68e43b399e20ecc1b38d051a3e545c9c3946b1d22335c90486e3191a11ec29a83231a3a47848e98f829a0b0ecc1b38d05234a2f1c363835d05d61b9c17b90c6a34b341468e868f07660d9c67894cb13c60c8c57b835d0bfa3e0c9158835105a32343aa913f03a653d48f5827118a21714b074d0587660d9c4f18d05068e532a682c35d178e0bdc17583352d6642da1d9c3b3234a34745ad924d10861d5428c8c5113c6597457b4cff82925b821d9cb5b1a3e0dac9568d150c2a072c68287d519fe1a641d98cd6a34b278c5ad83650c321a3ca5c913ca28717f41a286b0a27b0cf47c151278dee4df27c1cf830d69432e203973d24da112a834d227177d3e0e2fe8af69d23087434c869703a6493c0fc8e91234a0a22748c25708a50ece68a868916b618541ad81cb1a0a1ff491f8af7050209cc851905f098612f40ef8f83214200941d94d0586b63412683c69919ae4ab468a86df25ca181c3118b5b191a0d6c0e58c810ffa341637f87f915ed33fe67f8c171a031a9468f9575191a1b7495686e101da1b8c68a86070c4a32d468e855716b60cac10a83571a0220d4a58851518a1340610a8d150aae1a9428a8c510bf652c435887730c820c0a67fcd1f2aea323467f8b5b0c3634040a486dd255a03b43718d15196a347467889e3080e0cf4288973d08ea18fc3228cd70d6613d441a96650ff65ac2680c56719fe2d6c95686e11a2a177c0ef81cb06420d6c1498bc705ee41a267fd51714d9339623d91e0999711ecb044cad881a450a640c69123e50b9634982e4981b11e499544b78ab61a6c1e9861f2df619b42cd94ab096d2eee20a80b508b52b9e1ac85370d1a11ec194814f0a265c34b1e4709829e4d3227fcae709fe303468086b784fa0c9c384442b8d6e0c22212c42b0b7a10925a8c55b0ab216ca4e8cd011a0e182c2f784ff181a0d8c34791eb107e1bdc4e884ff296e3032534c3632419298e2f786b0923b48c442287d524d60d64534491986c23e940e592a304911af60d183bf03ae07ec164457b840606f22b3c29904420c8227fc56714c615ec1b384ff2b020a4c17b8bbb05d6087418e96b306a115ee5738b5104e61af448c857b1a0e1864640834712393206683868f0c322b9c2b38d0523d620fc622c6f7102915ee48c8a6309fe0dac6228293068e0c844e88d050bbe298cb468ccb15ce298c672836b102a20b48fd973d190215eca714c4597760bdc531836b15ce2d44139856705d60a04842491996a21af4573827314c613fc2b3891906d60c6c8478293278e4954a2d8bba92331af457382731a0e186448c891da4e62eea48cc4ff05260c6c6838a630d7a2b9c139856722d6449a35ecae70672274227fcce509fe341ca7f86bd1a0a2b9c4e883390ace340413e8919211e0d1c5dd82f705d6421248cc4ff1a0e1af46828567050244e4a3d9669238e2eec17590008d7b274427f8d070d5a5afc2bdcae70bfa0ce4a64869919961ab4b9e8c810c46) (q (ReplayFast.packedGroup 6 0xa9411e81011b2e037c4b58e90817704e46fd80c3019e03240668de91ab234ec6d88c13010205d46eb825701750b465c582d09a2307e412b923685a300bc70d83df027237ec09792490082375c09c8dfb0ab234441688dc9054a213a688c0fb0cd2156c329919505990f7e1ef83ef07c6344470e4af584b20a02577c2a5038237224b5c06502f6047a3c5c2592afd04e609c8db086eb1afc1a741398272050c0ce81e38a9a388a09cc1e31bd234946eb83751c2209042ec85e304ce04e45c5870f01ae034c69d8d590f1601ec04c81611b2e25ac0b78af492d7356470d85d90bc2387c22b844114050dd60a181e31a4a03ec32d85d912d62bbc031805b01ae034c8c88d3b032e05840b38d971c0a153418786d906e92bbe0a18d251bae078c6f481e517160104577802f2c6e064c6cb817702f2361c6ac812926ea15d24b5c14303c637a409c8d2517161c3c6b68d3b01ae37a46eb8e1b0bb217842f1819302f235641348e1f08ae090c220896a9b9f050cb1b4d6d8f160264aa6807b1b2e35640b980d323411e2e2ac855f045a50546e441e39a4a375c5c58aef005e373c6ac931f1a7636c40a18d6d20b21e2c6e4823f03c6377c8e381770a965d346c38e1d1bcf1d9c38d4d6d9b62036c6e782051a4a17642f18d6c9b9f34946eb820527de38441718dcf1b0d377e0a195e49717386c06780c9019a2e2c6f44aef87be2bba09cc1391b0e1cb44118d831c3d2bbe2ac855b1bbd04e6b038aef1c2204e4a918db09bbf4c04a9d4aef86a62bba6e7c1392a69360e25d855b0aba12fc2618e1d2ece386268dc92d1bae304c6d84d11a3aa3862609c2d91c220b7c6c380db2a492e2e6ac8d3b163b02049704af585c6361a577c65b0bb21b841ae8226925745ac92145858b3e09da113c2270dce2bd2113cd11044e2bbc1a38c1c844f16141a982270bc619a42ac855f0632304c554835b163a2e2c0e0892b16e92e2e2ec85e30cd2194c5c582c920b2099a688c3550b0b161457ac5590ab616b46ef492d8ab6157c0fc81da917b22f402485d90bc60d9c93a88bc8b0b161437348bd8cd224b231ac0370abe157404480e9005517e6187834c8b0b360c5778347117a17642f085590ab616b46e78e1716c6344460e8aff1a3609dc2fc92a90d26182413e87731be21fec3db82590b0a18d46b183b9087e115464a4aefa2da379c2ac8aef0ab62bd4113855f038237147c1859f0b5a38026f3d16d0ab2089c2af81c11b8a3e0c13e8de11bce089c8948e009bcf3454af14dd1828a152c8e34d858ab6157c0fe81da9b07089c6e88df91c06360c32982270bb2178c334837306e245b41648b8b20b25cd4a9f4d839ba2089c6fc916d0cd2178c18f8df91b0a156c329939105920b2c9a691951b05375633485590abe194c9a182c89ba70bac6fc4d85808e01246c24dd1abf6194c1138669059215642af8dd100be06f26e8c6690bc622f46e8831f0ab6194c11382c9232a1764b8f8b1d20b254fc134826702f20dca6e8d71f044e19a49c885e31ba22c7418c934d06ed374611386692722194c16580e9242e02242ad82c9232a17642f1905904d1360e9c58d84917b156c2af823f03be22f41b891f31ba924ae17581b11b8922f6a3e823f0ab6374445e81cb1256360c9a683771b5e379ca7d82431aad360e11f82270bc619a419083771ba6378416f8d8302ee36a26e9c55b039609cc57a4dd18ab6157c11f81df1ba209cc57f4d859b0a0b7c6e951f39a36072c5b14227a7ea377c37391f3044e47f62ac855d0a2e14641da51f3a806089c8d793f50dd2377e7258dcfa25209da2c1c5831c9534962ad855f2a15160e6ef85831c5d24b69a69580917b24b40e588bc844f157c2ac941523fa44a41134553a50235a2113cdcf27ea38848f982270aa61b9c9fa89e10d7e382a4f0c3391599154e6e792010dce373a113cdcf2bda373c9fa8e2123e626ec6e68d2523fa382c373855913b617b42ad89e10c12154c28d8969133e273411384052add47ce9fa8dcd0bc619a42ac855f0ca6122c9d38e0b26de47ccb8f8981132254c418f53a789164e846bd84911c821524ab453a185763b629b7c48b27ea19a4329952f1c1658346d18dbb02ca550c6a251fd9b9e1bb429f8114a24b47f46dd4dcfa7ea392c7118dcf0ac644929a6c15502ae485a97dc11325f61454a8a4f839a1a3e0c5e4519782f2465a9a5c3ff2693081c5a853379b5208ac6d652878ab2156c1049286a65753c41d84e079a6e381420f8e06a50f0ff42d94d7da50e35f2972cd2f1b5208b46d252a38486369a928d2511ad14a4e033806304fd49b60f681f11b8549a61cd84b8a3ab156c2ae84d107b144f606d91d49b8337042b18dd6895b12b489e51fdaa2636928f9c9690362276a8f6c0b508ad47967138e19083e34f28eac177033546960fe9236a323196c33386690cc2194c0bb817325ad34562ac855b00de3452894c55b225145e60fc8288a27b0fec0925129a24a167c68d51258ab234426fac62f1be941a66508c630a6a32aa82cc5590abe4d0a1bac5d90bc60dd413480d303253fa66dd955b1b513e0e0d88afa9d2303bcaae4d1f8bb2178c8ea92369a2b01b42d84d0b83465aec9d0478b81b61e2a683d069107d34162f7922a9a033fa473d822d1ff91d463a8875a99e342c482b822d1d5d335e1a8831a8e53) (ReplayFast.packedGroup 6 0x11546a783b503420ff45a88dab1b6a35a409781fd0406369c6d28d67095a468c6db44ad808236a40678d69005e13941f78961171649f21dac55d0ab206841d5c4b32ba906866b9878b1b6a15642ae81a1019a54e469741a19aee344406a878b008a36d40d08dab1b4e12ccaa48f06834336ec1f88da503de369c020803107561c143a581a1040a46ec1fa8db3283208fc13f43ab895a36dc099812d1b5635fc10291bb076a0eacaa443b58ab2157425983b48f1736ec6da83f11ad235e469780cd15d61e2c09781311b565d2c6db478b9aee36946888da7008236ec0f78031007615642ae87030e1e1c8c3c58d932bae360ca18478b9a22369c06a80451d2235fc171878b1b5d2bae6bc8dbb1aee15642ad8fe925ca2bac2c28af09b07122c20c83b49af310cc9eb4d77a0b235ce7f482769a7708248dd4b8b8ab2157c2bd92e4922f001448b91a31715245e00284df2346196c2ec85e10cce15646b989171a7535ce2ec80050cb6178433385590aba14541d883f51a7713642288e2f1c7a390c723843d1a7535b62af855d008a02040158c138cce19a40ba817101f12f162ad8bc52a792e2e5c584fe832b034c32d86670ab645bc26e8175026e065226fd4372a51115626f8455000a156c21c91c90ab2304a6acc65b0cce19a4330865300b6035c96b4d25886651bc1d84c138b5a3bd471c843f1c591eb621c85332d35160e2c1890288ab137c22a46358bb2178422b4455800a029c2ec85e11a3611522b2c4b3262d115622a89ac893311dc24c44df800a137c2b28c130c6902ae23780ab0f59304e2ac855d08660ec403780a48c6b364c01e80a70bb217842ac855d1a5e00b492880c502ca12b46d68db71a3612cc9d091bd1b6a11546d983b52baa36ac21f84191b7604cc31a456589be029c00285d90bc2304c8d18d1b08aa35b469284b3024a55246ac853f15de0f7c2b24d5980de55126a0ce4b1bea38f2692c005014e346c6928d6d0bc2176422a8d411ab135c602e819c9a8300148d18d7302c2350469f8d711a8535ce00291a31aea35e46bb8d71887e34ea63acd411a7e350c2a08c749adb346c8d1865b0cce13626accd3d02c235ca68dc5d90bc2156c68d4d259b36029c6cc843f1a4934ee25e85410ac934966cc85e1000a176422a8d9b2346367c32d86671a4a13646d084bd0ac934962a08da09a37115c8e44c13800a035c21980a489bf304c26f4c69844e196c333855b2392138c65e8c67a51631d2609c0a7000a17642f0855b08ae472460083df87be38d421f8e2a980300148d1855b2392199c32d84d90b422bbc63747ef8ce21fba5c5ce3d1c8e15047214565800a319c8fe856495df2bbc600456598e20cf42b24aef95de12f425f8d8895df38a42618d8e8b4304dc9de45658ab2156c6348c6b18e217d433886b1106a1c5c2b2859f0229137e26f803d014e001432d85d90bc2199c2ac855b1b7235a401784571b6a472406484411b6646b48d18db72a5a136409884bd18ce31a4635855115de34bc0b38dad0d7e31c42fa8671267a20d438b85650b3e168494c4aef8ab21574041843326c657324b7c04701de25ba4b5c0d70329258633385590aba194c1fe932b2ba918d62ac855b191232142cf85a108e115d635f852289bf001407484b3024a01cc08743df888211147134099a84e02620d9d4ef02a500160d9800485a3196c33380470096137a0f1c0452725048660a8bfb07762f9a05dc0e7242d01e6b1c809e8017011431a40059b6202ec70d8e1f000a35c432d85d90bc2199c2ad855d027a067403780d30016356422b8d9708820f5c03c8e1909c6361c2618c668177386c70f80051ae215046d880bb1c3901e670d8e1f000a35c401b85d90bc2011c748816f1ab2115c2208a38801700146b88e1b1c3e00dc0a480bb1c3a048400587c124e21cac1688d87008e039c0f19217010201e4a168d5885a303946c1811683c704f401b804701ce4b4409cc1752b6104860028d71025a04cc6c38dfb10920af415d8dc91c0a048469d816504622582090c0052a8235c205dc5e10ba212a4a4f851f003e10dc9b5809e8017386c70f80051ae20fbc2788d830016039c6c3400b9c3e00146b880370bb217842ad855d0976360c25e8d871c32011c09083dd23da485a002cdb103c602ec6f481391bf60b440028d3b01ae02ec6f481391bf604bc2ad855f032e05cc0bb81791b2e361c6ac8e1f01c6360c08b8731033a1c7403881db0aea375a002c00b000a05846cb8db103660f7c0b9819687bf04e405d8de91bf60b461be8e108367078c6d840bb8272346c6fd400b827237ec0f881ed1bd241646e44005827237ec09780051b0e038405d81011716002a05dc1391bf615642af829f15dd002e01f81391bf604bc0178727249254ec16f8d851bad001670d81391bf604bc017804707be0b4439380bb000a356401e87030e8625ac6e482a5047a04046cb80df001606cc4b78d3b045a346c6f4496f8abe157401a94c092d7386c0028d590bb2178c2ac855f20b237a42bd91b71c42375c134862f048625ba002c2d10e4e011c09c8dfb025e15642af80051b9200e47488d9701c6040414f81c0800b0b44393896b1bd2386c05d83df008e04e46fd812f005e0a9411e81011b2e00140058e910e0600d43a18d3b045a06ca4b5c047027237ec09790591b92)))) (q (q (ReplayFast.packedGroup 6 0x123c47741b1913a24e44938913036208a401b803911fe0ccc43d886501fe3cca489c5550452099c47f88c70cee52341a3832311b208444898479049f1a3c127492792ee248243dc8ff006e00e443d8f2e91df00d401c803b20923a4c116908690f703fc43245f5806e00ec24084f5097108a62fa822904ce1a8401b803b0a2e244c49c8405245a17ec4778aeb120e120427a97010972249c328866f0aae184492384d925c60d4c1dc88350ff62004b67820d038a493c43d4aebaec22776305827690075d8448945f5845217ae28a88e28a873ad488e841f226110761499384845308a42fa82670d8e13fc20e88e30ac200e401d806700d209dc2db86e508d2200c898441d8bea238c13384ff0cfe244c296840504ee182c2349311120e12042a187df0fba489c89f97050c8a4512114c9dd0bea099c36386a1006a00e401d84ff1242238c4bb86830afe1b942f58277113a182c2348eaf20ae445c71d8631083a08a4ab549dd807200ec2ce87898f1224822fac2670d8e146c374826713ba167428d80390f1a13fc49089390ce217d42c28927275e241c8a989128beb146c49c80390f1a248447785f52456244a4eec06700d200e43c685b704ce00dc01a8eb51ed613fc49082770bda182c28d893912262194296816123fd099e133893b13ba31a4575968b10f52bae0328037007601a43288aea93bb2774634c87b006e00eca3595170ca219742a484b893bb00e4634893913ba120448388ef12265cf49188837267a24843c6852293bb31d40328037007601a425c89dd0a0d34461a7948c98eb1944a8b887a98d321ec33f8065006e00ec03496750a0e12e432e951698271d7c9744c018ebe5cf25c5c47b28752bc62f786b495d7197434c850709712b667f182a71ffd2b4e17588c6949f0cacb8c48c3918614324dac39d012e3a22133c93b04ce51ac43d426784ce23fc46c80ed0dde26d448389ddacea21ea4dac977124219dc2aa84772ca62272133c93b0c4a0da410e806500c6019c03492ad2326099c0318067051125de33e966a92c3012402285e70bba09ba48bc3f52e2d1fce0aa829b2b011c169f581a3057d12be35386ab0699127e24f84af0cd90ec61528f54871b17dc3f941e383c6444c21f910e83c71114220910c80a7078c02980c30e0a0e340a183b1006a35b48d043b1aa6a0ec21c6c70503c6030c002839b0cce194c1c684b9028a1d2e2a5819c871b078c02993e10e0a078c002839b0cd215642af86530e964d0c166838d0a32152c2a683510fdf35ac6be8b9a8f1700141cd8d7c871b078c061819d0e96157c029855926861c140f1803501862c7496f838d028a01cc3348653059a196c33386610ab6137496c8aef032e4f1c45e83491ad62e844bb814f16d51d2e02994a907611c160f180530186454409e80c300aa524c1d88ff30a2a0672256c31902bd0ec6aa58d53019237aa1c6cd4d0192366a0f1c053018636d40648d4f0102027a02ac0350abe15740f1405380aa014c06580c5019a030c6da8d8b1aba37ac6888dd9071a0b7c6fe438d9a2237646c59197076101560298055019a36d42a78e3c80ab196c33384dd095a14fc02980cb018a0334002839b0bb217842e884371b6a362c6ae8deb1c6634441c68e3508a201521c6cdd902f20ec202ac05501860e349768d9a895b14fc02980cb018a033402a80050736196c2f086670cd219842e8855b0aba194c1ee92d9086e362c6ae8deb1c6638d425f84ad071a366c00584b92a6e35d2256c5e1244a5132029cd2f00a615346a3438d897e00142ac80e52a36293c1ce8a2680a70e340298d3d1a5634bc32d86670ab6157438284dd095a0fdc1eb874b1a4e031c69a972d1a8d1d2e0258d2f0cb617642f186690abe15740bc8171182602d405c8d3906421b8401592b3044d1c1632d85d90bc219a4330855b0aba194c1ee92d908ae489403a8179246e34e41718d32895b34bc09e80c303390e360298d3d1a5e030c32d8667071a59f426e438d8cb619a4330855b0ca6453c96c40539a5612b46a184c31a520384002838d00a610f469f44ad9a5612b4002838d1a5634fc0648d27001634b40728d43087a014a256c4c31a850ec61718e1280a7014c02a83b1022d11561c683bc87631cc43cb83bc875707d493d41a1936226d41dd89a08177011c05d419587de11bc93c84ec824b017c5a840058342049448b80050cb615342ec85590aba51bc8f186e9032e05e43704125800a115448b81a1032a04942a685590aba349422a8005122e06846ae84ad1a9217642f0855b1a4e05846a68d6108ae30048e4843d1ab504962a691a3095a00ec33385590aba194ca378d1b024a0ec46ad94f10756355c38281370286352c16d8d548e0b35746b1855b033a01b402d80db1a3e354c4ee8d50895b04f42a684b3033a01bc0924195800a15642ae95d5096606521dac0e52a3506560028455122e06840ca91a307fa4d249438d55007617642f189610756355c13591a505b235421d5c54d290205dc0b991911ab235c20cac0052346001448b81a107560ff49a485590b3a196c2ec85e10cce157c4b091af0a9a15ec256936702f205d437084dd032a0ed411344ad800a0ff45a843b588a22bbc6348c75076a37bc1168dca875715642ae83aa876b2b4c3f78ad8834311540028d4f03420ff49a49287000a) (q (ReplayFast.packedGroup 6 0x14644704d5d8be600b401993c30afa1e7a6adc35d2d4535660c7819100ed355e19182329aab00b401993c29aa719341844d5188f2592a6a6c6b523a65cf211bc02d006208da214c4050d6a484c21447a983ba077c03a802907ad02ee34883bb0c2614d4203847b0f52111a008c0110175350e0088e90917b004445e4d3f80224d3269ec011232134e60088d6c837f00440df4d3380225caa696c0112da534ae00892229a530044b6f4d27802257ca2bbc0110aed3496008948685f7004417d43e580220f923cac0110f29347e008933a9a3700449ed4d1180224e62685c01127f531d600892d298d3004496a4c0d80224b5a5f1c01125a10e5e0088396977700448bf4b978022492a208c0110821120e008848295d7004490b4ad38022467a015c011005501de008807694db1aac0ad47d38c321f4a4e8d095212610fc77149b59d4208b482949b386ca43524bbc6a92d8d16a62fd85a8817b0fbc05e493b8d4630320cdc143033524e61498d0a926714d486549318d3e24c22fbc5f72439249e29f928c924316fc78c47d38d1a1f4a3f2c6a30fc90aa633a82a88f7719cc3dd48bb8bda22ea45cc8b9000916ce22f85b292271aac9a347ad8d8e1eb2483c67514d923fe206950691df1b1cbb847a58cee1e92226c62708991dc62fb9740874317dc1d0445587c2115210fc415043d0aae0d182aa80cb0fdc0324487890e1dc2471c0c52e99237e0d1935a8747068c1d142c983460b22167c1a3059d0b2e0d182ca91b305c4a7d48cf865a586a463c6a52c2523160d1953084db1a7c136470d8d161c3245dc60924ad22e607d89b291671a6ca7044658c1a11923bbc1a30eed22be33d93ce914f17cca6946298d4618a2342c6852c2922961ae949c914317c4b2a489f80220ffc1039282913b05bc9c54897834655b2004c12901c2130c004952a817b150405e4337867a0cda24bc67b092d223e04b8e72911b130407548899f3610fc7ce4881809601148178ed7087e40aa43dc34f06a20c44166c1a30599066ea00819a90d7291c27f84e714a51d4e0d184b50ea51c160028d39083e384a24fc4390f5a5a6c2958a60877b050424f8704866f0cdc19d895480131c743cb929b00120ef2430c56309222e5a42fc6ab052653ca42dc06f00da16d2429c0b90c4e0d9c984484d8022189c34d83d30b36460c5dd81d524964b4c08e84e2903f19cc65347018a76292a2dec3e907e244422d9c4030c1a111a11ac5f3041e09d411a45998046009c0af4589a0420df4806441d82fa4c1217fc12d022d087e10f80b701210b96234845f17c50aae1a3917683631dd49359231107214442de86b4822b4dc488d95be817b04c425f84f1252a208a034c3932ba501962688901004e0f6201bc67325e6577a008c065006e00446884067aea6203a032c41d006d018e107832d2c1e1c047d2403b8bce10da01bc037055624ea01bc1b1116600dc01cc27904ed00de01b8011036201940318067050e00e445c893300760bd4175835b210a0dac78288de80770044440803984ee00dca2588390f0a0cdc5698388806f00440d888cf114a23141ad887b15a61624446401588f61442009d09d1d1a08c48234011913a25dc008948d007206c40318067050e22bc49080bd118d004600886bf0029004608a806500c60bfc0ce81b125260d1c0098011114e223c429827302be227a00ac86b266600544bb806700d216ca01ac35505c9005617f8889022a0d1c01a8013002200ec0af85992932147c43582ff03624a4c00a811500ca018c0ce81a312ee00dc01d8069270a19ac25c85072e5e0d4c40f889f115e467444b481f8362213442d885f298e21822ccc2ff10d64e1432f86d8802b06c400a806703ae588a173c21505cd0bfe35f811500ca018c0ce81b12526019c17f89770d5a00d401c803b00d216642d98ad321a63fb47f18e6d200608b42b1881e8b33019c0d8801503ae21ac4bb80690c3a1a5c2db8598913f00dc01a9158911306c410a821111110ec61d890c1054e3d22435c2ab022a21ac0328063033a227c0d888bb11424a4c13983390d7e3fba44fc2ab114204540d8806500c600d401c9293033a3402432c1cb1901078e0f18ef91df610f477b411592ee24840d888b310ca14fc08a851711fe019c0d880630506227413a889f0a32238a44fc035007626d22e6c6a30b99225619387688557225492682ab12ee248444a88430eaa227c46c889d259a231c1a3948c913f09dc44a8279055625dc49081b100c6019c1438039007617b442187b72cf2481441f915b2ae6231c35f948c900705847e142ab855624e23c4c2a7054a3a3a2f5c1a322ed0ec615083b085570aac44a85f50bd64cf401c88e30f1a24822f5c5eb04ee17bc35686c7006a00e440184690dca415c7578789106a1ad4118889c8f1317ac13b880308d21ab436386e50076445c01c90570c1617bc3db86310b3a158c3c448038bd61b1c4e845f5905a44fc92645eb8bd609dc44f85f50cde1aba2fac2770c16200c2fa8906913f20b489f81b1249a22ca44ac1b1116521ee33a88c6903f227c4bb88948b83182c319448f8bfe494a133c27103a508a690192668363099c0d88229055723fc339889d265e20e43c288330ec60cec2fe86a100ca019c17e868f288e0d7446c9697083a17044638ad3051a0aac1c0881f04e2) (ReplayFast.packedGroup 6 0x3247264f199ce6031476a4f0786da062a782c1ff040a0b32780c3ff0a0d3bee13e827914fd3ae62e795c49c8b09f413c8a789c6f068c6cf919b0b69349613c8a769657406c1bf900c96431aa430e83e71a492c7e58f8b2b1641031e0638ed487eb012c1fa80769c630394a8e4e258d52048c36a94aa9c2b08b45764bd5845a2f5204cc0992b5537fea8b80be911709f413c888a9bb709f46cecaed0b3e2bca6c6c241048a3ae2331c5310a5227321b2c3650cc636fa5dec4192bad2e8e5d18bbc8cb3141c28484bb0916015e41193dd00ad176e1fb84d10276141a1b2c66306ca196435485e50bb614fc724854118ce391422b81450dd3034c0ce465986ca1a9c29f86590cc6148c29084191c92122c25d85411c8a13442528e311c4a10f4abb46638d4e14fc35486e88cb3198c32c84dd0a7e4b0c5f5c5e50ba61a9c290852314af12949b543659c6e2fac52b8d9d02ea05e470a85e5244a0d5471b83651b1a1aa433186ab18120b8c16d96fb1bb64da46ff43658d5614b41b18365162d367671b85e50bb6115c5f5cbeb0a5614cc3548cf897d738dc5f58d638a5a31ea5f5ca570d521aac63f8beb1df6358c6ce4efb8d521aac5f5817306aa385252bce370d52198c32c85e50bb614fc52b8f0109ba051477d853f2b613c0629f81372b6238dc35485e50bb614fc77dc4570f5a127c51f4ef98ba2178421b471f887e03d438f84549def06049c54ee39cea05947d842b783460adc3364ed79dae3b8c0f981e520d93b8e76b905b03d2422a76bc1e703ea07c48324e93a70200aa748c67d0c0250a49774e8195623134a878b249cff09dc23484631851395604b93c2917b117c45e4e4ba7e225cc19389549c87058c0b28e549c7b4abc78f4009888a002271dc3e3087a002271cc1e503e23de24daccb5088210f4780401380263a044da480390063a3240ec677103938d629689bc9c5f17f4107869f080e186c71788010fa220d48f0863f265d38be324863d29c92506af0829306aa250432f835d2a2e2642716c5ad07f24724ae24e2b871e46fa0c1c123030525061aa8293128138a613e8a7a917b108c4214631917a244a211c5f10f6e1e8c21197210c61389e0d196c09c471afc7db4e218d4611a42028637101e489cb8a82f89c3f04c40998f1c811b0224046826a9c3b10cca174e1b8ae246da412c1450a0118ee19e917d105a18ea192c357064a20920d6c1ad0bd1386622f91569243334419f8c3c8fd714dc8a34425873a1fac3a7879f23661094490862f2b690a76010829c9c2f06ac0ed48c3829e230a709c14f14392b463638e0515a138460d5859a95a32b4456e49bf937e14dc4e24e059c0a14b42988ace9c0b2b8c2948ada8fb7279c67a87db19b530265ff8529181134cea528d329c0705847904a6581aa01da526ca57149a2992700c60b2ded37f6a7c818d030e034c03b41ad835a089414ec01f0539231e3ee85448c57025c2f98211080a58ec0a787d10faa1e8c3aa926b084e583c31588c69bf719dc8ba95f48f5b14fc3d64df9902619b4994815e9783497c28f4b2d8c1e18343048b2c975b059c7934ad18a6e2b425d1cba30a5a14c45d04ba3975a14dc5d14bbd977a2edc2948baa94b319dc33d8bc0949b293452c49a38a6e14e44d14b4f9ce2403c0b38f2096572d3c22f8b2a939f11a422e89aa9333273c4cc845f134d37d68718f53092243d26f7c65f063137ae1188bd58ac62bb25e8c4bf1b310b9617293b918150b961728bd508c62f426f4cfc31fb618bc7f045cd865a173252bcde914c214a452b4de98a6214b45254ddf8bae173cae54dd9806600c40168e7e997b053cb704c67997a319a6ebc4a5076d28de8008fe7054a3c8235ac14f0d691eb63d6852d146d339eaca959902bd319e633892719cd173610885ff0b99354e8ad9227029e379428685cb1aa5372e19a92729b9311a48b44db3852a06f26d8d6ad24cd300629a8463180136be14d81550635369e07481588fc3059c73646398be211a431c47918f221f826d0c6bb21e535de305821104fa0d6419386cb1aee506c4069618914b0d74347832b05221f0e45287c3105a52ca6cfc20304120b325aac5ff23b11846308860b16a9366e01680cb2491366609684f1252a0bfa6cbc35d228244aa217c5d50bba10bc04295c682a703940a94d8f84fa09cc59146b59af214b4993463b8d6a1acc2dc863b2475362e2968d790d9a471491893ba9b130dac9b24d8786523e926c2c187282606126c1c1ff059135e6296884522bd0c1632683049aef0844305827d2d8a56d2531c40529ce4b8a181c2150656183c13c85ef2c4a1dcc41a83030c82298a6bac14f1ae70ca4b4f4d6d86ae0cac6aa4d678656594493581b1107218fc3594d63829e26ba6aed1712b5520961c2929d1049355e33f84b88b2316448ca47dba5d2053c3ed4d558bde09e437e86b49aa309d48b2491f8d465cc2488c0a3014a007c9d848fd8bde4f9cbae42378be608da470c5fb1aa9226e29a923a8b530cac1ac91eb107e456c37b86b30c8244ea214c45f0b510e861d0891110c610a4470889b0a2a23f244dc6731aa21e4441993ac885317ec19e802d006610a448843a1926e0e8428b88fc874324dc44d8911005a00c40198d5d01da09dc13e85f30a3223841d093c3123e1e9c8c687571aad357613b89111aba))) (q (ReplayFast.packedGroup 6 0x2cae7cf907f05be4332150c2a120812bae1f282ce950f1a0481d4a679cfe40ca14cc157053200aa3c7c3ff1efa16d4101878e854718bc88b42a185463cec1508f2c94af4a8c6a74a3782c2058c750494d9f463e143178f9e928b18bc8854943a7e20ce454345dd8bba173c52b49239f2e3dfc16c8f8a8b632cac7fe454f9d1a3ad43178eae8a033d0c7b5862f1ec902ee4a289431292251c05d894c85a70d441a782d307460a4c2ad8d411b3e16c2277d5ef069d0ace8ce8ffc8387129c24d84a51df219b20d3c2b3264105060d386230a9e070c0a084ef0a01153e25481c284cb0e8c83641c38386152424241c38386153c0d385490dde19fc0ad922128860994a3c9459094a1afc35d920911be4c1c0eb958508a6370c33c83f70d2e248a4a8c159172e299a2a7c1a70a3a443c0e190d30d7e38f44a74437886e148a0e1c1c315d50a9e7f78e6b02ce3c6a0e1c4a9034e0a9c2a7851d091640a42538549094a396c37786bf0d76378ca3c8f1928b228dc1fb895116b605fc05c92ad03ba3a44a1a81c296b7188c35483e72052370c0c58697208928de0d382a72052153c2a486ef28f2516428e8de31e321afc2528e5b094e122c229817f01724ab40ee94351f62070e76b8db3038628da153c2a7034e1476a54862308ae51cc20a80a28a0315242808b5b081a1472153c2a715d713bc2a4852089df1b8c24242a78a9212a40d3947928b21bbc33f8de30a9e126c25290e30d7638f4a9f84ef0276389478092ad054e4bbc76d44efaa7e188c3548185030e011405c86d506d651b433684ef05f6392c7f744ef830a011405a8aeb0cda13bc2f441a78a92069c242403b8bae00ea0d3c549034d39ce149973e8aeb367c2da41a7834e099484480a4834f39cc25490e32226187434b93190ab6069c869857503461aa42a4849b0a0e1bbc6f183a3028e3c4c80e51138a9251e4a2c876b094a51e42ba81a31b663ec437741a78a92422425481a6a22350340af8186834f15240d34b21841251620d3c76b0aea51c4a3c81a30dde378c25286bb28b20b1c16588df1b66407432f8669034e0a5c7d885992a2e2c822bace730ae9443e2a486ee927f0d44904893e8aeb15242ba4943928a117c4a14575a8f24b042ba94711bc639fc805510d844602fa80ece3d203940661be8fee9b6736cc165497f866e259c199897e9e533ca480c4e93aa0636bc7494db39b660b1a860c30f069d422e140900aa08b1aa440990c12d0d2bae334866715d540fe1f282ca9ff754240c34a3997e258a45cd42a7a9ba41147fd42a3a0820a9c151903e945703b44dc4a25944a28ac22f8a38a04739bc735837f1cd93e0e0a094329ef701d47bd4e89806600b47444f7d87fe16d47bdc0710a093aaea2693c70a093aa67548eab207e07bc8454f138d765a1a739c5492111390e79181671ce538f671e8e432d0a3c4a7bac329067a288251bcf8320463df47868f7b1eea00fc07092490e4e041416d8a36a1c715243b550d5a4a234ba5ddcbbb06993e261de82b520d924fe49f897092a315742ad85e11f1124fe4a89751127d153e2a79470a1a7153c0cb501d9326402a802d005203a0de48094e1783f2385a865ce7302ca3eba862c813061e5b6a860c36b02b1424e04180e902bd422628d86eea10f4fdc1634f299fde18bc8094e7986d6062a4ccd0191e52059c73c49939332273c23189929f6b3ca473c81611f690f6e1fb83daa0ef0584739506d82824bda835d3c7289a141a033c0670c6d4196ad3818aa0b718941345041a082420c1528f3ca0af0d6c8424b1f84f22c7a828c37921110c9613c83249e8f00ac24183989e2f59cc31b4ad995b23c5c78e82a11e3d3cc67988f471ea20a9482850298276569a76ad02f1daa11148144f319e8e0a8c1508f30a09b17bc2f9970ea0975dac68c5049a3de2c327a3d04b1e8e0a9c85d504783fe56341404fdb87fe48627d8d2ef07fe408272dc02f006600b472d4f27837650fc7d845a78b4e16f489183e122293c367938f0d02563c72515ca2514553e6e5be84632de9378e89c8de29f2b07840ee8ed69f130f64a6a4ea99d563e6a744cea91d113db6020803f1ed93c6678c80cf1fb5378e132925d0a0d0c5618a866c9b87114c1fb90029a6b44949728aec9a13001469a8de31be237ac6e14a678112115a340c68114cd16f61f185bc8b4f169c2d18d089efb3df48628f9505be41da7bed0471f120b647be504785b60b8c8354aeb81f22baa6ffc55d2555034606880811bfe507a7bacf6f0c5e3dd2760c03f1d81411631796331ef527be13c89ee835706ac01550218b6a16b4101966ea0173fd4802837f2025400e3118fe988ae114c20983d89ef300fc7bc4fe7a55a189497f4f839f063c8a12ec25d05013f96adb8699255a47242714fe38d521b547f0c30d0cd9031e06780c69d5707cc0f581f11f3a4132754ceab0c5e3aa27cdcf9d1f353f6e0658e729f63157c3364f9d83c2541476b4f9b83da07d48224f839e3618bc7944f7b9fda18bc8054f79808601047bd4ec1808200f47604f55809207e403b4e67a79a399a56ccad905460a947f24f4987ea06e448b4f33825e04c48674f2f819a39ea73fce7f09fd3c9e09781291ee129960228a649dcf03140668ee69e4307fc10282c69e3339ac0668ff49c9b393478c4a2588d2118c5124e4d819a) (q (ReplayFast.packedGroup 6 0xb4c1f6c5ad0c0602ea15cc2a307fe514c15682b9094e120425283ed27ae148c7be86a70d8619b4101857f0b6e01b405243ed894a120425383ff0a3610d416980ba85730ffc9a7879b0a3e01c409d84350b6a14843538f9d0c42187cb4842ad85460ffca2982ad057213e41f0cfb71e563ddc95b865885730ab415183ff28a61e6c0a3812709763ff4795900d1cf63ddc41181f1007e0fb43988d9b08ce40ca156c2a307fe514c269813b0bb61e6c4d3848b055a3ff47db902d1e56403473d9027256e038c021812f03e2032c1f09550855b12ac2b682b9055a520c2e993b28407080c0d343ed89763c647958e7b1f6e41dc7bb42c594da56a2151c94909523ebc15190e30a020acc0b7817702ea3d84a2a8de92e5e312c1f6854e85473ebc4a490e3129a439424584a90a0204a407084bb10461cb43918105053e1cac39884f909ee196401f802f094a153c15981611bd205c47738ea9058a0a8a7d7d0e320fd252628f910b21c64314aac85010276269c625854f2932479c4a482b302de05dc0ba8de91ec20fb24a4d0c509a604ec4d3949921c6479c2a795590a02312c2669113094e3ebc6f481611291444e9a7967d0565443e0b08de8a217515487182b2a18b438c86290e5a8aa0aca869d4a925be0632862d0e3129a00fc25d854f005a431424584a50952140409488231d3e0a8c39687310e561c8c80e829f058a3aa60f092c11d510b1616286f4a18b438c9a792c3056541fe0cb82b2934f1294b4a43ed82c2269a162c2c507da44c283bc82324fe575a836c40d29a9199694b8452835b19940d6506b84f20b9a574c0d72cf91eb633c85ad03fa49021decae90779127e24f969b0f5a28fa69ec1791a79416e09f92fa95d3195c574429982aa0a625f5c54b17d54106351965e811f023c0af4d518be635426bbc5f11aed1c0629c8700a0770cd49e8501d8252526a217c5e5085d103e20796d0a01304dc89e4d43808a350a243c413090d33f63079624990700bcb834c4786b633f24a5cc8308be311a4a4c94912a614b44a54945928a4412512ca2520653ebe4e2815a9f47114c788845700960bea7cec085013d3e268169577204d3dfe0c595d901de00aa7bec4d303093dee4d3912e9ed74ccc8f385cf01753d9622984d103093d8622984d103193c8e2ef845685a71a6c1694d5d9aba208a788c4530c6a132a755c6990dd93aa67ce8ea893a7134c0c549c58d564e7a4d7c6ab062234fc336409d90461cb4398870f0e3a027413a88e2934f269c4e289af0a5a26924e2c52b0a6627324d3c9d3134e14e44e24e83a18a18841b84e358b123ff2151d11d054642a20a9c07f02a538161218e8299933d747b08f691e22130c22a4cb587460d3a625d12f28ba42d2574c6650cd23e22568c2db2211280e88490d106fa42d24d9cad11c0a2ba21b0c9b314060d8460e4a0393662d8a4e1cbd915621da462c49bda0120dfc80b49a39386268c4d2853b1379270e4e189cd0a6a26ba4dfd5d1137e14e429b8c6e937f31ec29d8cc28cc709e413e8a7c8937126c4e986631385126e4df86631c6906ae025958f079e06aa1edd4b50c6d0d2e2348a768283554c62540a181420d2c050814126663df41598f65014312a405040bb87fe57142d640a182820f6c65a813b0176048c00f849b01b2280c050449b828202ec1ed93330276048c00f849b02823c8c1594cb5a8d64db2501d06b0a2a3aaa3c7c3ff2331126e3c7885b01410f6e05d814126660f6ca548dc287b702ec24d941f02824ccc1ed893f147526d64da8a0304f23ff24dac9b5206524fe4da8cc91969126e0a0946b09360a0449f449b828e126c17e8f7b0a2a51e249fc1411e4616c405d849b02823c8c49f834f0a361464242493fa8d60dac49f8e789e47389405d4f018192033c775449b81764f5c24d80bb1c6f55c40c24e258a96515249fd59f2615126e9f080bb89360d2c05d8e25127e0504999878f150f4a7c5434e25927e152c9b0493f828251ac140849b9e02050499980bb0f1e0aca060c34f1c7902ee0a09333018202ecacf8af51b850d2e7bd9563051102ee0a093331e020d2c272849b02b602ea24dc1410182491414040bba56a02ea060cf0102824ccc49f80c1231e197c32e8f2307fe3df4a1c8e370a2e0d442d840c186963c0424d893f02824ccc7918f7d10b650e428b80c1248a0d3c2d8493f82824ccca1a82b2893705049998f0106963c8c1ff94351efa16d42d681fd0a2e126c25284a729fa173c2eb86d90dbe416c32f835306de38dc49f83511c493a7e06580cd21611b7674f86dc9dcf032c773434b82824ccca35834b1efa3aac159834b1ecb152c2424f2382823c04159434b86963c040a093331e463c040a0946b05020aca791c3ff233250e42d84eb985ee0a042d8434b82824ccc75c918f2b3e194432f865d06d63c8c25283ff20420d2a791ceb902824cccacf8f6506d651ac1a785171e450d2e71b834a9ecb05e46e14eb9828251ac9998f011d72145ca1a8f23a0d60aca75ccf2302823c042529029094e3ae41a793330b5a51ac1b5972905653ae6a35933321825a7436f806f1d713c8e78081411d6a3c8c1a74f2d9db640ea791c1410a2e299a789c36b06913c062a594709d6b0dacb478e9f8dbe197c9da4e6ba1ca107c74f4e2593de0a9a6f1cfaf20ee3c8a5adc2052581) (ReplayFast.packedGroup 6 0x226e346861711350c0e1ab8302921318543a848118a6a459a358c8112cf110aebb9842a860b0c14b1f442b829e242421543ad8c060eb22e3c2eb22c510ae358882d23f6053c287850d0b961934215434386ae3552136c67506861ac4136882d0b8e587a727c293068e5804b9f82811d093926baf8817241d389e20391e92e79385e04b8eb30d7e3a721d6c3ad0d065612055c0c9015524ee420883f272a24ea318c40d0c61385687b8f93097e43e23a8d65d0ea24e222e4c6a50b91332e0a78cca9c0b11ecb7e4e03a2ba589a640c1c5190137ae23d81149ba31f5493596269b971fcc0864dbfa2de00ea132c6ab04c9366e35f8e3c9b1b09e46e54d5b86b23afc8e24d2da89e5af4b2e4d1586b25a8a681cfad1c0639c2664cf1d1cda05847d44cb58d7e2fae80b8bad1ced2eee8328188848f0914123906295eb39ac87846878d0e423a543cfc91e9a058474b4a6d9f2e431c16f907a94cf3a3c7a281611f8929962f793e6928b25148524a258a02443c2a744ab8956344a4e7c6530cce49a400249bd800a0e6c77c49b5a12a435c1be90ba933719a482c82ce8f1339643c48e7c93272e6c2738ba686f3405480f8379200d25264a490368d0f1a1c8278e151d2d25d6881905521ae3a8c6f590fc92974264777824320e5252681c85412065040609881008ba7174c80790191ffd054e0a994ef2815026603d80988dcb1b9487c492981d200aa43dc0e12a35216e27389c0909704b40998f709057101ca75456d932615b2401c2c509f11eb65cf84e717551e5659c84e716811e4e0ea82688f1f182c572478d92ba25d4a3489b68e5b5ae458b4727986a35dc56747238c165b82386d4171942139c65d45f9858a340a24cd31b0931176e4de8ff88ba7174c1bd83791fd9174e800837f1fe1169e7e98f5902c23a922c6d4a90146021c22b458b9fbe3acc0b08f688adb273c4cd44f998aa117464844af9d5a3d8c0b08fd8895712ac2578241048a393a257ce051ca112ae2558161095e09041228eca895f3b341218fba8957363479c82431d75129eba28f10893f006400b815921aa212a233c0450096114a227cb9708ad11361b5972e87db1a3c6ad43e183160c3c0c24311a4521acc41691fb05a744fc415425985d6365a06ecd5306b20372129c7cd2255070e9268b46834f0d641af8b1881bb20fc6c540d584221c32045c0dd011653dc06a81a7086a13dc35f828120b2196c334917b28a60d24a3d82cc834f176437791e681ab1bb46de408b81ba53dc04584ab0a363fcc35f86a709ee120433f86c3094a069c0e193af09524bbc8198f2f1cb613e4245843909760f8431382d3008a035412c825304ae299405c80b7089e1e5482381e10b4e0c440ac91dd01be3c347bc92490dea1c9c3c98cc9020a399c813841f1f110b4e22984cf05a50f8614080dc86234ad479642d38c4e3c442298fa308ae0f4c70b8349061a11320e1c08b0956037428d86bf1ba2299a0d3c2070f1e0f0434d857f034e19b2045c0dd095613e427b82d314ca07fc02280d50f2a022cacd887a81170374169808b0502094c277408b81161bbc91c80dd0386501c169c08b09561bbc06e81c308ce114c1e9878f150e148a15cc3cd0055070e04580dd29ee070c15c86648387037404582b901ba53dc04590c11ec9022e04580dd29ee1bbc0e182d3061e469c8f3837285a75cbc24f90388387148c04580dd29ee148437784f909ee070c06c87ff05023d5410396f1150d070e16991e709f213dc25484a707da0f82045c0dd0a4213e427b81c3008a0354532879503fe022c1a7887b02aa5092045c0dd0386022c57a84ee838703742b685210a461b6ca7b84810386068c86089d3138a0d3a0e1c4af069a17e418889d3038515b606e94f70a4212047be8cb501ba53dc0c48f7d0a42120425384af1fc20d32255c43501b9119e0a2882e886b44e49a7925d0a110fb626984672e450b16162894b08c630b2189c2e719150b4ea4c84a50a41096e2f7920715e10946128825b0bd10ae605c828080cf17bc03342a38cfe142206ed0e301ba350406e89291a2a06746de40dd8572129424084a701ba05141519455033a01b45f5885b0cf21a6c33682d30a461b0c0d3857e85a7129c5f5866d00b6129428d85dd0076180c3c685e91c4e2eea162c4691295051e0a38fc08573037415181450f350ab67ad8ea702c23f52101c8031e85051e74581611e8103768718203054603740a384a7094a55c4156869b07d90ab610180dd028e120425389c5010636fcb174147a69e4b7a06ec20305460ffca298147094e129406e83ff204250e47ed887a81bb051c25382a3094a3dac27c848104060ffc34d89c5055a148c35386c310265a1c0af862101120374aca820906e238d2156c51b069d051e28f8203055a29b415183ff0f3601c42da869b0276051cb1586030a421b0416283e70b1a3faa156c51f05460ffc3cd80710b6a4ccc34d813b00ba58ac9a782030c06148435386c110260ab4301940d02be34b418991ab29465a72156c69b061e3a0a101d0e305460ab416984a50902129c1ff82b9086a148c35386c3204215fc34d82030cd910d63d68a2485a70ab42528481094e0a8c1ff945305a50ab628f82a307fe1e6c03885b5055a0ae4a54934f086a14843538f9d0b16188430f89b488cf127c72442d38a36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xca40a785af04ee0c1c3b98775239e48c47028e8080c71b8c28c946b188209dc5a48ae128da018a3b3c27d0e9f0844b07874f23f6460486e46438c8613fc03487670f9a593428c8c588f9b13fc03486430a2e32ea2e6c83f24cd06ae20285cd065a06aa321c4ff00d21d9c13b860b197a190c56b476784ee14643b34793867e33aa3b3cc4119f217166bb8ae088c301a427f84610b8a1b8c9998c1528d6301c5f38bfb2e7a1f443fd886516351b2642192668b8b11842e28be518322fe430b868d0a761b2441f922719ca30122e2c46117ce301c60e84070c1a4c445fd446180d213fc23085170b8a09da385d4cf2cb91716371933328d61d9c2e2870b0f9a330a2e2c5c519660e840548c9c8b8b2cd464c85c519451d9e371933328d60ca45988727a0d63222230c06909fe229423085190e4e23bc65d472798e631fc5628c2d029e59247024641a0d232ac6508acd186611ec70c446184ee1e4c230889b0a32182c393864108f23452230c7930c1622dc90a83590ece11823c9c60b0f2631ba477ccf90e17374438548b78c2e22da467c6170ecd12661ce84990bed22de3b38c988c570cb431548a580d2145c27f4767829e101c29c8766913714ec90a883f108e489c3c28ccb06b2233c5704793997a182c55d8643865a08441ac941d119d19063218cc31872173456b45e588be108a2e4c32906b24e32262c0ed196d11864238785119e2b1a225cac12cba30a2105d5bb253d06ae31e85c882bb14dc572406980d2082c60d40b18d1a14dc97a40698416118427f815d0d8e01a4a3594f5016233740769411195230c408ac14f022902c6a8b865106da4ab405c946b1b861534225406989fe05741058069065217943164069841611840ae84ff01620ca40d581910a2a01a40bc83c98a9a567a034c6230d52115c3948453200618d4034957d22de51349788465069e2bd484d8d8f156506ae0ae820b08c213fc28a8355098a02840588329091606ac9eb834f201e05fc0c08e3d09664b6c1409095212e3e0484c8fbd214e38c20d5c3290c46115c229900300d201cca268bbb06a613141a78f2881634ccc2a685150c464ab460b86970ab60ca43548793016a02c49eb817f069e38f425a84a32386466c0d58e11236106ae71e83c9079e06ac1f28d3b0c81131666c8cf3098a314a3c9c62308ae105439492ad069e1e4c0c295090fcb147471e47938d2e156c82281a305ee1906afc8ffe8c5b2d8413b906b1a3117964778cb88437086c3c9415d84160572264d0f721be43cc1f792c902e63bc40558fce88cb412c68e406588a601940c2415d9a4633dc194814f02b9112e05c92250c6a114c225916f0cba12e4a84818501d2023a08ac3550229112e31380b9244a1ca42f296870bca189ca7a80b9030a5424a56806b069e55f471e415d82ba3372105c4ff08c2112c232820b28e61454363827717e202843f2420b88ca188c264836d255a0cf460a80b90d3e09dc5fd8bd9180e17bc578847b080a20b410591fb041a56fc135924f029207e40ed9587031a00940c781228993119419e827717b22c6c9df88350eaa580c553446588ca53d4264846528e6029ca7a862d0c811f96bb692c92b3d1906198827714ca0d5459c82150c1e09e49528fa48c5b1454232c62d066209dc578882d23f646043208e0508c91906b138c408993132413b44c5829e37aa0aec36302b9112e27f86410896336c60c835514ca32dc67a814f08f6045428a8c548897190460e8641275211842f7844b098a331a225c7e529ea112c9df882d2302589c67c444b8896310a3f2c7e508962d32320c831114a2fe41ae8c05067a14dc32048318bde5d5a408c68d06ba47c2339c67317e118ee346853708f618ea396c72d2d722c52396c68d25621cb23f2c331042a0d5c3f2834319e91f96198847b029e06c418347cd96921714677426f8776155c23d91e11266389c3e880a7041a1fec640826e8ecf0ca448e92651ab5094e19e82528c9751241ac81b1199a474c18245c98c92190c32585c90a211a4619e83108c831f3441d44618c82118460d8691191e33645f08cf28d231a441b692ad19ba324c49b8cf701523462348ccdd0ece1a445a58b33116e02a45ac469186ae1a423b3d2ad06a61a445a58be116651a461948215192633dc23d814f102111862308bfb0c5b09dc2f784c519851326198834316811316b13926326b9118623082770bde0cf45f38d4d180d118613b85ef066211846a68af1105a4604232d2a915c111861988c7b089711ec0a781b12c4d086653483292d5902a61dd86130d22155c23d8535080e39443e887cf0f561fec3de844b088e119441884c5099218b423085a50ece1f94820871b043202a2368d0eb21d212fc7c64641913619045ff8cc719c20cc466d8d552302589a320c641198a31f4638861717fa0d8c3478e030da119063208cc117f231b419883108c8317bc3208bf524562f7a320c3310c820c446614641866231941b1868f029e190244dc89b15ce325c60f8cfb17c337447284ae7a752325413b85ef1a9a33e2532c3552dd1226e44d8c1b065231f448e8ae719ed226e532889b0bde182cbaa92b1242a2f8244dcbe5180a0cf444d4a6586b20cc4346938f14ca31e430b85a894cb29948f846418bde182c8f89325107e190471f4e518a6a332a6aac82d15e1) (ReplayFast.packedGroup 6 0x17d631d85f488e70d9c05c81d308e6214a2fac5f50f9a2b522fac33d0bea2bc20e1cb47167a52f48e8868d23e2070a2e3d4e70ecd11ce89c81f92ec62eea1d6c3ad00c6171c3738cdd05ee57e4868853719e62ed4305861b08e5171e1d68d2288ef0bac19a84768b770bac23bc27906b6072c1c08765254d0eb623b833d0d1e171c31d83ad0c7a16ec5d2463da6fa20b489f8637a4ce09da30dc35d06ce431a2e3cbb3067a19d42e3868f06ba5a9c66045c784ee1a3433a833d0b770d74b5344778dce0cf417b916d06a2430a1d6c675174d0aa656794691741019e5d585c7168900de03184ff006e0dac9568067055251ac66e92db05020eb46798c8f16ba14d4225c35b21450eb667b8c931a322bf45b086a3080e17cc62342a98d8e33dc66e827719262bf4076847b0a6a386465c82338a2a315a033c03709fe018c1b592ad046651ac3f9920923ee0c8c0a4815705520eb42258c6f04ee33544858ad715e2183413e883500ce1edc22f94d7243e30e423b8cce875b09dc3638c7b15c203b413e8ca70c1a0c8c033845f0a2a3102154c063006e08cc1a8920884671a7c01b84ff00c60dac95682330552362436e83230292112c1d68b3f18da334c56a84070bfa311a225c2770bde0e846a688f1012a2b02154c36b255a0aa413b83ad98de101c2f7869f1682335456b833d15e2155cb6642a986d64ab413b86c7165a17bc19e80ed15e2353462f88351662322456087550f6e487ca6b844b0b3a4a7c6424233998631ec1b592ad169233bc57088650eba1cb20f7d0292ac65a7201bc0371a46018c0f7803704660aa4149958102920eb444d8c70875b07bc0318233006e0aa41499581029231f423d882b0526207a154c03718fa0aa41368ba8855308cc01b8c7d00c607bc27f975b0d1a11ec5c88c8f0c165b74b70931102921014ac08c2b051624ec28a8c6083df00dc11986e709fe07bc64b8d2116ca186c67086a304f22c0414085f3041e37cc71341efadda31f40f78c71168633641af8279238a210c41f87b7244e472cb578c3b0a2a327a0f7d6ed178e07ba136c33504b107be3f58ac2806f08cc03184ff0c7a09b415481ef05265604b00832318e62b6c66d8149080e17f401b8ca10c1a09f4033845f0a2a30f20f7c2932b020524b00832303de5cf491888372c020c8c11ccaf10de22bea0f7c8f711f22b1464880958bfa11ec13e86f1106a20b441b88390eaa1edc8fd873f0f0a0054adf85cb0b86229c11c921f0c6e07bc04a83f12b4205a40978388855318ec3488c6e84db018c31e8367043a08cc32795ef06a20cdc0a492f92a060a2c1368bab18e62b6c20385fd22c20bac01b8835055232843d18cd1075a30f49078cda84db4be414586a308f609b4b9e9231106e1d1c34a85ba84db11ec5c98ac50bfa1a5413647478de22a5a327c2330d2218ec5c3937d105a44fc1ae920d18d918f6119864f19be325429a973d246220dc57f863d16c51cb61ad86152711193e31d86910c9d18f620386a30bfa450c31e863f0fa24782327cb270f9a2ae20e4c1c9177d16ee41b8675261a16ec327463da28618f48c54233846633da239cb4b19f63634679423399f208cc2398c7b0e5a4eb43c7447398f60cf4239883f0dee210c3db861704ee082e95e8ae1041633a2239c6170ec108ce03186e708e608cc3ba872d8c2e20b489f876084670a4c6128c65067a4efc346882d227e5ae459483672b0255c4119835d1d4d11ce67c86e70e8e22941a988b7107e1bdc396847317611cb639688b78c2e482a452c35d05ee3bf4863474798f22e2433a87472d49184e29a86a30c2609ba44dcd0718fa44aa40fd581029231c423d8c7d0a1a2046918884522551fae19c96ed16664ac41af827322d51f3634787fc8f1f2b1c40f932e8eeb0cf43788af115bd1d9e37893bf15611cb6893883e8c8703b4619457781da318a23bc59d0aed11ce4838bb28307028c05294a9003e01ac0c14233984a025c55d415d979a19d46914069a85e01ac5dd406389fe01a423080630162188c28c858d0dc651ac14086230a324ccc60a86df06a605745eb8aa512122c620aecbd9154e09f45dc40b180c6307403180b1153e2fe413e833924ce0d748b540b188c213fc034864300c6146428b80b10c4e163405c823f08721cb40ae8bef154a301423b80970a6e1fac8ab8e530fa203243d180ad2e8e11ca0aec5190a2e02c405c86270e5a1634353860b02ba0ce404b8ea11d660d2429b86c317da351c13e8e8d1022210c89f835d0eaa3a9c1198251035e1094209868518051cb65e98bd70c164c44200845681630a043b3872d16322fbc0d38c050c3202c2396c68d0c160574396827d108642d43aa85372cba2c5a3b3c28117a62a646c785372169190e0318bfb00c6307403484ff08c2018c28c87670c4e16343218c0717ae2a9429b83391c2d1d9e27f806900c6229428c868d0eea30149b987668eeb1a34305872d10861d5430582810d7e2f640ae833904fa597484c8537162d05763468aa102ba2a72321cc070a6e11ec32188108ecf14dc3b38b1917ae34b455247678c161cb4321c83f244e48d45ec45af8d1a14dc3c743078c1602c2031c4ff08c201a432186e328d64ccc28c8063060e0ca461c8ad70ece09da183ccbf06522cf48358cc080c71b8c31185190dbe0d4c999946b00c6)) (q (ReplayFast.packedGroup 6 0x1b92183c4bd09863e3a154c2a91981093630b85392d5e48c442292108417560c62f84070a72208441f92270a1611ec64e413f827e2b02083c63d020e321c5c98c2d158a0cfc631413faeb62b5a000c4ff006e145c28c80010742082c203813f0c2e4c4456b82771c9230e209fc13f020e5c9c1268277060e3162126c40715b62ad457d973d0c1a17943e8420b80c600dc00084ff001a146428b83a10d821b0c1e78c95049a54840e6820b0226044476c807300e201ac0938027004a007c3f980bf075e0f54ae081c129be3c64678804d1bb216dc76b85bd05664a621e7c4c515890e8663d83a104ee392462043a195c612641e7424d898a0e841268c5d171a309c8a393d30f9d0e8630585690742308c5bb853701fe3da21d0c27d0b5e025c5c380ff074115a662d97611841131655f8aab156e16bc55c44998c2e2b7c5568acf080622f490a43cf95be2a3c5568aed158e2b3c22f867b01fe12621d0cf431fe63972183d20f1c321e8429a876320762eaa09fc641196d041e9f486412e4e041c09f973d0a6a1f3c70c876320762e1209fc9211755041e52c8a9715b62ad457680ff08be1262006c4ff00c600dc000813f001900e61be90da801b00344df85190a2e1534ab8951917d5003640581070b761a3c01c800d2bed041e07685190a2e041a126c24d0a7214dc636424d98f214ec660420b81461ce405241cd850244e46e5413f8d7e00da083c4c50c8215da056d611070100368c485370a722c9a000c03700c6025432484ff00c600dc04a83a1068e5804000851709fe018c01b854d02ae052434783472c020a0414985192e7e1ddc1df830704160a9ca84960d1f0650cc35d900b00ba3c64126800d02fe04fa006c12700ba01c403984391d82114c0068107214e00a40cf81b707b216dc2c08ed7015a3a2445640ad8e0e1bd438d8749015a073476e424d82ae0a4c30c835f2d72210c38b8755239e09341e780a702fe092c10691c0879f049c02e807100e606bc21c8453001a041c85381b70b6e3b5c13b8e892b42597457685691595082e327820a860f176c4038cb4827f4704a8185df0bce041c228400185020a4c1a385192e7e525418f831b0a2e1aec2a685df0bce088c1a9846708a2366c083810f027e573c000413f84ee09f413c8efb0cc629dc1838a7a820f068c038813f020e0b2401581bd079e57721d0c3a10c935b949ea864929d90e8628b83a08c9305fc39443a181da0d1cb008a850a32190c56680970672393a04ac4ff006e018c04a83a10c9211cc75c86f10b761a72327c27904e61a5456f46498a32025428b847300ca2a1414086490c9e1bc60b8815502e6540c2338729172e3c8c92d464f8a2e019432786498b623b64153420b841614dc119463d95c62edc621879319550e8619184ff00c600dc04a84730c7a0a041d0869d061e0bdc34780390c92280a34ec4730a32019434e85172a411a76347858b00721922348cd8f155d0e8627f8063006e11cc14083a10d211a56b71827315a91a4628c8065256a23242a840658b1a187c032463d89fe018c31e80368c9f5484101463d812a11cc542828105ee45b484643a1861e0bdc71a4381830e21246cd42338cc62cfa105cefb168d025631e85190d561a7435f8095295255c4052973f27c218d40c2806b0cae52b204ac6bf08e618f428c83810c22082c1d0820d0bbe179c04a420b841608cc324976114ee0ce4afb4649841614dc119463d8c3e11cc327820d0bce1afc1c08649012b1a3c14082f72d72025442191cf06be18642a684570bb6029c29b88eb0c7a092a327c4730c3e14642c686bf07020e84324c20b046614dc2dd95f687431a3c14096b9107e489c1d0463d84f22b522ddc33506722a4a04acefd012a5a8419a8a8e8743145c2a693e3054e366c139827902922b2456f95f5155d0e0614082f7150a03b48b690830a2e2782119ca7d167e51a4583420b94fe2d1ca348b0880735ae4423878506be00e41c24095ad72211c3c2835f1dfa20f41c08efb15bd01969f094a92ae201942a8403780c613fc01b81c306d64ab4239809516c2567c36380ed15fa09dc68c8cb906b618243a88232812b018c01b84ff03860dacacf8473255a1b1c076820b0b760cf4311843904ee0e84a368a83168222d45788095106a05243aa95ff041a18f4b078b248b770cf413b946d15e20d6c37e420b969233bc30a833d04ee2b84653835b0e5a1d443ad86ff18821bdc40c820a88ef070c01b806305ee11dcafc85bb06a211cc96d8281161e0cd484145bb86d657e417b823f25b60a0482b4477838600dc03194e30cbe0dac66b81490d124ab43638439067a0d4423983190c7a4cfc23b85bb26ba20b48fd8b25080a00545a045bb85020bdc77e8b471df6420a23bc5bb0c9231345c0847704ed192619e85fb080a4efc41a882d0f461fec8fd88e12b7e143c00a864908fa11fc29e87d70c9e185448f821704261bcc0218041247d193e00a8cd48b770cf477e864f04ee16ec5d9464f99da458c5d7463da0da14746df461b8bfe155c10786150e1517d61af96a9239a1fe20e1c063006e070c373847325b60a0485a8d2319ee14dc66e4239812e310a0e1c23900c600dc23985f5038618ec5a045f58d1e1ff42fa8ae084731b9c01b806308e62d8c19e823910721e14542907106a60e120e1c35d0385) (q (ReplayFast.packedGroup 6 0x405c2ed8ffe82975a2c05c869728de400a09fc35b1691041e17b862306d6538c32f847305021afc18d83190ba605c42f3845680cf11dc29f8522801b1c74ad5400180ce00340838b7500020eb45e7833d0a7e2e8c5db815d0855041e00083ad001a019c5d58bcf067a2edc5e48af1105a20e48fd8785247a052406e8b1106ce0874af740dd84f23cfa033c001075a14fc19a833f0002003406e8ce126fa20b48c08cc7066a019c5ff870904222b6a033c00d00020eb449380dd19c2336c239806681bb00041d6800d01ba14a467c40dd80020eb406e800106a1037619a853f0dc9003600083ad0a7e00345d1810701ba04fc19e863b16f64efc416913f225504fe5c181c71769041e0068001075a14fc5d18ba904a62e8206ec001075a003406e833d0c7623f45d840dd8d1a00041d6800d0a7e2e8c06e8bb508f645f43ee85450a8e0fbc2758a95176a5d6c346847b22fa1dec20c8b91119a23441ae8d9705da0e1413880cf03a611c4a208b0e81bb02540838ba101ba2daa083c13f0c76041c5b6413f96e617245da41078d1a0d642d4883b0b7220fc37b94b6812b0ca419e8b72801b00041d6826d0a5a14c415440018296003427f80010a32145c04a918d020e052c27f80950416145c28c8e01074204fc1468ba5170e39245bc428da6225d842038b76827f04fc570420b866a052c27f800d0002145c28c80b1012a0e8410580ff1eae3b640e695210b61099e02d8d70849311ec4614235890a40520c1c53f132612142b4414d865203720a5c53f0612052c0a68bab17922e8c5db8c0104b22e4c5c2832516222a5c1ad81990f06140c2a2851b0f5905360a58309029a336c67a85290306315497487d523f61d043c287dd066a151c27c823516be0bac1ad8382846b315419a81d310a609c47f981f92b122bec1c49763012e4f941748e668307052c0a68cf519b614a4360851b196d053619a814b061205340c18b45046a30f42f8846906b62bda11ac14b029a0c240c18b4504f20cd414682eb07121dfc3b188af0a3632820c1c367046a074c429832503f230f456d81832ec611a4447423586ce1fcc663892718e6118c30684070a8e1f8c3ef87ab244e11243d880a7029206240c681370245053619a814b029a08d41248c5904b314a42348c1284932d3462185f108d2092211ac14b046a14a4360851b197508d60a6833502962d3413c9591070a1e0457185f304f2183c3aa87b7046a4b3431981af2e7233aa124d59115ed053619a814b061214fc0a682590a5209240e9885303f244e40e695892ec6495456c86bf29d10926162824884b30964239892684b3310c23483350a7e151c3f4878505d60e2413881d30493192424b414d82960c24192851b0dfd052e184853f04b22e8c0a58ba51742182c1698b87029a2c1ca208339151905360e98271064a2de42f883ce829714fc12c8ba30d1a052c5d8847b22fa1dec0a68b0b06be0664548414d84b2052c5d8853f174605345bf81c790224ba20a6c14b04b22ec423d83090c0a18c41f68b8c829714fc12c8ba30c165d744218845239e140c13384430e464c44bb085450a8e05340a585cb081213a4275846d0932230445f8b0306be09e40e3824889335d7442285030a8a139c423878506ba126419c851b15151266824838488875d7442187b70c162c241af82792e222dec28d86f084cf5d7442187b70c160964184826718025d845c086050c622e3a133c3670c160d7413381d304e25c445bd83258c0a18c2133c53f17462e24231910084b314fc19a826712320962133c6fd066a0c2429f860b04da14b463382670c160c92133cb3d04ce49ca1e7c4690e2d0c9613c927286130c241928bab17fe331c19a86f4864b0c24192853f174a2fe46608919066a0372192c3090a7e182c1928b6b17462e841948d53107e110a192c53f066a0c94293825885a7118c2a387df0fba489c1694325866a182c184828f055214b40a78d5a861314fc34a8309064a2f245ba8b8517462edc19484691aa6232a192c6950612126434a83350e161a54184833506920f3c19289270d39125e162912e86131a5429f851b06122dd45cf87ad17461f2c5db43098dfe103418484968d2b1bcc37e86948de714c428d86fd0de512666048c1917b6126423486fa8e2f3c5c2a3470b99ea1bd60a786f48dff249c3608cab196e300463146fd8a6209b237ac35505d6517a379c68d0de62db45b4847b09ce45f446346f38b920d64378d34517291a5637885c916de1a545b346f197621a545bd449798121b045f94309866a0a3c18484970d821ed429491812ae648945a6430999560c2456646c1892e139c3c84325866a0a3c1928afb04221f6a192c227066a14fc353832508d21a744d98529012e2d346d086272cb63a6234ec4690be2151c3f187df0f461edc6a9823915c6109c2e18b54879f2f6c55a83cf18851a562988dc92eb919ee56780971869198e3318c2308d231b2331c463186d193e0b08fdc8c931afc877464189ce317a31ed1db091d184e31286128c5b05243d845bd84ee2c342de8b708bcb18b460d45db8a523bf201bc4ff00c600dc1b586e32b3d16f619883428ad343d435f9132898b1afc7574499a27e47ec4f18bda830755c49f0818287ab42048fa90d0879f0a3c184c211029e0c2488d923c847308e4571433f86a2) (ReplayFast.packedGroup 6 0x14fc05686c7097615248df91c90972149420c82f7066a5db41bc82eb1c3e0e7c85c4035866a00040e3824502fa212408e86ef05ee02b43638549006a000434c92ad05ee59d424084d90b32057c1eb8083289a2d3c7ff837d054d09160e3884905ee02b4116836b069a08d619a833e845b02b40008699255a1b840c485df01a238f41a690e3064246fc32b866b239212e4a4c8524838f1bbc05681c706d60cd41a682f7067d0466089811127d604620e3c0ad000259d434c92ad2d3a01bc2a4969282bb0fbc278414b8a82404a056c0012cea1a6435480ad2b6e538c0b9817902ee052c0ae86e3038e515c240867f09ba515431a828d0d7e07bc12281ada0920b720aec14b000202b4adb81770d32538cb3a815c8297000405695b702e605dc0bc869929c659d40a581ad038f1b8ca39851e835b1b8ca37845928ae0bdc34c86a9090219fcb7d84dd0b6a0514a2a8635051a1afc4d38fb11e4e4fc4150878914ce3ee411683b1054a2bb42b18f4e8307540ca444107875a2df2056c107015a0dac0c186e3035a00040bb967f04661a6426e86672a4259d4a2b86d702e60bdc35486bf0a3e071c06b838884670ca45b841c78886299c1228efd171e14ac54041ad83061b8ca3780012cea02b436b817706d61a6435484810cfe55ec6ff83d70ab6466c14e86bb0a36105c0d64183815a05dc1b58107000259d434c815d8d8e04fc0e38182815b0bdc00096750d324ab4370815d0dc6515ca3780ad2a4259fcb49816f08121afc2ef831d070607be1948942815b057400092ad0dc61164a3785b52cea515c34c82f7020e07bc0b7811d081219fc34c86e10bb212044bb86e30c0e177c35486bf0a360c746ff959707ae1dbcb328dd7015907be34c86e10bb219fc24089770dc61164a3785b528ae181c17b957b2d263f9474892c328aa1774a1f86bf015b02b48248f9b136a41444ba41c7812a5db45ce8b6906862e620c1d76d160905762a686ee820f041c1b5817705ee052c371815d2a4259fc1a4833505d642f485f8f871e8a02f4b64415d820e0dac0b9817702961b8ca37800105ee1a6435484810cfe55ec26e8dff28aa0f5c2ad828d02ba022c13b415d866a0bac533414b80021a6409f854d0a4104fe14286ee820f000434c86e10bbe0bdc09f81070dc6052c0b786bf0639052e00092ad08b251bc34c86e10bb21aa4b49814525861424ac982a31bfa55ec2ee8fe504ca27147488f271cfe3cc209fc1070dc61afca3780012cea1164a2b82f70d3204fc0b7884908124fc41c1413f8d324ab4b4981450a120a8c34c86e10bb21aa4240957b09ba37e40a283f71bf9041e00086990a9a5afa01ad76d147100060838001027e00d40a584ff00c600dc1a0946b06d6145c0f74035820e00d4000814b09fe018c01b834128d60dac0b885a12666152c0ae40ad95222c2c5e180ad0ea22dfa0aec2f704662e9c77e8b8f127e14d43d483d482970004083814a827f11dc0838035000204fc1a6836b28d65144056842b221104fe23b8035020e0004a3594511b1202540568ba508562ec45b782910491041e1548035058a04fc194800116e20ce408383ce827f0aa435f82c5006a057409f82a9058a14fc01a8809038e2e9c77e8b8104b209da09fc2a9058a14fc01a82350a362024a388183027e04dc0bb819d01b609b209fc13f174d11ce87a84c11f2105760ae8ba688873f347a981611d3910ae5d885291749102606b80d1033a04dc0c643cf95222a345448c01151d0eb629f8f9b274508d629f851b132608d21d0c0d907134ce4a4b438394ce09141be8a86815b0d6c5854035800200d405683830296146427f4383800202b40a58476815b0aa405680ff866a0bdc1759736815b02b435f82a8815b02b42d082c50a7e2024a388035066a0aa428d952101fd0aa693082c4815b000405682a906833ad403142a98002052c056c2f7066a0004162853f05520cfc3778f1301590cfe1758ffe858b000427f86e308ed0aa600082a906d60d2415480010daa0bdc19a86a9058a548409e810d1ba612d48e142c5855205dc29f947105ee00d4930851b066a03fe17590bf1e8a04fc07f8c9c8553477c29f947105ee00d419a8001067e0b1431282eb28ae0aa484142c5800200d4354853f05d60b1219fc53f21110c26424813d0dd20632176cf4b1f8e058474a42c5aa42202419a8dd30a42181453380852b85019e0338fce85530aa49e082790f290aa685e837d21b10a3609e92f684db461c4da8541217a576c86c42459e7a3a140b08fbc80cf28dc7ab40358002019c01a84ff00c600dc371836b248a1b7417b851703de152c07e85a105d608ce14090cf21a23e2c77690c7211a12fc122823283df07bc2a8420b987e117463c403984a61afc80b8541202900d629f8035041609b4331803910120bac866426d841600d429f8067066a198c129880905d65b22129c6bf2025082e000814b0a7e019c19a820b10120bac0e3420b8d7e057201cc663206500d6033833500020bdc01c82eb038e5144acf933328d6334c1b58b3f006a2fe20e3c53f2e6e51c435f90bf068242f201cc00100ce0cd401c814ba8a209da01cc53f0d7e0574a38814b05ee14fca2b803902ee04fc17590be827f0bdc2948efd217a12fc7c3403985ee04fc2949099007242fa09fc2f71dfa04fc85b415d85ee)))) (q (q (ReplayFast.packedGroup 6 0x63c2a585ab0b720a8c29f8525083210cc6fa852108721322290c2632cea4ccc29045b9ae16145403245abaa42043428a801f2b8d16a61d6817302ae540c18c85698cbe0cfa1d6c4db00960eb2293c3ef076912d61a884b481770474023844d0aa213d4480826308a614940c080810866159c05d44f9806a000427c85692cea4ccc91c972f089a05dc0bc834d0a4d15a61a885688aef0394220940b0e361cbc17f8823219e23247a54569853a00d429ec6e5074a430a293c0950a433e4c77890c321f20b7c1199075088a1ea487644f9806a0004265844d09d30d3404a901a899700d4265916d09fe3bf4267c52d2071132e01a900c896b00d42d8400d8a7a00343ec44ad82c63eda24bc49720351266a688112892f39ec0b38f2a890f44248838541220911de2998d6288df1504317913488d7105c858428d8ab61a6c1464443980a14e45f2442d94ae36a2215caa715060b9c57944299eb63a9c0b390de882f42b477590a90e3e3f0a204ccf90a5632521e7c51b269d0eb6a5d83ac87630d748b643af875e05940b38f14875f395c0b18e62872310b41c843ad89ba0aa43358d10874b3bf48b6852d09fd0e7e20f8194839345b434781c8872f088c7a34383870639b21c9c8491192540498184da8713582c78e424984923ffa1c1c1651f510e06221826314cd0de60978378829740540a5901686f304ac78742a5854a09921a1d46d04ed0d06a7c8e93063a0f342d542b988ce0ae4229433f89b6012c68542c5863638ac749424582e605bc12284dc8553194432a84dc85470bac5cd41c99dfa45b40e4823284c7098c77e42458cd6122412242a185ca0d6405642998c0a55c2136c4cf0995098e119853922d90976187834884670bac5c741e582ca39da0ddc5411fed049e1198fa6823311bc088c3ef067d03fe0ef81dd004201b405f40bb890e00aa039cfd102ca3a8a01ac0bb109200d437686e70a2e1ae435d86bf0a920a84039834127ae55c405180a51fe60624011802100de01b4ae083af0b6e04441b381ef01fd0446052806d014600840dd8ff305ee2b640d685bb1fdd02ee01a82a100e60d049eb8e3680e70a8401a800106861bb437385170a921afc35d86b900e602ec023811d1092366c132817d02f6055ca818c75006a1b9c6cd950302ae3dfc00082f7022256f48df92f90502174a088d503169e1b9c65a82f7090e56140e081111a4e16b44cc83790232110456c8ecf1d6e218476941198dda0d742bb4111a37e0e642f383188177000403982f7006a1b9c35c86bb0d7e1bb42a4851706860a8426d95bd0176546408c93e30226061409f949510161a6c1119139035201ac0939585038202fc2d68dd908723e5478c80350dda14fc2dd826d1eda5984ad040bb854200d437386ed0a2e152400084db009601cc17b86bb0d7e1a9c29f83431b3609940aa81571a7e04441b3817f1c9a56f417b84bb05020a9c7868e5b035a0cd480a826d054602ec7ff411189b6012c0c5950300560e4c12e85d280e700d437386bf0dda152428b83430542000403995bd0222136a039c0350dce1afc3768517068601cc088c8491b3605f45a794d906ba03b2039c0350dda152400084db0dce145c1a181e52a32046408981110702061434d8073004e504c1eb41e585ee07bc01a86e70d721aec35f86a70dda152429f83430542000425d8d9b04ca396c14c901505523ffca44826d1dfa56140f2869b0b5a26640fa827702ba05046ce862f0f8e11ac3a788db24910796a44901509b6012c25d84dd058a199c1cb8089281a0f9c72682a304a2098c0f24343806a0d062a686ec854300d4150433f87d20fc488c433788823bfa178c3a52cb20fac88a41e59e1a0fbc0ae83a50f821cac0f282f11e76079c79a42f190463dba0f2c1f11c7207944118f3685bb0fbc237927902b90b16a448d0b023a057a154c37105022d3c153835d15090a965f580390a8239d40b38f24854700fc01e8ec285431bb428c86e6853b0cdc94242999e3e04c480a426d87de0fa487040ff81fe3c7a132ce4304a509263f08f1c846b3f2c7a881611d3108ce0b18f1a827f432c12940ffa02240542488fab1e52329205dc2f1074902b640185f8812b0cd404a4035827e000401a869929c60bdc31180ad2cea1aa435f86bb0d7202ecb4382812a7d02ee01a8001027e02ec34c8119015a14746cd40bb80021aa434c803529c6120409f867f096e03fcadb80ad046a08cc35d817d1bf213745e291a3017636ea07fc0ad01fe04fa119c51b006a188c056858d1b3504fe0008699006a538c056834d027e046431195b70a4a3d7c0bf87e4827f000401a869929c60d34adb80ad027e21240be87e4845b14ac717410789025c24b324035815a00d408386e305ee13fc116836b04665cdc5c78efd0d7e14ac80b422d806a041c05686e30d7e13fc17b909f2009041e08380350d8e5db45cd4107845a0bdc3718035015a0004b3a86bf0a36041c845422d8002120437784f52cca1a6409f8849006a59d428a822d02fa4ab48e484b90cde2e3c13b8b0d179610a45c0422d806a02b40009675045a0dac1a682f7012a3ffc2de95f8848b020c25642359092232426e4035806a1afc17b80ad046900d61a88034838f0fbc0284035848a071c023803500021a640be86e10bbe0c6414c838b255a19ac32b88490dde) (ReplayFast.packedGroup 6 0x36422d5c6690cce196c4e7855b0aba03e426e8055074b061431a83dd15de29041d280ec8aef26f44ce83610e0914f64de853c8acf15642ad85668ad315642ad8ff30acf16b46a082768ac70aeca00905a8aa737046ee453d939e1492293c0051b8e158c7054521845608bc6984437800a156421b44f98ab2157c16181c089d3268c72344cb9b4a449499b8aec899300142ac8d371b8e2f5470544b5800a0e6c2e8855f04021d32256c669059e392a24ccdb5019e36a221bc85d10b20e7442a442d95de251a1eace091c1622e46b743978bb2178c134842d07aa25b20f5c39724da07ac6e243ad875a36da214c00507d20fac71943d5800a0e6c2a943b180ca065a1bad38b1a7e0dd21d7c5310a6623921d6c1331b550e962ae855b0c6a0f741788a34872f49b46f042f187be1c046b0403fa54200fc17843939b6e04b46bf42f180a600141cd953b00665684719940505e100fe020803f1b010e266d68d9302c635a21c1cdad1a5e05946c94379865a1d3a19fc01900ba043a18ec32d068a2882184cf0527fe0b32092c06102490bce002839b0bc2174421b42ad9d62193c7b342a9869e13bc149958122190a761a784ef0ace0e5a146d3dd2039073649182db039909fe0fa81e703da40f2131c4a9090909763208c6e848b073c01a423380ca073a0edc9ef04ed075e17b8cc9039f0bac50541c787063ffa0d6c68f14e9059e6978dad02ce35a20bdd01b095a3caa093c1271fdd02ee05d8a1e8223022c050410d9dc6405205ec17b203502ee0a78a5c812b0ebc533407b98d20c82033ce9302ae00aa032c2f7000100ee31083d6806b0e247ff4001807600d400084bb00ce019428b9521012a05bc0b9817101e65cbc03d80bb0a32152c23384530e520aa41e395bd0d8a35641a4815502ae0ae405e8627039d02f615182812e920bac0d640bb84c62b447d0409580ca000401a803b00ce145ca908095247202ec17680bd07620ab205ec0350076019c03280010a2e025405d952105da3234233854b0a3210e429f817702f20aa426d804d0e520f1c1e995bd0d8a356472d834903c20d9c1409021040628947808111035a0bcc94c4095800200d401d806700ca145ca9080bd012a1a64b3a933323ce5cbc2e7817702f2071a05ec0650076019c05dc51927c1019600080350076019c03285172a3202ec24b834904ba11341bc810d017202f2086c065006a000401d80670a2e546405d84970692097422683790cca154205ec2811c6902ee28c957080cb00d401d8067017602f495a900d2072098c28c8064817b019c00080350076145c24c4067872600d400081d7247210e425d806702de46a40b880f3017a0e9418440bd9ed23c247d08d5d1d65019e1c9826728de116401a800103ae48e401d86a700ce5484b3f83ad01ae52a4ae193e1267255e439480212356046c0ed83d5074a3d2c7c590cf017a4332033c00103ae0e4c22c8035247200ec35384bb0a3619fc9f083ad109204f4119828d021a06740bc80250186076c1ea8b2b074a019a0ebc39303ae05bc000803502e65cbc079817100760a7425d831d076201ee8688f4b1f163bb474a90cd1046110403d80c92d85075e000803500760e4c14e826728de11640eb972f075a035cabc811b21a5075e1c980350076000414e82452cfe116425d817702f20aa45e08349089a0d9c1d680d72b8609fc01081d7067d091628d93e10b160914176429da8de1a9ca90867f053902ee01a80bb00010e4e01a8001099602ee22680ba8703252427f4379a072098c80643418a82433218ed109074a431a184cf4b1d2a3e2c6ae8eec846746a418441c78a2e14fc25d854b0a32136c15496932b7a1ea4716944d07aa3b5c0e3802f00663d720e3cb2b009a071c11984411d920b7c770429d851a0e4a122cefd09fe14ac11941cd85c641ba0e4c2ed06fa0ab20bdd6ef1f6d02ee1a481ef203500ee1a8803a812b0bb4131858a807702540e680bb02ee05d40b7803b01b6000401a844d10920d0414e831d26720e0205dc351039a02540008035089a13e405d814902fa05ec2a88665039102ee01a81cd1092125c04a900d000213e405d9038812b00d400081cd06f205dcb978095069a09121bcc03509d107361a88429007600040e683790a9648bc2d44379a8ae53dc1b3880b2a064be40ab8568839b07342148095096a000401a84bb21863e4c7ab837910461ccc3e4853f0976152c87b815d21e512d601d8429006a0004a2b92e70a79073601d842906a2036c09e819d000200d40e680950a4110a61a88035053a406a0e4c1c920190eb601a858b074a0bb201dc3510075071e7a590cf219a432479984911e02071a19fcb2b07aa3c0413180679f8e3e2c2bb8eec807712d401d816f053a212401a8067096a00ec0bb816f09f2064419f933906390cfe00084b5007600d40bb972f012a091686183b121bd00ee21484f9096a0644000854b09b609141d68173235205c40ab81552a060ae4693833f2e16472432f852500760c621d6c00109f212d40c884290a96091401a829d0a42019a122d339075a05cc6f782448853025425a800109f200d4264852100ce05cc8618f9305b610a2290c54b0a7e12eca9091a909163e4c7e790f70a4e43ca264c54b0322063c2d584c90b72387486190f71eae439c24882a28993430ca54818d06a6)) (q (ReplayFast.packedGroup 6 0x339a008caef0b050016000804b0cce196c3fb8047000a1524005caef121500162ec8001008a1784025845b0cce196c3fb853f00ba006403086d90aa21414a1285151aca549c1ef849f0386215a000c001000a002caa3807480030044002807500e201442e886530d8a00cc005865b0bb219a42ac855f08b2065c37681bd09c204d49af93f10592000402a403380ea002c0194075801601e4002800b0cb6199c131945307ee5564271401181a20014005954100160242002c01100165a240024011800a002c2ac807100ea02040088d09099214843348011059e0ec44b24081801600cc00240758cd215642af80d701e651dc16581c11ad600cc5e28df11c1637346bd8da30456058c4b2407180e21afc2b3407180161bbc2b3400580160014058808100ea059c82c899b00e2266c5ad807881a3002c17940b1800a15642af934300ea19a416786db0712178c334831f1c9636b2048c6ef1b7902069a58079aa5a13fa002c075286e004403a9437000901d6005876b1b7901c66b580559dea25547058dcd04623512028c13d01ae4f8428d8078800b00141cd85590995004633485590abe00440e04033a8de11645a8400b801615242a58dbc802312d4165400b8a7e196c2ec86670ba2194c00585170a3200442a686c50db2159c89c95e50066044caa4834709ba02c426f40338ba2194c36293e10bb2196c36c85672272579429f80050736199c2ad855d006605bc4d781710f1613740588635132a0f740d091e48067176432d86d9044e4f8429f85e30cd200cc09b805101a2579469e878b064226544c383590e09014609b93e10bc619a42b395e51a7a05d41908be3023a018a019c65b0ca64f8433386690cc230342e886530d8a00cc2b340118016145c002839b0cd215642e8855b0abe00442a886bf0b5a014402a94332a325834038874d059101562ad85590b5a0e0c08c40518ab615642d68167023100ce028803306910146334803f9e0a562a019c669104e0a02008c5190a2e00141cd86690ba2157c4889571014a01bc0368b510e9a15a435f973f071212b41ea400b801600cc028803f113a00442f085e30122014e0ba938a80a3002c2a68033007e04f4333865b09ba176436c853f0bc2178c33485672bca070c02992250c6a23640bc83210aed00fe29e80338bc600fc334803312de0c7c005854d061100ce01f800b01ae17642a6865b0db214fc33385e30cd2137401996d9127a1454028831902b634e40e1863500a50146002839b0cd2373c165856720b21fba019c00b0a9a014401940538bb2196c36c84e880a304f406b81eb27c100fe00580d70a9a178c028803f12de04dc0c9817709dd014606b854d027a07ac2b4403f80661b6c2b340338cce196c26e85d90db2089c214853f000a19a42ad855d01f2015431a83dd15de00cc1ef82f11abe352c6a481c301c212447854033939e00141cd8d7d18b5002e214803f00ea002c04081411a8639346d68d432a92122c424853f00a219a42ac855f059215ec01940518bc619a420e831927f900ce1d68005006636dc6d58d4f1b7600f41d5400b8aba156c333865b09ba020401f80750282002c31a83dd15de0e4c02984290a7e19a46db9437057a41641878dab059224b413f951909160142187d0590cd2194c1029408857b54fc002839b0ab20af469a41418bc619a418f93fd1b5904d64de8005073615642ad8e070a4e382c0a08c48810314f403ac03f00ea0c3caa481351092145404095351ba9020600880810c6a54fc073865b0cce156c2ae80a500de0f5c26c96e6861f01d449e803f0cce196c26e86690bc60c7c2ad855d295218d40c283dd15de27e44a38a4b142a0c740a78d9486134ff470641eb8a2a01e203ac03f0bc619a42ac855b0abe01d44b78389063e07ac2d69343059e557c6b5897912e6293c29341eb92de0e24a9f94c302333bd46dd40d1939e00142ac855b0b5a3bd46a08e411af612444db407580ea1b6c01f953f007e01d408c86690106034425a82ce82334fd4a9f40d1a802027a03ac03f0cb6199c334855b0aba0e2407c805509ba18d40c283dd085900fe2a8803f00ea03441ba811880a30014019839b00a201042a9891a8233178c00885e101223bdc27740d18aa200fc29f85b9137a149424584291b6e36e46c98e311afd01d629e803f8aa2046449e803f1fe62c7428a9549061d00fe2b183ad09f207ac01f80110102552424580e7026a1264214853f000a00cc32d855b0abe4e2c37381232a2e12ec0ef953300a236da01fc4f90ac607ac24c853f0612145432d830f007e0344373403f8832199c32d84dd072614fc2ec86690cc2156c2ae865308724bacae992d900ea523c01f430f8cce196c26e855b0aba0e92184c6670cb613741c98429000a00cc2ad855d27ae244431a818509160f74a888aef00a228d41ef8d5e82331544334811920b21b6c1a883090b5504664e78551061e0e5c292841912de14fc1a785e30cd20c8424c955708520014019865b0ab2156c2af85ad0dce0dac9d281df2a9e3e54a9980590f6600141cd8db51a9e36e42208118872f15441cb85b98cb6176486086e10dcd0e5e2d58550861f154429f85b90cce196c4b784dd0abe273c2ec855b0dce1b849ac830f02fe3c1c03195f1072d16e62d593ff00ea52a42ad89cf000a0e6c2ae863507ae) (q (ReplayFast.packedGroup 6 0xef20f7c001208907ae000968683af0004b6d41cf800210ba0e0c00112250686000897682cf00041f341418002486a09ac001074502160008084823f000415f411980025432083c001276503e600094aa81a30004a5740c180021272058c001238502a600085e880f70004336406990a645e40e9401582ce1b1c03480150a2a28ac2a8406980d2059c00a85150aa21b1c0768ca680d3059c36380150a2a01a4068855080d3059c36380150a2a14fc034807b00c61544b3a80ed015203e441691812c4e2fc2054cbef194a359c59b40698002059c36380150a2a01ec032836b03460a4c2a880690d3256dc02a893912ee05241918475015220b48fd8511080e03b462f40a98d662bc49bd40698d8e14fc01b80ed18be01a441691fb2e7a327203dc1670d8e005428a81410aa101a6a5e827680ab068c149807a802b14940b380150342128402a89e90d3201a4035d517129d01a6115827680ab059c00a894f13d2089c13b40158a4a00040b386a9034212cc25084b1002a01942a880690d3259944bb8055050a0e8c1c789170dae05f41f2806b010a15cc1a79087014901ae00083a3018101a60008065094212cc29f8063006e0e8c149836b0d2e01a4035818923ee0c6c68182a901fe4fdc73482d9199101ae032853f00c60dac259839b029201ac19180a90462314c0e08cf2815314fc3b38835105a1e8c8fd8277006e086c0548c6f114207ba054c47b2b7e07ba035c1550bd6237c033818304020b3a00ac1a1096212842598167002a1a642a8828500aa0004054897701e2047c03580b1014a0302058c30d014a38f2054c25102b5015695695b7020d005600a81670aa20684259839b016201549568f7501510156000928f02b61aa436a86d706de04642cd967b04be0ff42c9856b0bd2015406041199eea0e6c054c119012604d452f8a6f144221fc05441358492297441a882d0f461d548fd81d714a207ac516411982b60302058c15b096212842598f7501624ab48b78453014e0d3c13f40b182b6147471e834d00021aa436a836f0cda087c17d83e5071e535200ac1a102ce12cc25084b10aa229cc00086a9073600548fb828b048a4ab452e8119012604d41d182f7039e02c48008249106a20b43d191fb05c2075e2f78a3b27865cf451341358d52197c36983210bae024208ccde31c7a0c8c12488350f46046414981d6823338f41cd8cd706420a742eb85e7267e04647da813505a1091600086d51fc60e8c17b824485170004354862305161b547f1866d28fe38f414d93d7089d0a2e31192ad2bfe45bc2f394d4802b0e6c0a4801514ba0a2c51d853514a50a2e1458a2e84a3000435486d50629005600081490d52188c128829b1026466c36a916f29aa10042f383190646092441691fb14ba005452940a994aa28f40548a6a8357053c0d5408181022972124d3bf145d00d603282f7039e00d4ab8824885a328b44fe8e5514b50b3e1d481bc857b5cfc71e429d9b3e4552145c4050bf6143c3e892310f4620dc9e18bad277d09fe71e93d71da1098e1f98de680cf540c0334251a88625420d0c1a104ed070620286a300c6336401b836b191e4ab457c8d170bfe186c3098b5c834306844f4800102ce07040d0852500ca068c11884810d3259d44bb82850746060462b8c9316c2306c6c397332ec908c629f803718ae324c7248afc8343070429281a102ce089c24086992cea08ae000897106b635b44c683a32ea225f2113c9c90bde26744e08227131a0caca598d6d105a25c48fd91812c8e0db4b9e81492b0e26b2113c47b0bde1a7c1b592ad13be155c304822712fa512c33a883314c6518c0a4828b19ad089e202829312ca205441a882d123e47ec10693310029068600081c10a4a14fc03281a102ce086c24086992cea0e8c5a48d6d180d086e01b8c4118f6392457041a18002059c0e080650bde149429f81a126ba20b48fd918103de120434c83a32c4e2f620f7c03718725cf461441a18002059c0e0852500ca503c0d1853f0342120434c967512ee0a141d181ef106a20b43db91810302086ca3691ca8437589c5f341818c4655d417d818108ad06860328063006e0dac14992ad034205248fb831b031257bcab385e70539068620281a1043614d47248ad6843731bc23d833d0b8d07be578834506622a9a0e0c1c104ed07ae20280151c0a052450e91f7140a59744fe41c1929e14945398a5d0bde15443738a2f26ba20d441687550f6e47ec8c081c114a6120434c828527164b1c34181eb140e4e1cb138a1e83d75d94b3c8a3b29b61a020e0c4051c0a005450f814923ee281cb2e89fe8103053c04041a1867a4ddc57841678dce154207ccaf101f21aba0a0d76d148d01a69eb8069031104d63179158824b3fcc95a411980020a0410e825109dd03e6198867281a35db465c40b1867a283204cc0ed13750246000965a810f18642fa40818656192a03cc53f0e1901d6062809880e307bc72540058c1e001202ac08707210146310821a806717c471040119efe0622005c67d1f6100161ab91d68003000402e800500b61d2c005800504ce0002005c00500021534008400580020014005401185a204940258049008e156c008400b8096011c32d86670fee314400540058002017402d801700be018400285170a320cfc04f843702ce127c86a8065068e) (ReplayFast.packedGroup 6 0x3601780031f0a16847e190b5216204dc74f8161001a06440ba804d1dd61104a0595ad0e3642a438381e107e9003600193df1f0900260018f85008e139400a8137001205bc8ee400981de000c7c2804709ca005403f8e8d001a4e2c00481751dd500367e18e8d21620fbc85a80031f0a04dc272853f1e8604c40718f0b0916124cba4848d001a3bac069817503250036071807d0882191c03a95ab001a106420d84210e361c64ade87870e4a1cd4856965702a200d41e1407f9f8642c485a853f29523bac780844100fe4a6c38d87c5032a3d0c098815c832b000c7c2804709ca005485883ef1bee52a47758fc3216a14fc22080ab0832571c00f80ef026e1d4c9c588492a9205dc25990a5082e250408c812281df000c7c2804709ca005485883ef216a14fc0ca80d729523bac22080ef1f860b760558419014903be077808302de05620cac0031f0a011c2728015026e06540ba938b23ba080a0cac0031f0a011c27280151d1a3bac004820301fb03bc0b793528013000c7c2804709ca005485a90b108820fbc29f9549113a12cc7e190a9083e02aa001cffd0a9642cc85a80031f86039429f90b107de2f42001c003032a42a4858853f0a96159485a90b31e8612fc1f7887a8007122c98b8f43032a42a4858853f0a9642d485984bf07de000c7758f010012208c85687312b7a1e6420c8714800742d498b8f432162034c0b894a911b203f4746862708723a7c16e8419259e000a16ec4bf02520b720cac39b074606542a59748832b0e8c7a1812921620e8429f83a5075652a47468e9f0a9642d40ca90b2875742c41d283a107d214fc7758f010f5d0e9621c80fd1dd6110485a43a3a16a4c5c24590b107420fa429f83971dd63c0422087ae8743106420f96d91d190e5e074817127b1065625f819484130824569439391123b1a185c14f0d6a35e4322864d246237942e585c306150e46347939a871f07140e592411a310e2643887bb10e9078e0f18ebd092203aa1c1c16702b10dd630a81cb0b0d0dce07c928886df167c608422b84563fca146c28d10450d3602392ca8693120433f81a0866359d49048323209a315c61c899d1882353401b8c2886431b8ca35431d84fa2ac2138c27d155a09c4bad8aaa84e309f4556827d12b209e453b82710b922a640e989f285a714cc1694315864e586a0a6c52d02990c3e1ad908e8417082c234846318490c3658f8a810d22117455f8273165d0c2633584a305950c1e19c946685e7009c34242e185b227aa147c037038509a65a9858516ad0226044826884ff114c3bc92ea81ab028413b40998346522a01ac28f01a9005600a829b0132272400a8099006a09dc28c8cf9180e17146204035806a019404c80150a32145c1a396011ce609fa16bcefb05ad09fe14082771df60a9cafe960d2046310404b8ae08133005414d809881db1a8c13b899d13be09e420285f11009026604c80ed002a09fc28c8277133a26346bb896484ff03b44f5409981da00d400a85190a2e154435c86bb0d7e026413f82d984ee2594a34897c84ff0a4cb008971133a186434786a3080a09fc98889c106be5ae4421883f244e26e4afa96af02920c7c695820d0bbe179c400914b0aaa26a416c89d484ff17c42ff896281db005414d80ec84a30d1c6c440ed81da005428c851704a215443218ab1067209dc30589c284a303b401a8065002a146428b853f068e39ccb008c2f04a2190c140827f2bfa0af66c78d250d2109fe0329601029209fc23c8e7305790b4617e88de857b0a0478c8ab106860ce415383ed212e4254aa4960d10960b7213fc7232dc62c8a128c03500ca00541a396010a2e09fa076c251006a0af400a85190a2e154435d86bf01da019435382d105c20dc418382f304ed0c1e0d1891101220294051862100de01b49fb80232b9236ca179cd9b027e552422f8d8522e657f413e8ac084a30af4128801485c3061c0c4954927ae366a128c51705c209dc305825085e309e471442e1996e2b3415b8bf2857b00d403280150a32145c1a39601057a09fc07682d11ce60a041a195fc85b35d3c22842d1829257d491888450c6d0afe918884524cd0af601a80150a2e01941a3960119762ce41af868f2d52210c3aa965d159509fe1a394ed27aa09fc140960d0b610ade13e8378806b005414d803485531b8c922429b8dc6154214cc323275601c20d6d2212886570201ac015006a253c0d6815b05321afc52e8a1f06b20ca40a783731f910a660d68519053228a450b8a5b1aee27ea14cc1ad02b6287c118c359029e08c20d6c9530a32145c5188a61149229c4511862b140100d64a780150a3200d45174113868e51fc12f4035802a146428b853f14ea154452e86bf0d761ae413b947f035a27fc13e80352a32244408991392bf906b6202860b26220a4c7398299053606b429c82a90672025c13e8e85050244e410e831f2a6a50cc46f42a993ea27e426d83c72b7a0f4cba7868120424094576429b9ce627dc5208339012e392426d8e9b1d32397c519974f07de0ed44628e6485330a4c9c588df260a0af2145c817084d06b630581ad15c9097e8c6825e84ff05ec14c849684db39bc7f98fee84bf23149ea425197e206ac56542498da20c1c2394245991e09e4599423186e63f52000c00104d908ae00083a0844f000415b421b8002))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc22994a5016622ca0d2d3af09021e6c24084890caa4ebc920869b0c3e10c42289335105217545cb81a50afe58b20c1d3af07fe49040fe869b0c3e10c4b8092eb09fa19e4699807708a2114c41485d5016622cc1df86550afd0586774843f215d042e1408a85000503b617581be81bb2c64552965d17ad02d640a89e88153053c1d9408f822a2a9203dc27312c500de01b827680e309e44b8403781ba188c2c68005006e48e437184672cea0a04adb83532d1a1a6435486bf0d761ae428f81eb09020d240b0808f00ca01c417d94751b3612cc11382b12906071c2d68ddb2c6501c603295fd05f651d201bc00501ba00dc956862300e24ccc35c8457082a104c39486e306d6305c34b858d0a3e060c4b286b7131901c601b92ad02f202d400293330dc60dac1b68c170d2e028406e86230d521afc35c84ff029601c403d83950a3e128c241932d15d501ee03d80d5052a343a01bc03701720db4b6b87452005023e0768970806f001401b86510d72463a01bc0dd000a00dc27f80a90bce023c4b8945106b61afc07694e306d637ba047c0dd006e02a428f84150826175427f84670c461634002828100ca0bec0c1810b011e06c635f9450811f1974032851f0bce175405095a50daa0c640d895090212023c0c341b19aae0a744cc82a70c5e0992085c00528de11641ec935f200652940bc819d2b3e042c35f82ca8307019431186a909c2463c06a81eb0d7e0c2425193f728ee366a054c0dd006e188c00286a9015213848c795750d7e1aeca3a858d05020d0c7f781eb2bfa26341938964806f0014311853f0dc600dc36f897106a60dac076c98d042a03b44e440a9800a188c27f818301521aeca284183a2de1142054c6230d5202a427f84670cba197c06e80050502028428f84b92a12115c22880b51d2216b40c183d9005208941b5959f0d7e0c6c0b8814b036225c41348339069640c20d8c27906b63fc20c1d46f078a252436a86bf030e060c49440dd8c4606c4270968b01ba2a9c541896503530ca416e40dd8be600140d8968b068655d41a9862309c206a430286a9081a02a410681e105821adc58d80dd19fa1e02160c6b7182906c60d480050c0a103434b851915e613fc13e94510daa06c40df81e10d6e30540e0834705020c3c5ab41b1853e01944ef41a98b0206a40d881e1864e0ce416041b1800a0c8c28d862308ce25940328329154e5a34a71836b1b5e019c0d881e10cba3a4420741a9800a188c30286a9081a02a428c84ff062a51440d48a832cea0db419280a1154e0d5428d86bf28ce43620d4c581047e09e41ad81cb050206a4215836b20bd0c56002851909fe1adc1608065000a188c13e831529ea0a0458d968d068e2d045a4852921310c56396875901b90b0600286230c0a103428c84ff131a09f4b4681c106d62704140897113920d6c29490a283630daca8188c527050016002827683030d54148832b2c4e053c0d840058302001418a882d23024aa416043158bde52ca160c9652c4e2b82002c2c1000a00dc4f442dd9b0e4a7406e40d583460f9403d40058c46479cb3a818101aa1b1cb0b86ef2eda00142c085e4800b00145ac9701167500167d2838f0ee6473c00242db868606520c0c181058314fc95f428f8d2609e43b6837523f216fc3584285a87a1f9c45d418181aa1b1c0c08bf12eda48e401b898c830313fc16080d50d5223744c6828f0d320a140c0810685830354032898c843f14a460242038c0657120ebc0e903ad03561b5959f0dde03541e4820281ab188cb4680d484070dacaec959f002a1bba0f0d16f20d906fe505806512f906c698e863f036106ce042821e832b0a040014161896e49049d782952625054e1b984d326d904ae3779244822f0d6418a403580824bf2001cffd000600d2077c4bb090901fea53940a8007000c7fe400d856a01ea001d0b5001a3e1407780031bee0584859814500fe3bac02280d302f206fc03b90b1214a42b41fd84c32152026c3ce873305b6208c8468f4305c6527c25482c120ce0094058950b0d36121203fc1171f8605848598145001a3e14077800300fe12ec26190ad00960fdc0df95e9104a030c27f85290a5e054c254820280ff029c08b8161216601fc1fd83f708d501fe0068f85022e3f0c0b090b3028a03bc001812b00ee030c858844128161c6c397882300fd04ae08b800d1f0a3f0c07280030096016c85681950e6204aca3b908c832b1c7407a90b0822f058485981172b363d0a08bc1711dd642c42208f0102e642940b090b3028a00347c280ef000604a40708e3b215a012c1fb81bf2bd23a34ad5871b0e4a1cbc08b82db097642348c39401091657aa0b0c003216205762a084fe82730a7c14640ef81de3ff2095c00d1f0a04ac08b84c3216903be001845880ff514c7a14075853e0192006c003009a3bac09b8035033a00347a1816f1f8642d400180c301ae3a3410190b1088256b4323940b2152106428f871b0916129439290b3026250c2026c137027100d60018196801b22747e180e7026e000ca4f9493096642cc9c590a902ea42d41f58eeb033a035c8588e8d0882107c2a080aa801306cc94d4003800642cc2a58ffc8007000c7c2804709ca005485a8009097612f4856950900063e142d08fc321620fbc85a853f1e8604c40068e8d01ae52a4775844105b9) (ReplayFast.packedGroup 6 0x33d42948cda8303069461781811372019452482a305ee019428c84ff032e5144b9b8335141106a617881948303069461789b9035206ec14983470a3213fc376966905e20a040ef81c70d321b54050831b2a061ddc46281b903c24c5c0c041e1ad020c1c7fb41df8bbe1b5c8e041c785e2071cb4083391595071e270819683772fc40d481bb0dc632ea0ddd56509fe329c376814f037600640cb815b2d3d06ee231973b0a561d7a0d4c51909fe514465d41a5985e06940d441b592ba045c4c341a98d8e1bb4565860b03522fc41ac86cb064e1decb0d41a98c0a53b40cf41a58a3230ba0c2c27d0309067ea3481be830b257403289f683034d7c46f417b85ae065203bc3d300ed058e1a3918d02c315342a4801481ab09e40ca4017802e035200ac0170029019e00b806680ab005c02a4159802e0b120a0c0171ab103fe00b903e81d7005c4264061802e227a02fc017297d017600b8d2880b7005c17d404b802e55e2024c0171a3d011e00b8d1a808b005c688403d802e1042015c017005500862758544800b011c00c80210dde14fc00286c72eda00f4649860900ca59d403181d10292580419180050bde2b046378c7b04fa11ec9ae825b105a16742cf91fb190a56fc198929f18bd00f60028c888043011c00c8045050201941b58005053e00841ad8b308043391401e8b330042322a01ecb311c8a008439d8abc80430a140e5828f20be16942d180ff077e077c9b481dd1dca410c010819f210a01b401e8031036a0bbc04f87431d0e03143814045803200145f38019000a011402380491666091418940498032001402280470e4e0604594404780320014956836b06da2f9c30e869719260c0c5984045867a0ca45f4401980324ab41a9836b06da187434b80371c8a011402480470f020e12024ca7903522a6a023d37f0d6e2c4a022c32906722a6a00cc6e30031007622c946f0b69006e7fc81bb1fe9006600c803717ce1adc560401980ca068c1b59669068e0a4c27f831b2382540c14080370d7a50ac598801918d62af463b852904ea112a00ccb3105022b0413a81cb18de31ec2949062802f0184023804500960174434817b08a6050407580170dc6141c13384ff00720c5419481c711a639e4437401781d6305c0a080450096114c4348019002e006c00e804910de1df4474806528d6094445488d3112209d419682e6809303ac0bd805d00b6012427f816110f20284987404981d605ec024852f034a02840f0404981d6305c0bd805b0092017c439890528d6118c14188ab04d2224c13a906081d705ec07580450096114c4868159061e05ec022804b08a62394133888082b321a40bd887300ca0114025845311ca24140a0805b00be14fc23083472c020a1c11289d10672224a075c141008a012c229817b10d2011c075886f11f601940b1853f08c205641a38249067222420b1c0450096114c0bd830f02c605ec168416382f631420b0c86900ca0504022804b08a605ec00d853f08c20d1c28b825e81d721a443e806502820114025845302f6011c07581610a7e11840ac834704920ce4451416190fa03ac49a84ff0572058a075d215107e489c075973d121d03ae90a88430f56011402580470a760e4c43480650282114c0bd805b00be058c29f846102b20d1c07585192c02130414385b304e205820b1c17b00ba018427f850703c105660a0817b00ba018428b850482830114025845302f621a402e805b00be01840c281fd0282070c4378883110a341443a414182f605640a0890a82b30114025845311e505060c2817b0142305c43481fd09fe012c00c8017008a050444188770bde0eec106912108be21b428a833f0712056475e81631fad08360258045041a12fc132414190d205ec0fe80450096114c02d805f08c2050414382c102c214d448a41fd830a07f429f80450096114c0bd82e311ca118c1338ed485c70114025845305c614a429788e685c705ec050853f05a30114025845304ce0c520f0c04b008a011c23181e107250ae629f80450096114c0bd830f121a14bc47d41fd830a0114025845302f621a40fe88e511f623d447e8345112107f629f804b008a1bac49f4185808a012c229817b120a23b449f81850a7e14bc37581a5808a012c22988ed008e0e4c43c817b0092305c0fe892520fa0b8c0e590ff06da22c20c2c0450096114c476893f10d221e40bd804709fe11840e1854d1cf105ee43e817b069a152c022817b008e06140d2833f00ba016c02f806105fa339c4348065008a011c1f088de82f7099c00c8017008a011c0bd815f030a21f20bdc17b04ce01140238e7910f905ee376804b0032005c00d804502f60ae41a6808b127e23b20bdc26705a221a402e805b00be01841958ce702f50b46195833700ba017c168433790d2012c00c80170036011403282b9127e21ba195c04b0032011ca1284da86331bb4b7241fd920a07f447643158096011c8158f73206a2204948430f875e13fa184ce231f550b7630583da8583222c44c827311610a56346934082830da44b08ddf028109a645581cb1205099619b911e844b09e4455420d809601140238f9908823b120fec3bb124907864469120838f14ac48a4161809601140b090aa834b13d41a641838c1a5c4a09dc6e3266501de0c193af07fe49040fe869b0c3e10c40d296fb0276)) (q (ReplayFast.packedGroup 6 0x13fc4e0852f0a5200220d2c0d7026e067200fd0c303ce07c40fa81ed00c241d484e90fb20a6007c873419f81fa3f3a036d3ff00da4682030d0c303da0184829413986fa000a01ec03d2b39018686181e703ea41d470d90fa80633d5c01881af21864aec16381ed047a213c9a8402787ee511200fc897073607fc70780db00c243dc0138f572d32007c8618143041243b42c880f91f26130409c82f4804f018487b80db03fe04f407380e9125e3e4c7e794df21da43cc12b84c10e3e3bc200fc2e9003e009c07f9588805300a416741578d36141208bc7c509e101fe2a5967c80d7111403f40559e0a0a22007c48109ba138c27b83d6801726b4005800f00d627ac916805480d727b401ac02112cd003e4a789ad0016003c01a897113d2155cbb2880f080618344988964806b26b4005800f0be20db4b3a8625138227a4306869f139214d4137400f801e277c34b861d09c2253a007c98d001e25c403589de801f277c34b861d255a0d4c13c82150d4a100c30685f1239633f4407877305f24ff4b02400b814e002c4d68403006a003c371918d0a2e27644dc867703fa04ec4ef400f814e26b4201860d006a13fc00789d908461f8c4e4852b0a8d003e306800f0f6e045a007c4ff0fa2155443388630be2253c0ab880d033e59d44b889c9246614ac007419f93824ba44e441578c1a045e5aa8964814f021c4f5400b935a00d435f81171392002c4f58539225d002e28b89b913921afc19184030c1a17c409d815725721f443d187ab055e17dc22484470736276405383b92ce2002c0f182c3043d055e4ef8535129e2704190844d12e241ac4c641178d7e00d408b8f7a82a300844ae4117836213fa043c02112c901564af80211399010629489a4806b117c4d640218b9a311402a89c1034a01040ea81570042045c4c740218c16225442884ff0be609f4346853105ba11a4bae883f0396118c0f4840d08f62114281922710821ef4236819f07e2146c0da91850df2206c286802107720394205963102a225c439b8035010d072e08b898282af010436381cb02ad075602084ff0be609f4346853105ba11a423181a5129e07544b8820f1396265c19289a4841f045c4c441e9822e26120eac6c7047e055e3768244808306940cf860b0a7e055c4b8822924b22724305835f0d1a5ae442191cf11d603243aa823710821ef41f8883f010e07a4020827d0a6e11ec1c3926f24921f1c16f950f05aa131c5fb84f30aaa20720abc1570397072c4a786c7030e0b820e5c157043a253c1b3860b139633fcaf741a58afa1dea05ac6030349015602a819f0b3a02d44d693af13bd02d693388470f0a20fc37b819f0d8e160408b898d1db60b840b180b480ab182c350805512e20a041af86c9041e17cc13e91cf0f6e092c92c843b088237b48c54055929e01540abc60b112a263202ac19f0b3a1b1c02a89df0d160b844e4835d273a074202ac3670fe61a6c99196f107a20754015815700aa0b620cfc5f304fa08a42e0419981ca2f42033cdaf00cd01ae34b806a830f0d1cb00418594ea01944f540bf831a061c06980be81db06640cf80ed00ca4e0c9ea81c12c8503b60cf880b01da0dac4f3897104f20a040c2896913020bac199914881db067c4059383050225c417b81cb00e203b20e5c97b2cce258a0cfc277068e01940cf836b13d5067e0cf81cb0d7e4f2a0e5c34700ca0b820cfc34700ca25c4038828105ee03b61ad80ed210906660cc806505b106663638185a7aa0704376417f994e06140cf8347044a58041248b3706be05fc0e08ac909fe362c4238785033226da0bfc1850492067c1a382252c022cdc1af8ca7029205fc3e98c9a82ff26dc1a387772c022cdc1af83bf05022b24139833920ba423c0e5817f1962252c920853918b9092612491fb0fba08940cf8347034606146538cb7041a0dac01b84ff2706470462e942b0a564f042a24249844a067c1a38185194e32dc106836b006e13fc9c1862d18b908960c28a44833f061411289b6830b06140cf820d0302106428f419f937201940cf8a43049210640c042498c0219f40328185035a47dc14082f100061b8c28f4185849206144dd806514910616124878d05ee0a8c128818504b5094603291392bca0944806425b800609460b086ec8493067c0b18cae838305849ea4163868e058cb8d419f833e32ec0e084ff0dc6491437181a8841b1b8cb72836b022507060cf8cbb194e2b2c2f6827d03820da40c084190492524410642498ac24ab4a8f41c184fa2ce4307820f030217b42aa86a3080a55acb8841a5881a07020cfcca70bda155456581a5080a067c1a38a472c022ce41ae868f229908960328a44843f0894a908014824359c425982aa8033096c60d825f04920994090821f17f614bc50f80191319087e10f8bf88243099412f82510832099c17281210d2e545c50f4121982a09dc5fd8be702421fc4890859d06de4a3c9774267806e287a132d675143d097e12884fe84b71ab412886ef049109460b08249a8d6287a122c27d0329089628b93ea842f13fc42d89b8842718a43dc87a4841b1014234828b0c7100ceb3195550305003e2f884692cda203c91382790c1e101401992350a1e084c10b847d08fe003a0fec59f071907863058a692372210c2e5842281d703ac60a41c789ce330a0ddc53f1232) (q (ReplayFast.packedGroup 6 0x297428c82db13fe28bc15482b70031046eab087130b69033e9fe80ce805b04a429f802d006e1bb2016c45307a60d94032853f28de116400b81232472046c11f853f003a103422c976327c2000c05581d3069e04b4262912d22623c0c0168f9e825b11bc13b4129a44a115c311811b8a7e515c08cc6ed01cb0d0c001401788a60f340d184d50236046426b816f002e012c02d80e48247048c29f8729081a51cc22b86ed0bbe001c2d48052824714fc39481218a46147cb0e848126a9039622b85df258901660728058823b0014597410d8a2e087a006c1a3001904064a4810d027e15040804067ac860194b0082da8053065c032802927aa05ccb724029832e590c0cb806505261164a818099032e01948e093830bce36bc079950300ce045c024813508b21aec09083a90e9a00a42c7801c822f231428f83a70079041604584848207288c5308a010c562922080c14b03ca3eca065c56d09fd00b60f9802d0196098c47140f5a31a06f2078d08f1f7e059474340ef89fe11dc20440418a5e0102073c627008502660de809881cb091c76f82411dd100a6014839881c707ec0fb82c881c308146c140df82860bdc9af953505261c4c0fd958106ce528413040db86ba27aa067c34f000d033603280c984ee06fca3489fe80eb12040d040098286002202bc28d00ea015a013c01f04fa009a062c0650359030eb928c2c818308cc176400980ca002205ac9ef000502ae62582768137433c1a090d080ff01fc63c852918d901fe297852b198101f601089d680f7271c010895e806b272403d803513d501ee03d85150a361bbc095806a80f7146c4f4803513d6263403d851509fe25942fe832f00fa270427f8b8b135901f64a7967512e208b44d6407b806a253c01b89ea80ef00dc4a7403592ca00d403b8971249a210c41f87b70dee4cf44ec929f0b3a354413b4077806a17f428a807706ba13fc4e4898d24560e4433889ad016a276201ac51b13ca146c01a40778a2a13fc28d80771396259c03d83631b1620fc8ad91b480f7146cb0b40778602146c9fe836305221a3c3e1407187a601dc26d406d829e36c2035c281000601864b8807100f5016683c90a304863bca029c29927f9004e32a80128087059c0d940398a5a0c2a018c039129100be0e68a6c804f384c52d401f93e2053c4fd40138cba120408f4009a802064a003c01321ee001c01790f2800f004c0048e15003e004c87b80091f26001c7ab80e11b31007e00990f707de43ca009d01b0a9600247c980071eae0384094801f00263f3c018901b004e040c5748a36804f43e40048f93203605140038f570e421cac0138822806300247c990f9003e001c7ab901b028a00c4032802700ad00c60a280091f2643e400f80071eae0a7c14680278976130c87683f70a0d004e87c801f21e6001c7ab80091f26004c80d814502e23bc40648e3b21da0fdc0138065053e0a3425d8506804f001c7ab80091f2643cc00990f9203605c477880c91c7643b41fb81450cb1004e80d95b321f2007c87980091f26001c7ab80e102523bc40648e3b088243b480d814512d601fc750936701b656ac013871b0e321294392870f21ce0414a1183e9083e0a7ca428012803f122c0048f93000e3d5c00f83fb07ee43b401880ef104500c687390f300123e4c3988797013643e200fc48b288a406a003d0f3203600c400f8fcf0186034c778800721ee00247c980e521f23854220888705fd001e80d803100de001a018c031203604f43a54031a03604f4a3290f707de00247c9801f1f9e066487c401f81d2406ca4f90f7003e0162017c54121f1007e0048f93203603a4a4f90f7025a4c5c25990e709160e5c28a90f91c2a3bc4b6c8ea1018a1504220839e8013406c87c90f3005e002422080531de10026017938b1c1e00bc44e8fcf01ce002487b90f307de43e42a0801f097605d477880c928161c6c3c387c529261d4ca8084b30916439c276856f026643b486182b1023100be00490f721e60fbc87c85411eae00bc0188ef10882010c0b78fcf146e02ac20c93e0806300bc7ab94a90061010e0178f57026e064c06b8031946e067a017c009003e12ec87b90f307de43e42a08f5701fa3f3c0718f0b2d32122c0178ea1086656f403e894e805f002400f84bb21ee43cc1f790f90a823d5c07e8fcf01c63c2cb4c848b026200bc066806b2b721064ade90ed008601f4036803100c2596482993f321f501f687c90f321da10f400f800902ea05dc0ac845321be0d544c2406b8e22002487b90f307de007c25d90f90a823d5c098811680b3057487c401fa7be168400490f721f205d40bb9509003e0574879401f8a7e3f3c7ab80e321ee04c477890f307de0324220940b01561c6c20c8725003e019408189ad09165a64ade8452803f0a7c9c18063020100262a580fd1f9e002426890ed097643e487983e3003e05d408e8ef1019203d438f806b0e32439c1c5870f293e38942528f571d422ef4b10401fa1f2002426890ed21e610f41f180fd0086134c25d81371c1e4a240a9938b01e2068c7ab802f00fa402400180cf0182439c22a879d0336430c00f812f00b103061fd80c10a1101f687c90ed21e610f486f972f063601f4ad9845280fb28fc1b18a10801304dc091936d0b423f3c0d28ea100fa039c7ab8a3701be43e40ba8ef1018a) (ReplayFast.packedGroup 6 0xa6c03ed5e70236000c0138de880db0094005827700a6058414080b480a7058423c800928d60a0400182bd04f2045458d402582c2002492282810166145c0048161041a019492281da8017145c0bf8517001630bc5f78ac9001205840d5860723ce4dcc08a400b8012058428b81a90642291a004c009030a0444066800984ee023c03680250012017c010818712ad00260b0800b0a96145c28c8009068e07047398f83092d0026029802500120584005854b00da145c28c853f0d4e035403184fb00fa000c13e8aa680fb0edc0d18ff30782150c1b78c150c421a6c2cb96f10796000412a82972221014e012816100da146418e80030502061c5ec4025811e058403685170a32009402980a3185e0c74194814f119e000c06282812c6a44dc6144053811e002c2728517004a00246bb8aed010e053c6fd8aca8017023c28c80250016014c03e832906b2053c062830524d64604423877b23e20e1432295bf063901f604780530a7e01b40058161002a02a455380d500c60ce413e80032ec607e410396f1182a0d74495405380a614fc036800b002a02a4031808f0a2e146401293c900fa2fbc5eb8aa508f2101404b848f0ee21e7c3d391fb0eae48d406e858501d6110a03ec07d155e5934564407d8aaa084403e8c2f08f219dc127405380da0054054800b011e1464012800915da014c624807d181d02a60b096e502e6070203ec3590151014e005800915da0ce40b08007068e1adc608400b811e0024005807d15d9002e012808f0a2e010c23c805f00da14642aa867700a6175436192252c02002c4c58963064e02ea029c1610a2e010c33b855529da014c05d808712c502ee010898b0422093a047c06d02c2145c28c80250012023c4ed8969133e26ec33b839d08f2017c4f3800b04fa02e491280b30e52016ca768991042218a410987b901f6125402a84e52999023e0478c1d00da058428b85192dca0d1c0e08e7306ce05cc00a8281150a3e0c153408f8a32316428b80250012023cb268acc811f101415b8cb71a1a18f4b1d406d82c2145c28c8025022601b44a7808f140228c415b8a70811f30640818bda80db253c01281610a2e044c0ad8519001208c44f88a19143a283c509827d0c1616bc72487ed142a16742cf8a1a804b009452e400b8016028a021c151136d009667c80250086058428c96e5068e0704739836702aa05cc00a805f05020b5ca1282a6804b2b8428c802504ee35dc620404380ca2722012c0090a32145c4c48aa117a6329c6018339012e08ec602857d08490026021816100121804a7685190a2e023c05d8025020628c2012c06d0176023c0218161001214640858c59004a392464a40bb811e03040b080090c0253b428c964e811f002402180c100da023c13b80bb04fa05848c6860129da146428b8003227203e40869763024a40cc0ad80251882117c63d410d8372081c3b740bb84fa05848c6860129da146428b8003227202ec0ad95e7024a03e608782c305e502ee0b085190c0253b401280f9185218ac05d40f99c92233c5ec408f80da0304021816100121804a7685190502023c07c8003057a09d43158b1a81f3023c0b0918d00120a0403680c100861804a7683230a32069c00182bd04e64b7458d408f82c205ea036c16100da05ec004816100da2b8c56f918d0a322ab430094ed15420c8c04780251576117c0f0408f80120584571918d0c0253b455080430646007c6d8406d8182010c0b080090c0253b428c847900da2aa408a8ab480db030423c804302c2002430094ed0a3201b40478aae80db03040b080090c0253b403689f1057e5abc54d802501ab035458d406d808605848c6832300d9031691888450faa49ac30586ce8183010c0b0918d00121804a7683230a2e329c0608acd159201b454e40c182c2180428b800929da010c28c8c2f01822fbc1228e4917ba009450940c18086058428b8ca70a3230bc0d58601001253b44ee811f196d010e0b080090c0253b428c8517008626ec617898712ba35dc4db40438086017e14080610165010e004894f014e27ac01289c7049a26aa012c1610c0253b428c867d0a2e1a9c05c8627244a010c22985e7082656f402f92ef29fa00941fc939702825c0c00a937903d603e48b9400984ee002405340a3933e00844ac400982c2146430085170cfa5d0c051810d018a4ad400480c0823f09f40c08ca706f22fca088c08704ed03261948339154d02ee5538be71c922f6205bc00b133902ce0b08002810305843774019806229cc00c8a751062253a00cc01909fe4afc018c03113fe09f400c84ff010228bc23486ed000644e441790328063253c4ff827d003213fc0408a2f0672025c0cb826d022200c2040c01913fe09f428d894f032e0ce40598fef050244e421a8080816713fc35f903928a21652040c197129e1a9c00390150dda1ae4435862524121a64115815b023e38f200cc161017606fc04082930d56006453a860b019229cc0d1894f067a27fc16d827d0006579c52e863b0622294c51d801509ea129c0008525016602dc13f4081943e006453a860b017606fc0648a730102253a064c94f0a3227fc28b8a2f022629740d58a1e81770a7c00c80c914e900660b0894f003229cc4ff93ed105a460405d8123a48a0b6a05dca7313fe0d1450f80bb04221fd200cc161129e)))) (q (q (ReplayFast.packedGroup 6 0x12cc0398686804f008400484592ec6065c2d38d130956010416b4025801200840cb94a901a605c4aa285a6803f035c02d400584ee007c01280090dda009c0108011032e13fc22c9763000a118c85783430042002400884592ec6065c312836d1fce4ab405794a902e2067409e84ae804f00840048011032e13fc03f80050a5614bc56786b717e900960048011032e1164bb1802528d60392012c01f00120044a37946109fe319c89791330146146c13b80ad00f20b4c12e401f80420024008819709fe1164bb1946f00621a9c01b80350dda01ac03e80b90c4e48943948cad1fd2007c2f3851f00a20424023401fa44a5b5c0e780248023007c03080270022002a013c0092ae20f3c96f4011801201840138011020a09da008c00900861bb40108027003e0184acd90390d86056c2cc94890d4e122c28d807b0216020c29585291cf63cac061805701ce02e47bb817d0021020e01082391cf501ee00480430dda008400f803100c240e40ad81a30d4e14b4298817b2066028c73d9225017200cc33d406b801226cc13e81ba80c3010c00486ed0701010e013801f02b61afca3582da808314ac08e4027803e056c0048027008213fc0358061050244e43a286252cea141c00f80210d76010a030c021003e002427f802700c201de15380e9284a006a030c06b0042007c0ad8041001213fc01380610c0a09dc03b80a106861894021c043054901deb3a834280c309dc0048021003e056c020803700d613fc0309675000a0c3416b852b205d01860048021003e056c02084ff00d6009c050946d0c4a01840af80e9054901ae010801f001213fc01384972b362522030c36d0119010601080090dda032480d40278b3200c4849808325be4fdc07f401f803e0a0401380610c4a010406c805a8083009c0108009003e01043a29453020213fa030c0310346008400486ed24be3fcc05e40418062008471e8f210ffd009e005801f0012008401386bf129210d428d8124804f007c3a280090d7e514c4a4401f803e00d400f8003004e00c40d180210d4e1afc093804101421a6405894248083002400d84fe804f009c9e48020804f007c7f7801f0d7e000a00fc061003e00849e4802700820c24b7f814f05ae01ac03b80070d8651ac01093c929521a9c03d407780c2007c010804127920c240a7806b05ae5bfc01394a90d4e1afc35d807700f733d43b486070c2e024465680a880ef0db431285d327ee016a013c0210012009a020c021003e4f240048077004f009c020407780c2007c5528273163652a403d8077183101ee0048061003e2a940108c0b04f6301446b88d52952031c9e4809300620a7c296835d1af248c4281873f0a8a151c0b6868f1b2e0fbc097807b190605aa03dd6b72d5e11c200fc06104fa007c03d89f1004235cc7db407b84fa52a47db808500f60b5c043807715c5021e10c8020810b09f40058fb704f2021c58d969f06f61aec7d6808f06da2aa200fc01f00c101de1b68188803f008413e801f001609e4a5480850d7601dc0438b1b011e2aa401b96751536300454f408f8d4e0b4c54d862700b623fc0484077804209f4194814f04a601dc16b4085a06609f413c8009010a2c6c551846308d22a6c6568a98810b09f4010814f02f601ac03bc46308d22aec6568aac80c301840108077017a023c7db814f15c1018603b80610042021405e808f8062008495a82c31a0102160438031004200245528aa304f22c6c95a80bd057616241b684cf155101de0428aa700120184042827316361bb401080771b35021e550827d180902160108d9b00c2014c03d807705ad01ee6ba802080ef59d41b68ffa80d7002456e827d19c501860308021004e388a030c021004e39847d5822f00420ca44f8403180420194018405b8d4e029404f86050109010e35381d680835a7c9db403380b6129a012c1730b1500864b28033008605fc4c38021137600944d8800909fe26dc4a780372cea268402089708087010c01089ea808709dc28d894f006e02da010c02104ed00ce00489c909fe09dc2f9808704fa27ac0198077135901061ab808e806b00240304025806a0104012800909fe09dc4e4896508f617cc13e894f006e26b40c18407101e489c289814901da010a020c00909fe12ec24d80770081010e1aa898c806b036c012c9c9008612ec012806b04ee0024050807b006a085a03dc96504fa42840049139238e407a035c99d04ee002412c84fe8087014c012800909fe14a48844025804a1a3400484ff0a621b3441f915b00f611ec6bc87bf24624ba405980b50a165cf4200800909fe1a34298806b0086461495483b92c62256a05ac07b004a0a544a7898d029203b2059c02500124242021c043006a267203dc07b004b27244f58025131a09dc35b8964804b002427f852906d60da40cb8281004902b60e38ca6805300240144095812a39fc11a837f028d028e00480a305c902a66488be5029a31e2051c009041602b40a680ca812f04f4aa493171bf9023e193860d08c609f498a9258806300c413b407d801201b6140811880c31bb4001405f86aa0d6c58d405380121bb2012c0611ff1002e27f80098012002c0b0894f28d6017a005c277004a002c004816102f60c84973815b01420a6c09d807c80171464004813b02c2002c012827700a6056c03692e70142) (q (ReplayFast.packedGroup 5 0x1401883470042002400b8067002600345268013001600243769038801b001401883470042002400b806728fe0c5c009800f05261a9c083800d02c6587400880990b9e369c07080e30111005e0098031000a002418c4013806200140108347001e39cc005800924120a0427f834300ed00460188005068e237c2f5820101e9003e0188005068e068c353860524be00440ef800f0026059c8e086d503dd004e0078009000a00c41a3802100224824140851b001608841118013002e0a9c07481170055005e002822100620d1c28d800f118a0c5c00881a325be10cc03792ad0405004e0188005068e00449048342801f003c0048031000a0d1c28d8011090a482414084ff00164e0c1b581db00350046018800503460d1c029925e801f00c40028605068e146c0d1925f05261a9c0068135008a03dc007947f070623140ef8162801f00c4002834700ba00840048066801b0024755400b806200141a3802900410016009800f00220024005800d032e5a0c002869902ee00c40d186a70d7e146cb3f80d127f20b2a009c011001a002c00786d7003e002401081972d06001401b817302ee1164bb1946f0d7e1aec09094530129003e004801100160014a378197001a05dc01b869926665a4cb3f851b2cea11640ee96832ec6000c1868b2a801700341b880090dda00840088197001a05e40bb800508b25d8c353800f09b6008c00b813d00265bac00e80ab008200b40054023801200440cb800d02f251bc9f095c3003e32b4011803a802f003c00880090042065c00686ed02e632342c5815d0559003e00480210022065c00680310dda05e40b9800528de068c353945528a6162c02080332449003600b800d000a00240088197006e59d4b97800f0046166405f4017802e002400884592ec600d200bc00d000a0084004801108b25d8c0cb8017006e5b5c0388a81150a0b5c2968025031a52240ec805916360d8401c402580220d840124017801a00140048011032e00c400b94a901a605c40ce9477258604f49fc82cb0d7e009a00bc005002e010cb978040808700240088197001a06342cc800e802f00240088197001a06342cc8017001f00340028009002251bc3768699255a5a4c007967e802f002400884592ec65a0c501400d800a002400884592ec651bc0cb80310d4e04dc0b7804d002e012c17e800d2e5e00d401380970a36010488482a1225d010600480ee804f0724010400d8012001400881970dda59d402f8009004200440cb80050dda4d5c2e7967508b24ab40ee801d0d3213fca37813700961a9c0268031002e05bcbb181a3004e025c009800d044e146c07895af061a) (ReplayFast.packedGroup 4 0x143769039004a001400c803701de01a431388fe806f001403640358436034400a403384ee000c1be894480630acc13b402f84ee009400280a6801b002c006402d8016514200bc6ed127e3914001400d802e0032015c01f001e002c1b38008802f16ec00b402180420022006c00d000d00a619d833d12c900960058008800b00140b08122800b001400fc00b05b50076032801d02c2001c0089601067a008a00ec01f0646145429f80270026064403281a3090213d40b094d1026a217c14993e10d1200ac01183672b02037c034821d294203f4014970b09b61cf4161856507721fec016804f04c209ac7169759038a181c012923f0a860072016d76303f200ba011c023032900ae29f802700ca217c0c894d10ece20b441b913f0e7e00a40e8810b0c221d82014c29310be068c24084f50292528407e816909b603ec25c970b1e92245c14e87290af10016002812a804f00140e14025800a1192011c00525b5008600286ea803f00141a7401d800a313a00dc0050a4900660028522802f00144bf4013800a148c29284f50029004600293fc801f006413b400d800a0d42005c005010100260678005801200c400283470526003c00593d527060c7c28f804901da04d436a92768017003c004851f002e004c018800500420d1c004806706ee))) (q (ReplayFast.packedGroup 3 0x26007801d0001000e004800f0002000c00a80050a7e01940138293003a13ec009802b002e04d4266818b295200fc0188b211b3e16dc16681b7091215c401e401780ca00ac00084fb09fa055c4e9803f0aea00c2001c00f00ca005c00280010a7e003c01384bb00ca0a4c0c880550056063c2a580fd02e203cc26d801d0036106400180df003d000e00182cd125e153c019894d0a0202747764001800200b427f40018002008401b8065002f074400f4001806e01940d1801902e200843558293007251c4a7b84a70002022cb008016807313fc01b801902e61bb4243968308b2026cbb18138806f065c00cc00f004a) (q (ReplayFast.packedGroup 1 0x8cb00800e8003001c00180010a7e00340d182b500121aa4002800f00c601d434c80348013003400180010a7e0094004800f004e007ca68943303a1) (ReplayFast.packedGroup 0 0xbc13b800b00020044014800d0646)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35178 : (runProg 6 (evenMask 217) (s35178,get4 s35178 0) p35178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h60 h64 h78 h86 h91 h96 h104 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R Z7435 u16 16),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),(R (R Z4920 u15 15) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R Z5559 u109 109),Z1871,Z1871⟩,⟨(R u117 Z2784 117),Z6526,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4114 u15 15),(R (R Z7631 u64 64) u111 111),(R u65 Z202 65)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5066 u86 86),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2112 121),(R (R Z5735 u60 60) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2979 121),(R Z6805 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z461,(R (R Z4579 u60 60) u124 124),(R (R Z7784 u104 104) u111 111),Z461⟩,⟨Z1447,(R Z5192 u86 86),Z1447,Z1447⟩,⟨Z2290,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2290,Z2290⟩,⟨Z3341,(R Z7021 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z748,(R Z4798 u78 78),Z748,Z748⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5360 u60 60) u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2613,Z6182,Z2613,Z2613⟩,⟨Z3617,Z7228,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3839,(R (R Z7460 u16 16) u64 64),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4977 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1940,Z5653,Z1940,Z1940⟩,⟨(R u117 Z2845 117),Z6622,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4186 u86 86),Z7655,(R Z277 u86 86)⟩,⟨Z1299,(R (R Z5107 u86 86) u109 109),Z1299,Z1299⟩,⟨(R u110 Z2167 110),Z5760,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6847 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z541,(R (R Z4682 u60 60) u124 124),(R (R Z7820 u104 104) u111 111),Z541⟩,⟨Z1499,Z5251,Z1499,Z1499⟩,⟨(R u110 (R (R Z2397 u78 78) u109 109) 110),(R Z5871 u120 120),(R u110 (R (R Z2397 u78 78) u109 109) 110),(R u110 (R (R Z2397 u78 78) u109 109) 110)⟩,⟨Z3412,(R Z7073 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4849 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,(R Z5382 u109 109),Z1735,Z1735⟩,⟨Z2670,(R Z6282 u111 111),Z2670,Z2670⟩,⟨Z3674,(R (R Z7291 u64 64) u111 111),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,Z7502,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1134,(R Z5012 u15 15),Z1134,Z1134⟩,⟨Z1986,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1986,Z1986⟩,⟨(R u57 Z2918 57),Z6682,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z332,Z4267,Z7695,Z332⟩,⟨Z1330,(R (R (R Z5145 u60 60) u86 86) u124 124),Z1330,Z1330⟩,⟨Z2198,(R (R Z5792 u109 109) u120 120),Z2198,Z2198⟩,⟨(R u110 Z3203 110),Z6904,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4737 u15 15) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,(R (R Z5282 u60 60) u124 124),Z1518,Z1518⟩,⟨Z2459,Z6010,Z2459,Z2459⟩,⟨Z3458,(R Z7112 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4873 u60 60) u78 78) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3725,(R Z7337 u104 104),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4034 u78 78) u120 120),(R Z7572 u104 104),(R u68 Z163 68)⟩,⟨Z1172,(R (R Z5035 u15 15) u109 109),Z1172,Z1172⟩,⟨Z2036,Z5715,Z2036,Z2036⟩,⟨(R u121 Z2939 121),(R Z6764 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4501 u60 60) u124 124),Z7743,(R u1 Z389 1)⟩,⟨(R u27 Z1352 27),(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2240 u111 111),Z5816,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3263 u111 111),(R Z6970 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z657,(R (R Z4761 u78 78) u86 86),Z657,Z657⟩,⟨(R u27 Z1564 27),(R (R Z5310 u60 60) u124 124),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2560,(R Z6090 u111 111),Z2560,Z2560⟩,⟨Z3543,(R Z7157 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z970,(R Z4897 u78 78),Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5534 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3760,(R Z7397 u64 64),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R (R Z7441 u16 16) u111 111),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4942 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),(R Z5565 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),Z6550,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4122 u86 86),(R Z7637 u104 104),(R u65 Z212 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5077 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R (R Z5744 u60 60) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2999,Z6821,Z2999,Z2999⟩⟩,⟨⟨Z476,(R (R Z4611 u60 60) u124 124),(R (R Z7795 u64 64) u111 111),Z476⟩,⟨Z1472,(R Z5200 u109 109),Z1472,Z1472⟩,⟨(R Z2294 u124 124),(R (R Z5854 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3355,(R (R Z7035 u64 64) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4818 u78 78) u109 109),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5365 u109 109),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2639,Z6206,Z2639,Z2639⟩,⟨Z3632,(R Z7242 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R (R Z7468 u16 16) u104 104),(R u65 Z33 65)⟩,⟨Z1082,(R (R Z4994 u15 15) u109 109),Z1082,Z1082⟩,⟨(R Z1949 u46 46),(R (R Z5660 u60 60) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2865,Z6634,Z2865,Z2865⟩⟩,⟨⟨(R Z302 u15 15),Z4212,(R Z7666 u64 64),(R Z302 u15 15)⟩,⟨Z1310,(R Z5114 u86 86),Z1310,Z1310⟩,⟨(R u110 Z2175 110),(R Z5766 u109 109),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6857 u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4699 u60 60) u124 124),(R (R Z7831 u64 64) u111 111),(R u4 Z548 4)⟩,⟨(R u32 Z1503 32),(R Z5260 u109 109),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2402,Z5958,Z2402,Z2402⟩,⟨Z3420,(R Z7080 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R Z4854 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z5388,Z1746,Z1746⟩,⟨Z2679,(R Z6302 u16 16),Z2679,Z2679⟩,⟨Z3683,(R Z7296 u16 16),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3963 u60 60) u124 124),Z7514,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R Z5020 u15 15),Z1151,Z1151⟩,⟨Z2001,(R Z5694 u120 120),Z2001,Z2001⟩,⟨(R u57 Z2926 57),(R (R Z6708 u64 64) u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4303 u60 60) u124 124),(R Z7711 u64 64),(R u4 Z341 4)⟩,⟨Z1336,(R (R Z5153 u86 86) u120 120),Z1336,Z1336⟩,⟨Z2215,(R Z5798 u120 120),Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R Z6916 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4743 u15 15) u78 78) u109 109),Z599,Z599⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z5289 u60 60) u109 109) u124 124),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u110 Z2492 110),Z6030,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3498,Z7126,Z3498,Z3498⟩⟩,⟨⟨(R u27 Z928 27),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1797,(R Z5414 u120 120),Z1797,Z1797⟩,⟨(R u53 Z2732 53),Z6370,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3732,Z7353,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4040 u60 60) u78 78) u124 124),Z7579,(R u68 Z167 68)⟩,⟨Z1178,(R (R (R Z5048 u15 15) u60 60) u124 124),Z1178,Z1178⟩,⟨Z2044,Z5719,Z2044,Z2044⟩,⟨(R u121 Z2943 121),(R Z6780 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4536,Z7749,(R u65 Z418 65)⟩,⟨Z1394,(R Z5177 u86 86),Z1394,Z1394⟩,⟨Z2247,(R (R (R Z5825 u60 60) u109 109) u124 124),Z2247,Z2247⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z6979 u111 111),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4767 u78 78) u86 86),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1594,Z5330,Z1594,Z1594⟩,⟨Z2585,(R Z6110 u16 16),Z2585,Z2585⟩,⟨Z3575,(R (R Z7171 u64 64) u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z5540,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),Z6462,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3764,(R (R Z7410 u16 16) u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R Z7445 u16 16),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),(R Z4968 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),(R (R Z5574 u60 60) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),Z6570,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,(R Z4148 u86 86),Z7644,Z225⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5084 u86 86) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2151,(R Z5749 u120 120),Z2151,Z2151⟩,⟨(R u57 Z3013 57),Z6830,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4637 u60 60) u109 109) u124 124),Z7801,(R Z491 u78 78)⟩,⟨Z1479,Z5207,Z1479,Z1479⟩,⟨(R Z2320 u46 46),(R (R Z5861 u60 60) u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,(R Z7052 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z793,(R Z4825 u78 78),Z793,Z793⟩,⟨(R u65 Z1692 65),Z5371,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2648,(R Z6222 u111 111),Z2648,Z2648⟩,⟨Z3641,(R Z7254 u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R (R Z7477 u16 16) u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5001 u15 15),Z1093,Z1093⟩,⟨(R u110 Z1967 110),Z5670,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z2880 u64 64),(R Z6652 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z316,(R Z4240 u120 120),(R (R Z7677 u64 64) u104 104),Z316⟩,⟨Z1317,(R (R (R Z5135 u60 60) u86 86) u124 124),Z1317,Z1317⟩,⟨(R u110 Z2179 110),(R Z5779 u120 120),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z3180 u64 64),(R Z6877 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4711 u60 60) u120 120) u124 124),(R (R Z7842 u64 64) u104 104),(R u4 Z561 4)⟩,⟨Z1510,(R (R Z5265 u60 60) u124 124),Z1510,Z1510⟩,⟨Z2407,Z5974,Z2407,Z2407⟩,⟨Z3427,(R Z7089 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z882,(R Z4859 u78 78),Z882,Z882⟩,⟨Z1761,(R (R Z5393 u109 109) u120 120),Z1761,Z1761⟩,⟨(R Z2715 u120 120),(R Z6318 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3692,(R Z7302 u16 16),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3993 u78 78),(R Z7525 u104 104),(R u4 Z147 4)⟩,⟨Z1157,(R (R Z5025 u15 15) u120 120),Z1157,Z1157⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R (R Z5702 u60 60) u120 120) u124 124),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z2930 121),Z6722,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4307,(R (R Z7731 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1340,(R Z5158 u86 86),Z1340,Z1340⟩,⟨Z2224,Z5806,Z2224,Z2224⟩,⟨Z3237,(R Z6936 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4749 u15 15) u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R Z5295 u60 60) u124 124),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2505 u104 104) u111 111),Z6050,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3528,(R Z7131 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z947,(R (R (R Z4886 u60 60) u78 78) u124 124),Z947,Z947⟩,⟨Z1805,Z5521,Z1805,Z1805⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7364 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4084 u15 15),Z7588,(R u68 Z171 68)⟩,⟨Z1182,(R (R Z5053 u15 15) u120 120),Z1182,Z1182⟩,⟨Z2053,Z5723,Z2053,Z2053⟩,⟨(R u57 Z2951 57),(R Z6784 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4543 u60 60) u124 124),(R Z7757 u104 104),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),(R (R Z5183 u86 86) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2267 u60 60),(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3317,(R Z7000 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z733,(R (R (R Z4781 u60 60) u78 78) u124 124),Z733,Z733⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5337 u60 60) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,Z6138,Z2602,Z2602⟩,⟨Z3593,(R Z7191 u16 16),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4907 u15 15) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R (R Z5548 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6486,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R Z7425 u16 16),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3832,(R Z7451 u16 16),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z4973 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1924,(R Z5583 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2821 53),Z6602,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z249,(R (R Z4176 u86 86) u120 120),(R Z7649 u111 111),Z249⟩,⟨(R u121 Z1279 121),(R Z5103 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2161 u46 46),(R Z5753 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3037 121),(R Z6842 u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z523,(R (R Z4662 u60 60) u124 124),Z7810,Z523⟩,⟨Z1495,(R Z5231 u120 120),Z1495,Z1495⟩,⟨(R u110 Z2388 110),(R (R Z5866 u60 60) u124 124),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3384,(R Z7069 u16 16),Z3384,Z3384⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4842 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1706,(R Z5378 u120 120),Z1706,Z1706⟩,⟨Z2661,Z6266,Z2661,Z2661⟩,⟨Z3647,(R Z7272 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R (R (R Z7487 u16 16) u64 64) u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R Z5005 u15 15),Z1100,Z1100⟩,⟨Z1977,(R (R Z5677 u60 60) u124 124),Z1977,Z1977⟩,⟨(R Z2885 u64 64),(R Z6666 u104 104),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z327,Z4246,Z7689,Z327⟩,⟨Z1325,(R Z5139 u86 86),Z1325,Z1325⟩,⟨Z2186,(R (R Z5786 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u110 Z3196 110),Z6888,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4722 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1514 32),(R (R Z5274 u60 60) u124 124),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2415,Z5994,Z2415,Z2415⟩,⟨Z3446,Z7098,Z3446,Z3446⟩⟩,⟨⟨Z905,(R (R (R Z4865 u60 60) u78 78) u124 124),Z905,Z905⟩,⟨Z1765,(R Z5399 u120 120),Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R Z6338 u16 16) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3712,Z7310,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4012 u78 78),(R (R Z7565 u64 64) u111 111),(R u4 Z158 4)⟩,⟨Z1163,(R (R Z5029 u15 15) u109 109),Z1163,Z1163⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5706 u60 60) u124 124),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z2935 121),Z6738,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4410 u60 60) u124 124),Z7736,(R u68 Z372 68)⟩,⟨(R u27 Z1346 27),(R Z5163 u86 86),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2236 u111 111),(R Z5812 u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3258 u111 111),(R (R Z6945 u16 16) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4756 u78 78) u86 86),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),Z5305,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6070,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3536,(R Z7142 u111 111),Z3536,Z3536⟩⟩,⟨⟨Z966,(R (R (R Z4891 u60 60) u78 78) u124 124),Z966,Z966⟩,⟨Z1815,(R (R Z5529 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u117 Z2742 117),(R Z6426 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3754,(R (R Z7385 u104 104) u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4108 u15 15) u120 120),(R Z7602 u111 111),Z175⟩,⟨(R u32 Z1191 32),(R Z5062 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2089 57),(R (R Z5728 u109 109) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),(R Z6791 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,Z4551,(R (R Z7767 u64 64) u111 111),Z436⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5188 u86 86) u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2272,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2272,Z2272⟩,⟨Z3333,(R Z7010 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z739,(R Z4793 u78 78),Z739,Z739⟩,⟨(R u32 Z1607 32),Z5354,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2608,(R Z6158 u111 111),Z2608,Z2608⟩,⟨Z3613,Z7216,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4912 u15 15) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z5555 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),Z6494,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,(R (R Z7431 u16 16) u111 111),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,(R Z7436 u16 16),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z4926 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z5560 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2785 117),Z6534,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4116 u15 15),Z7633,(R u65 Z206 65)⟩,⟨(R (R Z1231 u86 86) u120 120),(R (R (R Z5070 u60 60) u86 86) u124 124),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u121 Z2117 121),Z5737,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2980 121),Z6809,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z462,Z4604,(R Z7785 u104 104),Z462⟩,⟨Z1469,Z5196,Z1469,Z1469⟩,⟨(R Z2291 u124 124),(R Z5849 u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3351,(R (R Z7026 u64 64) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z752,(R Z4814 u78 78),Z752,Z752⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5361,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2623,Z6186,Z2623,Z2623⟩,⟨Z3618,Z7229,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R (R Z7462 u16 16) u104 104),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4978 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1945 u46 46),Z5654,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6626 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4188 u86 86),(R Z7657 u111 111),(R (R Z279 u78 78) u86 86)⟩,⟨Z1300,(R Z5108 u86 86),Z1300,Z1300⟩,⟨(R u110 Z2169 110),(R Z5763 u109 109),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6850 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4683 u60 60) u124 124),(R Z7821 u104 104),(R Z543 u91 91)⟩,⟨Z1500,(R Z5254 u120 120),Z1500,Z1500⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R (R Z5872 u60 60) u124 124),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨Z3413,(R (R Z7076 u16 16) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R Z4850 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1736,Z5383,Z1736,Z1736⟩,⟨Z2672,Z6286,Z2672,Z2672⟩,⟨Z3675,(R Z7292 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,Z7503,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R Z5015 u15 15),Z1135,Z1135⟩,⟨Z1990,(R Z5686 u109 109),Z1990,Z1990⟩,⟨(R u57 Z2920 57),(R Z6686 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4275,(R Z7696 u64 64),Z334⟩,⟨Z1331,(R Z5146 u86 86),Z1331,Z1331⟩,⟨Z2207,(R (R (R Z5793 u60 60) u109 109) u124 124),Z2207,Z2207⟩,⟨(R u110 Z3204 110),Z6907,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4739 u15 15) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6018 u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3489,(R Z7117 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z916 u86 86),(R Z4875 u78 78),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1790,(R Z5408 u120 120),Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z6354,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3726,(R Z7342 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4037 u60 60) u78 78) u124 124),(R Z7575 u111 111),(R u68 Z164 68)⟩,⟨Z1173,(R (R (R Z5039 u15 15) u60 60) u124 124),Z1173,Z1173⟩,⟨Z2038,Z5716,Z2038,Z2038⟩,⟨(R u121 Z2940 121),Z6768,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4502 u60 60) u124 124),(R Z7745 u111 111),(R u1 Z392 1)⟩,⟨(R u27 Z1358 27),(R (R Z5171 u86 86) u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2241 u111 111),(R (R Z5819 u109 109) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3293,Z6972,Z3293,Z3293⟩⟩,⟨⟨Z658,(R (R (R Z4764 u78 78) u86 86) u120 120),Z658,Z658⟩,⟨(R u27 Z1566 27),(R (R Z5311 u60 60) u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2576,Z6094,Z2576,Z2576⟩,⟨Z3566,(R (R Z7160 u104 104) u111 111),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5535,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2748 117),Z6454,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3761,(R Z7400 u16 16),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7442 u16 16),(R u1 Z15 1)⟩,⟨Z1018,(R (R (R Z4949 u15 15) u60 60) u124 124),Z1018,Z1018⟩,⟨(R u53 Z1891 53),(R Z5568 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),Z6562,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4124 u86 86),Z7641,(R u65 Z213 65)⟩,⟨Z1235,(R Z5078 u86 86),Z1235,Z1235⟩,⟨Z2136,Z5745,Z2136,Z2136⟩,⟨(R u57 Z3010 57),(R Z6823 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z482,(R (R Z4612 u60 60) u124 124),(R Z7796 u64 64),Z482⟩,⟨Z1473,(R Z5204 u120 120),Z1473,Z1473⟩,⟨(R Z2316 u46 46),(R (R (R Z5857 u60 60) u120 120) u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,(R Z7036 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4822 u78 78) u120 120),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1659,Z5366,Z1659,Z1659⟩,⟨Z2645,(R Z6210 u104 104),Z2645,Z2645⟩,⟨Z3633,(R Z7247 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7471 u16 16) u111 111),(R u65 Z34 65)⟩,⟨Z1087,(R Z4995 u15 15),Z1087,Z1087⟩,⟨(R Z1950 u46 46),Z5661,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2869,(R Z6642 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R Z303 u15 15),Z4220,(R Z7670 u111 111),(R Z303 u15 15)⟩,⟨Z1311,(R Z5127 u86 86),Z1311,Z1311⟩,⟨Z2176,(R Z5767 u109 109),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6861,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4706,(R (R Z7834 u104 104) u111 111),(R u4 Z554 4)⟩,⟨(R u32 Z1504 32),Z5261,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2403,Z5962,Z2403,Z2403⟩,⟨Z3422,(R (R Z7081 u16 16) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4855 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1749,Z5389,Z1749,Z1749⟩,⟨(R Z2690 u60 60),(R Z6306 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3684,(R Z7297 u16 16),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3976 u15 15) u78 78),(R Z7516 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,(R (R Z5021 u15 15) u109 109),Z1153,Z1153⟩,⟨Z2003,(R (R Z5695 u60 60) u124 124),Z2003,Z2003⟩,⟨(R u57 Z2927 57),(R Z6710 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4304 u60 60) u124 124),(R Z7715 u111 111),(R u4 Z346 4)⟩,⟨Z1337,(R (R (R Z5154 u60 60) u86 86) u124 124),Z1337,Z1337⟩,⟨Z2217,(R (R Z5799 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z6919,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z606,(R (R Z4744 u15 15) u78 78),Z606,Z606⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5290 u109 109),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u110 Z2493 110),Z6034,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3505,(R Z7127 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z4881 u78 78) u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1799,(R (R Z5415 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2735 53),(R Z6390 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R Z7356 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4046 u78 78),(R Z7582 u104 104),(R u68 Z168 68)⟩,⟨Z1179,(R Z5049 u15 15),Z1179,Z1179⟩,⟨Z2046,Z5720,Z2046,Z2046⟩,⟨(R u121 Z2944 121),(R Z6781 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4538 u120 120),(R Z7751 u111 111),(R u65 Z421 65)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z5179 u86 86) u120 120),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2249,(R Z5827 u109 109),Z2249,Z2249⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z6981 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4773 u78 78),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1595,Z5331,Z1595,Z1595⟩,⟨Z2598,Z6114,Z2598,Z2598⟩,⟨Z3579,(R Z7172 u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z5541,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z6470 u104 104),Z2753,Z2753⟩,⟨Z3775,(R (R Z7422 u16 16) u64 64),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R (R Z7447 u16 16) u104 104),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),(R Z4969 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1909 117),Z5576,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),(R Z6578 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,(R Z4156 u86 86),Z7645,Z228⟩,⟨(R u121 Z1268 121),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2152,(R (R Z5750 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6831,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4638 u60 60) u109 109) u124 124),(R (R Z7805 u104 104) u111 111),(R Z492 u78 78)⟩,⟨Z1481,Z5224,Z1481,Z1481⟩,⟨Z2321,Z5862,Z2321,Z2321⟩,⟨Z3376,(R Z7053 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4838 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1698 65),Z5372,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R Z6234 u16 16),Z2649,Z2649⟩,⟨Z3642,(R Z7256 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R (R (R Z7478 u16 16) u64 64) u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1097,(R Z5002 u15 15),Z1097,Z1097⟩,⟨(R u110 Z1968 110),Z5671,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2881 u64 64),(R Z6654 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z317,(R (R Z4242 u60 60) u124 124),(R Z7681 u64 64),Z317⟩,⟨Z1319,(R Z5136 u86 86),Z1319,Z1319⟩,⟨(R u110 Z2180 110),(R (R Z5780 u60 60) u124 124),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6882 u64 64) u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4714 u120 120),(R (R Z7847 u64 64) u111 111),(R u4 Z566 4)⟩,⟨(R u32 Z1511 32),Z5266,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2409,Z5978,Z2409,Z2409⟩,⟨Z3430,(R Z7094 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z885,(R Z4862 u78 78),Z885,Z885⟩,⟨Z1762,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1762,Z1762⟩,⟨(R Z2716 u124 124),(R Z6322 u16 16),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3696,(R (R Z7304 u16 16) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3994 u78 78),(R Z7530 u64 64),(R u4 Z152 4)⟩,⟨Z1158,(R (R (R Z5026 u15 15) u60 60) u124 124),Z1158,Z1158⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5703 u120 120),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u121 Z2932 121),(R Z6728 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4380,(R Z7732 u64 64),(R u68 Z365 68)⟩,⟨(R u27 Z1342 27),(R Z5159 u86 86),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2225,(R Z5807 u120 120),Z2225,Z2225⟩,⟨Z3242,(R Z6938 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4750 u15 15) u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1553,(R (R Z5300 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2507,Z6054,Z2507,Z2507⟩,⟨Z3530,(R Z7134 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z950,(R Z4888 u78 78),Z950,Z950⟩,⟨Z1808,(R Z5524 u109 109),Z1808,Z1808⟩,⟨(R u117 Z2739 117),Z6410,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R Z7367 u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4088 u15 15),(R Z7594 u111 111),(R u68 Z172 68)⟩,⟨(R u32 Z1184 32),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2055,Z5724,Z2055,Z2055⟩,⟨(R u57 Z2952 57),(R (R Z6787 u16 16) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4544 u60 60) u124 124),(R (R Z7758 u64 64) u104 104),(R u65 Z428 65)⟩,⟨(R u32 Z1406 32),(R (R (R Z5184 u60 60) u86 86) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2268 u60 60),(R (R Z5833 u109 109) u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3321,(R Z7006 u111 111),Z3321,Z3321⟩⟩,⟨⟨Z734,(R Z4785 u78 78),Z734,Z734⟩,⟨(R (R Z1602 u91 91) u96 96),Z5338,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2605,Z6142,Z2605,Z2605⟩,⟨Z3594,(R (R Z7199 u16 16) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4909 u15 15) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5550,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6489 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,(R Z7426 u16 16),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R (R Z7452 u16 16) u64 64),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R Z4974 u15 15),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R (R Z5584 u60 60) u124 124),Z1928,Z1928⟩,⟨(R u53 Z2822 53),(R Z6606 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z250,(R (R (R Z4177 u60 60) u86 86) u124 124),Z7650,Z250⟩,⟨(R u121 Z1280 121),(R Z5104 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2163 110),(R Z5757 u120 120),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z3039 121),Z6843,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z526,(R (R Z4663 u60 60) u124 124),(R (R Z7816 u64 64) u111 111),Z526⟩,⟨Z1496,(R (R Z5232 u60 60) u124 124),Z1496,Z1496⟩,⟨(R u110 Z2391 110),(R (R Z5867 u60 60) u124 124),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3385,(R Z7070 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z4845 u78 78) u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1712,(R (R Z5379 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2665,(R Z6270 u104 104),Z2665,Z2665⟩,⟨Z3649,(R Z7275 u111 111),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,(R (R Z7488 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,(R (R (R Z5009 u15 15) u60 60) u124 124),Z1101,Z1101⟩,⟨Z1981,Z5678,Z1981,Z1981⟩,⟨(R u57 Z2914 57),(R (R Z6669 u64 64) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z328,Z4250,(R Z7691 u104 104),Z328⟩,⟨Z1326,(R (R Z5140 u86 86) u109 109),Z1326,Z1326⟩,⟨Z2189,(R (R Z5787 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u110 Z3198 110),Z6892,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4726 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1515 32),Z5275,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2418,Z5998,Z2418,Z2418⟩,⟨Z3451,Z7107,Z3451,Z3451⟩⟩,⟨⟨(R Z911 u86 86),(R Z4867 u78 78),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1782,(R (R Z5400 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z6342 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3713,Z7323,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4026 u78 78),Z7567,(R u68 Z160 68)⟩,⟨Z1164,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1164,Z1164⟩,⟨(R Z2029 u111 111),Z5708,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2936 121),Z6740,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4411 u60 60) u124 124),(R Z7738 u111 111),(R u68 Z377 68)⟩,⟨(R u27 Z1347 27),(R Z5164 u86 86),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R Z2237 u111 111),(R Z5813 u120 120),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3259,(R Z6958 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4757 u78 78) u86 86),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6074,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,(R Z7144 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R Z967 u91 91),(R Z4893 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1816,Z5531,Z1816,Z1816⟩,⟨(R u117 Z2743 117),(R Z6428 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3756,(R (R Z7387 u64 64) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z7604 u64 64),(R u1 Z176 1)⟩,⟨(R u32 Z1193 32),(R Z5063 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2095 57),(R (R (R Z5729 u60 60) u109 109) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2956 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z440,Z4552,(R Z7768 u64 64),Z440⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5189 u86 86) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2273,(R Z5837 u109 109),Z2273,Z2273⟩,⟨Z3335,(R Z7013 u111 111),Z3335,Z3335⟩⟩,⟨⟨Z742,(R (R Z4795 u78 78) u120 120),Z742,Z742⟩,⟨(R u32 Z1608 32),(R Z5355 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2609,Z6162,Z2609,Z2609⟩,⟨Z3614,Z7220,Z3614,Z3614⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4913 u15 15) u86 86) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),(R (R Z5556 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),Z6502,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,(R Z7432 u16 16),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3803,(R (R Z7438 u16 16) u104 104),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R (R Z4933 u15 15) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R (R Z5562 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2787 117),Z6538,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4118 u15 15),Z7634,(R u65 Z207 65)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5072 u86 86),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5740 u60 60) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2981 121),Z6819,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z464,(R Z4608 u120 120),(R (R Z7786 u64 64) u104 104),Z464⟩,⟨Z1470,Z5198,Z1470,Z1470⟩,⟨(R Z2292 u124 124),(R (R Z5850 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3352,(R Z7028 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R Z753 u111 111),(R Z4815 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5362,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2634,Z6194,Z2634,Z2634⟩,⟨Z3619,(R Z7237 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R Z7466 u16 16),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z4991 u15 15),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1946 u46 46),(R Z5655 u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2847 117),(R Z6628 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4190,(R Z7659 u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨Z1302,(R (R Z5111 u86 86) u120 120),Z1302,Z1302⟩,⟨(R u110 Z2173 110),(R (R Z5764 u109 109) u120 120),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6853 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4696 u120 120),(R (R Z7822 u64 64) u104 104),(R Z544 u91 91)⟩,⟨(R u32 Z1501 32),(R (R Z5255 u60 60) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z5947,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3415,(R Z7077 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4851 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1738,(R Z5386 u120 120),Z1738,Z1738⟩,⟨Z2673,(R Z6294 u16 16),Z2673,Z2673⟩,⟨Z3677,(R Z7294 u16 16),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,Z7510,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z5017 u15 15) u120 120),Z1137,Z1137⟩,⟨Z1995,(R (R Z5690 u60 60) u124 124),Z1995,Z1995⟩,⟨(R u57 Z2921 57),(R Z6688 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4298 u120 120),(R Z7699 u104 104),(R u4 Z335 4)⟩,⟨Z1334,(R Z5147 u86 86),Z1334,Z1334⟩,⟨Z2210,(R Z5794 u109 109),Z2210,Z2210⟩,⟨Z3206,Z6910,Z3206,Z3206⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4740 u15 15) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1520,Z5284,Z1520,Z1520⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6022,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3493,Z7118,Z3493,Z3493⟩⟩,⟨⟨Z917,(R (R Z4876 u78 78) u109 109),Z917,Z917⟩,⟨Z1792,(R (R Z5409 u60 60) u124 124),Z1792,Z1792⟩,⟨(R u53 Z2729 53),Z6358,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3727,Z7343,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4038 u60 60) u78 78) u124 124),Z7576,(R u68 Z165 68)⟩,⟨Z1176,(R Z5041 u15 15),Z1176,Z1176⟩,⟨Z2040,(R Z5717 u109 109),Z2040,Z2040⟩,⟨(R u121 Z2941 121),Z6769,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4520,Z7746,(R u1 Z398 1)⟩,⟨(R u27 Z1363 27),(R (R Z5174 u86 86) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2242,(R (R (R Z5820 u60 60) u109 109) u124 124),Z2242,Z2242⟩,⟨(R (R Z3311 u120 120) u124 124),Z6973,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z660,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),Z660,Z660⟩,⟨(R u27 Z1571 27),Z5312,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2581,(R Z6098 u64 64),Z2581,Z2581⟩,⟨Z3572,(R (R Z7162 u64 64) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4899 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z5538 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z6456,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3762,(R Z7401 u16 16),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R (R Z7443 u16 16) u64 64),(R u1 Z17 1)⟩,⟨Z1023,(R Z4950 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1900 117),(R (R Z5569 u60 60) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2809 53),(R Z6566 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4126 u86 86),(R Z7642 u64 64),(R u65 Z218 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5079 u86 86),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2140,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2140,Z2140⟩,⟨(R u57 Z3011 57),(R Z6828 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4620,(R Z7797 u104 104),(R Z487 u78 78)⟩,⟨Z1474,(R (R Z5205 u60 60) u124 124),Z1474,Z1474⟩,⟨(R Z2318 u46 46),(R Z5859 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,(R Z7038 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z4823 u60 60) u78 78) u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5369 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,(R Z6212 u104 104),Z2646,Z2646⟩,⟨Z3635,Z7250,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R (R Z7473 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z4998 u15 15) u120 120),Z1088,Z1088⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨Z2871,Z6646,Z2871,Z2871⟩⟩,⟨⟨(R Z306 u15 15),(R Z4237 u120 120),(R Z7672 u64 64),(R Z306 u15 15)⟩,⟨Z1315,(R (R Z5130 u86 86) u109 109),Z1315,Z1315⟩,⟨Z2177,(R (R Z5771 u60 60) u124 124),Z2177,Z2177⟩,⟨Z3158,(R (R Z6871 u104 104) u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z555 4),Z4708,(R (R Z7836 u64 64) u104 104),(R u4 Z555 4)⟩,⟨Z1508,Z5263,Z1508,Z1508⟩,⟨Z2404,Z5966,Z2404,Z2404⟩,⟨Z3424,Z7083,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,(R Z5390 u109 109),Z1755,Z1755⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6310 u16 16),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3689,(R Z7298 u16 16),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3982 u78 78),Z7520,(R u4 Z145 4)⟩,⟨Z1154,(R Z5022 u15 15),Z1154,Z1154⟩,⟨Z2016,(R (R Z5699 u60 60) u124 124),Z2016,Z2016⟩,⟨(R u57 Z2928 57),(R Z6716 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4305,(R (R Z7722 u64 64) u104 104),(R u4 Z347 4)⟩,⟨Z1338,(R Z5156 u86 86),Z1338,Z1338⟩,⟨Z2219,Z5801,Z2219,Z2219⟩,⟨(R Z3234 u64 64),Z6923,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z608,(R (R Z4746 u15 15) u78 78),Z608,Z608⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5291 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u110 Z2496 110),Z6038,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3506,Z7128,Z3506,Z3506⟩⟩,⟨⟨Z940,(R (R Z4882 u78 78) u109 109),Z940,Z940⟩,⟨Z1802,(R (R Z5416 u60 60) u124 124),Z1802,Z1802⟩,⟨(R u53 Z2736 53),Z6394,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3735,(R Z7359 u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4076 u15 15),Z7586,(R u68 Z169 68)⟩,⟨Z1180,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z1180,Z1180⟩,⟨Z2050,(R Z5721 u120 120),Z2050,Z2050⟩,⟨(R u121 Z2945 121),(R Z6782 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u120 120),(R Z7753 u64 64),(R u65 Z422 65)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R (R Z5180 u60 60) u86 86) u124 124),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2264,(R (R Z5828 u109 109) u120 120),Z2264,Z2264⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z6991 u64 64),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4774 u78 78),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1599,(R Z5332 u109 109),Z1599,Z1599⟩,⟨Z2600,Z6126,Z2600,Z2600⟩,⟨Z3589,(R Z7189 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z984 4),(R Z4903 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z5543 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z6481 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z7423 u16 16),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7448 u16 16),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z4970 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R (R Z5578 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R Z6580 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z242,(R Z4166 u86 86),(R Z7646 u104 104),Z242⟩,⟨(R u121 Z1270 121),(R Z5086 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2157 u46 46),(R (R Z5751 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6838 u64 64),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z493,(R (R (R Z4640 u60 60) u109 109) u124 124),(R Z7806 u104 104),Z493⟩,⟨Z1485,Z5226,Z1485,Z1485⟩,⟨(R u110 Z2385 110),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u110 Z2385 110),(R u110 Z2385 110)⟩,⟨Z3380,Z7057,Z3380,Z3380⟩⟩,⟨⟨(R Z806 u78 78),(R Z4839 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1700 65),(R Z5374 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6254,Z2659,Z2659⟩,⟨Z3644,(R Z7259 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R (R Z7480 u16 16) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R Z5003 u15 15),Z1098,Z1098⟩,⟨(R u110 Z1970 110),(R Z5672 u109 109),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2882,(R (R Z6662 u104 104) u111 111),Z2882,Z2882⟩⟩,⟨⟨Z322,(R (R Z4243 u60 60) u124 124),(R (R Z7686 u64 64) u111 111),Z322⟩,⟨Z1320,(R Z5137 u86 86),Z1320,Z1320⟩,⟨(R u110 Z2181 110),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6883 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4720 u120 120),(R Z7848 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1512 32),(R Z5269 u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2412,Z5982,Z2412,Z2412⟩,⟨Z3443,Z7095,Z3443,Z3443⟩⟩,⟨⟨Z888,(R Z4863 u78 78),Z888,Z888⟩,⟨Z1763,(R Z5395 u109 109),Z1763,Z1763⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z6326 u16 16) u104 104),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3707,(R Z7305 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4004 u78 78),(R Z7533 u104 104),(R u4 Z154 4)⟩,⟨Z1160,(R Z5027 u15 15),Z1160,Z1160⟩,⟨(R Z2026 u104 104),(R Z5704 u120 120),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2933 121),(R Z6733 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4405 u120 120),Z7733,(R u68 Z366 68)⟩,⟨(R u27 Z1343 27),(R (R Z5161 u86 86) u120 120),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2230,(R (R Z5808 u60 60) u124 124),Z2230,Z2230⟩,⟨Z3244,(R (R Z6940 u16 16) u104 104),Z3244,Z3244⟩⟩,⟨⟨Z637,(R (R Z4752 u78 78) u86 86),Z637,Z637⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5303 u120 120),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6058,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3531,Z7135,Z3531,Z3531⟩⟩,⟨⟨Z956,(R Z4889 u78 78),Z956,Z956⟩,⟨Z1813,Z5525,Z1813,Z1813⟩,⟨(R u117 Z2740 117),Z6414,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R Z7369 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4092 u15 15) u109 109),(R Z7596 u64 64),(R u68 Z173 68)⟩,⟨Z1186,(R (R (R Z5055 u15 15) u60 60) u124 124),Z1186,Z1186⟩,⟨Z2083,(R Z5725 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z6788 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4548,(R Z7760 u111 111),(R u65 Z430 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5186 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2269,(R (R Z5834 u109 109) u120 120),Z2269,Z2269⟩,⟨Z3323,(R Z7008 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z736,(R Z4789 u78 78),Z736,Z736⟩,⟨(R Z1603 u96 96),Z5339,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2606,(R Z6146 u104 104),Z2606,Z2606⟩,⟨Z3595,(R Z7200 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4910 u15 15) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5551 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6490 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,(R (R Z7428 u16 16) u104 104),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3835,(R (R Z7455 u16 16) u104 104),(R u65 Z27 65)⟩,⟨(R u117 Z1064 117),(R (R Z4975 u15 15) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R (R Z5585 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z6610,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z251,(R (R (R Z4178 u60 60) u86 86) u124 124),(R Z7651 u64 64),Z251⟩,⟨(R Z1282 u91 91),(R Z5105 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2164,(R (R Z5758 u60 60) u124 124),Z2164,Z2164⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6845 u111 111),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z532,(R (R Z4664 u60 60) u124 124),(R Z7817 u64 64),Z532⟩,⟨Z1497,Z5234,Z1497,Z1497⟩,⟨(R u110 (R Z2395 u109 109) 110),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u110 (R Z2395 u109 109) 110),(R u110 (R Z2395 u109 109) 110)⟩,⟨Z3386,(R Z7071 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4846 u60 60) u78 78) u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1729,Z5380,Z1729,Z1729⟩,⟨Z2666,(R Z6272 u104 104),Z2666,Z2666⟩,⟨Z3651,(R (R Z7280 u104 104) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,Z7499,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1102,(R Z5010 u15 15),Z1102,Z1102⟩,⟨Z1982,Z5679,Z1982,Z1982⟩,⟨(R u57 Z2916 57),(R (R Z6670 u64 64) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z329,Z4252,Z7692,Z329⟩,⟨Z1328,(R Z5143 u86 86),Z1328,Z1328⟩,⟨Z2194,(R Z5789 u109 109),Z2194,Z2194⟩,⟨Z3199,(R Z6898 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4727 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1516 32),(R Z5277 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2426 u15 15),Z6002,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3455,Z7108,Z3455,Z3455⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z4868 u78 78) u109 109),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R (R Z6346 u16 16) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3719,Z7333,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4028 u78 78),Z7568,(R u68 Z161 68)⟩,⟨Z1165,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),Z1165,Z1165⟩,⟨Z2032,(R Z5713 u120 120),Z2032,Z2032⟩,⟨(R u121 Z2937 121),(R Z6747 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4412 u60 60) u124 124),Z7739,(R Z384 u104 104)⟩,⟨(R u27 Z1348 27),(R (R Z5165 u86 86) u109 109),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R Z2238 u111 111),(R (R Z5814 u60 60) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3260 u111 111),Z6959,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4758 u78 78) u86 86),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5308 u120 120),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6078 u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,(R Z7151 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4894 u78 78) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1817,Z5532,Z1817,Z1817⟩,⟨(R u117 Z2744 117),Z6442,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3758,(R Z7391 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4112 u15 15) u60 60) u124 124),(R Z7615 u111 111),(R u1 Z180 1)⟩,⟨(R u32 Z1197 32),(R Z5064 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2100 57),(R Z5730 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2977 121),Z6796,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z453,(R (R Z4577 u60 60) u124 124),(R Z7770 u104 104),Z453⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5190 u60 60) u86 86) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2275,(R (R Z5840 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3337,(R Z7015 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z743,(R (R (R Z4796 u60 60) u78 78) u124 124),Z743,Z743⟩,⟨(R u32 Z1611 32),Z5356,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2610,(R Z6166 u64 64),Z2610,Z2610⟩,⟨Z3615,(R Z7221 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4917 u15 15) u86 86) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z5557,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),(R Z6510 u104 104),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3792,(R (R Z7433 u16 16) u64 64),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R Z7439 u16 16),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4934 u15 15) u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,(R Z6546 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),(R Z4120 u15 15),Z7635,(R u65 Z208 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5074 u86 86),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z5742,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2982 121),Z6820,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z469,(R (R Z4610 u60 60) u124 124),(R Z7790 u64 64),Z469⟩,⟨Z1471,Z5199,Z1471,Z1471⟩,⟨(R Z2293 u124 124),(R (R Z5851 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,(R Z7030 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z754 u111 111),(R Z4816 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5364,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2635,Z6202,Z2635,Z2635⟩,⟨Z3620,Z7238,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R (R Z7467 u16 16) u64 64),(R u65 Z32 65)⟩,⟨Z1081,(R Z4993 u15 15),Z1081,Z1081⟩,⟨(R Z1948 u46 46),(R Z5659 u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2848 117),(R Z6630 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z281,Z4198,Z7662,Z281⟩,⟨Z1305,(R (R (R Z5112 u60 60) u86 86) u124 124),Z1305,Z1305⟩,⟨(R u110 Z2174 110),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6855 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z546,(R (R Z4698 u60 60) u124 124),(R Z7824 u111 111),Z546⟩,⟨(R u32 Z1502 32),Z5259,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u110 (R Z2400 u78 78) 110),Z5954,(R u110 (R Z2400 u78 78) 110),(R u110 (R Z2400 u78 78) 110)⟩,⟨Z3417,(R (R Z7079 u16 16) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R Z4852 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5387 u60 60) u124 124),Z1744,Z1744⟩,⟨Z2678,(R Z6298 u16 16),Z2678,Z2678⟩,⟨Z3679,(R Z7295 u16 16),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R Z7511 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R (R (R Z5018 u15 15) u60 60) u124 124),Z1146,Z1146⟩,⟨Z1998,Z5692,Z1998,Z1998⟩,⟨(R u57 Z2922 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4302 u60 60) u124 124),(R Z7704 u64 64),(R u4 Z340 4)⟩,⟨Z1335,(R (R Z5149 u86 86) u109 109),Z1335,Z1335⟩,⟨Z2212,(R Z5795 u109 109),Z2212,Z2212⟩,⟨Z3211,(R Z6914 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4742 u15 15) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,(R (R Z5288 u109 109) u120 120),Z1533,Z1533⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6026 u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3496,(R Z7122 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u27 Z922 27),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1796,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1796,Z1796⟩,⟨(R u53 Z2731 53),Z6362,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3729,(R Z7352 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7577 u64 64),(R u68 Z166 68)⟩,⟨Z1177,(R (R (R Z5044 u15 15) u60 60) u124 124),Z1177,Z1177⟩,⟨Z2042,Z5718,Z2042,Z2042⟩,⟨(R u121 Z2942 121),(R Z6779 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4524 u109 109),(R Z7747 u64 64),(R u65 Z415 65)⟩,⟨(R u27 Z1367 27),(R (R (R Z5175 u60 60) u86 86) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2243,(R Z5822 u109 109),Z2243,Z2243⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z6976 u104 104),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z669,(R (R Z4766 u78 78) u86 86),Z669,Z669⟩,⟨Z1593,Z5328,Z1593,Z1593⟩,⟨Z2582,(R Z6100 u64 64),Z2582,Z2582⟩,⟨Z3574,(R Z7166 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4900 u78 78) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5539 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6458,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R Z7402 u16 16),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7444 u16 16),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z4967 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),(R Z5573 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),(R Z6568 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4134 u86 86),Z7643,(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R (R Z5080 u86 86) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,(R Z5748 u120 120),Z2145,Z2145⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6829,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4636 u109 109) u120 120),(R Z7800 u111 111),(R Z488 u78 78)⟩,⟨Z1476,Z5206,Z1476,Z1476⟩,⟨(R Z2319 u46 46),(R (R Z5860 u60 60) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3373,Z7043,Z3373,Z3373⟩⟩,⟨⟨Z791,(R Z4824 u78 78),Z791,Z791⟩,⟨(R u65 Z1689 65),(R (R Z5370 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2647,Z6214,Z2647,Z2647⟩,⟨Z3637,Z7252,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R (R (R Z7476 u16 16) u104 104) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R (R (R Z4999 u15 15) u60 60) u124 124),Z1090,Z1090⟩,⟨(R u110 Z1959 110),(R (R Z5669 u60 60) u124 124),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2878,(R Z6650 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z315,(R Z4238 u120 120),(R (R Z7675 u104 104) u111 111),Z315⟩,⟨Z1316,(R (R Z5134 u86 86) u120 120),Z1316,Z1316⟩,⟨Z2178,(R (R Z5776 u60 60) u124 124),Z2178,Z2178⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6873 u64 64) u104 104),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4709 u60 60) u120 120) u124 124),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u4 Z560 4)⟩,⟨Z1509,(R Z5264 u120 120),Z1509,Z1509⟩,⟨Z2406,(R Z5970 u16 16),Z2406,Z2406⟩,⟨Z3425,Z7085,Z3425,Z3425⟩⟩,⟨⟨Z864,(R Z4858 u78 78),Z864,Z864⟩,⟨Z1760,(R Z5392 u109 109),Z1760,Z1760⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6314 u16 16),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3691,(R (R Z7301 u16 16) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3987 u78 78),Z7522,(R u4 Z146 4)⟩,⟨Z1155,(R Z5023 u15 15),Z1155,Z1155⟩,⟨Z2022,Z5700,Z2022,Z2022⟩,⟨(R u57 Z2929 57),Z6718,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4306,(R Z7726 u64 64),(R u4 Z353 4)⟩,⟨Z1339,(R (R Z5157 u86 86) u109 109),Z1339,Z1339⟩,⟨Z2223,(R (R Z5804 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R Z6932 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),Z609,Z609⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5294 u120 120),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2499,(R Z6042 u16 16),Z2499,Z2499⟩,⟨Z3527,Z7129,Z3527,Z3527⟩⟩,⟨⟨Z944,(R (R Z4885 u78 78) u120 120),Z944,Z944⟩,⟨Z1803,Z5417,Z1803,Z1803⟩,⟨(R u117 Z2737 117),(R Z6398 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R Z7361 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4080 u15 15),(R Z7587 u64 64),(R u68 Z170 68)⟩,⟨Z1181,(R (R Z5052 u15 15) u120 120),Z1181,Z1181⟩,⟨Z2052,(R (R Z5722 u60 60) u124 124),Z2052,Z2052⟩,⟨Z2946,(R Z6783 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4542 u60 60) u124 124),(R (R Z7756 u104 104) u111 111),(R u65 Z424 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z5182 u86 86),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R Z2266 u60 60),(R (R (R Z5829 u60 60) u109 109) u124 124),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z6998 u111 111),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z732,(R (R Z4780 u78 78) u120 120),Z732,Z732⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5336 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2601,Z6130,Z2601,Z2601⟩,⟨Z3591,(R Z7190 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4904 u15 15) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R Z5547 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R Z6482 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z7424 u16 16),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3831,(R (R Z7450 u16 16) u111 111),(R u65 Z24 65)⟩,⟨(R u53 Z1039 53),(R (R Z4971 u15 15) u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1919 u109 109),(R (R (R Z5581 u60 60) u120 120) u124 124),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2820 53),Z6594,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z248,(R (R Z4174 u86 86) u120 120),Z7647,Z248⟩,⟨(R u121 Z1271 121),(R Z5087 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),Z5752,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z3036 121),Z6839,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4651,(R (R Z7807 u64 64) u104 104),(R Z515 u15 15)⟩,⟨Z1487,(R Z5227 u109 109),Z1487,Z1487⟩,⟨(R u110 Z2386 110),(R Z5864 u120 120),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3382,(R Z7068 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4841 u78 78) u109 109),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1703 65),Z5376,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6262,Z2660,Z2660⟩,⟨Z3645,(R Z7264 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R (R Z7482 u16 16) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1099,(R (R Z5004 u15 15) u109 109),Z1099,Z1099⟩,⟨(R Z1973 u104 104),(R Z5676 u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2883 u64 64),(R (R Z6664 u104 104) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z323,Z4245,Z7688,Z323⟩,⟨Z1322,(R Z5138 u86 86),Z1322,Z1322⟩,⟨Z2182,(R Z5785 u120 120),Z2182,Z2182⟩,⟨(R Z3183 u46 46),(R Z6886 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4721 u60 60) u124 124),(R (R Z7852 u64 64) u111 111),(R u68 Z577 68)⟩,⟨(R u32 Z1513 32),(R Z5273 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2413,Z5990,Z2413,Z2413⟩,⟨Z3445,Z7096,Z3445,Z3445⟩⟩,⟨⟨Z899,(R (R Z4864 u78 78) u120 120),Z899,Z899⟩,⟨Z1764,(R Z5396 u109 109),Z1764,Z1764⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6330 u16 16),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3710,(R (R Z7306 u16 16) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4008 u78 78),(R (R Z7556 u64 64) u104 104),(R u4 Z156 4)⟩,⟨Z1161,(R Z5028 u15 15),Z1161,Z1161⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5705 u60 60) u124 124),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z2934 121),Z6737,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4407 u120 120),(R Z7735 u104 104),(R u68 Z371 68)⟩,⟨(R u27 Z1344 27),(R (R (R Z5162 u60 60) u86 86) u124 124),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2235,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2235,Z2235⟩,⟨Z3246,(R (R Z6943 u16 16) u111 111),Z3246,Z3246⟩⟩,⟨⟨Z639,(R (R Z4754 u78 78) u86 86),Z639,Z639⟩,⟨(R u32 Z1555 32),(R (R Z5304 u60 60) u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6066,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R Z7136 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4890 u78 78) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,(R Z5528 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2741 117),Z6418,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3753,(R Z7380 u111 111),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4104 u15 15),(R Z7599 u104 104),(R u68 Z174 68)⟩,⟨(R u32 Z1187 32),(R Z5061 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2086 57),(R Z5727 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),(R (R Z6790 u16 16) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4549,(R Z7762 u64 64),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2270,(R (R (R Z5835 u60 60) u109 109) u124 124),Z2270,Z2270⟩,⟨Z3331,Z7009,Z3331,Z3331⟩⟩,⟨⟨Z737,(R Z4790 u78 78),Z737,Z737⟩,⟨(R (R Z1604 u91 91) u96 96),Z5352,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2607,Z6150,Z2607,Z2607⟩,⟨Z3596,(R (R Z7201 u16 16) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4911 u15 15) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z5552,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),(R Z6492 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,(R Z7429 u16 16),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3837,(R Z7456 u16 16),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4976 u15 15) u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z5586,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z6618 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4182 u86 86),Z7653,(R (R Z275 u78 78) u86 86)⟩,⟨Z1288,(R Z5106 u86 86),Z1288,Z1288⟩,⟨Z2166,Z5759,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6846,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4681 u60 60) u124 124),(R Z7818 u104 104),(R Z540 u91 91)⟩,⟨Z1498,Z5247,Z1498,Z1498⟩,⟨(R u110 (R (R Z2396 u78 78) u109 109) 110),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u110 (R (R Z2396 u78 78) u109 109) 110),(R u110 (R (R Z2396 u78 78) u109 109) 110)⟩,⟨Z3390,(R Z7072 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z811,(R Z4848 u78 78),Z811,Z811⟩,⟨Z1734,Z5381,Z1734,Z1734⟩,⟨Z2667,Z6274,Z2667,Z2667⟩,⟨Z3671,(R (R Z7282 u64 64) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,Z7501,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1129,(R Z5011 u15 15),Z1129,Z1129⟩,⟨Z1984,(R (R Z5683 u109 109) u120 120),Z1984,Z1984⟩,⟨(R u57 Z2917 57),(R Z6678 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z330,Z4265,(R Z7694 u111 111),Z330⟩,⟨Z1329,(R (R Z5144 u86 86) u120 120),Z1329,Z1329⟩,⟨Z2196,(R Z5791 u109 109),Z2196,Z2196⟩,⟨(R u110 Z3200 110),(R Z6900 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4735 u15 15) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1517,(R Z5281 u120 120),Z1517,Z1517⟩,⟨Z2454,(R Z6006 u104 104),Z2454,Z2454⟩,⟨Z3456,Z7109,Z3456,Z3456⟩⟩,⟨⟨Z914,(R Z4869 u78 78),Z914,Z914⟩,⟨Z1788,(R (R Z5405 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2725 53),(R (R Z6348 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3722,Z7334,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4030 u78 78),Z7569,(R u68 Z162 68)⟩,⟨Z1166,(R (R Z5034 u15 15) u109 109),Z1166,Z1166⟩,⟨Z2033,(R (R Z5714 u60 60) u124 124),Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z6754,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,Z4414,(R Z7740 u64 64),Z387⟩,⟨(R u27 Z1349 27),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2239,(R (R Z5815 u60 60) u124 124),Z2239,Z2239⟩,⟨(R Z3261 u111 111),(R Z6968 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4760 u78 78) u86 86) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),(R Z5309 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6082,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,(R Z7155 u111 111),Z3540,Z3540⟩⟩,⟨⟨(R Z969 u91 91),(R (R (R Z4895 u60 60) u78 78) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z6446 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3759,(R (R Z7396 u64 64) u111 111),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4113 u15 15),(R (R Z7622 u64 64) u104 104),(R u1 Z186 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5065 u86 86) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u57 Z2102 57),(R Z5731 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2978 121),Z6798,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z459,(R (R Z4578 u60 60) u124 124),(R Z7779 u111 111),Z459⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5191 u60 60) u86 86) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2289 u124 124),(R (R Z5844 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3339,Z7017,Z3339,Z3339⟩⟩,⟨⟨Z745,(R Z4797 u78 78),Z745,Z745⟩,⟨(R u32 Z1617 32),(R Z5359 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2611,(R Z6174 u16 16),Z2611,Z2611⟩,⟨Z3616,(R Z7226 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),Z5558,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z6512 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3797,(R Z7434 u16 16),Z3797,Z3797⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35178 ok35178)
