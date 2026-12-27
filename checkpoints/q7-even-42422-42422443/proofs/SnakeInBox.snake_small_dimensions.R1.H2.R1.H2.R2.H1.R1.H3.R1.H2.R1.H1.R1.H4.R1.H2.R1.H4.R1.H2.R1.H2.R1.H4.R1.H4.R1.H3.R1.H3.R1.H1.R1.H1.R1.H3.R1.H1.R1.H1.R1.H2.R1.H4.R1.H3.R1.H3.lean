import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s24464 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138549069316186) (lf 90117) (lf 90117)) (node (lf 12685025421) (lf 1022431477239513148) (lf 12685025421) (lf 12685025421)) (node (lf 1098999269854691524) (lf 7674593220167616217120) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3277079)) (node (node (lf 10403029131) (lf 963872582355566650) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665770) (lf 6936669403027247153164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752254009504) (lf 8560145030894435418160) (lf 140752254009504) (lf 140752254009504)) (lf 3539291)) (node (node (lf 10403111059) (lf 138546787516506) (lf 10403111059) (lf 10403111059)) (node (lf 11953940561512800755716) (lf 1153024868229808142) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7584211047) (lf 1153035867104346182) (lf 7584211047) (lf 7584211047)) (lf 138549069406332)) (node (node (lf 855771900802187406) (lf 1022424877619511318) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8707854109071898132676) (lf 1153049057888632852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2089211) (lf 102266661453852))) (node (node (node (lf 1335431) (lf 102266258800686) (lf 1335431) (lf 1335431)) (node (lf 34637904994319) (lf 140752723673156) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415255) (lf 1153025968949411872) (lf 135804250415255) (lf 135804250415255)) (lf 3162407)) (node (node (lf 13758505101) (lf 117661435084876) (lf 13758505101) (lf 13758505101)) (node (lf 1548349) (lf 1153012773467504652) (lf 1548349) (lf 1548349)) (node (lf 9003074083391570215076) (lf 1153049059767681072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441009)) (node (node (lf 118207768879251) (lf 1022395190134030348) (lf 118207768879251) (lf 118207768879251)) (node (lf 963883583378350214) (lf 140747018584078) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 13577312605488510992464) (lf 17181671518) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 963883575726948357)) (node (node (lf 1315106069256880132) (lf 1022431474957811738) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405666967751) (lf 990888685111476246) (lf 131405666967751) (lf 131405666967751)) (lf 14093884496544902529118) (lf 13825064988))) (node (node (node (lf 1105927) (lf 95665028644910) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 140752723837016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 140752253616160) (lf 14564384969) (lf 14564384969)) (lf 3522881)) (node (node (lf 7600842271574581174406) (lf 963883577471844430) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8523341871) (lf 8560172032700990390284) (lf 8523341871) (lf 8523341871)) (node (lf 893027) (lf 972880879913992252) (lf 893027) (lf 893027)) (lf 3359103)) (node (node (lf 50031738707979) (lf 1044959917515800588) (lf 50031738707979) (lf 50031738707979)) (node (lf 15638012103) (lf 7674566191972782178324) (lf 15638012103) (lf 15638012103)) (lf 2007251) (lf 1106010)) (node (node (lf 95668787273862) (lf 124805307940896) (lf 95668787273862) (lf 95668787273862)) (node (lf 62127843418129) (lf 140747555454998) (lf 62127843418129) (lf 62127843418129)) (lf 3227907) (lf 918829992099020846))) (node (node (node (lf 1187973) (lf 14362771542) (lf 1187973) (lf 1187973)) (node (lf 103915996995733) (lf 6051198665889813790732) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825364418639) (lf 1153024869840420902) (lf 69825364418639) (lf 69825364418639)) (lf 3178833)) (node (node (lf 14026940559) (lf 14362034262) (lf 14026940559) (lf 14026940559)) (node (lf 516129) (lf 6125039686479826386958) (lf 516129) (lf 516129)) (node (lf 1859755) (lf 7674737355146901635140) (lf 1859755) (lf 1859755)) (lf 125351036682247)) (node (node (lf 33537319477269) (lf 1022401787740766228) (lf 33537319477269) (lf 33537319477269)) (node (lf 927853687049044106) (lf 990895282047123476) (lf 927853687049044106) (lf 927853687049044106)) (lf 16980549813) (lf 17046683655)) (node (node (lf 1532075) (lf 124805710594086) (lf 1532075) (lf 1532075)) (node (lf 14430134419) (lf 990895282449776666) (lf 14430134419) (lf 14430134419)) (lf 3293453) (lf 13691502668)))) (node (node (node (node (lf 155659) (lf 15302115428) (lf 155659) (lf 155659)) (node (lf 15906349221) (lf 140752723607612) (lf 15906349221) (lf 15906349221)) (node (lf 1098999269451923604) (lf 7674638256163890004000) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3277083)) (node (node (lf 11476787339) (lf 12482986042) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124557991190806554) (lf 8559982881516640485388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 8560172052492199690288) (lf 1876195) (lf 1876195)) (lf 3514795)) (node (node (lf 14161240211) (lf 15301656676) (lf 14161240211) (lf 14161240211)) (node (lf 15369609413) (lf 7674728318260832927758) (lf 15369609413) (lf 15369609413)) (node (lf 8523735143) (lf 1153049061244076102) (lf 8523735143) (lf 8523735143)) (lf 95666437832750)) (node (node (lf 2214830097) (lf 124809334931478) (lf 2214830097) (lf 2214830097)) (node (lf 8707854107422429315212) (lf 7674566193072293806102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14020088513050675347516) (lf 138550545711132))) (node (node (node (lf 1335443) (lf 927837187595681838) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 124807858077766) (lf 97318524510351) (lf 97318524510351)) (node (lf 972895731106496662) (lf 7674737335355692335136) (lf 972895731106496662) (lf 972895731106496662)) (lf 3457327)) (node (node (lf 9961593089371192508422) (lf 125358016593996) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8389107741) (lf 990888684440387596) (lf 8389107741) (lf 8389107741)) (node (lf 108203214782563297027211302) (lf 990899682778054716) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424627)) (node (node (lf 7895918115861830975622) (lf 1022405085738827788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5436416071) (lf 6125012668180596998164) (lf 5436416071) (lf 5436416071)) (lf 958563) (lf 113258758275150)) (node (node (lf 15369281699) (lf 1044959918455324698) (lf 15369281699) (lf 15369281699)) (node (lf 131405532684431) (lf 7969840199041750106134) (lf 131405532684431) (lf 131405532684431)) (lf 115457101795695841518534718) (lf 14362001436))) (node (node (node (lf 581639) (lf 138550143057966) (lf 581639) (lf 581639)) (node (lf 11879702697) (lf 17181925596) (lf 11879702697) (lf 11879702697)) (node (lf 12765696389844703002698) (lf 7305757420083579682852) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227973)) (node (node (lf 2214731791) (lf 113257214591054) (lf 2214731791) (lf 2214731791)) (node (lf 8523341871) (lf 120955675066380) (lf 8523341871) (lf 8523341871)) (node (lf 909355) (lf 140750105591868) (lf 909355) (lf 909355)) (lf 3473791)) (node (node (lf 837756402512576650) (lf 1022407284896333838) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14564335817) (lf 8560009907512451268628) (lf 14564335817) (lf 14564335817)) (lf 2023635) (lf 15301640197)) (node (node (lf 15637749927) (lf 1022421580024102948) (lf 15637749927) (lf 15637749927)) (node (lf 14027448521) (lf 7674566195271317061658) (lf 14027448521) (lf 14027448521)) (lf 3514795) (lf 95668115652654))) (node (node (node (lf 1253521) (lf 15302295652) (lf 1253521) (lf 1253521)) (node (lf 1098981675319574692) (lf 7231790286609372577804) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17248788697) (lf 7674737338654227218470) (lf 17248788697) (lf 17248788697)) (lf 3424599)) (node (node (lf 11879587985) (lf 125358687682646) (lf 11879587985) (lf 11879587985)) (node (lf 4094042145) (lf 8560009904213916385294) (lf 4094042145) (lf 4094042145)) (node (lf 7584194661) (lf 7969930296323065118788) (lf 7584194661) (lf 7584194661)) (lf 229383)) (node (node (lf 88521357615255) (lf 1022424877485293588) (lf 88521357615255) (lf 88521357615255)) (node (lf 12249124496039062568972) (lf 8560145015501272629268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023543) (lf 113260301500444)) (node (node (lf 11745452171) (lf 1130506872374657072) (lf 11745452171) (lf 11745452171)) (node (lf 14832787605) (lf 1153025968546758682) (lf 14832787605) (lf 14832787605)) (lf 3244303) (lf 13825720398)))) (node (node (node (node (lf 548883) (lf 1294448) (lf 548883) (lf 548883)) (node (lf 1062952877965000868) (lf 124809335259198) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 52232775720983) (lf 7010609512704666730528) (lf 52232775720983) (lf 52232775720983)) (lf 3244321)) (node (node (lf 7453250302387237781643) (lf 12483084346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916399648923) (lf 6936696424625011425292) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 990906279042613296) (lf 57731139018789) (lf 57731139018789)) (lf 3424615)) (node (node (lf 151734014066692) (lf 139653278580836) (lf 151734014066692) (lf 151734014066692)) (node (lf 98530627489893313900199942) (lf 990900779202691086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735087) (lf 1044956073788506192) (lf 8523735087) (lf 8523735087)) (lf 1474565)) (node (node (lf 88521290481808) (lf 1022405086678351898) (lf 88521290481808) (lf 88521290481808)) (node (lf 52232238784583) (lf 1153011674626949142) (lf 52232238784583) (lf 52232238784583)) (lf 141304224653501) (lf 927853678659469340))) (node (node (node (lf 106501) (lf 1026916379263713326) (lf 106501) (lf 106501)) (node (lf 131404458762415) (lf 124809335406672) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 990906277968871456) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359035)) (node (node (lf 113810124972175) (lf 13691125836) (lf 113810124972175) (lf 113810124972175)) (node (lf 16980091061) (lf 990895281510252556) (lf 16980091061) (lf 16980091061)) (node (lf 62129454243913) (lf 990900782289698876) (lf 62129454243913) (lf 62129454243913)) (lf 3219847)) (node (node (lf 10805780631) (lf 1022420478901846028) (lf 10805780631) (lf 10805780631)) (node (lf 5973286981) (lf 990876590349172756) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 117656670388310)) (node (node (lf 15369412773) (lf 1022413883174158368) (lf 15369412773) (lf 15369412773)) (node (lf 1071971074416656526) (lf 7674701301061115166742) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1153061709118619886) (lf 139646433181724))) (node (node (node (lf 1630343) (lf 12483723322) (lf 1630343) (lf 1630343)) (node (lf 483379) (lf 140753059471464) (lf 483379) (lf 483379)) (node (lf 104576584825607806998102042) (lf 8560181053094384680996) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162439)) (node (node (lf 3288473613) (lf 13825261646) (lf 3288473613) (lf 3288473613)) (node (lf 140200551768223) (lf 1153049057351761932) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958125) (lf 990906279982137406) (lf 1958125) (lf 1958125)) (lf 9060532229)) (node (node (lf 102264984453258) (lf 1022424877082640398) (lf 102264984453258) (lf 102264984453258)) (node (lf 5302231115) (lf 1153012774004375572) (lf 5302231115) (lf 5302231115)) (lf 1859795) (lf 835589)) (node (node (lf 1044931881915957412) (lf 124809335046180) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 941365585509941392) (lf 1153009475872096282) (lf 941365585509941392) (lf 941365585509941392)) (lf 3211529) (lf 112162266923084))) (node (node (node (lf 1646745) (lf 16912908412) (lf 1646745) (lf 1646745)) (node (lf 1098981675319459988) (lf 8559955859918876213260) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 17248788641) (lf 7305757426680649449520) (lf 17248788641) (lf 17248788641)) (lf 3277145)) (node (node (lf 1204243) (lf 1135024762163953750) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 990883187016384526) (lf 4765294659) (lf 4765294659)) (node (lf 8389501005) (lf 1153040265016705092) (lf 8389501005) (lf 8389501005)) (lf 113260301967438)) (node (node (lf 105014166282391) (lf 124809334915092) (lf 105014166282391) (lf 105014166282391)) (node (lf 121510062301381) (lf 990906277163565076) (lf 121510062301381) (lf 121510062301381)) (lf 7986798679) (lf 10604036124)) (node (node (lf 12685025451) (lf 1022435874480783408) (lf 12685025451) (lf 12685025451)) (node (lf 14832836757) (lf 1153040262198132762) (lf 14832836757) (lf 14832836757)) (lf 3195157) (lf 1026938373388664918)))) (node (node (node (node (lf 1204357) (lf 12081020974) (lf 1204357) (lf 1204357)) (node (lf 1062952877964951692) (lf 1022435875822960708) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 103367511432038389123694614) (lf 1153024869437767712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3195173)) (node (node (lf 9887797105876965343236) (lf 139650460008506) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9224227824150620029082) (lf 990879888347234316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474179749) (lf 1153040263674527792) (lf 128108474179749) (lf 128108474179749)) (lf 3457387)) (node (node (lf 810731505810817156) (lf 17046683750) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 118211393151171) (lf 1153035863346249742) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040714415) (lf 1153049061915164752) (lf 16040714415) (lf 16040714415)) (lf 12482723847)) (node (node (lf 11476983971) (lf 1022420479841370138) (lf 11476983971) (lf 11476983971)) (node (lf 100949364644900102929465414) (lf 1153012774138593302) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445872513900345000124) (lf 963883575726948380))) (node (node (node (lf 1155205) (lf 1026916379398012974) (lf 1155205) (lf 1155205)) (node (lf 7010555477762724118670) (lf 140754334384208) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 189121973370952) (lf 8560262115688654241824) (lf 189121973370952) (lf 189121973370952)) (lf 3506491)) (node (node (lf 113811198828687) (lf 139651667968076) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341807) (lf 990896381021896716) (lf 4228341807) (lf 4228341807)) (node (lf 128108407095464) (lf 936852082894962748) (lf 128108407095464) (lf 128108407095464)) (lf 3441021)) (node (node (lf 14563942553) (lf 1022431474018287628) (lf 14563942553) (lf 14563942553)) (node (lf 7047159881) (lf 6125039689778361270292) (lf 7047159881) (lf 7047159881)) (lf 679987) (lf 1144031962022789206)) (node (node (lf 10847144907794593103878) (lf 1022425977802244128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843434573) (lf 7674737329858134196246) (lf 62127843434573) (lf 62127843434573)) (lf 17249067261) (lf 917532))) (node (node (node (lf 1187975) (lf 963883582035247182) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 7674485122781442850828) (lf 12550824099) (lf 12550824099)) (node (lf 16980353229) (lf 6936768496512700645414) (lf 16980353229) (lf 16980353229)) (lf 3342663)) (node (node (lf 5436219409) (lf 138552290541646) (lf 5436219409) (lf 5436219409)) (node (lf 1144019321196232862) (lf 7305586271203111387150) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1958115) (lf 120959030509630) (lf 1958115) (lf 1958115)) (lf 12079824903)) (node (node (lf 15944730714125) (lf 124809334865934) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758980291) (lf 8560081965106489327636) (lf 13758980291) (lf 13758980291)) (lf 2007157) (lf 138547391594608)) (node (node (lf 3154468875) (lf 1022425978204897318) (lf 3154468875) (lf 3154468875)) (node (lf 1761491) (lf 8560081968405024210970) (lf 1761491) (lf 1761491)) (lf 3326217) (lf 102265185501242))) (node (node (node (lf 1006739467) (lf 7896134307331279798330) (lf 1006739467) (lf 1006739467)) (node (lf 4228177943) (lf 6936651388628737638412) (lf 4228177943) (lf 4228177943)) (node (lf 17248690337) (lf 846773493277622320) (lf 17248690337) (lf 17248690337)) (lf 3391835)) (node (node (lf 10134659219) (lf 125351171489882) (lf 10134659219) (lf 10134659219)) (node (lf 14161600707) (lf 990888684574605326) (lf 14161600707) (lf 14161600707)) (node (lf 16980484301) (lf 7969930297422576746566) (lf 16980484301) (lf 16980484301)) (lf 10604306544)) (node (node (lf 105014032031887) (lf 1022401787874983958) (lf 105014032031887) (lf 105014032031887)) (node (lf 130306155323533) (lf 120956211937300) (lf 130306155323533) (lf 130306155323533)) (lf 1040507) (lf 95665028186140)) (node (node (lf 12684976269) (lf 140752723509296) (lf 12684976269) (lf 12684976269)) (node (lf 16443482309) (lf 140747823890458) (lf 16443482309) (lf 16443482309)) (lf 3326229) (lf 1144031963700510806))))) (node (node (node (node (node (lf 90119) (lf 139648580960346) (lf 90119) (lf 90119)) (node (lf 15906349233) (lf 1022435875286089788) (lf 15906349233) (lf 15906349233)) (node (lf 990910679371776148) (lf 1153012774809681952) (lf 990910679371776148) (lf 990910679371776148)) (lf 3293463)) (node (node (lf 11476770955) (lf 117660227125306) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665754) (lf 7674539165976971395084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140751985574048) (lf 1153025970023153712) (lf 140751985574048) (lf 140751985574048)) (lf 3244383)) (node (node (lf 12013723795) (lf 139646433362010) (lf 12013723795) (lf 12013723795)) (node (lf 13758931139) (lf 990896381156114446) (lf 13758931139) (lf 13758931139)) (node (lf 8523751535) (lf 120959567380550) (lf 8523751535) (lf 8523751535)) (lf 139648581017726)) (node (node (lf 855771900802154638) (lf 1022425977131155478) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8117504253868195217548) (lf 1153006177068728342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056379) (lf 125356405981212))) (node (node (node (lf 1204363) (lf 112161863598126) (lf 1204363) (lf 1204363)) (node (lf 34637770711055) (lf 1022431477910601798) (lf 34637770711055) (lf 34637770711055)) (node (lf 118211661586583) (lf 7674728328156437577760) (lf 118211661586583) (lf 118211661586583)) (lf 3211559)) (node (node (lf 918813498284261508) (lf 13690945612) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094124061) (lf 6936768482219049484300) (lf 4094124061) (lf 4094124061)) (node (lf 57731273252903) (lf 7674701321951836094524) (lf 57731273252903) (lf 57731273252903)) (lf 3457393)) (node (node (lf 118208171548823) (lf 1022398488668962828) (lf 118208171548823) (lf 118208171548823)) (node (lf 963883583311200390) (lf 1153049057485979662) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13577312605488510992432) (lf 140753059414120) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963883578881130574)) (node (node (lf 160535408844804) (lf 1022435873004388378) (lf 160535408844804) (lf 160535408844804)) (node (lf 114912858267791) (lf 1153018271696814102) (lf 114912858267791) (lf 114912858267791)) (lf 14093884496544902529086) (lf 1144027563506122780))) (node (node (node (lf 122887) (lf 11677777966) (lf 122887) (lf 122887)) (node (lf 1450033) (lf 15235514462) (lf 1450033) (lf 1450033)) (node (lf 14564384921) (lf 140748226543648) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 7600842271574514024582) (lf 117661569302606) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228341807) (lf 8560226075896518934540) (lf 4228341807) (lf 4228341807)) (node (lf 893003) (lf 1153040264479834172) (lf 893003) (lf 893003)) (lf 3383707)) (node (node (lf 10404368996933625331722) (lf 140752723214348) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14027399365) (lf 7969714097152671875092) (lf 14027399365) (lf 14027399365)) (lf 2007219) (lf 139646433181701)) (node (node (lf 95668720124038) (lf 1044959918857977888) (lf 95668720124038) (lf 95668720124038)) (node (lf 12396576851988690042896) (lf 1153049058022850582) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260675) (lf 927837191353778222))) (node (node (node (lf 1253509) (lf 1135024765922148438) (lf 1253509) (lf 1253509)) (node (lf 99517816152213) (lf 6124985642184786214924) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576312102422495310) (lf 7674701309857208188966) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3244369)) (node (node (lf 10805715085) (lf 1135024762163773526) (lf 10805715085) (lf 10805715085)) (node (lf 4228259873) (lf 6493974567954688507918) (lf 4228259873) (lf 4228259873)) (node (lf 2056395) (lf 891820484667686980) (lf 2056395) (lf 2056395)) (lf 6845333511)) (node (node (lf 33537319477261) (lf 1022405086275698708) (lf 33537319477261) (lf 33537319477261)) (node (lf 1679437) (lf 8560136008302017871892) (lf 1679437) (lf 1679437)) (lf 2007269) (lf 12080889884)) (node (node (lf 1400971) (lf 1044959919260631078) (lf 1400971) (lf 1400971)) (node (lf 14564352197) (lf 8560136011600552755226) (lf 14564352197) (lf 14564352197)) (lf 3326221) (lf 1144026466142371916)))) (node (node (node (node (lf 286731) (lf 10604118118) (lf 286731) (lf 286731)) (node (lf 15906152589) (lf 140754334220348) (lf 15906152589) (lf 15906152589)) (node (lf 1098999269854576788) (lf 990888685782564896) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3490077)) (node (node (lf 13624270987) (lf 1135009369000984634) (lf 13624270987) (lf 13624270987)) (node (lf 105016045559987) (lf 1153006176397639692) (lf 105016045559987) (lf 105016045559987)) (node (lf 1859779) (lf 1153029268558086192) (lf 1859779) (lf 1859779)) (lf 3424613)) (node (node (lf 7748434236364146507923) (lf 15301738596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412634141899923931268) (lf 882783598598979598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927759) (lf 8560262142076933308496) (lf 7449927759) (lf 7449927759)) (lf 1026916381478387758)) (node (node (lf 158331889221648) (lf 124804636852246) (lf 158331889221648) (lf 158331889221648)) (node (lf 8707854109071898083468) (lf 990879889018322966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1711436586065756220) (lf 102262098051100))) (node (node (node (lf 1597587) (lf 9298086850338686091310) (lf 1597587) (lf 1597587)) (node (lf 105015240155303) (lf 1044959921408114758) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108004270019068054) (lf 990900780410650656) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522863)) (node (node (lf 81605370723237347941498886) (lf 9298185946023162839116) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685107381) (lf 1153018271025725452) (lf 12685107381) (lf 12685107381)) (node (lf 1908841) (lf 1153029269363392572) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 963853893275631750) (lf 1022407284762116108) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5973286983) (lf 6936669407425293664276) (lf 5973286983) (lf 5973286983)) (lf 958547) (lf 13825515598)) (node (node (lf 12148088997) (lf 140752723329050) (lf 12148088997) (lf 12148088997)) (node (lf 1071971074416656582) (lf 990895282181341206) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141304358953199) (lf 1144031961552699420))) (node (node (node (lf 1171591) (lf 139649654702126) (lf 1171591) (lf 1171591)) (node (lf 11879702673) (lf 127558583386206) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844703002650) (lf 1153024869706203172) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260741)) (node (node (lf 3288473615) (lf 13825163342) (lf 3288473615) (lf 3288473615)) (node (lf 105015911243935) (lf 1044956069225103372) (lf 105015911243935) (lf 105015911243935)) (node (lf 811051) (lf 1153049060572987452) (lf 811051) (lf 811051)) (lf 3506559)) (node (node (lf 86871821664394) (lf 1022408384407977998) (lf 86871821664394) (lf 86871821664394)) (node (lf 15638077641) (lf 1153009475469443092) (lf 15638077641) (lf 15638077641)) (lf 2023603) (lf 15301910628)) (node (node (lf 11879653541) (lf 1022424878559035428) (lf 11879653541) (lf 11879653541)) (node (lf 14027448465) (lf 7969714100451206758426) (lf 14027448465) (lf 14027448465)) (lf 3547567) (lf 95668115734574))) (node (node (node (lf 1384593) (lf 1474662) (lf 1384593) (lf 1384593)) (node (lf 1098981675319574676) (lf 7674512144379207122956) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832836769) (lf 140752253665318) (lf 14832836769) (lf 14832836769)) (lf 3178841)) (node (node (lf 14027071633) (lf 9371972927815693402198) (lf 14027071633) (lf 14027071633)) (node (lf 401441) (lf 1153009475066789902) (lf 401441) (lf 401441)) (node (lf 8389533805) (lf 936856480941473860) (lf 8389533805) (lf 8389533805)) (lf 1105948)) (node (node (lf 88521357615247) (lf 1022425976996937748) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912724082829) (lf 1153025968144105492) (lf 114912724082829) (lf 114912724082829)) (lf 8523800679) (lf 117658348077084)) (node (node (lf 12550758563) (lf 1022424879364341808) (lf 12550758563) (lf 12550758563)) (node (lf 14161584277) (lf 8560181047596826542106) (lf 14161584277) (lf 14161584277)) (lf 3260687) (lf 1135020366399242318)))) (node (node (node (node (lf 548899) (lf 138549069316208) (lf 548899) (lf 548899)) (node (lf 1062946280492531852) (lf 140754334236734) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48934106488855) (lf 7674692299359418548256) (lf 48934106488855) (lf 48934106488855)) (lf 3277089)) (node (node (lf 1155085) (lf 12483166266) (lf 1155085) (lf 1155085)) (node (lf 103916399583387) (lf 7010483400919983849484) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280644) (lf 8560226095687728234544) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457383)) (node (node (lf 151734483853316) (lf 917606) (lf 151734483853316) (lf 151734483853316)) (node (lf 98531217785703672605851654) (lf 1153030365788028942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449731119) (lf 140752254009424) (lf 7449731119) (lf 7449731119)) (lf 1474693)) (node (node (lf 2617548835) (lf 1022407285701640218) (lf 2617548835) (lf 2617548835)) (node (lf 44535523106831) (lf 7231871356900223533078) (lf 44535523106831) (lf 44535523106831)) (lf 141304224522429) (lf 963882476215304220))) (node (node (node (lf 172037) (lf 11677679662) (lf 172037) (lf 172037)) (node (lf 131403519221903) (lf 124808529166416) (lf 131403519221903) (lf 131403519221903)) (node (lf 1777753) (lf 936836689732173856) (lf 1777753) (lf 1777753)) (lf 3391803)) (node (node (lf 96217938911371) (lf 1135019264605814860) (lf 96217938911371) (lf 96217938911371)) (node (lf 138551150198964) (lf 846753702068322316) (lf 138551150198964) (lf 138551150198964)) (node (lf 62129454227529) (lf 891816086621175868) (lf 62129454227529) (lf 62129454227529)) (lf 3375485)) (node (node (lf 14563877015) (lf 1022421578413490188) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 8559982885914686996500) (lf 7047028805) (lf 7047028805)) (lf 974899) (lf 117656804704342)) (node (node (lf 8412526037914533249156) (lf 1022420480244023328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1071971074416623758) (lf 990896381692985366) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1153061709118619838) (lf 15301640220))) (node (node (node (lf 139271) (lf 1135009372759359546) (lf 139271) (lf 139271)) (node (lf 12550840499) (lf 5903597691702104670220) (lf 12550840499) (lf 12550840499)) (node (lf 1810637) (lf 1153040262869221412) (lf 1810637) (lf 1810637)) (lf 3211591)) (node (node (lf 5435957261) (lf 1135020364117360718) (lf 5435957261) (lf 5435957261)) (node (lf 105015844126878) (lf 6936642382528994508814) (lf 105015844126878) (lf 105015844126878)) (node (lf 1941731) (lf 1153035866567475262) (lf 1941731) (lf 1941731)) (lf 9060614149)) (node (node (lf 18143888236565) (lf 1022425976594284558) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107537483) (lf 6936768486617095995412) (lf 6107537483) (lf 6107537483)) (lf 1859763) (lf 1089638)) (node (node (lf 1400875) (lf 124805576376356) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 6936768489915630878746) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 1474718))) (node (node (node (lf 1646761) (lf 17047126142) (lf 1646761) (lf 1646761)) (node (lf 516135) (lf 1153002877862707212) (lf 516135) (lf 516135)) (node (lf 17248755921) (lf 7674692308155511570480) (lf 17248755921) (lf 17248755921)) (lf 3293529)) (node (node (lf 1543675923) (lf 1144031961552912470) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 1153012773601722382) (lf 13356277955) (lf 13356277955)) (node (lf 16980484325) (lf 140752253911108) (lf 16980484325) (lf 16980484325)) (lf 117658348478550)) (node (node (lf 105014166282383) (lf 124804502634516) (lf 105014166282383) (lf 105014166282383)) (node (lf 130306155323589) (lf 8560226080294565445652) (lf 130306155323589) (lf 130306155323589)) (lf 974935) (lf 1294364)) (node (node (lf 11879669901) (lf 124809335144496) (lf 11879669901) (lf 11879669901)) (node (lf 16443449541) (lf 120956614590490) (lf 16443449541) (lf 16443449541)) (lf 3227925) (lf 117658348290134)))) (node (node (node (node (lf 1335429) (lf 7896044228741662457902) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 124809335308356) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 7674701306558673305632) (lf 119311441748167) (lf 119311441748167)) (lf 3227941)) (node (node (lf 9887797112474236461060) (lf 9372080998813587701818) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9224227824150619963546) (lf 8560009903114404757516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229124) (lf 1044956071641022512) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3285391)) (node (node (lf 1237015) (lf 16912449648) (lf 1237015) (lf 1237015)) (node (lf 7896134315035445444742) (lf 1153040261392826382) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139654017433774) (lf 140752254074968) (lf 139654017433774) (lf 139654017433774)) (lf 12483354682)) (node (node (lf 12013854883) (lf 1022421579353014298) (lf 12013854883) (lf 12013854883)) (node (lf 100949364644899552838074382) (lf 6936768487716607623190) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9445872513899808129212) (lf 113255738097692))) (node (node (node (lf 1220741) (lf 1026916380069101614) (lf 1220741) (lf 1220741)) (node (lf 8781442908838841073806) (lf 124809335472216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 23086178376) (lf 1153040262600785952) (lf 23086178376) (lf 23086178376)) (lf 3522875)) (node (node (lf 6420178585566483398790) (lf 963883575995449422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8523341883) (lf 8560145011103226118156) (lf 8523341883) (lf 8523341883)) (node (lf 15638003880) (lf 8560226102284798001212) (lf 15638003880) (lf 15638003880)) (lf 3473789)) (node (node (lf 1269787) (lf 1022435872064864268) (lf 1269787) (lf 1269787)) (node (lf 13490512069) (lf 6493974571253223391252) (lf 13490512069) (lf 13490512069)) (lf 111830139851395718072385586) (lf 737285)) (node (node (lf 783718705347707014) (lf 1022431475360464928) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62127843434569) (lf 1153035863883120662) (lf 62127843434569) (lf 62127843434569)) (lf 17249059068) (lf 16912449564))) (node (node (node (lf 1253511) (lf 13825900622) (lf 1253511) (lf 1253511)) (node (lf 12550824083) (lf 1152999579327774732) (lf 12550824083) (lf 12550824083)) (node (lf 52232909938767) (lf 990888686185218086) (lf 52232909938767) (lf 52232909938767)) (lf 3457357)) (node (node (lf 9731956877) (lf 139651802185806) (lf 9731956877) (lf 9731956877)) (node (lf 139650795946142) (lf 1153003977508569102) (lf 139650795946142) (lf 139650795946142)) (node (lf 1958091) (lf 1044956072580546622) (lf 1958091) (lf 1958091)) (lf 102263507337244)) (node (node (lf 33537051025429) (lf 1044959917650018318) (lf 33537051025429) (lf 33537051025429)) (node (lf 13758980235) (lf 1153018271562596372) (lf 13758980235) (lf 13758980235)) (lf 8389566565) (lf 16912449541)) (node (node (lf 3959775243) (lf 1022431475763118118) (lf 3959775243) (lf 3959775243)) (node (lf 1728707) (lf 1153018271965249562) (lf 1728707) (lf 1728707)) (lf 3195149) (lf 12483543098))) (node (node (node (lf 1812045835) (lf 927843785336537146) (lf 1812045835) (lf 1812045835)) (node (lf 11437512784544167936022) (lf 1153003977374351372) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 140752254075088) (lf 8560136023695180660784) (lf 140752254075088) (lf 140752254075088)) (lf 3440987)) (node (node (lf 10403094675) (lf 15301640282) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 8560081961807954444302) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2072813) (lf 990906280519008326) (lf 2072813) (lf 2072813)) (lf 1294469)) (node (node (lf 105014031999119) (lf 1022405086409916438) (lf 105014031999119) (lf 105014031999119)) (node (lf 121509793800333) (lf 1044956069761974292) (lf 121509793800333) (lf 121509793800333)) (lf 1007707) (lf 11677319196)) (node (node (lf 12685025445) (lf 140754334122032) (lf 12685025445) (lf 12685025445)) (node (lf 14832672917) (lf 1153049058291286042) (lf 14832672917) (lf 14832672917)) (lf 3162391) (lf 125354929586266))))) (node (node (node (node (node (lf 286727) (lf 125354929602660) (lf 286727) (lf 286727)) (node (lf 15906250893) (lf 124809335242812) (lf 15906250893) (lf 15906250893)) (node (lf 1098999269854691476) (lf 6936768493214165762080) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3326231)) (node (node (lf 13624254603) (lf 9298122885732774887482) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550600218) (lf 7969687071156861091852) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827491) (lf 7674728336952530599984) (lf 827491) (lf 827491)) (lf 3318163)) (node (node (lf 14161207443) (lf 16912449626) (lf 14161207443) (lf 14161207443)) (node (lf 15369543875) (lf 1153025967741452302) (lf 15369543875) (lf 15369543875)) (node (lf 7584211023) (lf 140752253927494) (lf 7584211023) (lf 7584211023)) (lf 139648581034110)) (node (node (lf 855771350710796430) (lf 1022431474689376278) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8707800064226900869260) (lf 6493974572352735019030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2072701) (lf 12080431132))) (node (node (node (lf 1335435) (lf 7896134300734210031662) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169894) (lf 1022435875957178438) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804116066455) (lf 8560172043696106668064) (lf 135804116066455) (lf 135804116066455)) (lf 3309863)) (node (node (lf 1171471) (lf 1144026463994593356) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 7231916387398939181068) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798918) (lf 990896384243122236) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3482023)) (node (node (lf 118208171532435) (lf 1022399588180606988) (lf 118208171532435) (lf 118208171532435)) (node (lf 1646665) (lf 1153003977911222292) (lf 1646665) (lf 1646665)) (node (lf 13577312605488510795824) (lf 140753058463838) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 963883579015348302)) (node (node (lf 11342749859) (lf 124809334964250) (lf 11342749859) (lf 11342749859)) (node (lf 131405666967695) (lf 7305757412386998288406) (lf 131405666967695) (lf 131405666967695)) (lf 14093884496544902398014) (lf 117653784674332))) (node (node (node (lf 188423) (lf 11677859886) (lf 188423) (lf 188423)) (node (lf 7583703087) (lf 127558584336488) (lf 7583703087) (lf 7583703087)) (node (lf 1777865) (lf 1153049058693939232) (lf 1777865) (lf 1777865)) (lf 3178821)) (node (node (lf 1187857) (lf 9298122896727891165262) (lf 1187857) (lf 1187857)) (node (lf 8523341883) (lf 1153035863212032012) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 1044956072446328892) (lf 892971) (lf 892971)) (lf 3408255)) (node (node (lf 102815008776339) (lf 1022399588314824718) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564270277) (lf 990879888884105236) (lf 14564270277) (lf 14564270277)) (lf 2056439) (lf 139646433181703)) (node (node (lf 11342766245) (lf 140752723378208) (lf 11342766245) (lf 11342766245)) (node (lf 12396716465226540187664) (lf 6125039693076896153626) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326211) (lf 963865988372807726))) (node (node (node (lf 1384581) (lf 1144031965176905814) (lf 1384581) (lf 1384581)) (node (lf 103915996881045) (lf 6936642381429482881036) (lf 103915996881045) (lf 103915996881045)) (node (lf 1576329145188270158) (lf 990896382766727206) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3260753)) (node (node (lf 11879456909) (lf 1144031961552732246) (lf 11879456909) (lf 11879456909)) (node (lf 499761) (lf 6936696425724523053070) (lf 499761) (lf 499761)) (node (lf 1663147) (lf 8560181070686570725444) (lf 1663147) (lf 1663147)) (lf 7516422151)) (node (node (lf 33537050976269) (lf 1022408384810631188) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535388872717) (lf 1153024868632461332) (lf 44535388872717) (lf 44535388872717)) (lf 16443547829) (lf 102265185058844)) (node (node (lf 11745452195) (lf 140752723427366) (lf 11745452195) (lf 11745452195)) (node (lf 14564352149) (lf 1153024869035114522) (lf 14564352149) (lf 14564352149)) (lf 3162383) (lf 963883580558852174)))) (node (node (node (node (lf 548875) (lf 1294438) (lf 548875) (lf 548875)) (node (lf 15906349197) (lf 1022424880303865918) (lf 15906349197) (lf 15906349197)) (node (lf 1761367) (lf 8560081971703559094304) (lf 1761367) (lf 1761367)) (lf 3178785)) (node (node (lf 11476885643) (lf 1026922976467779642) (lf 11476885643) (lf 11476885643)) (node (lf 105016045559963) (lf 6125039685380314759180) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 990900781484392496) (lf 1859747) (lf 1859747)) (lf 3457381)) (node (node (lf 1220629) (lf 1144039658134306916) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 1153029266276384782) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 1153040265822011472) (lf 7449927727) (lf 7449927727)) (lf 95666572230702)) (node (node (lf 10805829785) (lf 1044959918186889238) (lf 10805829785) (lf 10805829785)) (node (lf 1695823) (lf 8560009908611962896406) (lf 1695823) (lf 1695823)) (lf 1711436586065690684) (lf 12482723868))) (node (node (node (lf 1597603) (lf 117659421818926) (lf 1597603) (lf 1597603)) (node (lf 97318524477583) (lf 140752723689542) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076770979996205891734) (lf 8560181050895361425440) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408183)) (node (node (lf 9961593105863934074886) (lf 112157703061580) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 139100906021045) (lf 7010609501709550452748) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129454243941) (lf 7674737350748855124028) (lf 62129454243941) (lf 62129454243941)) (lf 3449251)) (node (node (lf 963857191877664902) (lf 1022408384273760268) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 7047028807) (lf 7674539170375017906196) (lf 7047028807) (lf 7047028807)) (lf 958515) (lf 13825531982)) (node (node (lf 15369314469) (lf 1022407286104293408) (lf 15369314469) (lf 15369314469)) (node (lf 936862535504150670) (lf 846759199626461206) (lf 936862535504150670) (lf 936862535504150670)) (lf 141304358953151) (lf 125351037190172))) (node (node (node (lf 1237127) (lf 9372080992216517935150) (lf 1237127) (lf 1237127)) (node (lf 97318457376912) (lf 17181728862) (lf 97318457376912) (lf 97318457376912)) (node (lf 12765696389844702937114) (lf 1153025969217847332) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293509)) (node (node (lf 5435957263) (lf 1135020364117262414) (lf 5435957263) (lf 5435957263)) (node (lf 140200551866543) (lf 140752253452300) (lf 140200551866543) (lf 140200551866543)) (node (lf 614443) (lf 891817186132803646) (lf 614443) (lf 614443)) (lf 3539327)) (node (node (lf 102265185853586) (lf 1022413881966198798) (lf 102265185853586) (lf 102265185853586)) (node (lf 15638143177) (lf 7231862348601457147924) (lf 15638143177) (lf 15638143177)) (lf 2056419) (lf 15301640199)) (node (node (lf 15637749925) (lf 1022425978070679588) (lf 15637749925) (lf 15637749925)) (node (lf 14027432137) (lf 990879889286758426) (lf 14027432137) (lf 14027432137)) (lf 3383707) (lf 11678236718))) (node (node (node (lf 1646737) (lf 1474672) (lf 1646737) (lf 1646737)) (node (lf 1098977826827436180) (lf 7969660049559096819724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17248788689) (lf 7010609521500759752752) (lf 17248788689) (lf 17248788689)) (lf 3211609)) (node (node (lf 14027202705) (lf 14362132566) (lf 14027202705) (lf 14027202705)) (node (lf 1441185969645944864) (lf 7305658328797149446158) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7584194637) (lf 8560226106682844512324) (lf 7584194637) (lf 7584194637)) (lf 95668115193861)) (node (node (lf 105014166282395) (lf 1022431474555158548) (lf 105014166282395) (lf 105014166282395)) (node (lf 112713566560397) (lf 8560172037099036901396) (lf 112713566560397) (lf 112713566560397)) (lf 8523800663) (lf 10603937820)) (node (node (lf 12550758539) (lf 1022425978875985968) (lf 12550758539) (lf 12550758539)) (node (lf 14832836805) (lf 8560226083593100328986) (lf 14832836805) (lf 14832836805)) (lf 3326223) (lf 1144027565653999694)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912728188) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877965000844) (lf 1022425980218163268) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 52232641372183) (lf 990895282852429856) (lf 52232641372183) (lf 52232641372183)) (lf 3326241)) (node (node (lf 9887580933094851559428) (lf 1144016568390123578) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105015911276699) (lf 7674566187574735667212) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 1153035865627951152) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539303)) (node (node (lf 12147925139) (lf 138546787516518) (lf 12147925139) (lf 12147925139)) (node (lf 98531217821732469624815622) (lf 990906276760911886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718415) (lf 1044949469739335760) (lf 17114718415) (lf 17114718415)) (lf 1474567)) (node (node (lf 11208532131) (lf 1022408385213284378) (lf 11208532131) (lf 11208532131)) (node (lf 52232238784527) (lf 7305658333195195957270) (lf 52232238784527) (lf 52232238784527)) (lf 9445872513900345131228) (lf 112156226453532))) (node (node (node (lf 303109) (lf 1135002771931217966) (lf 303109) (lf 303109)) (node (lf 105015105904783) (lf 1044959922079203408) (lf 105015105904783) (lf 105015105904783)) (node (lf 189121973370952) (lf 8560226086891635212320) (lf 189121973370952) (lf 189121973370952)) (lf 3440955)) (node (node (lf 113810124955787) (lf 1144026463994773580) (lf 113810124955787) (lf 113810124955787)) (node (lf 1564735) (lf 8560136003903971360780) (lf 1564735) (lf 1564735)) (node (lf 15638233288) (lf 1153030368875036732) (lf 15638233288) (lf 15638233288)) (lf 3391869)) (node (node (lf 10805780629) (lf 1022424876948422668) (lf 10805780629) (lf 10805780629)) (node (lf 5973352521) (lf 1153006176934510612) (lf 5973352521) (lf 5973352521)) (lf 811091) (lf 14362386518)) (node (node (lf 1368103) (lf 1022421579755667488) (lf 1368103) (lf 1368103)) (node (lf 1071970524325265550) (lf 1153025968278323222) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1153061709118554302) (lf 7517028380))) (node (node (node (lf 598033) (lf 927853685504589900) (lf 598033) (lf 598033)) (node (lf 12148170915) (lf 6493893502061884063756) (lf 12148170915) (lf 12148170915)) (node (lf 2072797) (lf 140752253648932) (lf 2072797) (lf 2072797)) (lf 3260743)) (node (node (lf 3288604689) (lf 13825343566) (lf 3288604689) (lf 3288604689)) (node (lf 139650796044462) (lf 8559955861018387841038) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941707) (lf 990910678028714046) (lf 1941707) (lf 1941707)) (lf 10604306460)) (node (node (lf 18143888236557) (lf 1022431474152505358) (lf 18143888236557) (lf 18143888236557)) (node (lf 6107553867) (lf 7010555462912068419604) (lf 6107553867) (lf 6107553867)) (lf 1728691) (lf 835591)) (node (node (lf 3154468899) (lf 1044959919126413348) (lf 3154468899) (lf 3154468899)) (node (lf 6107586627) (lf 7231916395095520575514) (lf 6107586627) (lf 6107586627)) (lf 3260681) (lf 927843788423544890))) (node (node (node (lf 7379454317793767374980) (lf 1144052855897833596) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 516119) (lf 6124994649384040972300) (lf 516119) (lf 516119)) (node (lf 14564335777) (lf 7969840213335401267248) (lf 14564335777) (lf 14564335777)) (lf 3342681)) (node (node (lf 1812111379) (lf 138552827412566) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 6936768483318561112078) (lf 13624713411) (lf 13624713411)) (node (lf 15906676941) (lf 140750642462788) (lf 15906676941) (lf 15906676941)) (lf 10604306522)) (node (node (lf 87421577519247) (lf 1044959918052671508) (lf 87421577519247) (lf 87421577519247)) (node (lf 114912724033677) (lf 1153035863748902932) (lf 114912724033677) (lf 114912724033677)) (lf 17114783959) (lf 98967723819036)) (node (node (lf 12684976293) (lf 124806381682736) (lf 12684976293) (lf 12684976293)) (node (lf 14564237461) (lf 1044956070164627482) (lf 14564237461) (lf 14564237461)) (lf 3277077) (lf 14362591318)))) (node (node (node (node (lf 1138823) (lf 837765194242801710) (lf 1138823) (lf 1138823)) (node (lf 34637904994343) (lf 124807723860036) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415303) (lf 990896382364074016) (lf 135804250415303) (lf 135804250415303)) (lf 3260709)) (node (node (lf 9731940491) (lf 113263388508236) (lf 9731940491) (lf 9731940491)) (node (lf 9224218816401005428890) (lf 1153009474932572172) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 140752253747248) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375473)) (node (node (lf 1252047976952643590) (lf 17046683760) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 927851487757353094) (lf 120955809284110) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129722695761) (lf 140751984640088) (lf 62129722695761) (lf 62129722695761)) (lf 13690830853)) (node (node (lf 8338730055520019054755) (lf 1022424877887946778) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912858300615) (lf 7231916392896497319958) (lf 114912858300615) (lf 114912858300615)) (lf 9335178535360133824700) (lf 1026933971449659420))) (node (node (node (lf 1351813) (lf 125356003328046) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651726) (lf 124809066037336) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1777879) (lf 120957017243680) (lf 1777879) (lf 1777879)) (lf 3350935)) (node (node (lf 7600770206283894702214) (lf 8412679181188222074958) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 516143) (lf 1153025967607234572) (lf 516143) (lf 516143)) (node (lf 128108407095464) (lf 1153035866433257532) (lf 128108407095464) (lf 128108407095464)) (lf 3506557)) (node (node (lf 50029725442067) (lf 124809334849548) (lf 50029725442067) (lf 50029725442067)) (node (lf 14027399367) (lf 6936696429023057936404) (lf 14027399367) (lf 14027399367)) (lf 2023669) (lf 1089626)) (node (node (lf 783718705347707014) (lf 1022435873407041568) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62127843434513) (lf 1153040261929697302) (lf 62127843434513) (lf 62127843434513)) (lf 3162371) (lf 17046683676))) (node (node (node (lf 1384583) (lf 1135020367875637326) (lf 1384583) (lf 1384583)) (node (lf 837768498751226002) (lf 5682263784414951669772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825364451415) (lf 8560081975002093977638) (lf 69825364451415) (lf 69825364451415)) (lf 3440975)) (node (node (lf 10805715087) (lf 1026938369496268886) (lf 10805715087) (lf 10805715087)) (node (lf 516157) (lf 6936669404126758780942) (lf 516157) (lf 516157)) (node (lf 1958059) (lf 140752253861950) (lf 1958059) (lf 1958059)) (lf 113258757996572)) (node (node (lf 33537051025421) (lf 140752723230734) (lf 33537051025421) (lf 33537051025421)) (node (lf 13893198019) (lf 7010609506107596963860) (lf 13893198019) (lf 13893198019)) (lf 16980549861) (lf 16912523388)) (node (node (lf 1433771) (lf 1022435873809694758) (lf 1433771) (lf 1433771)) (node (lf 1728659) (lf 7010609509406131847194) (lf 1728659) (lf 1728659)) (lf 3244301) (lf 1135009371282964538))) (node (node (node (lf 1812062219) (lf 113262180548666) (lf 1812062219) (lf 1812062219)) (node (lf 1531963) (lf 5903651734897633214476) (lf 1531963) (lf 1531963)) (node (lf 120960776274080) (lf 1153024870511509552) (lf 120960776274080) (lf 120960776274080)) (lf 3473755)) (node (node (lf 12013707411) (lf 835674) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 1153018271159943182) (lf 1613893) (lf 1613893)) (node (lf 1941709) (lf 936857580453101638) (lf 1941709) (lf 1941709)) (lf 1294471)) (node (node (lf 720663361889681550) (lf 1022407285433204758) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 130305886822541) (lf 140752253517844) (lf 130305886822541) (lf 130305886822541)) (lf 1007675) (lf 1135002771930857500)) (node (node (lf 11879620749) (lf 1022424880169648188) (lf 11879620749) (lf 11879620749)) (node (lf 16443482261) (lf 7674584212968361459744) (lf 16443482261) (lf 16443482261)) (lf 3211543) (lf 10604118106))))) (node (node (node (node (node (lf 548871) (lf 125354929684580) (lf 548871) (lf 548871)) (node (lf 12684927117) (lf 124807186989116) (lf 12684927117) (lf 12684927117)) (node (lf 1098997070428668052) (lf 7231916398394055458848) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3162395)) (node (node (lf 10403045515) (lf 102262098313274) (lf 10403045515) (lf 10403045515)) (node (lf 94905178115550791936065562) (lf 990876589812301836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 990899681972748336) (lf 843875) (lf 843875)) (lf 3342687)) (node (node (lf 12013756563) (lf 17046683738) (lf 12013756563) (lf 12013756563)) (node (lf 13758963909) (lf 7305793436785970806798) (lf 13758963909) (lf 13758963909)) (node (lf 7584210991) (lf 140750776680518) (lf 7584210991) (lf 7584210991)) (lf 837765197128482862)) (node (node (lf 1318945) (lf 1022435872735952918) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898132620) (lf 7305631311597431685142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1711436586065756268) (lf 1474588))) (node (node (node (lf 1597579) (lf 927837186790375470) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169870) (lf 124809335324742) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1108004270019068102) (lf 1153029267484344352) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359023)) (node (node (lf 9961448974183116652550) (lf 1026932872743518284) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 68723570860061) (lf 7674638245168773726220) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 1153025970828460092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359091)) (node (node (lf 711652314142883974) (lf 1022401787203895308) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4899528773) (lf 5903651739295679725588) (lf 4899528773) (lf 4899528773)) (lf 974965) (lf 113258623877198)) (node (node (lf 12148056227) (lf 124804905287706) (lf 12148056227) (lf 12148056227)) (node (lf 113813078204559) (lf 7674692293861860409366) (lf 113813078204559) (lf 113813078204559)) (lf 14093884496544365527102) (lf 1026938369496236060))) (node (node (node (lf 319495) (lf 1135002771931398190) (lf 319495) (lf 319495)) (node (lf 7583703057) (lf 17181728988) (lf 7583703057) (lf 7583703057)) (node (lf 1777817) (lf 6936768495413189017636) (lf 1777817) (lf 1777817)) (lf 3195205)) (node (node (lf 1140973581) (lf 1026933971449757774) (lf 1140973581) (lf 1140973581)) (node (lf 69823216705583) (lf 1153040261258608652) (lf 69823216705583) (lf 69823216705583)) (node (lf 909387) (lf 140752253845564) (lf 909387) (lf 909387)) (lf 3441023)) (node (node (lf 102815008776331) (lf 1022405085873045518) (lf 102815008776331) (lf 102815008776331)) (node (lf 15638012101) (lf 720657310548230164) (lf 15638012101) (lf 15638012101)) (lf 2023651) (lf 125353251881060)) (node (node (lf 11879653543) (lf 1022408385884373028) (lf 11879653543) (lf 11879653543)) (node (lf 14027448525) (lf 6936696432321592819738) (lf 14027448525) (lf 14027448525)) (lf 3416479) (lf 95668115554350))) (node (node (node (lf 1646725) (lf 1474650) (lf 1646725) (lf 1646725)) (node (lf 846776247694688404) (lf 7010429357724455305228) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832836817) (lf 1153025969352065062) (lf 14832836817) (lf 14832836817)) (lf 3342673)) (node (node (lf 14026940557) (lf 1026938369630568534) (lf 14026940557) (lf 14026940557)) (node (lf 499745) (lf 7674566188674247294990) (lf 499745) (lf 499745)) (node (lf 9224444023323630321834) (lf 1153030369411907652) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 229381)) (node (node (lf 10478020867438799962124) (lf 1022420479438716948) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12249124497688531386380) (lf 990896381558767636) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007221) (lf 112160789856284)) (node (node (lf 12550791339) (lf 1022420481317765168) (lf 12550791339) (lf 12550791339)) (node (lf 14832787653) (lf 990896381961420826) (lf 14832787653) (lf 14832787653)) (lf 3211535) (lf 113260301779022)))) (node (node (node (node (lf 286739) (lf 138549069316198) (lf 286739) (lf 286739)) (node (lf 846773498378748044) (lf 1022431477373730878) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 52232775721031) (lf 1153018272367902752) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 13624369291) (lf 125356808634426) (lf 13624369291) (lf 13624369291)) (node (lf 103916399648939) (lf 6493974566855176880140) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 1153030368069730352) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 1243008891726479364) (lf 138553766936676) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 56630687948871) (lf 7969885230639977381902) (lf 56630687948871) (lf 56630687948871)) (node (lf 8523735119) (lf 120960238469200) (lf 8523735119) (lf 8523735119)) (lf 1135002772535476270)) (node (node (lf 10805829777) (lf 140752723296278) (lf 10805829777) (lf 10805829777)) (node (lf 44535523139599) (lf 1153009475603660822) (lf 44535523139599) (lf 44535523139599)) (lf 14020088513050675347516) (lf 1144016568389681180))) (node (node (node (lf 7158066364012550996100) (lf 9298122879135705120814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155279) (lf 1022435876628267088) (lf 105015240155279) (lf 105015240155279)) (node (lf 1108004270018969750) (lf 1153030366995988512) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3424567)) (node (node (lf 9961593105863866925062) (lf 13691043916) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16980091067) (lf 7305757406889440149516) (lf 16980091067) (lf 16980091067)) (node (lf 57731273498697) (lf 7969885255928744820796) (lf 57731273498697) (lf 57731273498697)) (lf 3187075)) (node (node (lf 10268893333) (lf 1022413881831981068) (lf 10268893333) (lf 10268893333)) (node (lf 5436416069) (lf 7969687075554907602964) (lf 5436416069) (lf 5436416069)) (lf 974947) (lf 1144027563976278094)) (node (node (lf 125906229469349) (lf 1022408385615937568) (lf 125906229469349) (lf 125906229469349)) (node (lf 8781587041621250719886) (lf 1153024868766679062) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141304358887615) (lf 737308))) (node (node (node (lf 1368199) (lf 1026922981702271034) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 17181925470) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 7674737337554715590692) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3342661)) (node (node (lf 2214731789) (lf 125358150811726) (lf 2214731789) (lf 2214731789)) (node (lf 140200551866527) (lf 140746884366348) (lf 140200551866527) (lf 140200551866527)) (node (lf 109412288176133264657432618) (lf 1153030369009254462) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 113258757996549)) (node (node (lf 102265185853578) (lf 1022420479036063758) (lf 102265185853578) (lf 102265185853578)) (node (lf 1663051) (lf 1153011674492731412) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 1135032459349426276)) (node (node (lf 15637815465) (lf 1022431475628900388) (lf 15637815465) (lf 15637815465)) (node (lf 14027432081) (lf 8560009910810986151962) (lf 14027432081) (lf 14027432081)) (lf 3178761) (lf 1135002774213197870))) (node (node (node (lf 1384601) (lf 139650057355376) (lf 1384601) (lf 1384601)) (node (lf 9002857884217955877012) (lf 990873291277369356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832771233) (lf 7231970450385677025328) (lf 14832771233) (lf 14832771233)) (lf 3227993)) (node (node (lf 7674638256168252850316) (lf 14362214486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1597507) (lf 7969741115451901263886) (lf 1597507) (lf 1597507)) (node (lf 8389501029) (lf 8560262135479863541828) (lf 8389501029) (lf 8389501029)) (lf 112160790339660)) (node (node (lf 88521357582479) (lf 1022435872601735188) (lf 88521357582479) (lf 88521357582479)) (node (lf 121509793849485) (lf 1153030366190682132) (lf 121509793849485) (lf 121509793849485)) (lf 1040503) (lf 125354929586204)) (node (node (lf 11879669925) (lf 1022431476434206768) (lf 11879669925) (lf 11879669925)) (node (lf 16443482329) (lf 1153035864151556122) (lf 16443482329) (lf 16443482329)) (lf 3178773) (lf 117658348109910)))) (node (node (node (node (lf 1138821) (lf 17046945918) (lf 1138821) (lf 1138821)) (node (lf 1062952877562298508) (lf 1022431477776384068) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 103367511432038939215151174) (lf 8560136014899087638560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178789)) (node (node (lf 81000833945388945089052676) (lf 138550948364346) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227824150620029098) (lf 7969714092754625363980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307766132933) (lf 990910677089189936) (lf 130307766132933) (lf 130307766132933)) (lf 3359083)) (node (node (lf 12147957909) (lf 16912449638) (lf 12147957909) (lf 12147957909)) (node (lf 118211393167559) (lf 8560226076996030562318) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114718383) (lf 140751447769168) (lf 17114718383) (lf 17114718383)) (lf 12483338298)) (node (node (lf 12013838499) (lf 1022413882771505178) (lf 12013838499) (lf 12013838499)) (node (lf 52232104501263) (lf 7674593214670058078230) (lf 52232104501263) (lf 52232104501263)) (lf 9445872513900345131196) (lf 13690830876))) (node (node (node (lf 565253) (lf 1144009971320176686) (lf 565253) (lf 565253)) (node (lf 131404458745999) (lf 140752723771472) (lf 131404458745999) (lf 131404458745999)) (node (lf 23086178390) (lf 1153035864554209312) (lf 23086178390) (lf 23086178390)) (lf 3473723)) (node (node (lf 113811198697611) (lf 138552156323916) (lf 113811198697611) (lf 113811198697611)) (node (lf 516155) (lf 1153024868095590412) (lf 516155) (lf 516155)) (node (lf 15638233256) (lf 990906279847919676) (lf 15638233256) (lf 15638233256)) (lf 3416479)) (node (node (lf 14563877013) (lf 1022425976460066828) (lf 14563877013) (lf 14563877013)) (node (lf 7047094345) (lf 6051252713483388846100) (lf 7047094345) (lf 7047094345)) (lf 811059) (lf 14362402902)) (node (node (lf 6912598055) (lf 1022424878290599968) (lf 6912598055) (lf 6912598055)) (node (lf 1712209) (lf 1153029266813255702) (lf 1712209) (lf 1712209)) (lf 1148555360443678910) (lf 835612))) (node (node (node (lf 1188989885118201860) (lf 13691682892) (lf 1188989885118201860) (lf 1188989885118201860)) (node (lf 12148170899) (lf 6936615359831718608908) (lf 12148170899) (lf 12148170899)) (node (lf 16980353229) (lf 140748494979108) (lf 16980353229) (lf 16980353229)) (lf 3293511)) (node (node (lf 5436088337) (lf 1135020364117442638) (lf 5436088337) (lf 5436088337)) (node (lf 139650796044446) (lf 1153002877996924942) (lf 139650796044446) (lf 139650796044446)) (node (lf 1941675) (lf 1153040264614051902) (lf 1941675) (lf 1941675)) (lf 95666437472284)) (node (node (lf 33537319477275) (lf 1022435872199081998) (lf 33537319477275) (lf 33537319477275)) (node (lf 13893214411) (lf 990888684977258516) (lf 13893214411) (lf 13893214411)) (lf 9224480056518695862450) (lf 138547391594598)) (node (node (lf 3959808043) (lf 1022424878693253158) (lf 3959808043) (lf 3959808043)) (node (lf 6107586579) (lf 990888685379911706) (lf 6107586579) (lf 6107586579)) (lf 3293449) (lf 963872585442574394))) (node (node (node (lf 1138699) (lf 112162668904506) (lf 1138699) (lf 1138699)) (node (lf 319511) (lf 6493929530858903093260) (lf 319511) (lf 319511)) (node (lf 17248755873) (lf 990895283926171696) (lf 17248755873) (lf 17248755873)) (lf 3359067)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (node (lf 13624729795) (lf 7674638246268285353998) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 1153049061109858372) (lf 1941733) (lf 1941733)) (lf 10604306534)) (node (node (lf 105014032031895) (lf 140752723279892) (lf 105014032031895) (lf 105014032031895)) (node (lf 121510062301325) (lf 1153040261795479572) (lf 121510062301325) (lf 121510062301325)) (lf 1024123) (lf 95663551791132)) (node (node (lf 11476967565) (lf 1044959919931719728) (lf 11476967565) (lf 11476967565)) (node (lf 16443449493) (lf 140752253567002) (lf 16443449493) (lf 16443449493)) (lf 3293461) (lf 1135024764445753430)))) (node (node (node (node (lf 1204359) (lf 837765195719196718) (lf 1204359) (lf 1204359)) (node (lf 26941189316623) (lf 1044959921273897028) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 8560145022098342395936) (lf 119311441649815) (lf 119311441649815)) (lf 3309861)) (node (node (lf 13758472331) (lf 9298086866831360507980) (lf 13758472331) (lf 13758472331)) (node (lf 9224227823600260169882) (lf 7231862344203410636812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003056068993060733092) (lf 140749300285488) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408241)) (node (node (lf 87421443301523) (lf 139654889193596) (lf 87421443301523) (lf 87421443301523)) (node (lf 963880284776317062) (lf 140752253468686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454063665) (lf 1153049062452035672) (lf 62129454063665) (lf 62129454063665)) (lf 13691297868)) (node (node (lf 160531180961796) (lf 1022425977399590938) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912858300559) (lf 7674638250666331865110) (lf 114912858300559) (lf 114912858300559)) (lf 2089087) (lf 113257214492700))) (node (node (node (lf 1613957) (lf 9371972905825460846638) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715618958) (lf 1044959922616074328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384969) (lf 1044956070567280672) (lf 14564384969) (lf 14564384969)) (lf 3473729)) (node (node (lf 7600842263877932630150) (lf 963883576800755790) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1040447) (lf 990899679556829196) (lf 1040447) (lf 1040447)) (node (lf 909421) (lf 990910677894496316) (lf 909421) (lf 909421)) (lf 3539325)) (node (node (lf 50031738724379) (lf 124803965763596) (lf 50031738724379) (lf 50031738724379)) (node (lf 14564270279) (lf 7010483405318030360596) (lf 14564270279) (lf 14564270279)) (lf 2007267) (lf 737287)) (node (node (lf 92370185240710) (lf 124809335013408) (lf 92370185240710) (lf 92370185240710)) (node (lf 62127843418185) (lf 140752253534230) (lf 62127843418185) (lf 62127843418185)) (lf 3195139) (lf 1144052852273938460))) (node (node (node (lf 1646727) (lf 1144027567130394702) (lf 1646727) (lf 1646727)) (node (lf 103915996995749) (lf 5903624713299868942348) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825364451407) (lf 7674692302657953431590) (lf 69825364451407) (lf 69825364451407)) (lf 3457359)) (node (node (lf 11879456911) (lf 117655261102166) (lf 11879456911) (lf 11879456911)) (node (lf 516145) (lf 1153006176531857422) (lf 516145) (lf 516145)) (node (lf 1859787) (lf 140750239809598) (lf 1859787) (lf 1859787)) (lf 117656804573212)) (node (node (lf 18143888187405) (lf 140754333843470) (lf 18143888187405) (lf 18143888187405)) (node (lf 13893197963) (lf 7674692292762348781588) (lf 13893197963) (lf 13893197963)) (lf 2072821) (lf 17046741118)) (node (node (lf 1400995) (lf 124809335062566) (lf 1400995) (lf 1400995)) (node (lf 14430134467) (lf 7674692296060883664922) (lf 14430134467) (lf 14430134467)) (lf 3260685) (lf 1144016570537721914))) (node (node (node (lf 9597722763) (lf 9298086856935755857978) (lf 9597722763) (lf 9597722763)) (node (lf 34638710399003) (lf 6125012663782550487052) (lf 34638710399003) (lf 34638710399003)) (node (lf 140752254075040) (lf 990896383437815856) (lf 140752254075040) (lf 140752254075040)) (lf 3490139)) (node (node (lf 14161191059) (lf 917594) (lf 14161191059) (lf 14161191059)) (node (lf 11953832472922519257092) (lf 7674692289463813898254) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 8560226107782356140102) (lf 1957999) (lf 1957999)) (lf 138549069316101)) (node (node (lf 855771900802187414) (lf 1022408384944848918) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 130306960629901) (lf 140747421237268) (lf 130306960629901) (lf 130306960629901)) (lf 2072827) (lf 1144009971319816220)) (node (node (lf 15906250917) (lf 1022425979681292348) (lf 15906250917) (lf 15906250917)) (node (lf 16443285653) (lf 8560027928508030550048) (lf 16443285653) (lf 16443285653)) (lf 3227927) (lf 1294426))))))
set_option maxRecDepth 524288 in
private def p24464 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16042db41c1809e070214fc583053d16662bf8598814700e4051419d891a067217dc48b05f5046601d8118817f012c05f40c38096030a094c04d025104ae026812a825b013409640c18096030205dc04b017502f602580bc824f0134093449d8912127224fc489093d06ce01e81b2861700fc18542978b060a5a14cc58305310a6e2c1829a853b160c14e44a1891212822cec57f0b39165e2bf85968b2b15fc2ca4021807a00826d8c04f1b6116f62de80149c5f0364716c329078938ae05d80890116139a714c31f09160be42ab41ed89c207b40f585571c4f0f7c1f0802e9c4b138426f80911b49388e62c82771735388660c82eb18f9387e015802306c138761ce8e1b85ee0c7270cc051085137fe013835f1bfd2d9e1ec840695732ae45b3815f1839385e1af80b5012138560a9815f150d008602e80210365384e00e801f0295163e2bb858e9c23156c27785898aee16225e2c15913212ce60eb8dde8b1715dc2c54a8d978a2a340ac8b389c1f07c42734bc796962a740ac8bd088970f4c22e844a8cbf1a9432f4abb88ba1682548cb691576057c60f4a818c622a440ac8bc68c63054c0af8a808b1f163c318441b8836155a706c6290c6d189e36186269c07380c02b4def845208bc14f4de980ae380c04d468d89ba084a2f2c6a50d1902a602186af0bca02a216cc5810b0608bc16c46b9808602a2252c5090949174e35585d300ad1856333818b0c7a18521e2c3c51bd2015a356c0571bde067a345c68b0d5a1ae2705c41f0305382633585fb8d5e17ea703c6930cf923360c588cd0bfd381633685f18d6217c2701cdf90ba13806079811c9ae304cc09345db9ae2176a6ffc31f07691b1e16282c3109918be36386ad0c5d37f62f4866f8d5619ba6fdc60d11c71abc2f248cd8d561842205c8cd0816238a466c45d08c223326fcc6b10bb537de09c80e900e937d607580749be70a944274df188ba117c45e4def8c321742316c6330c5937b621d85d580ae17543384de99bd2174a6f5c66f1bd31aac3314d798096090230dc5e90d56186a33fc0e100e9053e2b6845d07a6112c33f86890c721b2c14284c90b5105360a780230299102e22f88c48807100c2a0840a8c870be417984008c7718ec321868099eb15fc6bc46698d5a19a262bccf50922315a6f3c0ed00e93796321863a8d271a943494d7d8afa0b146be4de3857e36726f0cd430d65377e2be82b71af9360e2438d829bbb037c05e4ddb861e12926ecc4ad0a45375e1ab83809bab0d1c03a46078d5e181a6e9c5d500ad37460e684ba9b8b10f46e24dcf8b060b342da4d7f8b9a168234cc2a91991133e34c84ce8d8315d42d846b58aee15b42d245c78b8e1ad233cc3b90a4917362bd86c10d8a17342e386b30cf235fc261858c9b9b160c2ce854303c20a726e5c1e709cd372605c83b09b8f0c241c04dc587b210aa6e1c58303ce0b3428b82970a9616da33bc6c30ced169e2bc85a69b8315dc36086c50b9a171c3598679089a112c261852b0b0d36fe1ed83dd005d10be2c182cf0b6d10a62178549085136f61af835d005d36ee2bc85871b7318ac2d1c5790ad614242d14db7839e12e2254c487095136d61ab8d949b6707240e2849c9b1f137c0e481c51b1d36c624681bc8d2f173434b84ce8b93172433f4daf89e236b622f85791b56161c35985cd0cee1b0469c4dab88be0d5428785790a4e14ac2d08d4108911ade35b867886b30d6c1ac802e9a83350433c4da98056052a115c22b0499129e25684a69b4f1a443634da5891612340174da38ada11842d04da18d76196e352865a8b37115c27c859a9b3f0edc1d84d9d8a06366e2bc856f0b45366635a86b70d3d365e693869c9b2b13f46ad4d938a0636462bc85a29b1f13542b1849c9b1b15e415f85a29b1730845b5815f157936260cd81c29b0f02e40f382cb047935d624484f71ab518ae6ba86c08b97172c31546918d5a1a426c2c1d70449360e18784a89b0303941264d7f8af61124295858a9afb09441404d7b83ae094414445a18af216826bcc4550abe16526bbc6771aeb1b0c35946298d4a18a22eac69b0ba909c6179831c832b00f40e281950365099e133854304e106ee02781c7045606ea6b9c5f11ae31ac43074d6f81fe03f42ab4d6d84a60a5a6b5c33d07420f426b4c54b0aaa109a6b3c3411aa935960e684b89ac7159c1354d61838e07141084c23984630941978c349abf26e419489ba98470cdc1998c229abb0cec19e83809ab7160c0f084e69aab013c6aa4d5981f604626abc2d30a2e0b5a6aac1bf005a0c7a6a9c051068201d26a8cc450a3e30da6a7c4fd0421353603884ba8c331ac430c4d4b838a352a000c00b0002067a6a5c04f032a06fa6a4c22b1a8f013c0e381c08d530034001800100ae0c442e786518d5e19422c7c5cd0d66163a31ac34b00e91306260858f0d66173431886a70502132c29d44c18982131429d82810d521ab431a4d458a320ed26a1c6c30c6135062e386c49a7f0c640174d3d8b060abc27d85968937122424d4d3b8bfe1aac2f44d398af2143c1aa85a10a621122320c5cb0c8134de0d88d3589120c242504d338af215bc2d24d2f850614b46974d318d8a18ce35b86329a5f0a1426285889a5b0d1c25d4d2b8bca1abc3304d298b06078414b4d278d861b0225bc55f0b3912d625a8073096d) (q (ReplayFast.packedGroup 6 0x63422184829e4b13ec67a4e3b831e38ea666c30f19993c8e2dc8cf49baf0f1c6eb4d3789fa34da790c4eb1cbd3c7e2a5829c9e3b349c6c84f1b8946348a78cc2a50b1939ce27b8e729e2f00a401181211b4d3c560958f13820a040c2ab4f1180fe036c0518ebf01760d5c28c8ef68023004400483930d720c4431285ec9e1f03740b58190871703cc0884383871613541c1437f86fe0dbc273461581ae18541e14f0d84b207ac14e4ef5864e0bc40878ef505fd193630f864c8373128c0dc4f0b89ee1272784c0d70c22062a24bc03101a617121b9c49706e60c2a783c41d063d3c160678031008a03cc2e78eff8be23bfa781c4d709ca0e1a780c029004a054277fc15f021d300e07a8153021d185e312860487670bc417f43ad875a0eca2ebc5d70c2d178e17f864f0bc52e3e6018b8e9d2b01bc74a4c0384ee300a77ec53d0a92101277dc51705a216d277cc4d109b60e1a77bc4fd1d013bd632785f89de70d3425d4ef18bf61a12054c07d01513bbe0e582169ddb0cb42e94eeb80e6093231fc6670c7d3ba626a84e504213b9e27d85610b393b961b5837909cd3b8e01a80451ba53b861f183f30aad3b7e0838081052205422ebc5d703713b762f985e89db7041c2ab4ed981e6043a76bc3cb06353b560cb81b29da7098c08c4ed1838a06f22fbc4990979178602a819f0c3e17dc2f08ecf821e002404a4ecb80aa002c0078eca9d9b107c0954ecb812a3a5c0874ec981ea05640874ec78102028a762c61f0bed3b0e03c86b9012e3b066fc85e69d3f043c74f811c9d7f01fc06d80bc9a63364469882809d7b020c07380a29a7f389c6d38427024a34fa75dc1cb03653ae675885ff81ee17a42ff811c9bab00fc6ea4eb78ace36fc2034eb58a660a02759c0cb01923022758c07d0d713abe06b80cd15c52d360198037006a2d32353c33514690b6606f822f05b21a9a6d3ce27085512962b585a31b4e1292756c54b0aaa10aa755c1d7044d3aa619d86c29d4b064c0cf4d3d83c23a9469e4ea783c20a6a752c543053918ae315858c9d4704c40964ea181ba030274fc5f10bf93a76040814a9d37021c0a54e9989ae0a7274bc5df0be93a56034824c9d270d4c1b44e9189e21632747c10102513a3626e829e9d17159c2ab4e89899a0a22743c5610b2d3a1626285889d07077411e4e8183ba139a73fc517059a16da73ec1b104dd39ee0e5824c83db07b414e4e678b6616d42a58e669cf301fc01748418a22210273bc13f029d39d609781269ce706c424e4e7184a60a626e0cdc10b4934de2b18d368a7714ec3594e6f8ba617a2736c4e5042939ae12882829cd304cc0964e6789ba0a5a732c06d0615398e20284030ac60c2a730c3d90809397e154858c9cbb094c1354e5b851a053272cc20909cd395e09881269cab06c4729c4f70941394612985568b0f13bc2ad85869c9f07846b644499a4e112426385a09c9b18ac2c44e4b85e60c6a724c5891c8f37841414e4587b21002721c6b70891390617f864f00ad38fe0f382409c7b021c05d4e3b8796120a6bdcd7b00560c7271cc4550809079611e823f03ca06fa061c087018538de6b781189c6b158c24d4dc7878e0d5c27a84531b8d38ce04380bc9c630f1c1ab83aa8d83145c3604e2f8a2e16d2716c4f10b0d38ae27a85630612126a700c5150d8137fe27c84590b2937be1a984489bd30d542244ddb8202049a6bdc429084e0f840934d39839e12ea32ec5150b61105e32e8669082d34be06f80c0875b136c1d646c385e60c7a358c0491c5d1abe0248e2c8d5700c46f444c18aee1302353c04b1c551a9600e8dfe829f15f40a746a38aee34ba34dc5711bb51a2622f8d388d0f160c6f7463182c218c2342c0451c01129624384a4889715e42254675858635ea142c57d0509124e2428492834300d40d0419f806a067a17fc03705fd02660188098812b00c404a40978062025a04dc03101350476022811c822300cc08840a78086029a055c043015502be02180ae815b010c05641b9808e06e2089c03302250c0601b8300834700d40d1410f8066043a189c04906250c5602483148623012418845a58af2169229dc6c30a75170e34d85c28c971a6c325461d8d3618722efc69b0bbd17ae34d85ea8ccb1a6c33246558d3619522e0c6ab0b81192635586488bff1aac2ff45f38d5617ca305c6890c15133e35284ce8ccf1a94351463d8c7a1a1a327c63d0c9d196631e86748c8f18f433346258c7a1962310c6850c49187e342861e8b7f1ac42df45d98d62191a2dec6af0b79175e35786208a771a9c29d40578bb2015a2e8c5d700ad173e2e880568b8b173c02b40158b8a00522e1c5c3002917062e080148b7f16fc00a44a78a02121c25342818afa0a02144c57d05110a0e2be8282850f15f414345878aee161a2c6c5770b1916a62bc85a8889b15ec22644518af61142224c57b0891113e2bd844e892b121424a4e1b80a2386a70ec0511c3935c60268d709bbb012c6ee4dcf8a2e373a360c5810d8136260278d88896f15fc25b4db3891236ca138c05104e1361e28c8d868b3715fc2cd4da38a1e368a6b6c5831ad9359e0e48d669ab300ec6ac41bd809e06f20dfc04f037d070e02781c2863f014418f432380a20c8a18ec05106390c6e028831a8643014419045b38b0216ca2dac5810b6916c62c085b08b6f) (ReplayFast.packedGroup 6 0x4e407590048e2b03c408d811d081a359c711464f88860c6a1c5d04518e217dc6378b530e2a411c24790490602193c2fc838aa093008c1b180a315460d9463b8c7308da31f2823c045006603146e985f507151c56822871518e13ade011801f003200a475b45f7868217da822cb53200e31d41c580f10bde17ec7f25043865640ea820c37718ed40fe30b8314a07b17ec8038fe518e940ee8038c74a07305ac7885037882231e281ac341063d40ce38c81b2a063056455180e3205f0dec051502da05a2a8a6fac01f00320d0c6fa502d86c640ae07180a2a053103c63c502781462a8a812c1bf18b1408e0698365012d408603d8096a03f15d47a948cd919a047280ec4d507693a3e0b48e8ea03701e480cc0c70d71405e7888af4a00f401c63b84691c4140560a9901381ea3d223cac10102551e4e03f90128c2b0cbc1b2815f0f2a185422d8792a027036c051501182ea3fa2807c38d074631c417884150621403607c817b0251402e1e186630cc2192447182ff001a1ae2382c0f902551c0e382870300e9402628a85b4a00f11dc63e4eed80923bb2802c019003e01d20cbc19704b9005e00b801d00e9400e194839107853b3e6fc8ecea0030bd41854fff80920bc47204ffd821205427fdc083010a139a7fcc49906153fde1ca86b89feb0e4c35c4ff3843e029a7dfc0331f7d3fc60b78f109fdf0bc425183129fdb05e471e4feb80f20d9404c45998abe16627f4c1331d1d3f9e01c80e300e90e961cf83a509cd3ee619382f106220bfc2ec86529ea714542db4ee7875a0d5c1d58ef90a323ee2322c2b11dcd0ea628a8f530b6908ce1d383a909cd08a6114823309cd0ece192806d0c8a0ecc1b180a29fcb104c08e4fe381ea043a6a6c06f1a99386e1a08e1a9fc30d1c2fb4fdf806a011419c8dd29fbb043c702ce0508693f6e01380be9fb3064c0d04089811208a405f4f499e92062a31ac0ed0c693f5e11681bd004a02fa52ec0370662374a318c07d014d15863188a5d02ae29922aec5610aba06ca7eac2e705c22ab24ccc99902c6055c4934fd38422085c07280a29f8f1384244848d1f8e028c03580e5036608427e8c41313193f3e0438da49d73032475c4fc789c23f1a7e6c04b00b209041264fcb856e1f7a7e4c0c912a93f1e10b8ebb04293f1628f89ba9f8712b44574fc1891221a27d3cfa7143e0cbc51a4fbf9ba63ef62fa810e9f77036c7dcc07f017526664cc815512613ede77885c49f6b033c7d9c07b01293ec617382eb13cd3aee244848d1d753de606c80cb12a93ca627d853f1ef23ca27b6cf6d135d3ebe16885b69f133e244354fad93660b944d84fab86ee028a7d4c037006a272a7d3c3370666285a356c1930d59259e4b3816102ae25824b3c96702a626627d2c0cf01ae24e2767c5f11d9d3e8e29f84069f4300cc01b89689f3f037c117824c9f3b007402c80a29f373da44d44f99808e010c4a54f9780fe02fa6b0cd61037d3e56300811c9f273da45284f87843e256a7bfc51f13e53de629f84fb1ef23dfc23b846b0b293dfe27d853f1ef23e4c15885470aa212247c38a2f1e4a164c25a8a3506721014200843b026a18bc3358119130a10ac2fd80f11d523dfa7c9c47908de16527c3c4fb1f0e33d27c8c1311f1b05c40c84f879ef20ac42a385510a7e164c2028401026a18bc08c842b01e23aa451d8989066a3dfc3028f838cb210ea7bfc11d0822104c5144e09823a382421a4f799f063e1c7bc8f8d0b263da47bf8f609f1b25dc7ab8f690402057c4a14f89895a21b27c3cf83056218bc7bc8f250b263da47c382eb03123e247ac8f8d0062262451d80451f1f0ce46f64f8d9f1218bc49d8925125e0ce40fd892b1dc63e2e338843a9f1308044cb8d5900b63d3a7c3c1551efe24f27c2c1551f0918be097862e9f0b033c03d80950bb7176c0c54f83938a164c4df4f799eea3de27c0c02301453dfe1008f5c9efb012402289829ef70bac4f54f79948a164c5284f778a8e15442154f75891212d27b9c489091a07340d94f71839a084a1b8c3711edf0d0c1854f6d84ee25ea7a7c03b1e9d3dae50d89d1092229127b4c4891ecf1ecc3dc84ad0f6d3d9602b864f06013d8e362863305053d8649e815f12e13d7e17589f69ebb26fc7adc2eb13e53d664df893d02be05544b88f3b13493d5e4e282eb13f13d565148a3d0826262a7a9c17907691ac61c986b09e9f03ec0408da49e9715742ce4e738aca39ca766c3411ea5093e022824f15b535562ea843495e7134426b823c8ec31954338471989ee126a38ac34109711b060998ecc849f093c38a462f81f20462127c04715e60124589811b12be25742b38d550846093c0cd825303861b0438c87610eaa15bc162827b0c5e168a6aac04715e601245898d551e9601247a78b129e9701cc03885671e953d4e0e484b89ea312443a64f4f82563d36015831e9e97011c57980491626257c4ae81bf0052066c0958423884610942ab4f498c1e17c40874d5580e201bc6aa4f4781f23d16097812a9e87157c6ff4f4184b207ac14b4f3f8942073424d4f3d89fa085a79dc1371ab13ce606e8e3c9e6f013402581849e6b101c1bd84049d170f64745469b890e1a6a799c515085d3cc660482df18353cbe15f85a2957715b455d4f2d9bca1b346c84d358ac634d2795c51507553ca622a859c9e4f))) (q (ReplayFast.packedGroup 6 0x16724f3c6c50c6639aa325c4fd070102f606e8e32803340ec05e90470056006403980bd081a0c7a05ec0bd173603e45a980f10c96401c63a8e0502211c5629e84068c97192c63d83392075192e05e8b9b01f22d4c00c80f10392073462c8c47022217f62fa861d1d4913d6078810e817b02f481d410982123b6a05ed0370179047e03c811e81ff031c55140bd81fe02f48218c04892f12d410cc4f51a69047e063809681ff31cc022801900d603c4011802b0bfa2d4c07e80ff0432047c08e86010bf6082c24b901718dd17f607886850bfa17c4088411f819a2bd40698aa3017a301408f817318d9047e4f389e91e210416037806b032102f6022802b017a2f4c084810701f62d4c019810518e6035c10c8fb6820b02f45e980fb16a603c40118d671d3d02f6078813b023a17f430085f10caa041457a864b18e6047c02a80bd18e21c5463740bd819e2a8c0c3811b003201ac4f389e9004602fc05e817f046e08d477280a298e3403c63c411f808a03c408e8601023e233238acc7707f6300c5a9464b808a03c408e8601023e035c466420b806e0cbc6e9411f803201ac011802b02a605545a98aa318ee03f407f8fab014631bc1bb803718e6035c08f410581e204743008045003201ac011802b019204140a9815516a62a8c63b80fd01fe3eac0518c6f06ee00dc639811f8432374a082c0f10209006600c903a820b032446640198032047c602864b15ea032408280f9173603ec5e9804501e200ac38a8c7118ee0fec6378037066229742e2860111c6082a38ac11f180a192c57a80c9020a03e45cd804501e23f943008a5d0e29006608f8c050c962bd4064801918e6041407c8b9b008a03c419e8349068631c463a8c6f1fca2974300464b803231cc070864b154641043c9464b820a047c60280fb17a6033c0aa818b0c9631bc01b810501f22e6c02286110c26174c52e832518ea04dc8024019803200dc38acc6f0c9704141fd8c76803300ac08280fd01fe086408f8c0501ae03e45cd80fb17a6011401485c511c6006457a8631043606f47114019820a03e45cd811f180a011401580fd01fe086406b85c50c9631c407d8bd30bee2a8c00f801901b61c5463a8137067e01d238ac0f1020a03e45cd811f180a00ac07e80ff0432011406b85c50bf63b5a325c10501f22e6c078903c8bf301f47fa4219864a0ca410c8c708bef055401880d7008a173c6fc8fb48433279c4f4832f066a31bc63a83f31e0e155a105ceb1023a0e34206831a823f31dc2388c7c820b03c4011801f00322d4c019811f18f6401c63a83391e2e04045e9820b020a04c410c8c7301d637d403a8c6f067a31c40248fff1f7e0d8c0ac9026843304141058f1702022f4c08f8c7b200e31d419c8b53006603c44f389e90bee05645518ff115ea010c10c45f79e2e0414098820b023e31ec8038c7506722d4c0788023003e00647df810f0092010c00180070bea31c457a85df0c96037403a833b18de408c81682fe820b3c5c0808bd316a63014082871518e5176e2ed8096820b2d4c78b810117a630140a9820b023e31ec8038c75067203c408283431f7e007c00c802b0092010c6388af50746038418d812100e904161058f17020a047c63d900718ea0ce45a980f1003e00640158fbf0092010c6388af5080e0cf41d180e10a7a17dc03a43b381ce4112105c5f918e23c5c08f8c7b200e31d419c8b5301e20ecc10590291fb90ece78b8eff0bf231c478b810117a6047c63d900718ea0ce45a9802300520d0c63782f11f062a8c1d986512092409418a5049a00e31d42fc9047a05231c27c1c0c5019e031c7648c0515ea17bc0b780bd0ca20e3481483109dff279c4f48c7301ae034c0668c0515463fc457a45f99e2e04045e98b5301e2279c4f485f9021e300c764820b180a2a8c7f8833d1dfd17e608f8c7b200e31d419c8f830bf14116011903098db09d4636502589464092821c46f18ed40c61ba80a2a02f2a8c7d5d02f18ed3c5e5cd811f18f6401c63a833916a640dc778c4351de219aa77fcc73019a2bd276bd037023937566e986130315359e0af8aa318ee193e0738faa8bc70d942f190228bef3c5c18d438b806603c410ccdd30bea044208fcb53023e311c0788029022217d430e8ea52049083e10784d70431082e00f810117a6054c0ac8c05154604c47f3411f96a600cc011801f13ce27a41058b9b02022f4c1c5811f180a04c42fb8159154631dc7f380e31fe2028c1bb903106822bd41b18c7318de31c40668ffe8bef2d4c1058b9b0c9e047c6028131071603c4011801f003217dc7df8c6f018a01d46a9834b18e231cc77a80d306c6409a327c0291dad17de1058b9b023e3014098838b16a603c400f85f71baa31c406280491f7d047e5a9820b173604045e98153071603c400f80190052279c4f4864f1ace31cc1a58075023e3b5c7df80cf0192405c5514ed7808e40926b3c20b173604045e98b530e2b035c0a980f11e91193e5a9820b173604045e9815301e203147a4438b84162e6c0158325208631c42fb8c6f06620cbc63a8c730266107c76b900484172d4c8228c710bee31bc1c5833118ea03c41978c730682359c60290470e2a17f44f389e91dfe2a8c105864f073a0e840fb84e68c9f00646a983410056193a823c32f18e601540738aa302be3bfc307818a9acf) (q (ReplayFast.packedGroup 6 0x199c31b50f388aa191285fc0f31f7d377e1528dde9d0b0d4c2674ddf8c66171c7428ddea167122485f505982be4162813c1eb204d359e0668d669faf032c7eb4011865200422b5c56b216543c62ba85b2915713ac45550efa156037c0c14d578b62355c2d950ed80e201a41e84e9f81e63a7a140c1d7050119e627686789c8f0a94723858a8f7f0a8c15287bea1d7115425bc4fb096d43a680083b49cd70a8c73550e785461e22872c2f306153a2631986b71d111c662b18718877b0ef41cc41178ace10042028307022d438e2028409088a0c2a744ce8908a10d462788350a1c3136c1c44e818afe3a0286fc3450811045e08b8074a1bb0bf420450db887a11ea743c4fb1d0d435628c90d4898f379436686390b920f4c22e85a9098e114286cc3d9087a10a4215853d21af09c420345d78326175c0d04e6b827e39aa86ac0b90475434e09f904aa1a30d942ed50c78a22431a867c2511fe70b147f950cd96ca2d2c0ab8163166a3b1c53950cb83ba08ea0f7c1ef03fe139a864c15d1539431e287882a9d031464740453b87020d2c24d4485890a14ec2c350c586320bea861c5110897112c6a08abaa18331c40a850bf896a294285ec081205542ee05c85191b92139411e508586aa421285cc0b9030542de26e8214a16b3b5c0c050b38a1212a27a5c1c71e9542c62ba855684bf097c2ab4129825e04a2856c2c121594146828829ea15f02e411c4ff38c9a3fca856c5111b213c7678e86b2a157060c0bf8087017d42a6215842907be0c72853cc4105d632726e5c5810a2e372a775c06d1dd542966208b7d02be2b32851c2cf0b6542860f0829ea13f15d4217509d85a23d4a832cc7120c929f60b28a7ca1370ad47275099855e34a284bc31d08513a0627d8f291d01410e122904289e715d47d744a189e6128284ac2450a0e1492849c575084d3ebe28b8faea123121c2858355099d423e6a184caa11b0ce46aa508b878e11f2265c4cb0a6e0a02844c2bd0ef5411e0ac8a988b0b16142dd429b878e411a0f3c1e705960a6a843c2531c850d461a884cea10b144c267507ba0f63ac2841c4e50425420618684a8a0ef41dc63f507f8276415a83ecdfb0315176e03d80cf02aa176a60ec2df05d630726b9cd73031541ee19b8e6ea0f304fc1519072a0ef0b8460550758572075c1425073856e39aa838c6b70c6641be22784cd899a0a12836c08102a141ae0b68190a0d30b941758c16a0cf035c466506582120542831c4ab1ce53fe612a8ff8a0c314548294ff983be3fe282fc4d509ca085a829c35720a508d61ab823520a541761d8834f099d22ae27684e9115539f61e38357070d15962b28e7ca0b72d84558815f182941660b28c1485eb0bd41b047cf902609143e7505783c2094c155829c9c9f0aac727505586aa114233cc5050cf1414e1e383b0a0a3152c2db437d86da0df4273504f9d2a40da826c16102c629c2825c353089d41267fd80a29fa73f4c0408216a08f0d5c6e4504589a2136c1c049e993d20a72821c5070a4536a60138da8a01f0b2c807504180ae191c1e1503d80da01c40c8503b98162d5c0a98bd6a06f03a40c85031811e02041c3502d809a012c0c15029920e236c22d88f6a04f09647f5829e9af3013c6bc449b9e7e12ec24d50259b66127469684a0a04713dc0fd849d09420d1c69c5017817206026e4c5191b91390e0f382cb053d115e55d83d308ba390c36243ff88ae0ffa807c1e71ad904a607c8128a01b15bc6938d431b22401e2648dde9737141c5cd4fff807a00ec1334ff9834e06727fbcfeb1e193fd615281d71c2237846ef4ff3854a16243598d43057615bc6ef84c91c9937661228dd89fdf14342568b9a9fd70094014814a9fcb00940ef8fd29c9b39346c841ed8b0607b27f0c3271ffd3f3602e8fcc9f970afc7e54e2980a238a26bec56f1af92e6e2758b9a919b03dc4664fd780fa3fca7e3c4d31f8d004606680109ceb03e473a4fb7867210ea2fcc0cd0bf13ed60668ff49f5703347fb4f9786663fba7c1c0cd1fd53d2e06f8fd69d87031c7614421826610821b9c34b06e531be1a08c6e9e5b0d2c69c4eb7822a3ada78bc12f20193c1e0e68fe09dff0d1c7fc4ee5839206fa76dc5751cfd1a6e285869a9a7b0abc69e4eb3819a3aca757c0d91d5d19d62be86749ca3036c728408981be0222127c043049d3b5e06d8f969cab159472a4e4b8676392a70ec33d1c3909c619d82709d97146405c82409afb0b147968d7c98b3095c62c4e8785623a1a698c45f0899193625f84c51a611086210812a893f158c24f4301866612440518363060219346fa43ff89f216721f5c3eb07fe155a728c07f1d7e146405d47618ec210d2711c0290255381602285d29beb12447ec40ab801a02aa6b3c3950159192626a83b0800f00dc32485d3000e0bfa695c0c700f20e547fb8d2b078534d626e84e5076931e676585e098ef039c1bb8ec6846b08d42734c7589a213741084c7381c202fa31ac1cf0c6931c6047808d09cd31be1d0831c98db039c8184c5984aa00ba316c0ed07a109ee128827b0c5a0a02623c5831ca12f4e12a82571b792e6e12285229007122c2a88547084e1fe619e831c8fdb1fe43f6845b10052d4e09a8190847f100c20085671ab108e611f84dd0471089e28382268d2f121c2808696954713cc7a549e989ae) (ReplayFast.packedGroup 6 0x6ec4e5893513ae064c2f0912ca2df0a3401e84d909c2352c4eb827713020134489823b05a545868b089b6a2db31dc50d406380c605d40934fed845e3fb27d9c0d11f6545ae50d915d88e228828adce050bd1455e50b80d901a627ac49a81fd1d4a272a89dc4b5143d443e206848b0822105450c910f14293ea602385ce9dbb25448ab90fd1dba043a7d0d14f13ae154c29f8fa11d7606dc13687849f4344ec7d0803b008e137c270827704e62604506804d01f239d46d2915d02f605dc04889b712a226740fe915b0c623ea4737513ba27609dc4c0515b8192033c4a8893502f608bc03f80c501753e8675d82771302272c7d0804722b61ab489dc489064a44ec6db8a1ea2770c9489d832d22d33ec450a516784e6283413b898101d23e4275dc5530a7e07ec1358ebaa2cb11c4200515b818a458c4f5915b136e09dc4c0827302623e34506516381aa03644db8a1722c311e4510515d84ee09cc4c08a0d026205c4093515b85ce033c4fe82011269455e049915722ba05dc4c0827722b6275a8afc07909163eac80c8a17071a0e5c3fc8a14a2bb03c44ce80f501ee25a44c0803b009a38928add15701e2024c246804f037e453c03289eb1c4a05b48acc2eb136d455e506854709b216dc15f8910a2ab123410d82230386275a8a9c0c901aa25328a8c4ad04f5244679485bb091212d4488514f891a45360e381bea2970554492514980761234245808701f600ba8a3c28d056545162468ee49b5b154c29f912f04d209ac0fe8daca28725fc4c684a3130533d62698cf4a27f44fc511513da27a26e2488ca51122209ea353c6a706720cdc51746a78d4e28fa8a0c32d065628fa1b8c48909160dc289fca350946276a89ec9af0946270a89bd13714a144ee1998339143144e650a8491139944de4f284a3145944560a281471b492f165e2896182be05544b05071839e12e280ec5c71c213f9679a830a9f9f24c44fe83651401265e4cb82eb13212f165e289629f8b0dd41854fb18916107c18f4fad938e12444eb4f87826206427bfc45306153d7e05a83b09c733dfc5224e079ebe270a488c911095a2462488c4891221375e28f89f89b5b03e47124d859f623eb2687c0dd0321341e4e18fc51361340e4e8849114352c762a8853f123b0d14202491382023f3a485cf8713c523fe1ec843d0abe38e233fc3490cfd235646a86c491df13ac6d6464989a21922458c94312ee057c4e2489389a24072436cd0f163a0e4c681484596320e5c68048119a2e341c1c98b208f7314541ab83b48d9b12b4448469586aa115a31fc2450c7e425233ac33f0d82107c015831a8b9713dc0d48fe48a77013402884308a6713f46eb45319d020b52289c33d1ad60f441ce84e68993144c15b81b7099a1a3c34a86330b962ce41728d84898f0d5c18190c486a313ec2ce43139c0e1332055c0570ba618942f480ab062509ee13d8810844b1434112427b8f7214ec44988ff027e0a8c13d82bb06a2379436685a312250d4615d82850506132429c85331b2241c4362427b8a76224c15188ff027e247413d83510a7a15d483988ef0c7237941e985c90d7e412c4588dff10d909ee29d889311fe0ad4168884504f622c4263891b0b723d0a263c2d1108a04fc33a8de50d7e0a8c263427b91fe04fc33a86390b92075c15190d30a620f4c47785751b8a046c13d81b7122521b6263891a8a7721b488a853a8b370abc2cd453b8a76242c48d8f1d88aa43ea6e6c4fb055e3732744c13b089514ee48e82cf0a75242e3dc8845059214442b78f1d0552131e2c684c70b15235635b8d308b53057c55644c790da156c48584f11a6e22c2144c45d07a6131c74482890d8a13242d4453b9c9e21b21a8c57d123a3d4c46a85b30b6e16e448984d109b613fc28b891b090e211415281d7057244dc35d86b306a2350c45882810a7614b447f890b09de14da89bc1d71226121c2be8e11121614ec45884f106a2162431b852d050114ee2b18453061214ec7154de987a637a282ac3d320a944d619e831e9b0716b408444cd8ae2360a228c2bb08ba15b41e982a3027e114426384cca11f157c2ca45378afa162435d86b3211e447a297c5350a5214bc29b84c08973122425c4d9d858a367275ac4eb0b111b2e2e486cb0d02379415d8eb4844b0b0c59c81b71c1a08920f5c25903d60a7a899c3050811360e2858d829a630d546985131810200ba7f9c5390a6214ac1528ff2913705fc04381828f7f1efc3c782a9113544be2b3803d007609b231fc63f05d9353e0f082ab1a9d44b602386aca25714e42285129859e393a889cccb05ce3112221c5410a7a110c091842a817b05ac05e44498cee11226a0cd41222534ce15f8d32a24f0a943c65125829a3b1c0f08214a2470b14410512181ca3b1a75ac5a70b4a132475a511f83ae421288ec4ad1019446e25a8d24a23312b434d4d999b3238b2867c56f219d35961a08d64a22f0c6421851158596393a889c50f08be1682487c4ad121d44461d5910f867e0c7a886c2450cf13b6674b8ed89b33366484a510b86a6115a791c4fb1e4544262818456a20f02e46e48d4507920c7a882c5c70b0d440e1aa850f08ad36362b78d8c8c57378c154862aa203171c2c64dff8b7237fa87fc5b90b62134479150fd80f2029a87dc2af096d43e609a8d58a1ef0f4c22d8de8a1eb)))) (q (q (ReplayFast.packedGroup 6 0x38c5a94195800a0654249899110f21abc4df40a9878602a433046af8b2626ec066848909160fb41fd837b0e42258c185803302b60cec4d989b904020e4c68386ae90f324a45e284af87f626fa249c195000a124c25783fb10f125a65288dd7146d21e600280a5095e25a443c898109be0dc426c83af12ee00141b883ed12da056449d8939135624fa4b6c00506e20fb44b6897312de26ae1c986b0930325a41f685470aa2109a4bbc93702b225aa4b4c3710cd7136426f866a90f300142578371134202944cf8393133e137c002837109b20ebc1f689a30a8e154421389a70d63103c4b444af814a00fc3588271095e017c1928345163a389407880f9117e28ec7048988895f134c26f848909160c2c2578386822f00fc2a88489091601c4037805b00d204e408b830a8d63137c26c80a5076a137c24484d309160cec18583c7070d124e052800509b2137c2c984930cd70ec41384493832a124a08bc1170aa214fc1838405026a401408c4493800a164c335849307ea0fec4d28a27146217e42f4866f1476103c21b4493800a19ac26f859309b202941d788790912122c24986b1068a0c2c1b189a5144e28c406685f90bda191c80146b18a7e154420244938a8e154400283ed084e3ca42388a2d148226ac4bb840f02b6124a335c593134e28a45198981140e19ac4b9803314860fb43908a4b040227d428f86b09303056c335897290f3164c1c68271001d164e244848b06863f120cac0a5000a136426f81950b2626040408c6d076209c4007854713021b642a8800509b2137c052808118da0ec4138843112a200fc43c89cb9486289c20a898890f3136426f80a50762151c3928971148628c44c486850fca18040b691150bd616dc50888791ace267616389109303001426f85510912134c245853f13022c74185840508ea0e1a4c0c0a5000a136426f8371076209c44c0800f801e28cc1c98a28930300141f682710aa2151c21385e5117e25a62388cf512d122fe45f8f5492d323141548492917f22fc2078411130522fe5128415130d17960988e8e8927122445e88bf118a13bc2ad85890d7617948a884928b27065402180a5000a151c26c84df0aa212244e08963006624d41d889bb04e203341ca89b91abe26fc1f689bd084e103c45e88bf0906254449481651366164c46284ef0ab6161c35d85e5092612b41e249518912122c040837b1cca40ba36cc04d02021b6249ac371137d1c862a88489091614fc1a38fe4832b00140ca866b87f6290a0cac00507f626fc0ca84af88f2291a0cac4df07f6029426c83b104e2003c1fa85510a8e09c421380fb007e1224269848d091628ec513840f117e1c946d29031061601cc1a38a45094606fc4ef400f872a0e5c5114005800a286a004cec101290016004800512d212241f88a19001e0ce489d400f801e12bc50b400f800a25a40ca899d07e22864086895101f60edc50e800f0cd626040268f4f126a10d46fe915e8cd700144b4810d12a228741ca84d9076e137c1d88a1901f6003c06485470aa2046c21587210bab10d402185d4832b272c50c89eb08a60654257c46d14410656026800512d200ec07c8da500ee287450b800f032a035c21a866b0cde238c3088fab031625440aa84ae93d728744e58a191302443c07b8a2108da285c4ebc3351c11272e2348a20936f151c2a8880d809a01442164785809639e22f0cfdf1f1508b640687f5061e1fa2094c0f91b490436025914880c7122c89a400f943a00144b4803b09b2137c245840d221e103c4c08a15009a04a41918f5f1b49001600289eb22d64562004d15d136d0016002848d001224d40af800f136d00262468009001f459c8a689d6801300144db8161040227f2002c005142e00244c080f3021e17d4007861d0bc1003e02280330bea374c7d38277228a275a004c005142e00cc0ca810d0bea08b403189510086173c30c80091396043c007819e8db312342458039226100260028a17045a00cc0ca806312a2010c2e78df9021a17d4026848d091600f408780f1001203d4017899d0102025449a4063821a17d40268fe3021e26740788063122508b606280d9019a034c06b89eb12a224d44db916700fe05bc4eb822d017504360028a170c3a04342f0c0d9019a455c4f5895113ae177e0e3822d1b6104360198005142e06540868dd2895f1e4c49a410d808e275c36c810d0aa614fc6a5826c832b0c9419a832922d22862002c10d0aa614fc002826d1d7627ac1759160800b00144db8f7b000a26dc0ca899d01ea043c2fa861d021a3aec4e5848d05c228340dd8ea513ad00160029167229e275a002c9eb0bbe272c0ca899d01ea043c2fa861d0be2068c752819f13ae00143c284af228a287a257c033095e458c2e745df832a267407a810f0bea177c0868ebb13d63ecc49a820705ca27f20cac10d032a45b47d0826b89c2134c10941958bc226dc8b6893522e200cc244826b1ee6065450f89d71d9e011c2e78785095e1e0a135c5e1136e45b449a91711d3e2544135816d141a455476e426b8aa6043429f826b1d7617844db9173130209d48b78a0ca2e703ac7c34e9f807a3a7a8b8c0d1018e27ac4a8916702d6275c1168f388bc3178406780c9126a254401c8e9f8096244c50e8981221e3a7a2f0c033091a0b9c17082eb13fa28344f581fb0402) (q (ReplayFast.packedGroup 6 0xe1c02b836304e226041c68ec312b10ebe08b800500820fb41b8893d019e0d141fa866120e229141a3803300ae0d8c19684b9075e256225cc00500820fb41b8893d068e045c01f804b12263c144c4407b98063a5c03d437184020dc2257c3291ba50dc6002834700ae045c08985f30b260dc421dc2e714010dc67848116868f001402083f507da25c202bc00500820fb41fa81171ec208044b8800500820fb408b8161140901060028057068e41c4002804100ae0d1c244848b06160dec27084d31ee212e2192c0df1fd906562e78df900f705548104057800a01041b886a7022e1224245807b00ae28fc51a894101ae0fec1bd8975061600cc19d8a2b009235542e784af0be21b6460189a880af00140208371064a01ec3538195008200141fd8371022e015c06b893508a61e4c49c432589120c920cac4890e9a45443aa40578082045c00285cf00ae17c432c8fb712de24ec6018951134501ee08b80cf0062001402083710d4e065451f807b022e00140af83fb12e90656002804106e21a9c0ca843b07f625ba21dc117019e00c40028489091619ac1fd8ded009225aa0cac11702be3da203dc6e91bd9010603d85510a7e101408b80410062033c0aa8a3b134a04344ac8043032a3e3c5224195822e00140ca8343142d0106020893c864b1d448a8874880f73dd403d411f8656355203dc1170912122c002819506860c2c1b1804100f624bc49e811f1eee3aa44ff8f7d0d55047e08b8041032a1224245800506860c2c192853f023e24f46a589eb091a06fc03781c300f624bc1b18551080a00fc07c8129024e01dc05980970bc210ea08fc07b008224f408b8041125e0c94244848b000a06541a1830b06c6154429f84050bf23ddc75489ff13fa1aaa03dc041127a453c08b83250912122c002819506860c2c1b185510a7e101401880cf0bf23ddc75489ff13fa173c6fc8097023e01ec4ac810d134917e608b80cf0062001401f812900ee025c6fc8a4513be0ce47d4443b8876380a2f0c48900861b84371895b095a1b9221dc33912b61224245800506860c2c1b189ff04e20e347614325832a00141a1832520e227c41758116864b0654020893b064a27fc51f8a250092045c06780310912122c002834306160d8c2a8853f080a10ec4ab810d134601ec506443b819e00c41d7c11f1dda1772192c489091600141a1830b06c609c44c0838d1d86255a0caca3b022e28c400284890916134c02084df070e0c2c19d8325032a10d433880d7127a00c451380491ba5065600284890916134c02084df070e0c2c19d8a27081e290a020c117000a164c02080d7146101062a8853f080a2864002859309b2137c0ca810d0db23d3c02889b71f3a0ebc1b1804112b612bc4b687248083014435380410c8e196421d8a2f12ae28941c983c28083137c26c8051075e013c02086a70bc2015c36786d30da227b489f45e18db207f42f04129809a04a20cac0050b2628643538117007e123424581950d5e3da402680f9135200bc03f895b0c6217e410d81fd13ee3b444854195822e00142c98a19134a055c5188a0504020652357cf9b1ed2045c002898d0d5e23342068ea88bc328ec4e885e11311286e19a83c31bd610d250cc117000a0d1c50bc1870972073c7ae4a1580ba12e2497c0d5019e24ba506c5cf1bf2025c49e49ffa282289419c8a2a93db147c4a6839313d927f6024804713b127d617389fe93d700d4018892a8bf3010c08b80050316183430988e31d620e341388dd3006a273c2fc89cc8c6341f4318493581ae3f22358c4d909be0eac76b46af935228d44c69067095f28fc7e88a2a832b38e413d4117800a1ac425781950d5e045c06e854709b206440b985b71e5216ea357c4af08e21ac20cac1950d6212bc23889588d5b03dc70444af832a00144a386af068e41c449a8005032a251c25786af068e12e44d889bb01b2258c019848b09120d1c185804b007e137c269848d039207344d789ad008e1ab44de83ed070e01fc01780f1022217d46e98d5f04ee3ec44bd46ad808e26c406c896300660cd435646af926a1aba4bbc2bb11211abe25789c313760cdc4b186af1252034c4f58977135a177c4d78047006a00fc2e785f113ea3b244c849f58bbe26bc06f804b122625ec13c8fed136927ae357897704d526ae4da85df135e09e44bd46af8d5e1e4a4bbc9bf126a25dc1fd8eba92ef341c13d46b1832a2714002842d135627ac4bb84d9000a151c26f85510912122c229830b0676109c1d58a2d146e290452683910d6127ae4bb847a935700141b88a4692ef11d44bb4981874609c24bbc3ed07ea198401f84d909be134c246848b070e10f475483ab12ba012c03f8ebf005e15442a9816f02d6042a48ecf891f8119ae19d8f7e885b3dd47c94195800a0654335891d000a10b41c68271091212d47b4896d946a0e4c515442d800a10b42a883710a7e11d42024879858a2442216c0050b260e3413880a5007e10b402680f910f23892216c00507ea0e3413885510a8e10b445f87a88e6744dc399491d871a09c44dc8397138119ae0ca866a8e43136426f83b08d5f0dec4df466b800a1c8400280a509b2137c33586ae8e431224245834306160d8c761872090f317942a3855107ea109a390c59306e224f2357c3af0f4119862a88489091614fc48e830a8927) (ReplayFast.packedGroup 6 0x1417e80c500ae04d42a9853f00a6046403d81fd040209a2090c29702a101ee7bc894d019a27ba02bc0230146114c1c04055802a000406280050aa2154c03d805500ae000400a8053128e032c4d8914f1ed901ee0008015024201ec4dd41218002031406680d9128e26c47f689aa80f731dc4df405780020054011864f137d01564dd80cd01b2251c4d8807f0bbe014c0fe89af021626b418089c300ae09e44da40538072123424587848083154400282fd1f45005600a80010082014c23a8467137d014e0698001137611dc51b40418a8e1544215801500020104029807b00aa25ec059c46f131101ee4de846f1475015606880c7000201540028063128e26c44dc81170bbe0bc4209913d0ec20c52031c47908de291a029c041002a034406380d30002136426f89bb130a25544f78a2f0bbe018c51983ab00a5018e4ed817300f5014e02a80c5001638cc4d04041802a031c0698055000a0bf42a8853f00c626144aa8a2f1466002c4d0810d080d00560008929128611c449e400b88221ab2000c055000a033c064804100023e9449081170bbe2504496800b126e0bc42518015124a014c49380f701660c5430b811c8167002c49b8415127d014e002800b126e0bc40868923127e105481f8684802b033c00080411f4a045c4a080c91242177c496800b126e128c029804b12260052029c005091200f40598746802b00040678041019224842ef892d1f4a045c4a0800b126e128c02580050a8e154427085530912249c00a803b025e014c498829d112209fc499817b1e2e109c33f81cb100a02ce248892a80a7005401d81290002033c02080c91242177c4968fa5022e250400589370946001424481fb12561244029817b1009014e2a384d909c2154c2448933053e224440280b30b6e267441c4015819e00044938041019224842ef892d1f4a045c4a0800b126e128c062854709b213842a9812103f6005425c8933053e22442db8878802b00040678041019224842ef892d1256064c0028fa5022e250449180f502a6002c49b84a305e2014c02a803700ee00542e186250c123e5c18a814308b624fa090c9271246054c2ef892d022e250427085530a7e24c414e8121028224cc0bd8ebb04d21d8a0a0c27f11221d9425180b5034224da090c5df125a045c4a0804b097224cc13f86db11221d946d284a3024a018c49b407b84f2283a02bc1cf0072151c2a8848b045e1ac481a8d53026e10aa000c00101ae0104100843a800301048a780c90002015c4a980050082045c4ad81fd129212444a584a30912242202bc0c90002151c2a8806312b2015c233842a80af03240208001000a045c4ad81fd12921244031833d081a01547d88957086a19cc30f81a280030004005c3a303410006020800118ee012c36c803900fe369407881170016015c4c4400b8a8e154436c84310082012c09d803900fe36942ef80c51bba02fc0a28faf1222002c4ef8a450946289a005c04103fa001417e88911ed6122447388f9058a15bc12882888003012c01c807f1b4a01042ef811703fa014c06285470aa601ec0008ddd017e086c1178687024206840a0800b1f5e271c4e689c909ea24420a0c0f1000a25e44be897f1306450c0c982f1037222440a086228343122c3fc400b800a0484248807f018a000405f80411bba012c01c8da50bbe151c2448129024a3ebc03189110342002c4b98965058e25aa005c07f1bba151c06280bf1f5e24440028491009600e46d280f10bbe002a163cdf1094623e20d0c20112cd002e244810f0bde17d4303861d1fb206844ca89e1001637c40a14121808201fc03d804b0072369407885df022e07f44c689e313522754094897502a617f4087400180f6012c01c807f1b4a03c402085df022e07f40298005006e0e8c0908a2b131a278c4d489d505e204a40c9897502a6043c2f785f50b7a18740004121808207f403f807b071a0e8c06281210bbe00142a384d909c2154c4ca899312f2267c7cb81930972128c32b85b7053e266c448862112220b1c0dc4121808207f408b807f009600e46d280f100f60e341d183470aa6151c2ef80c5000a0bf426c84e1075e12e42db829f06e2244405d81211f5a124489c89c909eb128c4bb41218746012c01c807f1b4a151c2a884890ff611743f884270242092433f44b982f608bc05d43af8c9e26221b8c04103fa045c03f804b00723694078807b071a0e8c1a385530a8e177c0c384d909c216dc0bf829f122204a41b8896b13b227340a983af0c3a3ef21d7cdf500090dc6025803900fe369407880410bbe07f40298055000a0bc41b8896502a627941d785ef0ca20c44207847313b90ebe025803900fe13d46d24371800a0bc42518f971122194c0a082c51391050600280370912064c24885bf028223e21a3c5530082177c0298005006e138424489e113a6269c4c58a291496064c178849109463e5c40288f90ca605ec2df829f0282223208bc34b20e101ee03f804b00723694078864f0082177c06289df00ae02fc11782791421015e08d8055000a0e341d189cb144e047417886010caa0c42020c0d501ae454c49789ef00fe193c4f9400580ae001402083ed1eb6045a02bc371000a01041f683f50cc20d8c08b8347127a033c02b8a27075e01ec4d24057800a01041f68371127a134c1fa866109be))) (q (q (ReplayFast.packedGroup 6 0x1fc624484f709cd097e2b3825e887f0f6421f84068fb3031c18846a9866a1ab225fc1f1040608ca1c9c3930d523ed21bdc37b1d8d112615484490d6612fa228c6cb08a1066e0cd81be84bb38a412e831e8f332b9c600821f18111e1626985948ecb04fc3ec476381be01d23b0c04f039201d23afc5070a0a1404414475d82ca058c5a34759852e096c0a5475787960f2403a475589aa1344025805107691cbe22e845f0f3116a62d48a931822059459f45a98b52058439747538a960a5a3a8cbdb17de147c5fd474f81722bca26bc4d709a235e23a6c037006a00c454f474b9a8e0672225c13f08950976015802d04b91d2600b900502a11d1e2b38253055a27a22d4c5a916b91cf613890928e73155c20082fd00091cd64f38d9c8e63058454e472f967e058c53346519b6606f2326c2bf0ade0a9412886510c9a1acc78c472b839a09b2393d0df0809149e284850310810dbe26a84db06de3fec81544bf8b1a162c25f85271afd1c961678e668e470a8c59c4539839609a2141c539050514de15c82a50a6d1c7e15c82a5071d1c7615290751bca019c35f852b0b1514be69d901a871f14bc0eb857709d6141c122858d0d761acc3148667099e350c1139095208641d4066838f20f51c5e2bd8e848e2330ac0ab8cb085f71b5c17d470f89e21c3a385c0e707a11a9e1a183d0882f0ee435343698e221b9c1b4871d0552114c38584170e911c2e01b83090e1632a21b4c4f1055200c401b83690e751c463ad84550c8a1c42389c18d031e01d2387c031006e3a4a385c031006e0c2410c8207157d1a2e2c68d7721ed125627b81e10556415c0d88d371fa5105e2778e110d1600d401b855b09290da61a9858d1b420da2094c571061e142c22d835507a6105c1cc401b803604a233fc01b0cfd1c2600d89128e0f006c5e946fb8036316231ac01b0c691b9600d8d3e83db006c0f646e38036369a370c01b1c4d1b6e00d8dbc86b3006c1ac46d7803636fa369c01b1b4900be00d802e80eb006c03a46d1955232441b28c8685930b2489146cf8aa2437400246c18b0242c2358c517037915762ae85968d5f006c1a48de68d57104c1c98a1a8d4f13c46cc44af809212ba34fc03522591a1e2bd911e890b156c242460782a6181a0a0c043028112b612984ac816f0d7c05b403d867e00f21efc3df2189131e1ef84c68ce7031c87e466b8ace3972330c567188d09a62b3826884df159c137465782d63ce211ac519046912162bb8484877b14141de46558af64212329cc1d20ed194615f900c8c8f00dc7f0463b809e3f3231cc01b069a073c6fb4631a0fa3eaa312c1691ce9188e1b280070bba025c001800d007512be06b84ae862303cc20a83111f2918861708c1883430f1c71883ad1ca23be20c9c193034109b62b3826c8c3700144998365141d185e03f902a8c131054466419580620652303c0c920250c462f586550d72003418845fd814608147fd45f980da01ac25d45ef817214641658e3e8bc311843f745df865e0cdc67242218442087c63245c395f22bc410e8b028b7f0f740a5457996ca057c55b44c3804e00ac0a844ad8ace0aac134441f85d60b7c61042c79d4a186c7eb41e98ace095c13740b783d202dc04840678c7237942e486bf089e130c2c640659cd618ec825403f85ee40d201ec41f1e9a1b0201dc03706ca0cbc720403989a2137410b401b807200fc00d803b0e15006e01e8039007e1c1c128806500360a94277855b1c920b1c36b4065807a00e401f82b70e0d00fe01f803d0e2d00fe01f87131caa1d2c7fa801a80c3440434f403d8b7e1c4a00dc713007a00fc72a8759007a00e43878245007a1d3c01c806100ca019c25e824d007a019401c801b037a1c3c3ab84ad036e31722b5c3d3089d13a627d8594844b075c11244cd836e133202bc05716122c2c1c88b06807b00f4389443189d20b042888dd91b2e168a1b8c15917b50b1e09f870885630e5c76142898486361a13fc045217d00f61588ffe807700f401f8430807300e41b88579007600fc13f84550e7a1d741a98daf09e21cac144873507b210f420387530a7a156424385091b76109c71682b5061a1aec34984cf0ad6074c0da8ecb0df50a26885850304f509fe13f873500720dc413d850322161cf201cc371007600e401e803f00ca019c38f821908a61d2c201838304fe11cc1e384bd0512315c69242898b3e0a2416345bf84a644ba218c5631ca50dc63af86fb007600fc77d8faf0a7a15241b884308b7b2d0c54b81591795164e275858c89eb11a42d844b98aaa102221dc2a521cd10c601d803f075f14f42a4840886e311a420343478aaa101a18acb45208e2f32180ca65167a0554595400980f2031c00490fc858f1cc4230872685130a2422e845b0e5d0a2639c845f0e4509fe01d803f087a100a120c04f0096139426d824084f30cec87241b981c20cf41d18fdb063906860cf8ec51fc5050e32e83208283033410540b38afe160c159406387ca0fdc2ab405780ae33ac1c98ce280af0e5c1ca8ce080ab01e40049018802b000402a897b002a001417e84df09a602cc4c280cd128a1e4c1c08471131d015602a806300ad01ee00282fd0aa214fc2004057802a015c00282fd09be134c1c08793146203344ac405780ae015400282fd0aa214fc235840680af015400a84d309be) (ReplayFast.packedGroup 6 0x12e41d785b709ba0a7c159826d03f6242244dc477088a11cc44d820909ee080c27e89ff228e0a3413684c3061612e24ffc4b51211226e3678477088a111c44d84b9075e285c4ff894d141d285e2c091470b5e0a34136825f18e23ff24ffc89b0e320ebc23984770b6e145c48489ff0706284625984a11a2127fe4f790ee91371b3c23b8445088e16041f1889b1e0e12d44ff8a0f228e16bc4b88c710df601746964a0f8bf234e4109808d03ba0a4c05f814d140b1e540c1489b87e60f8c3678581113616bc2d6862320c9226e1f986cf08ee111423984470b02226c0f082911dc216ac27387951212408c4ec8a05096628361708cda940b12cc61f49d9830643bc06f89d89213242450289e193be3cc244dc2b30f2a130c0a6889b205a1bec13681fb12122784502c2e320ed2786798827513c127fe2b1913293fb158c899802e8947158c785423b8a2e08ea10ec4d5210502ae4f68ca31976317c65c8cad16be2bfc10e832d09460e5c01980cb015527de30382450f990bee17d802e93e70ccc1968ce0921f40cc2b181b28f3327b42fa8c350f3230a4573890f032a3004019832d094602aa4f8ceaf13e2147c61f8f4916f527c67578b571e92302a4f7c1330f2921a63668868921f30cc573839718511b364458df3054a1b32434c88b109f206443486bb0d66199c6a1907511223fbc42748699c2221a2445c90f122d2216448888510fe04a444549bf98022a5460d89bf15cd27b6024804700862bb24f5c4731342001e17580069343277c618494d869a37424a2c4a1134118760198037006229a22f1c56309350ca64a2861c864f12c419481a399fe0c9c676409780922532006c17d0965001e4a28097001a001a060c61d1846068c2fa409b97da3e14561400381ae12d40c5860f0c2237e400184b1065e0efc04d8ac08007174c0238045000629d42f18b928177037c3b1824901760304013808b13d30c7c795499393262d124d0c17d13a612cc1908b171a2a33fc1cb87e8928b03544d0461d934203640688a94822718744a2851f022518666a4861893cf12c42e9427f933e2d144c9827e93cb00cc01a803114c12516606894516910a5614a8556932b0eb419f89d2926b021c1d8490998fe202666d851f19a118762fa8c09132a2a3a2efc1950c3a24d2259d11d10110ca619485de896312cc25889088d9f14fc36749e393c62ec413b8c6293c709d41398b968973150c25c48e782161b4a06dc0db00fe239c75f49e1970a147c5c649df9816147c61f49d581b601fc75f80bf133a3eba0a0c51f02822b523e0c2450f860ee43e044a18fd20ee43f041a3834609fa0e6c4bb096a073425049d38a2a0ec41d6835d063d18665a68805095e062c688860f0c223bb430c8ce118d237d462744af81ae062c30886130ba612bc2ef4805808a2752304c7e90fc20ee440282e717be32b45d38609197120161738804930703544c1480581ae20120f2c51703c917d62fa8b40938f26bc0cac195130526be30e89c692d72d5c8098bd692730ca434f492d85fa0014103820d03f2127480084e68c4716042d6828b0aad187630e8c2917122d0449c8c348c3b147c496419581b225aa004c2450011025e006804514ee2e7c3118b9c801b18744d740078da2065401b80071c8218442ee800d13a6025c5534195954a06545ea49359676301c5c28935181924b64968329185926561db80d3132918761978337191117d659d851f1691068e1db892d0a3e2652089cc0917122d0461a8bfd022617d4123861d03463b8a4eed06905ce31ea248c03509220ccc7b249d984920b44120807484ff308c13f8b8893ab01240238b9493a7035c0c549d1866e17da4e6c04f038e01d24c9c3b7133e2e2c4c98c3e9393034c0638b18938f265459d49bf84460022492cc23124a173a3b1c04b0ec526e6062899f009601d24d7cc93066632124d6c9ad1a320cb468049ad866e0ca468449ab8396099a4d0c9a1019e035c55349a1951e034c604497792ee2b8c0638a8e933f267c4d080d3019a294a4d0ca95018e2b9a4cfc0cf01ae032452c499d8b7616b40bf4995981230345c28993866e09fa4c7c2e11901262e1688182930b10547dc49839d663abc57b497d82fa258c0c04979839609b24bbc0cf019229524bacb5505c22cea303cc0d16b22bec3038bd8857b0af43e6497395fa303c5ad860717b525c639584ba92df090c1728e2092db069c36b496b81962b9a4b2c051067601d24b1c581025616b478949558a3e2dc24a9c0d501b230d24a8cb4905c62da24a6c04315b1251654d80d11289252e06580d114a525165ff8b8d153631e413f49439ae6044a49cc32d04fd0be6725831b05f21022473cfaf017d01e65c68ae91536032c03c88e6926f05dc6b84935866609fa0d1c4b3034524be099812a925b2d2413f8b8c925726444b184e11ac626cc14e815b0f023ca421d438589a6137c1c242638ace098c2ab4925808e010c57045618602058c2b0492182b6057452f430195020c02489c15502a629ca188c3970621242e0b98ea091f30ca41c8831091cf3b6404a47d9872e1f62466cd13159a0d94679488d958e0d94678487990220e541c88b1290830cbc3114371964a09dc5a842f186e22aaa01dc2f1007520e605080749053094c3c6480581922bfa3fdcf330a2a151c6da47f983ba)) (q (ReplayFast.packedGroup 6 0x54418581070432358c487421984ce21a20cfcc050a3e304a03cc08109ba16ac2d780db0f2a060c3ac814c80270084040813b0b7211dc2228473088e1b3c029858101ca07f40f98205139a34e4763836304320c8403c879509ce0df440284b9075e0c9c137819d01b60c1402e824906b203c40cf8f6700262d246168ef51849067e193842f187e004e009805781ae032458b4013969a174c2e885cf1a22198c30f85d90786015c17f86470026067c628442f91160aa4259842f109d01e60728ec7010211dc23984470b02136c2d585170b5e192c1f98109029604ac855402188e6014c01081b3088e095c3ca8477041e00e409d85b90b02253403c8d750fe2077413f40798366268401c8f6700f106ce26a8e6c80f3095c1078445005a01e40d984c31b5207841678753085d06ce043804b0dae0c2c87183af0ace16dc0d9817900d638ca03cc03913ba01e2182c075200a384c217815080f317d403c8c0c805b00b401280291fd60c2c0a883af085d095e26890b6812b1b5c4fe402180a6111436785811a7200842b184f7093638ac24e83050b96072c04a81ef18e20bd204ac47308ee111422389b90ec634e42dc86cf0b0216ac28b85af0d6204241268059005e01dc01c82570316183c6fc80951fa909fe3dd877b0f5e1c743c6425784ae3fa44c989be84af051c60a81ffa24e1eea01cc03920b6058c0b08a6e80732d1482c8a98804311cc22386cf00a600e40ff827f20620e0c3ca80211ac619ac12b81508043072c23b8445088e160476a802103663b8403a8feb0b5a092c877427f888a111c01c81cb0ec607fc367858104fe07bc80083af0b0231c470f90c1085e052a13fc477088e16bc3ca8183029a3fac72781b280730c842228d390b7211dc239844700a600e482f89a10f2a251413f830b011a36a46e182cf21dd09fe1d785b7064a09fc4cf8618934b0b3c0c14945928a26244c7cc171692059454d4989998a058c565494591160aa482d4937987e2fd40a98b7a925b16040998f14857b0af4404cb49153605645e747998a3e278a190c33f064107d60fa8e588c47056454a40538b72014a171c13312c509ae09b8e3683a3277c3cc408d9342022e261830a80a7111c239844508ee022c1fb83e507ea0234100820d040e394c0e8811504c20aac25a826b05c6014c095817d0966381a171c5810aae16b421089d5001a202425a8c1f05be3032135c11520d9074608c8d59056618bc07e89d5214205f431184b509be0e044a2408d81160fd41f283f708ee11cc0e8811504c2099472a808d05c609ac25a85810aae16b4210899d06c220e625987c0901312d400687c185d6263a1b0c4b513c10b8e04581d1011a0fdc1f2826107ea395425a8473088a0c8419382650e9a045423b8447029204ac7be80150b8a26244d289cb0bf6047607b811c829312d42c085570b5a10844ce80bb001a283461f408d888a0fdc1f2826106420994155811508ee16040a4814d02a202340438f450426060c26985ad0aad05261fb83e504c20fd472a84b508e60c9c132874d0556045423b8445088e080c0f88149091a13642a3810d0b6e267c0a88937037601dc7be82e3139e1a7c4ed42e38b8a238c5218fab12b105262c085570b5616b421084e718e227640a441d188e60fd41c183e507ee11dc22381191ab20acc015802301fa42841b085af0c4635d47ac84b51ed22912045c1d10116081c0fc820d04021b3c23b8473088e12d42fc8563043240947638793047625f444d898305d625aa0e8c08b040e08043678477088a11cc22385811072159c739826d0a96095425c82571dbe036c496812b12fa145c2d7800d0386181c37e81d1101201d405087c105c63cc241cc4450116083410382010d9e11dc23984470b020acc4fb83e307e61274311892d0b56145c77080db052236240c081d10dfa20e4508492d83f20df449649f781160ebc06d82b31cfe1c6425c820d040211dc4ff90a1059e12cc4fb49ff875e12e4367847708e6285c48449a189fa0e1a15ece1516f50186030852481171b3c2228581057a16bc2d6808b0d1b0824346496ba07625aa44dc47708e630c43e08c0a8d1b12d44a684bb0ac613dc729821d00ba084c1828ee11ab6078c37d82b28413111469c408b93fe0af42d685af0d9e11dc2228473088e160444d81f50412139c346825f03560f6c1f1838306c2022c0778016913711cc23b89ff057a226c5078e73143226842598a1c943309b412a84470d9e159c4b18445064211cc23b82d1038620144d78a19143b0bac64d4a1993ca0ca44f38611031640ec70a8954935f0ca461889af187e147c81d4a0f93fe087415e85af0d9e0acc1678d751b2a11cc50849ff857a16bc44d86cf08ee1114223858103f6080c0f884e70d1a1b3c2b38e7304da258c12b8255097240041ac804b02fa1bf2346c2bd0b5a1b3c239858105660b3c1458ee107061c6450842bd9136111415e84b5129a12ec69c856309ee394c02e89ff04260c1415981e30df609b215ec2bd03f611dc2398908857b226c15e89ff056609b42a585b709a21a324ffc1e120a2134410942bd93fe0fcc44d8477088a11cc2239023141e09b42a58257025616dc0bf85170176003415e8cda941f27fc1f9902303e2226c23b8473088e0acc850825b20a204ac77c817f142127fe44d847708e6) (ReplayFast.packedGroup 6 0x41c10e80bb1e6603c4159410786be1b3c2dc84450b02041c8008141056625b412f414188e607ec7a9828d0282001c4d741c5801a111423989d2837b058c54341a9996e2ac45f089d11755069660a8a9902ba2f320c4c7830eea1e047fa878882933cac1d6905f03961d8a0a0d03b057a147c1758c30820f1b3c739871903520254159825b1dc103c6383826c81df08842e140db887622141548780815709941094053841e022403c402d810216fa00bcd5921420aca009c2190ee5003600683f707ea004c27b87191e7e3bca009c4770026014c00683f706a20f9409b870507ea160425a8017005a2754107808900f2267401dc03b13d5022626984e1042901e609b8d6f1da6018a016cd59010e043400c81e11ada16b4330401788ee11142398013001a04dc3828053002e05f43b9847708e6003409b8705096a014c0098445005a005e6ac80fb002e020402b81e11ada0b3c0a540578102006607d8150802f083c12b80ef035601d400b83051c2616b481640138b7211142398477001a04dc38283f500a6004c07289cd00322754029800d07ea04dc23b84730026111407289cd00321c140be877308ee11cc00681370e0a11146db805307ea004c07289cd003200b60be8321096608b43888bea803307cc0728d5901f6020476380791ff200641ac814b02a20b3c31d4013864211146db85b908e611dc121800d07ca04dc38283f507ee014c1c188ab0026029405d80df1e961d8c04488050492072c3af80bf21de1d3410b802300ee021c15a84d3023205240168f671052148c34e86271d561dea016c09d11160aa460a8189196e279c2ee802d1561004e19084451b6e11cc23b800d07ca04dc38283f500a6004c02b817d00761dca02bc137088a2734402847708e616e41fa8db71ab203ec02b80ab0296005c0a681cb095902ae09d898b21de0b3c13f4057933e0c9c04e888b055200ec4c590ef059e09340e5815100ee015a009c5b9070622ac121870500d60164125875f002605f401d8f670a461a843b787710ed61da43489118807712cc04e40138b7216046ac80fb002616bc2d680ab029a198426f8f7d0da601dc01d8f67148902ae009813b0b020b3c0e0880502a201dc047827f00770c9c01d809d931230fa01dc99f11160aa460a805703de00144fa8a01007624c202bc74d13ce32dc2f485dd005a2abc52b8a79156610541c9402d81320d9465440138306393c0a6400d805a1114006856305f213dc009847708e6111c367805309360c242e5805700961e4c01c8215041e0ca40f181dd129a0254078809d12c626bc7a4877b048a2d5a04ec77b048a41da02bc00d0ac6111427b849b061200b40298057013a17e44a680a30106084204ec00d0ac6111427b849b0612015c7ce86cf088e004c23b897d1cd2014c2e5802d08e6160424e81f7035a01d4062809d05ea1fc428b85af0d62226c3e0879912d5015e3678447001a158c009847712fa014c01c8772805b1114006801308ee111c029856309ee1b3c69c849d03fa072c01c87630059008627b82e31a7212740e5812d0ec6060200cc64b0145003600c80db001a004c2dc847708e6111c02980210156015a06dc6cf0b021e4c06d8ed70b560ebc1b68ef6815700847b384b5025603c43038953187e27c47a48b72804312d481d89370a3e222c154819f16be054c5ef400d8032004c2dc8477001a00844ea805782fa1dca010c01903e611146db800d1ece0c8422380e5139a004c2dc847708e61b3c029804d00ea26ac1248ed713da30fc0958103053a1e3402b8f67015610ec5b1400d803211146db81fd002616e423b84470d9e014c10c888b004227540064021855213ac19080e5139a08140f982430b02013403a82491dae1d7c4f681071ff6139c01080a306da0ad417183630ab23ad435d86bf0cce190429282ed01ae32a424886471891041e2d781811cd100662398053003211dc19480391ece12d461f894316f5006623b805300723d9c25a8321088a11cc22380190176037c7a58763011209240e58f3d017e27940138023061604ac8778c3f100a186425780cf1585006623b805300723d9c25a8321002611cc22386cf133e30fc00c81c7039627b482f89a116f602ac0be8608815712d401082e302560fcc07883271f7d006623b84730026014c01c84470d9e00641c183f3005b25f43b9401988ee11cc00984b5003205f4508401988ee11cc00980530072267c1908445088e013403a824b1c4606f44f680190043060409640199ece12d436782e302560fcc07883271f7e2dea009c445088e014c01080130f2a00b42b182f909ee158c0408477088a11cc367858109360c247ce8ec70f26172c04a806b018a17e407881090b5a06fc00c89c70316183c2f8810f12ea1e644a840198432074400c816112aa25d200cc0190a3e02aa016c44700a611dc01080790f2a004c040813b0b72111423986cf005a028408384e51dd20db41d780db060a01740d581c5034a0d6411d80f1064212d419389ed05fe3d9c2ef8983031634447df861316b205045b642ff896a10bc10ccc3f198a05845bd410788ee11cc2c08d951dee192c0a6815107e6360c855402d80a6111c23b802100f2004c0408ec70f26111422387950b7211dc016810700d612f44ee8c3e820f01ac25e813b0966262c0c182cf0986))))) (q (q (q (ReplayFast.packedGroup 6 0x119c0368e55096a0c8477d81d103f6351c87785bf08ce267c25a861d0a3e170c2e541d1895e09fa036c4b1011a119c1f7800313de022c00684551df6451c85585b521de01b42fc84d104fe126c25785d8811b000c25889ef0116187400683211df612e41d785b30b620b3c2df84d109ba02342b38595070e39541098d4b072e07441758b8e811b000c045808c8963022c00684b108ce115426d80031caa0e4c2ecc4b51ece33dc68c8c4515a22e0430a8d2487272f1c48983931669136e00185d1056512c6001800d0ba2022c36783af042e159c496840982fa11141f9c481078703841e842178bb2157c159408b801a0fb410b83c313de0d141f183d101c217e44d28e7301150f8e00184808787000c1f983ed07c6165426885b5059e17621cbc3c3096a27b45c78dd5031612c43068b2315a2342469288e3072d0f8e0068003042e0fcc1f689ef1df617648a389a5052642aa10bc3f307da003400185d1042e1762149c0e10901085e001834509020f4407085f9042e39cc015830a801b000c006846b075e16cc0b68003001a11ac1d785b109b613742d981711df6242c25c8475064202342b3840901220f7404a88cd0b9621e425f8790811b0ebc2d985b1059e134484782b2801b11d409c800306423bec1f6834507c60fcc0c78293001a05cc05f85b3004e152c87189711ce50036155800d02da16cc2da854b09b625c4739808c801b16042ee8d3912e2152c00685b08bbb39cc185802b02560f062e58879097e1e82149c4750272000c1908efb0bb2428c2e8854b0f2a0a4c0a28147017a025417781fb1a8e172c1dfc87910aa0f041df8c550d3e31aa2ecc4e90565174616790a30b9f16d42a58e8c8b9726b45dd8ac516ea340468b87d91631170e2e185cb02be09dc55045cb969e2d4449c8b6e8b8729ec0af8b24872f0e5c80d45bf82f2030a1e1c3c312ed16ae23584751df115860b1816114e5147e4cf8a9d124a37e461b8c271f062baa196c333065a339a28bc397162912fe5fb8b7d02b22b320f7c4bf165a07bc5e444bf897e07bc0aa8a6a897f188c5a044bd9c1a3aaa257c2ff02be07da04ac34d097612d44a6805d0392067404a44ada14a04a224fc15f1555068e0a38259005d02c62578dd50162068a24bce2b060910ee0a9816117c90bb627e81f909cd06ce13f87510366054c176442f85c2303a1f2c5010a0e1f221e1c0d512950e9e0ac815b156d0e4e0af8a8a870f0acc0fd826c87071344870419593060652139cbb504e62e621bec1fd093d0d8665e86cd1a310d7e1178d2e86a325bc71082e7181d06f60de8c40862b0c545fa40fd823203f400b431582aa2b2a182c4b31a450c061f882ee85ff2aac568851f15890be62a5810a83ef2d6c5c0851f16e904a63b481f70eda1dac094877085df344c64e851f1a450bb65ad851f1701026e04d831485c72df4620815317ed06ce3a8827f02a62dd2077c0ef0b8606cc63f42bd96b6054c5ed427f9aa2303a135cfeb1c26095e0a586db126908b61ab84f9070d088e1308556844305dc7f440138966004a10cc94d092d085e497817c834b06940dec1bd156205545f041bd82ae06f2108c15102fd07460e88c0a807700ec4c7402180422ccc0af8a8883ef1da41dc876683df054c0af8a8283a32aa40af8b56838b134c26f8380833f067c60b41b38446316a0d4c5530aa2239a0a4c15b179905062a989671255041e7a3817e81bf3ba41d84097808a025a058c4af13e6375204ec2031c1d026e70a8b3102aa29ba001c469000501e6275868a80c71584180892114fa2c9a029c2a305521f7201dd04d156a057c5b1402182a60554538400d89a2137426c825f0425001e5e2892912c2248c0a98926800700342398445000e0fd400185330161000e031800d000e0fd4223870507ee16e4222847308ee16044e981130292008425a8f2b063e0bbc01d85ad00a601e419280df139a1d3404e8f67187e000c04d409d896a027444582a90352305201dc007001a11cc222844700c6274c0108f2b063e00ac08c83f707ea044c25a870508ee393c261817f017600ea031c447000e1c141fa83f7001a16e4222847308ee14542c089d302260524031854b0b5a005c0a081150556080c05d90c11339018e08380628293122c26f89e8828314542db854b002e0aac132821d1e560c7c261836102fe12d441c411389ee126a083c26104d5001e00684730a2a001c078c3571c623aa43254007800e0034222847301631e4c4e94007801a001c27e8e7c800f16e42228473088e003423b81c5000e008479580b101833aa41d740b1888e11140108f2b01823d4c07880b0818303041078d651e0e13dc2f140c1839e1d8a058c0211e5616040588279097203042b38e288183008479582790072030411780bb1e660622060cf6713ba0302058cea90e3100861d381490365001e0e2804b0d9e11142398447001a11dc0038795025600ac1ee81070a7a39a4871831f016200847958075035a0872083cf5301e305ec7344007801a11142398477000e14f42d683af1d523cac8009023043a253448440078d9e16e4222800d0a2a1604346800d1ea6071436785b9088a11cc23b85150b0203c479581f5097e3aa425c87191c52159c8a382b31e66041c0038112820f12cc15e40f1838a012c2dc844508e6111c0068477074e) (q (ReplayFast.packedGroup 6 0x8ec10c848106ea08041be80128477000c01e802b0129074610c85f90145050e0a18375075d050e0608ee6807b003400480030b0200f40a1865d0a8e3c441234143801200f4233800d1d7e000c043c321004a1fa201ec00303a20d2401e80c1028500f60018009005600f4006858103a20d24043865d0a2a151c78887b90d4a028a043c1d10692000c004802b007a003475f83d10432021a0e8c02b07c506a615e8c0e805700240718139001a0642012c879108a2042006c009000610cc77d800d0056086401281a901ca09341008f231356114c24083b7078e0dd41908ed701b607420d4c003005606a41a841d199962c0460c8b65175e332465a832d01920c420d4c009001a06a476f8003005600947a181d0810f0dd404341d18566081c13640259df60b3c01289a4835300ac00680031df600242c0817d00963b5c03f81a90a2a0d5c176408796fa348c6208c9d163e2efc6908d05065a0354188402b88d6000c004802b01c6003477d8f43010e05b42d990090a960ebc23a821906420c240e88201049a25e4392822f86c221e442d41d18006003410c818988ea0bba062c0cd01b22bf2043c003001a3d0c004802b06c63bec0c282cf08ea08640458e2b0642038c09c844505de09344e68201135626b40628d1310f203341b88033010d031659186cd1601021e04b9040801b00243c9808707da119c0068003001226940be899501023b1c19080c501ca17e438c809703ee0c9c1c58150810f00243c980030012003401e8ec702f900f60738480801b0024001802b08d60032015cefb02e600968048ed6801b00240718139000600342228d39129a1d847638c9d18d62fdc58f82c718a900360018efb08ea2654190800901c6028c01281c305de08040fe8267077e344a004c0091cd2002409980030256008c01e8efb001a08641b18e2b0056114c24083c7079e02fc043402b82e216ac2da4009801a114c001802b001242943b9402b801204e481b800d0006086423a802a8187114c24040098186000c77d800d04320d8c00484fd1c56114c73e832121de42940438f67064a311456885db17f5021e8528f671646446c56882b11a1100260c480090186000c006821908a63bec24083c7079e02fc0438e2b1ece31145688f8517f506260618003001a08640c440098186000c0068219031200220e4c2eb194100267158f6719422c8c0048ad08313074423390a4818711d40018efb001a08642358ef91e0616c42da853d0a960b3c6ff818f05de09344bc81cb05663cf2046c3d1090100360068e690006003404680c30312402428a865d0a96151c11780bb0692119c1d784471d520722117c325045e0b6416982031d31072632e8f2d0a7a14541da84d5200212740e58757204600e436a40bb932a08bc7758e950175030e001800d011a030c094c35f1c5e34ba061c12908ce000c04684451a720c8400684a10b95025624084450c5902360068e69011a119c0c4800d00060a4c04a83cb0392030c71e41c985c61dca04ac08d06920a4c28a80030d4a19742a4854b2012119c0c4800d075e3aa41da8d3520020c2c25d81c9012a08ec085832905a50c2e28a83b509aa34d432e853d201212746a5823b05a60c2c194c28d06a10c2e171877b048a3272149c08d08ce04a60c4800d000610cc25640c39b9e0532046c2930006030c32e853d011a253425a83ed1ca50236001818901860034804808d1cb60d42061c29305fe000c0068189025202340a68dcf018504a6149812905ff0d3425a83ed07de044a094c003031207444ca800d086604a2149c003031212020e6c0d101a632520c4c46b031106be2e785b2831311d409c800d0006064481b803b8bf20bba015c46b05dd00360158455001a06bc0158467001a11ac1f680030e32176401d888b055201b62bc8c1880570034001802b039a00e4036834d1a720d42036c00300da05e43928efb052619744ca854b075e130c1a4830b0aca0622149c00307c60d24316835080db3bec2d990090a7a152403641cd800600ac00687251df611d40b685b30b6a14f42a483af0e4e063c261830b039a34e44a68c74839b13441778e7b093900ae006802b035f0d3469c894d041d00ae00680030e4a3bec015865d2012152c04580391ac606262cc848107960d4412681cb09460622015c00d000600ac240844507a218b4070896f12e500ae23a80031df60c84015890b02e20f02015c4750272003400185b30b6a3cdc29e854909a21374393818f00ea3bbc177400d8006003432e90090a7a152c167802b039a06ba123c467132907361f6834d039a25c415941af801a00ac001900901160b3c32e854b08aa0e1c233832903ee07444a1827e811b0bfc3a88f8504fd00ae001800d0cba152429e83af0e4e3aa401583a9011a34e44a6821c811b000c006865d0a7a0ebc754802b07521524393900120120b3c73982168057000c006808d0cba0ebc75485490a7a1c9c804808b059e152c28a821712e2091c0268133025605ec3ab802b076a0c2c26a81af0939091e32e854b0a9214f43939009059e085c4b8817d0096111c33f897905c639cc64e8f67048e2fec6229015170102368048481011711d40b9899480db1c9c03689ef21560a4c0c1406d87e60602006c06d011a119c001808b001a39542ec84b1011a000c006808b13de) (ReplayFast.packedGroup 6 0x13ac154887d0d1622220dbd0f7036e0c4a0edc27b09d60a9c0ed868b11fa0f7c47d88670b261aec34990630d35076e15388cb03a30f4c09f806720f1029e187850b0ae2121c1e9845b06aa0f0433e867b0cbe1a4c334839b07320ef434d84190a3a0eec702868703a217a40ed80a6879f0f3c23d43df8ab644646ef868e879f063c35343c3996632bc2088ba487070e0c1e0c45b072d0efe6c986c50b8e3c82141c28320dd0e3e15c838e87673a2482b40a9819a02a21d7ccc3175e104466443a9857e33721cbc13f20a90e2e1e990d28623151c188438789de156c726438587a601921c1c6811bca41e21bec3d309090dd60b2873086e32d9460c815317c90d8605c836086df0aec7b185a686c314640468e82845b1164116435f9bca1afc2c9435b856609541acc1a704d90c161828cc6868b306421d8b6506830fc4663432d940a0602194cbb504ee319a00bc0ab002d0c9e208840f170d0c961a08d4d0ec1083e00282fd070902260448263041d0c4629f85530aa21ce2058c27901622592185c4030686398a184cdfb1d610c16620816116f90c0628c87f885ff039c76342fba15a20720efc1df005d0bc65bf8acf02be310a16ccbf9159e05645bf4007803e00740a580070da90b260a8817c858f012c02883ac857b341478d8c6a85630b3c878429383060a340be428185720a0213fcdab0b161acc33b8d270d11097e00282fd1f4e270c51a8941135217dc4c6424b863200ba112c22511a508662598bc3188a08645fd406189d60182123c2f116b508ee03e81f6845f097c0cb422b893e2d6a110ce0b07590876122822484333ae459142178192062a104c0d3108107de06b8630834705140d141e9838e08aa0e8c57b2121023e04781508393117c2f041bd89c60dba0ddc04b0e1106ce1ae83de835f01346d641ad8a7e1e120cac4c30639064e5668b7d163e2efc29786848313086c16a4149883e10bc641414389ca067436d413799ba0b7c64e4129859204a4161889882530b2442540dba00209e46a240c181821cbc3cd84610f4903063d587b108b61e8a05fd029017e117c22e88c2817f232c23088e08177122c26f84d9222102c60d684a2812b3d1c0be408d8496092403a4087810e02345a281571661023604381610291021e5b08c1502a62f82015cbf316f2054c61e401395922fcc0aa8c3c801303240678a568007004c00483f107ea000c04682090e320c12009c02b002600241f883f5000619742a3851520123d1c2c08efb059e02341048eeb090214cc38c80870f2605e41cf809d037a3d9c889408d800600ac00483f1214d022e7e188a8810f1a9402bc01902f900ae00980090006402409b84750116343c4ca4013800600247a383f10056004c09b80e5088a273401dcbbf04ee31aa015c03b00120fc40018013041204dc3828095092e0fc41fa8095070616c42a58445026e120407689cd1df6093427e805d039600ac05d80fb02f900ee00480031e8e0fd41f88475064223346898bbf1a42341467983911309004e0098009000608641f88057092d004e001800907e2004c01d808705de0d243854057802600240018efb1dae3d1c01d817d134a015a01dc00907ee0fd401d834d022612d201dc4750012000c18040138012004c1f880030076086424b403d8392311201dc00907e2000c01d803d010f0d342fc808c807b000c00483f100260fdc1fa82ef0692044c182403b8012004c1f88137000611d401d81908027000c009803d00120fc426885b502da429a01ec01309fa00241f880031e8e1024001801308ea00241f882ef09ee12d2009c003007a021c167816d00260d42043c00907e20fd40018f471df6021c0c1802b090100f6058800907e20fd400183f7007a3d1c77d818500560bba05dc38909ca06741ac40b1859e004c0018351010f000c00483f507ee00f41f88188807b0d3424d84b4802700240018321002500ae070802b017e0d6c1c4402b86920f0a009c3f107ee16541fa82b3022a099472a8213043a12d40f181df07120bec02f805907a20bba006c51719f50026001800d002600248048e6902f6091a004c013001a04cc004812b004600ac0728453014500ae00982ff0006003401e80091dae0c84099802b025600a40e189ed0162004c233819507da07dc043827e816300340998003001200ac05d812b00460884009846703a206ca043c033016100ae23580138006004c015865d0a2a0304718403d9df639a2015c0090056000c006808701760804099812b044207f40f4810303e60a740098f43005206ec2198481076e00f205dce2f1cd227bc85a40878056003400480030176402404340bb81ca04cc7c6408780060c8423a800d0bca004c10c802b0266013400485b30b6a38bc0d7853d0a9613448228ed70b2a0d147f38e2b12f20804117403d81b60b8c6258c6116ca064c5f2402b801a39a40068003005600240098375075e16cc367892d0ace0f1c7a18475076e10cc167821701b63882015c013000608641774013801a0024001801306921c2c32e842107660eba009c0030902003400480e302663e04095400d802600f400680030056402423380ba8057003401e801308ce000c09480868027002401e80e5001a000c009865d0286002401e80e50b02000c009865d0a8e14542fe4013801200f4015800d0006))) (q (ReplayFast.packedGroup 6 0x393c43a4057802602fc03c8057022a094c721813b020e0254462411580f2218c083c05700f2004c05f85bb22060b2c46b850308ae0d4c44f82bf08a6337205fc07900ae004c05f891f218e102c08388c5105e0b042d386c50d6e41fc6984107a18e0eca05fc07910ea01e4431805700f2431c34a885c811f0aa4345407980ae16ec0098079011e004c46d83550556125482b813b020e23ac1548e110d6619dc05f844c820f116c34c40f19a8234c203cc05701e2219442f886f055201e2078c05707c60ef442c405780ae241205ac16116fd015e48380130b76219c02b82a91c9e0aac24a82b5199202d423086c5203a237202bc2a91c9e125415a82cb00ad02d62878d9a812b23542058d32811f0aa413f8e4f092a0ad416583bb104a22f4288856f070d015e45d8827118e1444277855b0ada3932009c0131e4600f601e80170026220c444805711323a04032c34f221209ea02bc89907a6117413d83ef0a060bec36286b71bde21dc6e38891104210c4447403d80263c8c009803d08aa1914439403d802600f413d850308aa19142258860807b11543228866802f004c00b80570b723bec448803d00ca21ec44081b7103d0196443803d800616e42af845521fe3d0c2a4803c80af005c02b887b112a2204287856d08c2168436286b71bd2221a02bc01710fa222444c83550a0a115c441401780263c8c00b403d88020f3c23f401784f6005c47b88db0706241a00bc01321e6004c22a8503096e0a8401e88c311c202fc09f8016807b12dc150803d08c2368c36286b7072e219a01ec0bf08a2232a014c2a3057639da00bc35506dd004e014889703b6053c00b8012803304fc03240179df60a6c05c801707960f24239847908da025200bcfaf0a9214f405c8efb075a26547549165011d004e01481db029e145407882b705460a140018013031e005c1e4847908de402432e81730a7a152477e86a50802028c7548893076a34d48008cc7056609948118212802f06340c780f10a2a0b1c00c81730f2640247a984710a7a152c2a48efd08023aa41d58ca509ca13541598265002e04546a3814280330b1c28a8581076219241d689d30e4213948248ea900e63bac0e083130429004e01481db029e03c428a82b7050a000c15185810026120c23f8e3b201219741e4854700320e7c3c9817907260fec01e803f98322adc0aa8be4807b02740e984b503a200f200cc5150d4a006432782c31e8e015a00cc5150d4a19742a4854b0a7a0acc00c8f47022a0b2200cc515080e25c47548e7321d1004e0a7802903b603c415b828500060a8c01f83cb079211b404a80b50f26004c00c81790349004e3c983a3016a16040018311076e0acc08385ad02f205ec009809b04c20fac0e984b503a222ac18a863f18720c9c417410795723d1c08a8210812b145435280a3012a130c7fe815101f60c2a01fc14f0052076c0788515056e0a1400182a30b0200fc05a879308fa041c00c85ad02f2018c1fe83fb07d2067c1d584df20be35bc2ab8263032d067e3c98063033e022472a8f9f039e07445f18c1702aa2ad20cfc25d1f8e01c471b401998222ab42d4815500322f72083c793016a0b1c2c082b30ace041c2d6819f09be1c1c2ab86d707d20d620cfc567058e14542c08f2b1d523adc36981f5033e0fa4111419f8ace101c2aa826c820f0acc28a8f530a9615240838ea907f60eac136835d03623bfc0e88a90820f159c75b840702a2041a01fc2c7054614541d88649075a26544e9803f1d5201c40398eeb1c6a0cb40e081d1056a0a1418989dd033d0c4e1598eb71ff21b6a142c8f112020a144594095812a026a161d0cd06ea01b211ecacd198e05945be414f8052053a0e9ce5505650746445891a829f247c48282a3027e053a0e3cf471e2a1524203408f81720b1c6e48721075a071c7548549080e3d1c0be80fb011d019615b8064838f146405c8dc90c92138c83284e30a320a6c05c817d1e8e3c4c78a86db00d20d6c8248062829f053c47a402983b6074407882c30a2a0c4c16882a9112202e42bb827b110621dc44484eb0b260f4c1a986b30d2e19dc0e9904b047a3b2c09d81c7037e405c0c28029031a04aa189c2c3055209ec43b88211d221aec3338b9b09562144739888f1fde2242161c0f105860e647d7856905a20a9c13d85930d761acc34986771a860c4c1c5874111fa41cc280813b07be063480b4313a0f2228a078c515078e114c07842c3854e09ec2c986b31a8641e459c8832850b04fc1c2414f858a053a0e8c1db07ee07444798895054e09442b982b7120604fc1e984c100ca156c45a8dc7121907461fb889907ee1efc0ed84eb03a20c4c47241d1850a0a6c0e88e910d66350c83c890683a307444524285850a074441b428583ae0b0c1428743071d0fde1f9864d11020afc44383bb855211741dd43f389d618aa1f7c56d11050f8e2b6845d07a6112217dc2fb215a206a17dc56d15760bea061c3c701850f7e05c836103ba0f2476583ad036a42021c7c2a703ae0ae414289030e8a0e3a142c2a707a604fc033828486df1b2c895836e87833fcc15d80670d4635dc14143bd855209fa1ddc5cd0d690e6e31b828083b7076c44b839b11ae23c41c18900873723d446c875b120a029c48b41db83b6220c1ccc27b09d62384189d0791bc2397a0edc1db04f6) (q (ReplayFast.packedGroup 6 0x78408f412183c2047c0b6875302410a2601c8cc681bf00e406f819f198d06c61ec8dc5023210f429e802308f631b420040df833e01c4024803901be0bac0d8816d175e09d414442eb88de11ac20690f9175e2f9466186a91979037e0c6818f08d611bc171842921b20be422980b1096a12643c980de85c704642298023205507b608f816d028e3d0414b81818a96060208fc42900a207b2038c31d00e2451c01c814880e3012401c831d01660acc03881e1081a06a41c982e3040e0834189832108ce193c1bb80e700fe144c12782eb15d630ec17d8c2f0196047a190c43d090501c6317829306423cec6ac81b9090611fc03880691b0e114c1e843218c5e37142a58e430641084e0be807f04250c8631781b902f90c7601c8350862b31dc0b24313923a42ca0adc43b02b62f420b2c06d0ac22a740b28b4a86230f6419e8343084e14f421f430b82ae2cd217bc3d902fe3cd217acb7d17ee056c66340e195e603820afc15f0b790bb621490d905f2114c71d80b08043008440441b9887a10a40dc848285870e8428d4079841a3fec03c82f7005d0a265b58abd02ca329a0f6cf1f03d9074e07281d284970afc43941d383a6412211cc3d9080209c4214423586da0bd2108c17f1cc107b6215817f0aaa07b206dc3651435026e439856f0135021e1618a8c80f307e410684e6807301e402482890072021c31780db07b211dc0bf82110851036e05980490072021c1ec81350c5e0a2403c8477031e05fc2148401062216ec19d896504e2164411c817321f60b5411a8e8103ba092486a8d8f01b508e601c8087051211dc03c862f009216ec21483d902fe100413890f9030a02e423c90fb025233646688be71766335411bc3350015042e1f0825b0215084e01786e1222d0696163824b0759060621480510dc504860b68169024210aa0bfc53d0a8210aa078c0cd072a3ac2070c1dd0472084a04dc86710e603c442d4087809201e447f85ba807300e418a8289009211cc04d81a5010e18bc6e28f7702fe05f421485450f2638740dc82371ded026e18a8473009200e41448079013618bc6e28f7702fe05f4214854501c20cf41d185bb130238740dc83d10b220e2411b82ec81370c542398039051201e404d802b01ce0c2c0c08793078e0bfe1898866830300ac04d818110ce21cc22f885b2116028c0428dcd0a6100e618a828900f20124239831d007218bc6ac842907b2110c108c5bb08022a8c1ff827880730c7418a84730512012401c832100920c54239831d051200e417f83c710060dac03c8d9504220b2c28d4211862a0c74144803903c2051417f837900f208442dd431d862a11cc024828900f202cc192862f1ab203ec7bb842907b201c422186430b7610044c0831d0b220a4c1d090c0864b0c54239804900f20c948a38177051a10a4193839d0a610c9e024831508e60c94146817708520cf40ca432580920c9447f82b28643130c17f906d078e0f34190432580f20a4484c85ba8643049484b41218aaa0f8409043158512012421e847c84c7107420d400d84c60032189c85b08be21ca185c0790b750bee0198035166d098e1c883951621088e13182231a160ccc67442f987b21c546e242c98bf20c920afc15f14da0554597415f82be054c54242c38586298c0aa8b288587057c0a98a7e857719bc2e98435008e010c5774263866a098a11ccd4b0471037e63a80de85371b8437282f9005d08c6072823120910a2603c84550b750a163a5821284c70cbc19b8cee84bb0e54587422386620ce467641e983fa07a40ce414f933226ca03cc5b9009201e42ba8f3309e6053a10ac3d921ae424a03cc5b9009215d46e2862f087a01e402483d9087a424c2ba8dc50c5e13cc2298271080e156442d827b103221c420b8856829f053c43842118b3a00e42a18121810204820fac3351aa9076e569815315b906d619a8438832f05c42ba8dc480f30f6439e8402809306d403c8049032e004a0ecccc108262eb20eac24500c1074e0f9837e8383174400941b580f216e402441b197ca0e9c5b24197855e1c9203cc19700f1067e15182a910a5065e78e803c8053228c014887682b305645f8408f8642023a0a7c27b1032053c42840578026015c16785b92011053e153835f167104561448848820f103c20a8ba8817f02fc22f845d118102fe464846111bd015e0098095059e393c024c871012a015c0098f330a960b3c850813b059e167c79985470ad2152c29e8515071a1fec694804910ce21ac154858304f6164c35d86b30d2619dc05f83d30ad6412c1a78823013a361a05fc27b105a361c2f79023036a129c474404990ce215c15484f106a63a4435d86b30cb61a4c33b870f209611342b5853507aa0f5c2328683017e143438b81d903aa17040248047095102fe2b588ec812b004c02b8079012a16ec727849520ae0b2c0b680bf076e0f1c48f856f1092144485686c90cce041c4788901221622ca083c8ab2129025603c85bb00ae0e340098e4f0556415c0b6817702f202fc1e382ff05522c0455b901b0bd2331c3378095075e10dc66140bf8906120404ac2ab07e219aa03cc87110e6219c1f1886080af004c02b82cf1c9e01e2047c643064501e6438805700260b3c727801300ae01e4430827b09d6023c42d4079859e393c4334057802601e405f82cb00ae) (ReplayFast.packedGroup 6 0x361204dc0411e9e00540c0400189120004020809b003618bc03b8265015604344cf84b51e8e103407c411d946a292c7d5895a81f3056407c811d000a12240218f51129104760ac8005006e17146aa88e3029d03e60028037147e17544ad40ab8036151c26c84df09c2024473a817b0b6e244415f899b136a3e14499409b890615442a3842b008200040ac848d0916026c07d810d005e1c8403b8323117e02ac8a781571ed902ae04d854709b2138426985bb0b6e02ac8a3409b82ca056400280f90136270c51a89a921a2250204dcf69013605544cb800b229625ea07cc5510a8e10ac00a8005006e122c81a8f7d117e17146aa85fb130e04744d14001890601047a782010306006c03f801b00ee03e4097800102b2001401b8547091a39d42dd812b1f5e10340e18f9902ae35544de41838002060622985510a8e10ac0ac8005006e122c3c9872102fa0c8c7be88bf1aaa1f94007895682eb083c3cb81290c35059624484b502b2001401b8015229e05046f6825f01363da20adc48902b50576244820102b712d44b4827a8183030452640d993f227141748a08800300044dd80d913610566002832f066228ba09bc137137905564e089a702aa24fa0abcf99000a00dc00082bb1aaa17a40a7ca3d145e3eac4ab4141808e01144bf41379276058c50141219332053c494815d1321047e02f8a1482172b1c0ac8b7681fb2fa46108155157903b613a82728073103473a8f110071039600487d281bf15bc40b40b586e2056c1858b4a8167076c572407198422dac0a98be8807f01c43ed4035806a00fa04dc9bd1346055449d4039807209ea038c13f0ffd00e625a82188013002401c8f248093080409b4035806a43245e8403582ae058c5454009809200e403882b1001218bc092804d006a026c0b4816f02e242840f5854b0166080414780b505fe0b6205ace17034a11d437240b380e2002404d817102d23a9a04dc03501360804024803900e20ac4004862f072621cc8a382bf1b15026e0048071009200e4158862f02ca0c14059813b02ee05d463b84830442026a059c03500720024317816501ca01c40f083050092160c0a0829d0642152c2aa846706ee17f46b5842680e300e4024800900e205c4878819f0566047a038c04900720024092862f0566067c1b8906d00d9002601a80390092103400480b500e20acc10082b1032600e402480b5006a01c40fd82b3062600240c6820303e20804074846b08de10a402880b302da05ac1488145028e037c18b8361050a069206fc0b521b20122059c049085201440fd820303e200e415880b302160b6417f8233062e0c6470b8185139a00bc145819c80e302d4004804901be01c423581e103d9037e05a8009033e012401c840d175e2d9434286050cb2331c206846b08de330c0da8cbc816b00d4004804921f2371409a854b0ad215d405a82a1056603f472182b5041902d687c80490072037c0cf82eb0511002601a80390092002405a82b305620a4c10082f10726451c17f90b9037102d60248039001200d420681210b060ac40b2830501da03940f08313040a074c05a82ff0a32360402e8181028a051c1bd81b3034600bc0f48d2883033c34085829d0a96084a05ac0b5188504860248039001200d4206819f01db0594072830502ca0dc460c8baf16ca31dc1bd80450d0a32f4655860101ae082a004c035007201242068dc50a8a151c21e848308fe10a40768f2d067a114c3168d6b0bfa0e8c1b4817d0306093c6ac91471d2a0b2c0cf8ccb19863064004908c81bf07840f3829d1d2a096c08c40718072048411e403580e200e40c0803501be18bc0b484be81bf00d406f82b30092060401c82b100e210340d88193837a0e3425f816b032506c615982b1031a0f646e280fd087a14f4165847b0852100411c8e1d05860f1c6ba8278806b037c1598049030200e41588071006a05c41d48872806b037c1038049030200e4038818f031a06c410f844108ea00e4024840d18aa2df45df8c9d1a2600d4022868501b2180c300861f1ba63a9419b8c6b0ec2348a10fc211009106f617f8d208303037c1598049007201c40c0816902da43e40b582b1031a063c237846b10e605fc21483d905f20bb478381bc83030604038846f01be0acc0f0804900720ac410f81250c5e05bc0b881eb05b20bfc70b81a4843f0604038846b01be0acc0f0804900720ac4150842900a2087c16c887305fe361c70b8319053607ac15a852705f5087e024803901be0acc1588071031a0a846e280fd0ad20ad4165820d90e6149c125418180e2060422990bc830301c40c682e301be081c237846b00920acc01c82b1031e06040b78171214235a42aa854310e606f6186840d08a6101c05884b509560b2424781bd041a00cc16f824f15fa325464c80cd03e9083616f8b5a837b2c146338c83189a129410f85d6830301c423580df0566012401c81bd030a42840f5807f030106f605982b303c208341588313037a139c27f82a1056a21cc17dcdc50ad2092e6c886c50b8e21c42c9827a81bf01c406f817102d23a9c024807101be00e40b890f1033e047e1258ca681bf01c401c80df05f6048408f90f90479047e024843d023d0486024843d02410bee06f8071009211bc17d816d21f205ac0a381451e82069486c42fb809201c406f846b023f)))) (q (q (ReplayFast.packedGroup 6 0x1c1db82a901761aec3338009117209ec27890951c9e0b2c425401b800e00dc0318001029a11b416b83e3077a3f2c00d809b01fa284c03883c907f60ff4089803880c71efc3f187df09e2006483c852b0b1d00de40b80df0fa6014c3598d27006e426c6c9400788a6001a02ac0551e421fca02acf210f96133440540539e4209ea023c2a30505006e029827f00361f5201bcf2f1015008628185091229001e02a800700ee0f9c01087bb0aea00dc7d78772806f024413d402180aa001c3b987bb011209ea003c00100aa160403b83fb07ce0fe40108009090601fc206857509e6424c360807b1b8a0bcc13c808b020616bc0bb817b0df600dc00380830fe100de00082550cc207bc0af8063133e0cd411784f713ca194421a8087008e19c2010c07707f20f9c1fd8055004215d42418dc500f6000405985af0d82040c849827905e61604093806f010a0b4c01b80b7000e1fe205bc06305661fe470d8e72806f000416985af0d82160405b819b0f2600dc865408584b20a2c0178063010a35d2059c109029901ee80f8214804301ec02a848300ee008402980b31002204c3ee86ff025502ce08b86b30cee0472010c14d07f20f9c1fd8053025e3d4c754854b075a02943c980b3056604340108e730966201c8a8880a825f0004029814d0b0216b42ab8ea9025d02de03180b7056504be79583ad0e0e029415980b2816f00042c085ad05a6155c05b87070df60bcc795407b80ee01541fd83e707f2120c40a807b025e428412987d2825f00042d686610fa503e628a90511d521394795407b85fa04ec03d87ff01f21fa422d87f481f303e43f04109800216042d6829480f7000409d85810a2a01ec12d81090b5a3aa4795834f09ca0a5c15081170d6619dc3ff856b0fe904ae3fb87eb014e203a090d0791131047e00d87fe823b1f843ed87ff07161fd208bce910fc104363958d2c81f30d4c278844d0cfa172432d86bd1d261d7474840b380c61e4c05940d98c9a1e32060c7970f5e13c41a982bf0f6e168c6dd86c50a561adc227907f0f0d02fe19c915a81773a4445c40ab8552205204dc7d700361fba03dcfeb04ad01de13d807b0f76000402a807700f600242b3807f07b215d427986c11b8a198404588b711b2212444b872321ea443203dc07700f6015404483d90aea13cc048c0010dce1ba43bd871f0f1a19843c340898f5e13ac37386e90f5202243c682a51e321c7c359877b0cee350c83982d121ee04ec80b87a081130b3c727878680f7000403b800900f6015403f83d90aea13cc330873b0e7e20cc38f888880f7000402a8077001213ac03d8e5f0d6619dc6a1808907b215d4330907910ed022602b88a121ee227203dc00100aa01dc2c080090ace13ac1a9807f07b215d45b386c11b8a1984130807b0d761acc32d86671a86022c04883b90cf20d9c12180930111024683c887c811714547a9870702f60ec203fc0092252004a03dc5930b0e0a9c72a888e80ef09ec3b988150ffe13ac24185bb0fc2397c35d86b30cce19dc6a180770fea15d46e28e7516ce158c03d87cd1db641e43ed407b8966410a03bc353071615ac3ed813b20ae1f4a00dc13f0035011e0238dd280ab16ec2414037800200da020c87d077221da01bc2050461006e15283c0802b0d24188400f818e0152003c0850469001606686aa8003003c0008477000d00060008015035a0014239800e800b0054000800505fa0714244853f096a134c2ce8a311486291400d8365127a1e4c4ac8721072a00dc1038d02806f12244674015801e005423980068037122404588a722a222b200ac001001e120413d843d000616ea007c00100f5001e5238001800e11ac003800108e226dc08f8051009e013400740079e52000408f8051009e01342a385510a76001c233846d001f22fc3994007800201442a885470a7601340038469117e1cda003c4d90002012c26f8051076a15442a3853b0b62120c1f8845312ba3e740078007012a1b72000c00108da11bc00a80f91411005622a8001002a045c23682a1048613642a385b1076e2444244827b0a06294403081d0802b0004237846d1ead000600083f1002a0004234846b116210b200ac00107e2000423480150aa6006c0fe826f0625006e00a800108d211ac06c401580020804234848909b212d44b4854709ea244421e8a4d017602fa000cf290002005401b80410c4a006c26f84e10122010e0b78e74806f00042388015008204d42a88547085613642d884df09c2154c245815b206e025401b91070e42195c0b9829f02e900560008471002a010c36c8041003618bc03f81af02b5010e00085510a8e10ac26c84710b62137c2a9854d091614fc020815b0926025401b910707563bac714403789b2151c2d880c0802b0004238815c8003000404d80150082006c03b8159091212d408681bb133e047401b8f69015500de0028037026e0b9c4a380431bd9047600282fd140224c47e7894f1a56281a086c489096a04847b48005146a08244a040ab938628d452581f712b5005604d8001008215442a3842b002a0564002803709c21224269848d091612d46b081410b8a174c4718611015603ec086802f0e4201dc19188bf1eda062c08e908d026d02ae24484b5024202aa07cc2e7138902ae7b4825e813700040208f4f0136006c317807f035e) (q (ReplayFast.packedGroup 6 0x2dc2f4407b806600445d185e517b6327c64a81cd00f605bc1278afd072a39bc758407b80223a8c5d1400f80222e8c0268433000e04c400781691bb5003e03d801117460134219800708de02045558c95193e00445d18131001e2bf406e816f0321003e1ca800e81032f6c0088ba3009a10cc003846f192a0cd464f89fb00fe2bf4062839501ed01ee0088ba3009a10cc003846f192a0cd464f89fb00f601fc57e80c5072a02045ed80f780fa1ae405ec5e90cde10d205bcb5b0066174a040c101010205a40a5407b80222e8c0268433000e04c403d816f1cea376c123407b80222e8c0268433000e2aac57e807b048e02a608081691cad01ee0088ba3009a10cc0038c9f08de32541ca83350c4a0fec5ed8c8b06ca02a2008c11b016e303c64e8011192a119c64f8c99082201ec003804b003a040c32786f31556004c0b1829318f901ee05b8c9d002232542338c99193e104400381030dbd004603d8c99066a02f457e80b7193a001c0288c8f08260044704407b80f60fc464e40bd809601ec05b8c9d07e2001a03dc0b7181e035c5ad80f300f608ac7a4407b96b603cc05b8c0f01ae03dc64c807b02a63d2203dcc9d00f6114c3c9407b816e2f6c0798c0f01ae3d2405b8c9f00f61054647833f081a303c08d816118fa02f41498da9063d02f6009814c80f702dc64f8c0f01ae27ec34286010c0a17ec33285eb0c7a18340c5816118fa02f4647833f00f62bf41ca8d6708ca0b046418edf1cb60a3400480130ace03f203dc0630f26081c27e81f90012353c03d8194817b23e405e900281ef02dc1db8433090502de08b8c95016e2f6c07b8c9d08d6327c64c841113ad02f657e83630f2502de64e80b71916045c64a846b07f6327c64c8b5b08220cd477840b7822e325409089fb017a049c05b8aab039a32742358c9f02263262093c117192a02f4090832f15fa031480540bd871a02f457e8395193d04861b18365217a2aaa08ec0fb02d63a6a08bc46f1939045607d80811c9e0542089c411143500f60e0803c821b14641384109887a041e003847e806b166c01a4103809a3862061c2b9097a0a02055c2a503ae14dc294852d0caa0e6a01ec03d01290196003847c808f05b482b402b88d2001a014c4550abe13a422a86450f0e115405587ff0b72115421e8103007a205c21e845508e611dc2dc8107020600f401484f90186011c01583f500ca0e02014c817021a1d1c0848028821b43ec3e8810988ba442c281876517e5041e2dc8455087a040c3fa803d80121d1c01e410388aa02ac22a90fb0299030e2bf843d078e08b403181028127114c0498f43078e436c3bd80a1078e114c86d847b0186111c68781028143015c04a409f826a04c4108409381260f1c1638453087a422c26383d906ae2684050809f0ef6041c00485670c8a1bec05985ba820f124c0c8813105ed024e22981070126114c2dd90fb1041041e83083c706ae26843bd80571f75040e22983c706ae06841d886491aba1b0c82240c1907a454442140938f9a114c049877b01571914004409381260a8c152877c8127024c3e683c706ae3cac83084530a660c1c18180aa812703040498847109a1b1c3bd813f0e69024e0608dc7012620fc41d856f058a0efc3bd40938ab61f3413e8453078e0d5c70890cf0d7a182c4d0877f0126004c09f8167087a061c84540c1878e1f34163827d1b8e114c1ab88351062156c29989a1013e1ddc1818009054e004c2b386fb07b202cc8678836815702ac0b9847d087a015c00187788157407c18f407983c6077a02ac2b70f1d011e3f681c908ba1f92003c455000d00d61578ff709f6078469e8fd30aba01ac0e5912480370c5405a40158f6e1e343d084c90f51001e003801b002a011c2368efb00aa001c00d801508a611b402380130012159c878857500f216041ec821500e23714849826102ee0cf4385803480f33bec700805700ab1ba43dd86e704f61e3438f877a808f11b477d82cf05621744804814718e60cb474a8148802b00543b940378786041c0ec4015802a205200cc8d7048a20aa00ac00700360054229846d003100861ec9092803300646ab401588a6001c010801b08da373c8768019002a37143ff87e90fea00dc87b40159cea04b409380151af500de33e85c90d261af402a40198aea0062010c01b000e11b470083c7102a00663ff80210fea0f4c3f080190fb500866e783b704f602ac3e683e503a9006e010801b12090086010801b0f5d008601083f304f50086483801b80361eec229801b0f7a030406c401b88a6006c01b891f057e00842b78d910d8a1adc3198047027e225a023c047112d0006000807881fb000413140df8002071a05dc0011c6d0276000809c816f000481c40b380021b0204dc0010a2502460008dca811300041f5408780021982042c0010749020e000822880ff00047f8407b800208ca03bc001084501c60008e8a80df0004789406380023c42029c00109cd00e60008556806f000400d80070b0600dc01c8009012a094c745856900c6014c22f88d880c70edc01080630d92199c45b827b09da425408a852480c700846c640538042168436286b720fe11341a988b68073006c40a4037923e006e229801b006e22bc15f8db900a500de1548e910d66349c6f1827a8037006c3df80bb0d66350c090401b8036) (ReplayFast.packedGroup 6 0x32ac7a4809b00f60fb41824063813630640418043175e01ec5b28033008a37542e280b500c617ec00481790d0a393c206801280c701ec505806300d901ee03d8085011a32f2042c34119860cd40218baf010a331c021807b07e2330c1fd8cab023a114c66483af160242f40508ab680ff01ec206807f19560d04661809321f2159c722809d156e11bc65e80d3023a036c0808cc88143031c1ca80da813b03ec87c8e9d02da0452049c07f19560d04661833100862ebc042cbe50016332203fc3fb198d01ee1a08058808701ec021805880f7021403f80431832024c73489ef17ca01ec580817b0c42329a049c085008627bc1a24083819e020c55b408580860c8402180848123119c663407f808601fc042c085198d01fe021838d199232f424183910125010e664808d197a01fc048839500862c02048c07f1cea01fc3128be50136330c0468cbd066a0274206816f1602033407b407f811a32f46648b6500fe2c040668395014a05a45f280f51d6217a42f9811080ff02845b28a0b00fe0242052c0a116ca04c40c880e301230e9c04840a1813602742068cc3011a32f419a8b6501522f9407a8fdc813b3a8c2f28cc902de05c47a38cc708de2f945b280f5160232f406683951d6217a42f9809d0012043a04ece710026043a04dc46b198d024e33a8cb4812302a45f2408588ce001a041ca0b01ae03540648cbd18fa2c043c984fd06d607cc04280831dad02362378cc680a70bcc63783731dca066470e80528117152c13080ba80eb0b3c3b9406f88de001a01cc3dd04b600e2032c2ab0011017e16f8cdc80bb11b4238846900b50036006810880b700340324059801a041a003c00d000d0006006800080a30034389404f801a0232026c00d0d5d012e0068638805f003431a4029801a00ba00ec00d00e9006609f84eb1cbe1acc33b8d430505005e00b800909e6004c1688e4e802f002489485b9005621f42dc802b002e00744158019044900762dc802b002e00740378826803b0874468401785520a8c43f400d8dd600a4004800d0096014400e83ad0116005c15690ea8053003400e805b00b20644014845508f900a6014800d8096014400e83ad01161bac02d805900ba017c026800d012a1bc4380870311de1bd2006c6eb0116012c028801d075a0244006804f0de502460258051003a0eb4396400d809a022c001801d00a2012c04886f7061e00340498cfd0772114c3774093803a014402580930822026a048c6eb0116012c028801d075a013e0048017003e393a026c04b00a200741d68729004a1bac37c808b00b2013c026805d002e02544d2801f012211c479b824d01de1c3200ec6fd003a1bac02d805900ba017c0048f371c9e1d2200dc01b060900760508e13014a0284375805b00b2017402f80090ace1d2400e828d013a0f441ff80c0813b1bac004856700a201343aa80c308da119c2cb809c81871bac3aa80090ace1674060c08b01290296050805b00b241aa050c6eb00b60164028804d014211d42378479085200f40c840a18dfa012c026817c813b10a404a401f859e005a00ec05b00b2007c00e804b009a017402f814b134a1d22048c2cd0482135c048409b84ba33e2049c051009601345dc839515b1022e21e8102801b0034436407983fe0aa41518896805700ac13d406f856e09441529079027e0482015c09b0a2a00ac03c808b00de0a942758093014202742ba843d07b23714081909302e2019413c8007076e39142ac8eb50d761acc3338d430149027628a808b0139029606090070a41028680f809c813701bc03c802b213a13cc2b4805704a21ebc3d4837d0f65022e122808a80df026c121856300de0b4405c874f03ca36cc857406f81360914037809d80ae1dea04dc02b00f2026c3598d430d76199c15284eb200e148c2558e73024d026e2758f1881170a94275857d0a0e075c15c808b0b1214a429680c30502029431b8667099e42541a78d9e8117075c283857d0d761acc31486671a86089c84a84cb014a0edc82e407980f2015c3dd4079887a040c037843d203e15d404583d91b8a424c0b88279000e10042b3887080df13dc80f85750b0210f41ec8dc50ac6371c406909302e201bc18c806500f2026a045c51520a605cc095402b8056022c27980570f19022e04e802b1122140407c85810e361e3441080a1055209142ba8dc500e201841db808a81f300ac44b409d805600243c6402b80563ccc2a4853d0a2a0b3c804909f01f100ae0968515059e3ccc2a590090b0240b485081450056194c6a38d29013a07ec0a1412da2520b3c8048f330a92152c29e8515213e17bc721804f025a03e623b80f8825b42e44f7862f000e1012077c21b01de195c32940f9a01211e42388401080a03e4754811d075902ae27580aa81370f2c04d412b878e0192093c7d300121e1a090ce470a56019a08dc42902fe045e1388e448227395c751857500dd04061ca8b0081fb098401c40b780121dea040c2bf120d01ee0648309042d00461a58760801f32740078c99087a00445d1800f193211ac2338c9507e22d6c03d8afd202206a460780d720262f6a03dcc0f193e00445d1813300f61e545ed407b82a608ea007c01117460134219800708de003c2068f4700222e8c2f28bdb192a0cd464f89fb16b601ec555807f049e2bf406283951d62))) (q (q (ReplayFast.packedGroup 6 0x70c0254025a09e005c0078773002243c412288210f8a1f243e386ed014e1f0a011c01700ce016200ec575002e00740458058803b00b416782cd002e413c3b9800f00e200d43e94011802e4022005c0471c9d001e003803d0016124c240400b800e00f407380a30046002c223811920ae00fc5fb400b892611fa003c43d08f611fc0758ebd010a028c01380230232159c82b8e4506863dbc00e8e73039e004401c8e01020a435416a8090800300240008075000e01740c7800b1f2202a473880190035002e0058075000e10f4037805d006601d4214840d001205b482b8189004900ce004800100ba006c727801880170174000801b00ea001c21e817302de05ac7568299003100062298075000e063c21e840d00de0174793800900ca01e4044821b000210a402080250c2e02e486c827104ca39543a684b50446002c5f88b8317de2a2c02280d31aa9002e111803300162ef46298cf11a3e2b1c446804501a61242005c74d001629ec5db8b911786034c7a881f4806734343568bba804b01041868009030a0ad40128033071a09c472a84b5044601541ca8d0d00162eea02acadb0d5a2c6a020cd1d1a2e2f043548bf8806700940198bbb163201f42ff80ae806700cc56d8237163500ce07885ed0c7a1194231813f1122129425591511ce6223a000c05d00de01d42298007087a0194793818f00f2022410d8009081a00cc09280010082017c012cadf17e22fbc03d8d668003159c1ec838d004a1094000827116ce027c4af839514710006212856707b2293c03b809f0106095416c810d000101062298075000e00cc0c7805d00de10f40328f2700f2022410d840d0082347468b8b21066a01f405e80ae808301d4229800700ca0174037843d1e4e063c03c80890066086c20680411a1a2c6403e807b015d010603a8453000e019402e806f087a3c9c0c7807901123e44019805500ae335c58d808100fa03c409f85e71bf20104100810b158e0fec4468098808342ec020405580ba01d40038033049e063c7c88009081a0cd40438081027a01fc21a866d0ce217c40888ad707f6015452e8b0c810f01d42068086811301d420682d50252337c5f48cd319ae0cd40058bb50066021e582807f81e201ee2f4866f086d01e603a840d02da3b1c7808f0f015201e40948cdf19a62c1455e8cd7066a0e5405e901a80f3038412481bf00950106020827a80c32efc0308cdd02e211fa017d0f1005e11fa030c2b521e20184017c169005e2fda00cc01900f101d600c809480e300643e7406b80321eea034c0191091001e21e800680af34340668b1a80ab04ec02a846f139201a458c8a5b00ae0312034c0cb019a003c5628057840201ec1548056805f337403482bf005d01a686d8cdd027601a402a812680d311d423c813b01ca00f42b38e6080cf065c21e80171c0215d481e8067215201a46bd8e5680cf40f47c890a8808704e4021404d88fe01342404005800a09ea02fcbf900ba2fca01bc019006d015e00c82bf123d00ae00c802a80ab42248438054805f048c52482b521e2018402f800f10e60b74074856700fe015c21e847b005e01dc7228343139a0af448c406185c2310201cc07300d60f4201bc0170b7500861548772800b001440a8019a1e6049a002c019000a161200cc12700323a1c40a80350ee500663ed8005102e049c7438815023e1dca002c127000a1dcc3ff8021102a00d43ed803f054e00643598d4300e900d6155809a804300143b98035029a00fc04e40198b161634295852d098a019c143401784f6001601c8061000a01742dc8071003200ac0108017056e1ebc01b877b05a213cc7d787a90a7a023c3db845b199901d683c87728033001402e85b900c201c43ff82b700321dca038c815007200843dd4061800a01742dc806100e21e2c009843d004101c601c878d004300ac00480130ace045c0104061800a1f6a02dc255034e09a201cc43d000500de13d80ab002d0016002802d9c9e049a00bc27b002e1e82002c005005a016c03a82cf059a16e43e683b704f6141c122881505520182016c43d0115001616787d3059e159c04685ad010e094c16680391216041481e847708f201742c0807107b60c6c82b828d005a358c044813509760da481b828d012e024c01b82e515f2323464b8c910da2001201cc2cf08f216b42d781270ace00e41359056813f159c07e40318062034405f867280ab0afc02a409d88aa2fda04dc2a90035022e001827a806f022c01b8cbf211a3312049c16d0126396c5d54093826a05b481b82e51741022612980890cd502460948cdc8117022c06580fe81172bd40688a5680330a9c00c40578a86022a00fc057003d02362c08112810b04e404f40398b0600e2037c46700dd012e0768328805f012c017847a8107150c1a3406d887a046a031c5450a9e10aa029c3d90165010e1a68760806703740b78f868037006c02183af0036330c0218baf00f62d940798e090036330c19a833106720cac65e8cab199632d40218baf141609dc0298c608037026c60c808300862ebc03d8b65006601140318b01011a006c03680b5197a021466485d3072a17a482083c5015a0d8c122912118f9023604d8c190106010c5d7807b16ca00cc022808d1ba9018e031808d810a024465e4085813630640418043175e01ec5b280f3065e) (ReplayFast.packedGroup 4 0x1d4214833d00520f1c1d1818500961d841ec80b1047d00a6008807500de01b200ac015002f049c01b82ab0052002c00b9037026a19aa014c029055619ac1f8805880530aac12980170a7207846b680291d2a013200bc2ab04f607846b6800f002e00a61658004802f007416d8245016e0aac0348037002d007601b801d0009009e0e080748047008c008401f803e01d200ec01d214500960338010804301442208074802f006c1548025024e0a84010900f0ef6415c727849502760ad400b856f215a1b142e385870f5a009c1548025024e0a84010900f0ef6005c2b790ad0d8a171c2c39057028e016c0a280291c9e05dc09d849508be430c3d3879d087a0c6421440178552005c3de40278b4a370436291050f59005e01282a9003a005c8518772804b0aa400ac06b002a03643de4015802a005c77d8772802b009400b8011002a1ea4033800c802b0094008877b081a0b4c0158014804b1ef43c682a50ef61e340eb85111af9004600b8e2f002e43c4013802d0022009400987a90f3e1e2c3bd84c90f69009e01380250ff9009e012801721e200443e5880b0fce06dc3f94025802e43c400180110b0200942d980590a7a00b40c680130f521e3415b8cdf19ae103c2088ccf176a392c06f4025802e43c40018059002e43c401290271d46)) (q (ReplayFast.packedGroup 3 0x49c00d82ab00060014009800121b5001e0038009002e001400980250001002600b8005001a004a003c0030902001c054800505ea12fc0b88048800f000c240847b01ca00140058005000e063c07280030026009401081ab04ce080417780430075001e09c80e5097e05b40b5801119ba0084039800b0252013c0704003800a001c02c8009000601d2004c00d000f001c054802700de11d40b8802e800f11d4004806f005205b40b9801f0046018c756842920ae0b5419e8e1d00a206ac136806d031a0cf4027800f03ba086c23a806f078e0c0486a80071d9a2c7c0308d1b159a00c4691402988ea063c0c6806f0022) (ReplayFast.packedGroup 1 0x1504f600dc00080170031000600d8007024e159c1308001003a001402980128003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24464 : (runProg 6 (evenMask 217) (s24464,get4 s24464 0) p24464).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h64 h78 h86 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u92 := (R u28 Z1394 28)
  have u26 := (R u32 (R u28 (R u27 Z1395 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1399 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1400 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1401 27) 28) 32)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24464 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5034 u15 15) u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1116 86),Z6546,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u106 Z2183 106),Z7417,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3427⟩,⟨⟨(R u65 Z206 65),(R Z5555 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1469,Z6769,Z1469,Z1469⟩,⟨(R u112 (R Z2504 u111 111) 112),Z7658,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3741⟩,⟨⟨(R u65 Z424 65),(R (R Z5833 u109 109) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1738 u42 42),(R Z7000 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2807 53),(R Z7822 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4116 u15 15)⟩,⟨⟨(R Z755 u111 111),Z6202,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1971,(R Z7172 u64 64),Z1971,Z1971⟩,(R u121 (R u117 Z3142 117) 121),(R (R Z4785 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5232 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1137,(R Z6626 u64 64),Z1137,Z1137⟩,⟨Z2225,(R Z7460 u64 64),Z2225,Z2225⟩,Z3498⟩,⟨⟨(R u86 Z270 86),(R (R Z5677 u60 60) u124 124),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1500,(R Z6817 u64 64),Z1500,Z1500⟩,⟨Z2611,(R Z7687 u64 64),Z2611,Z2611⟩,Z3828⟩,⟨⟨Z523,Z5954,Z523,Z523⟩,⟨(R Z1816 u115 115),(R (R Z7035 u64 64) u111 111),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R Z2880 u64 64),(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4517⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6270,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2009,(R Z7234 u46 46),Z2009,Z2009⟩,(R Z3232 u64 64),(R (R (R Z4856 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5303 u115 115) u120 120),Z88,Z88⟩,⟨Z1181,(R Z6686 u64 64),Z1181,Z1181⟩,⟨(R u112 Z2273 112),(R (R Z7485 u46 46) u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3619⟩,⟨⟨Z332,(R Z5721 u120 120),Z332,Z332⟩,⟨(R u32 Z1562 32),Z6861,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2722 53),(R Z7760 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3880⟩,⟨⟨Z619,Z6022,Z619,Z619⟩,⟨(R u68 Z1854 68),Z7076,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2933 121),(R (R (R Z4640 u60 60) u109 109) u124 124)⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z6338 u111 111),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z2046,(R (R Z7291 u64 64) u111 111),Z2046,Z2046⟩,Z3321,(R Z4925 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5387 u26 26) u60 60) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1320,Z6734,Z1320,Z1320⟩,⟨Z2418,(R Z7596 u64 64),Z2418,Z2418⟩,Z3689⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6933,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u117 Z2748 117),Z7797,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4027 u78 78)⟩,⟨⟨Z664,Z6106,Z664,Z664⟩,⟨(R Z1919 u109 109),(R Z7133 u46 46),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2979 121),(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z6438 u111 111),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u121 Z2125 121),(R Z7358 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378,(R (R (R Z4999 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5044 u15 15) u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1120 86),(R Z6566 u64 64),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u106 Z2187 106),Z7428,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3446⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1473,Z6777,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7665,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3763⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5854 u60 60) u115 115) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u106 Z1755 106),Z7010,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2817 53),(R Z7832 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4222 u109 109)⟩,⟨⟨(R u32 Z772 32),(R Z6218 u46 46),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1975,Z7196,Z1975,Z1975⟩,(R Z3180 u64 64),(R (R Z4797 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5263 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R Z6642 u111 111),Z1158,Z1158⟩,⟨(R Z2237 u111 111),Z7468,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3540⟩,⟨⟨(R Z303 u15 15),(R (R Z5695 u60 60) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u32 Z1516 32),(R Z6825 u46 46),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2639,(R Z7744 u46 46),Z2639,Z2639⟩,Z3837⟩,⟨⟨Z541,Z5970,Z541,Z541⟩,⟨(R u4 Z1825 4),Z7055,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2916 57),(R Z4540 u120 120)⟩,⟨⟨(R u86 Z897 86),Z6286,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2022,Z7252,Z2022,Z2022⟩,Z3237,(R (R (R Z4873 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5310 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1209 86),(R (R Z6700 u46 46) u64 64),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2316 u46 46),Z7524,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3635⟩,⟨⟨(R u4 Z339 4),(R (R Z5728 u109 109) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1571 27),(R (R Z6878 u46 46) u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u53 Z2729 53),(R (R Z7767 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3884⟩,⟨⟨(R Z646 u78 78),Z6046,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u68 Z1862 68),Z7080,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2937 121),(R (R Z4681 u60 60) u124 124)⟩,⟨⟨(R u68 Z1006 68),Z6366,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u112 Z2061 112),Z7301,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3337,(R (R Z4932 u15 15) u115 115)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5405 u26 26) u60 60) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1336 u92 92),Z6740,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u112 Z2492 112),Z7612,(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3719⟩,⟨⟨(R u68 Z377 68),(R (R Z5804 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1620 32),Z6944,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2754 53),Z7803,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R (R Z4039 u60 60) u78 78) u124 124)⟩,⟨⟨Z732,Z6138,Z732,Z732⟩,⟨(R Z1949 u46 46),Z7143,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2999,(R (R Z4740 u15 15) u78 78)⟩,⟨⟨(R u117 Z1065 117),Z6456,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2169 106),(R Z7369 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3385,(R (R (R Z5009 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1124 86),(R Z6586 u46 46),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2196,Z7444,Z2196,Z2196⟩,Z3471⟩,⟨⟨Z225,(R (R (R Z5578 u60 60) u115 115) u124 124),Z225,Z225⟩,⟨Z1479,Z6783,Z1479,Z1479⟩,⟨Z2576,(R Z7674 u46 46),Z2576,Z2576⟩,Z3787⟩,⟨⟨(R (R (R Z464 u12 12) u26 26) u42 42),(R (R Z5861 u60 60) u124 124),(R (R (R Z464 u12 12) u26 26) u42 42),(R (R (R Z464 u12 12) u26 26) u42 42)⟩,⟨Z1787,(R Z7018 u46 46),Z1787,Z1787⟩,⟨(R u53 Z2821 53),(R Z7838 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R (R Z4301 u26 26) u60 60) u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z6234,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1982,(R Z7214 u64 64),Z1982,Z1982⟩,Z3199,(R Z4838 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5286 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1164,(R Z6658 u46 46),Z1164,Z1164⟩,⟨(R Z2241 u111 111),(R Z7475 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3589⟩,⟨⟨Z316,(R (R (R Z5702 u60 60) u120 120) u124 124),Z316,Z316⟩,⟨(R u86 Z1544 86),(R Z6844 u46 46),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2672,(R Z7750 u46 46),Z2672,Z2672⟩,Z3868⟩,⟨⟨(R u68 Z577 68),Z5990,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1833 4),(R Z7064 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2921 57),(R Z4590 u109 109)⟩,⟨⟨(R u86 Z908 86),Z6302,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z2027 u111 111),Z7259,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z3258 u111 111),(R (R Z4882 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5337 u26 26) u60 60) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6710 u64 64),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2321,Z7550,Z2321,Z2321⟩,Z3642⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5744 u60 60) u115 115) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1599,(R Z6883 u64 64),Z1599,Z1599⟩,⟨(R u117 Z2737 117),(R Z7783 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z3954 u115 115)⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z6070,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u53 Z1874 53),(R Z7106 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2942 121),(R (R (R Z4697 u60 60) u115 115) u124 124)⟩,⟨⟨(R Z1018 u92 92),(R Z6386 u46 46),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2079 u120 120),(R Z7306 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3352,(R (R Z4940 u15 15) u26 26)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5415 u26 26) u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1340 u92 92),Z6746,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u112 Z2496 112),Z7645,(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3729⟩,⟨⟨Z387,(R Z5812 u120 120),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z6967 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2761 53),(R Z7811 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4080 u15 15)⟩,⟨⟨Z737,(R Z6154 u46 46),Z737,Z737⟩,⟨Z1961,(R Z7159 u46 46),Z1961,Z1961⟩,(R u57 Z3013 57),(R (R (R Z4746 u15 15) u78 78) u115 115)⟩,⟨⟨(R u86 Z1104 86),Z6474,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u106 Z2175 106),(R Z7391 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3413,(R Z5023 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5205 u26 26) u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1128 86),Z6610,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2215,(R Z7452 u64 64),Z2215,Z2215⟩,Z3489⟩,⟨⟨(R Z251 u22 22),(R (R Z5585 u60 60) u124 124),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1496,(R Z6789 u46 46),Z1496,Z1496⟩,⟨Z2602,(R Z7681 u64 64),Z2602,Z2602⟩,Z3806⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5867 u60 60) u115 115) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1802,(R Z7026 u64 64),Z1802,Z1802⟩,⟨(R u117 Z2848 117),(R Z7842 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),Z6254,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1998,(R Z7226 u64 64),Z1998,Z1998⟩,Z3207,(R Z4850 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5298 u115 115),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1176,(R Z6672 u64 64),Z1176,Z1176⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z7481,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3595⟩,⟨⟨Z327,(R (R Z5706 u60 60) u124 124),Z327,Z327⟩,⟨(R u32 Z1555 32),(R Z6852 u46 46),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z7756 u111 111),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,Z3876⟩,⟨⟨(R u68 Z590 68),Z6006,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1838 4),Z7069,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2928 57),Z4618⟩,⟨⟨(R Z940 u20 20),Z6322,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2033,Z7272,Z2033,Z2033⟩,(R u112 Z3293 112),(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5364 u26 26),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1279 121),Z6725,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2391 106),Z7568,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3651⟩,⟨⟨(R u4 Z353 4),(R (R Z5750 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1603 u96 96),Z6910,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2742 117),(R (R Z7791 u46 46) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z3987 u26 26) u78 78)⟩,⟨⟨Z657,(R Z6086 u46 46),Z657,Z657⟩,⟨(R u117 Z1903 117),Z7116,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2946,(R Z4714 u120 120)⟩,⟨⟨(R u53 Z1039 53),Z6422,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7341,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3359,(R (R Z4975 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5533,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u27 Z1358 27),Z6754,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u112 Z2500 112),(R Z7649 u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3735⟩,⟨⟨(R u65 Z415 65),(R (R Z5823 u109 109) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1700 65),(R Z6978 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2787 117),Z7818,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4108 u15 15) u120 120)⟩,⟨⟨Z745,Z6170,Z745,Z745⟩,⟨Z1966,(R (R Z7167 u46 46) u111 111),Z1966,Z1966⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u86 Z1110 86),(R Z6490 u64 64),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u106 Z2179 106),(R (R Z7396 u64 64) u111 111),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3420,(R Z5028 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5035 u15 15) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1117 86),Z6550,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u106 Z2184 106),(R Z7422 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3428⟩,⟨⟨(R u65 Z207 65),(R (R Z5556 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1470,Z6773,Z1470,Z1470⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7659 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3753⟩,⟨⟨(R u65 Z427 65),(R (R Z5834 u109 109) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u106 Z1743 106),(R Z7005 u46 46),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2808 53),(R (R Z7827 u46 46) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4118 u15 15)⟩,⟨⟨(R Z756 u111 111),Z6206,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1972,(R Z7187 u64 64),Z1972,Z1972⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z4793 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5255 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z6630,Z1146,Z1146⟩,⟨Z2230,Z7462,Z2230,Z2230⟩,Z3500⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5684 u60 60) u109 109) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1503 32),Z6819,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2623,Z7735,Z2623,Z2623⟩,Z3829⟩,⟨⟨Z526,Z5958,Z526,Z526⟩,⟨(R Z1817 u115 115),(R Z7036 u64 64),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2881 u64 64),(R (R Z7851 u46 46) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4518⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),Z6274,(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z2010,(R Z7237 u64 64),Z2010,Z2010⟩,(R Z3233 u64 64),(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5304 u60 60) u115 115) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1182,(R (R Z6690 u46 46) u111 111),Z1182,Z1182⟩,⟨(R u112 Z2275 112),(R (R Z7487 u64 64) u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3620⟩,⟨⟨Z333,(R (R Z5722 u60 60) u124 124),Z333,Z333⟩,⟨(R u27 Z1564 27),Z6872,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u53 Z2724 53),(R Z7762 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3881⟩,⟨⟨(R Z621 u15 15),(R Z6026 u64 64),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u68 Z1857 68),Z7077,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2934 121),(R Z4645 u109 109)⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z6342,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R Z2052 u48 48),(R Z7292 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3323,(R Z4926 u15 15)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5388 u26 26),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1322,Z6735,Z1322,Z1322⟩,⟨(R (R Z2423 u15 15) u48 48),Z7599,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3691⟩,⟨⟨(R u68 Z371 68),(R Z5794 u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1614 32),Z6934,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2749 117),(R Z7800 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R Z4031 u78 78) u115 115)⟩,⟨⟨Z666,Z6110,Z666,Z666⟩,⟨Z1924,Z7135,Z1924,Z1924⟩,(R u121 (R u106 Z2980 106) 121),(R (R (R Z4735 u15 15) u26 26) u78 78)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z6442,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u106 Z2164 106),Z7360,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3380,(R Z5001 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5047 u15 15) u115 115) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1121 86),(R Z6568 u64 64),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u106 Z2188 106),(R Z7430 u46 46),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3456⟩,⟨⟨(R u65 Z214 65),(R Z5564 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1474,(R Z6778 u64 64),Z1474,Z1474⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778⟩,⟨⟨Z436,(R (R (R Z5857 u60 60) u120 120) u124 124),Z436,Z436⟩,⟨Z1761,(R Z7013 u111 111),Z1761,Z1761⟩,⟨(R u53 Z2818 53),Z7835,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4230⟩,⟨⟨(R (R (R Z780 u12 12) u15 15) u48 48),(R Z6222 u111 111),(R (R (R Z780 u12 12) u15 15) u48 48),(R (R (R Z780 u12 12) u15 15) u48 48)⟩,⟨Z1976,(R Z7198 u46 46),Z1976,Z1976⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4822 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5266,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,Z6646,Z1160,Z1160⟩,⟨(R Z2238 u111 111),(R Z7470 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3543⟩,⟨⟨Z304,Z5696,Z304,Z304⟩,⟨(R u86 Z1531 86),(R Z6828 u64 64),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2666,(R Z7747 u64 64),Z2666,Z2666⟩,Z3854⟩,⟨⟨(R Z543 u91 91),Z5974,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u4 Z1827 4),Z7058,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2917 57),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u86 Z901 86),(R Z6290 u64 64),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z2024 u111 111),(R Z7253 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3242,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5311 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1211 86),(R Z6702 u111 111),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2318 u46 46),(R Z7530 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3637⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5729 u60 60) u109 109) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1593,(R Z6879 u46 46),Z1593,Z1593⟩,⟨(R u53 Z2732 53),(R Z7768 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3885⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z6050,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u68 Z1863 68),(R Z7081 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2938 121),(R (R Z4682 u60 60) u124 124)⟩,⟨⟨(R u68 Z1008 68),Z6370,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 Z2065 112),Z7302,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3339,(R (R Z4933 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z5409 u26 26) u60 60) u115 115) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1337 u92 92),Z6742,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u112 Z2493 112),(R (R Z7629 u46 46) u64 64),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3725⟩,⟨⟨(R u68 Z378 68),Z5806,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6945 u64 64),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u53 Z2755 53),(R Z7805 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R (R Z4040 u60 60) u78 78) u124 124)⟩,⟨⟨Z733,Z6142,Z733,Z733⟩,⟨Z1954,(R Z7144 u64 64),Z1954,Z1954⟩,(R u57 Z3010 57),(R (R Z4742 u15 15) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z6462,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2171 106),Z7381,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3386,(R Z5010 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5052 u15 15) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1125 86),(R Z6600 u64 64),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2198,Z7447,Z2198,Z2198⟩,Z3472⟩,⟨⟨Z228,(R (R (R Z5581 u60 60) u120 120) u124 124),Z228,Z228⟩,⟨Z1481,Z6784,Z1481,Z1481⟩,⟨Z2581,Z7676,Z2581,Z2581⟩,Z3789⟩,⟨⟨(R (R (R Z466 u12 12) u26 26) u42 42),(R (R (R (R Z5863 u60 60) u115 115) u120 120) u124 124),(R (R (R Z466 u12 12) u26 26) u42 42),(R (R (R Z466 u12 12) u26 26) u42 42)⟩,⟨Z1788,(R Z7021 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2822 53),(R (R Z7839 u46 46) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R (R Z4302 u26 26) u60 60) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6238,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1984,Z7219,Z1984,Z1984⟩,Z3200,(R Z4840 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1165,(R Z6662 u111 111),Z1165,Z1165⟩,⟨Z2242,(R Z7476 u111 111),Z2242,Z2242⟩,Z3591⟩,⟨⟨Z321,(R Z5703 u120 120),Z321,Z321⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6845 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2678,(R Z7751 u111 111),Z2678,Z2678⟩,Z3873⟩,⟨⟨(R u68 Z581 68),Z5994,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),Z7066,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2922 57),(R Z4604 u115 115)⟩,⟨⟨Z914,Z6310,Z914,Z914⟩,⟨(R Z2028 u111 111),(R Z7261 u46 46),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3260 u111 111),(R (R (R Z4891 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5338 u26 26),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1268 121),Z6716,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z7560 u64 64),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3644⟩,⟨⟨(R u4 Z347 4),(R Z5745 u115 115),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6891,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2738 117),(R Z7786 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z3958 u120 120)⟩,⟨⟨Z653,Z6074,Z653,Z653⟩,⟨(R u53 Z1879 53),Z7108,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2943 121),(R (R (R Z4698 u60 60) u115 115) u124 124)⟩,⟨⟨Z1023,(R Z6390 u111 111),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z7333,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,(R (R (R (R Z4949 u15 15) u26 26) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5416 u26 26) u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z6747 u64 64),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u112 Z2497 112),Z7646,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3730⟩,⟨⟨(R u1 Z389 1),(R Z5813 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),(R Z6970 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2784 117),(R (R Z7814 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4088 u15 15)⟩,⟨⟨Z739,(R Z6158 u111 111),Z739,Z739⟩,⟨Z1962,Z7161,Z1962,Z1962⟩,(R u57 (R u27 Z3015 27) 57),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124)⟩,⟨⟨(R u86 Z1105 86),(R Z6478 u46 46),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u106 Z2176 106),(R (R Z7392 u46 46) u111 111),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3415,(R (R Z5025 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5226,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z6614 u46 46),Z1129,Z1129⟩,⟨Z2217,Z7455,Z2217,Z2217⟩,Z3491⟩,⟨⟨(R Z254 u22 22),Z5586,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1497,Z6791,Z1497,Z1497⟩,⟨Z2607,(R Z7683 u46 46),Z2607,Z2607⟩,Z3823⟩,⟨⟨Z493,(R (R (R Z5869 u60 60) u120 120) u124 124),Z493,Z493⟩,⟨Z1813,(R Z7030 u64 64),Z1813,Z1813⟩,⟨(R (R Z2857 u115 115) u120 120),(R (R Z7845 u46 46) u64 64),(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨(R u65 Z851 65),Z6258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2003,Z7228,Z2003,Z2003⟩,Z3208,(R (R Z4851 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5299 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1178,(R Z6674 u46 46),Z1178,Z1178⟩,⟨(R (R (R (R Z2268 u12 12) u42 42) u48 48) u60 60),(R Z7482 u64 64),(R (R (R (R Z2268 u12 12) u42 42) u48 48) u60 60),(R (R (R (R Z2268 u12 12) u42 42) u48 48) u60 60)⟩,Z3596⟩,⟨⟨Z328,(R Z5717 u109 109),Z328,Z328⟩,⟨(R u32 Z1557 32),Z6854,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),Z7757,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,Z3877⟩,⟨⟨Z599,Z6010,Z599,Z599⟩,⟨(R u68 Z1848 68),Z7070,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2929 57),(R (R (R Z4637 u60 60) u109 109) u124 124)⟩,⟨⟨(R Z964 u91 91),Z6326,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2036,(R Z7282 u64 64),Z2036,Z2036⟩,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z4901 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5370 u26 26) u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1280 121),(R Z6730 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2412,(R Z7574 u46 46),Z2412,Z2412⟩,Z3675⟩,⟨⟨(R u68 Z361 68),(R (R Z5751 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6916 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2744 117),(R Z7792 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3994 u78 78)⟩,⟨⟨Z658,Z6094,Z658,Z658⟩,⟨(R u117 Z1907 117),(R Z7117 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2951 57),(R (R Z4721 u60 60) u124 124)⟩,⟨⟨(R u53 Z1043 53),Z6426,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7342 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3373,(R (R (R Z4976 u15 15) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5538 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u27 Z1367 27),(R Z6763 u64 64),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z7650,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3737⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5825 u60 60) u109 109) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,Z6980,Z1706,Z1706⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7819 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,(R (R (R Z4110 u15 15) u60 60) u124 124)⟩,⟨⟨Z748,Z6174,Z748,Z748⟩,⟨Z1968,(R Z7168 u46 46),Z1968,Z1968⟩,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4781 u60 60) u78 78) u124 124)⟩,⟨⟨(R u86 Z1113 86),(R Z6492 u64 64),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u106 Z2180 106),(R Z7397 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3422,(R (R Z5030 u15 15) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5042 u15 15) u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1118 86),(R Z6554 u46 46),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u106 Z2185 106),Z7424,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3430⟩,⟨⟨(R u65 Z208 65),Z5557,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1471,Z6774,Z1471,Z1471⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7661,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3756⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u106 Z1746 106),(R Z7008 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2809 53),(R (R Z7829 u46 46) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4120 u15 15)⟩,⟨⟨(R Z757 u111 111),Z6210,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1973,Z7190,Z1973,Z1973⟩,Z3158,(R (R (R Z4794 u26 26) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5259,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1151,Z6634,Z1151,Z1151⟩,⟨Z2235,Z7466,Z2235,Z2235⟩,Z3505⟩,⟨⟨Z281,(R Z5686 u109 109),Z281,Z281⟩,⟨(R u32 Z1504 32),Z6821,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2634,(R Z7737 u46 46),Z2634,Z2634⟩,Z3830⟩,⟨⟨Z532,Z5962,Z532,Z532⟩,⟨Z1818,(R Z7052 u64 64),Z1818,Z1818⟩,⟨(R Z2883 u64 64),(R (R Z7852 u64 64) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4520⟩,⟨⟨(R u86 Z891 86),(R Z6278 u46 46),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2013,Z7250,Z2013,Z2013⟩,(R Z3234 u64 64),(R (R Z4868 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1191 32),(R Z6694 u46 46),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z7488 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,Z3632⟩,⟨⟨Z334,Z5723,Z334,Z334⟩,⟨(R u27 Z1566 27),(R Z6873 u64 64),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u53 Z2725 53),(R Z7764 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3882⟩,⟨⟨Z637,Z6034,Z637,Z637⟩,⟨(R u68 Z1859 68),(R Z7078 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2935 121),(R Z4647 u109 109)⟩,⟨⟨(R u68 Z999 68),(R Z6346 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2055 u48 48),Z7294,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3327,(R Z4928 u15 15)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5389 u26 26),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1331,Z6738,Z1331,Z1331⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7601 u46 46),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3692⟩,⟨⟨(R u68 Z372 68),(R Z5795 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6936,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u117 Z2751 117),Z7801,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R (R Z4035 u78 78) u120 120)⟩,⟨⟨Z669,Z6118,Z669,Z669⟩,⟨Z1937,(R Z7136 u64 64),Z1937,Z1937⟩,(R u121 Z2981 121),(R (R Z4737 u15 15) u78 78)⟩,⟨⟨(R u117 Z1062 117),(R Z6446 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2166 106),(R Z7361 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3382,(R Z5003 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5048 u15 15) u60 60) u115 115) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1122 86),Z6570,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2189,Z7432,Z2189,Z2189⟩,Z3469⟩,⟨⟨(R u65 Z218 65),(R Z5572 u115 115),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1476,Z6780,Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7669 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3780⟩,⟨⟨Z440,(R Z5859 u120 120),Z440,Z440⟩,⟨Z1765,(R Z7015 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2819 53),(R Z7836 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4240 u120 120)⟩,⟨⟨(R u112 Z791 112),Z6226,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1977,Z7200,Z1977,Z1977⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z4823 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5282 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1161,(R Z6650 u64 64),Z1161,Z1161⟩,⟨Z2239,Z7472,Z2239,Z2239⟩,Z3574⟩,⟨⟨(R Z306 u15 15),(R (R Z5698 u115 115) u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1533,Z6839,Z1533,Z1533⟩,⟨Z2667,Z7748,Z2667,Z2667⟩,Z3861⟩,⟨⟨(R Z544 u91 91),Z5978,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u4 Z1828 4),Z7062,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2918 57),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R u86 Z903 86),Z6294,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z2025 u111 111),(R Z7254 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3244,(R (R Z4877 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5312,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z6706 u64 64) u111 111),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2319 u46 46),(R Z7538 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3639⟩,⟨⟨(R u4 Z341 4),(R Z5730 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1594,(R (R Z6880 u46 46) u64 64),Z1594,Z1594⟩,⟨(R u53 Z2735 53),(R Z7779 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3886⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z6054,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1864 68),Z7087,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2939 121),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u68 Z1012 68),Z6374,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 Z2067 112),(R Z7303 u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3341,(R (R (R Z4934 u15 15) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z5412 u26 26) u60 60) u120 120) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1338 u92 92),Z6743,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u112 Z2494 112),Z7643,(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3726⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5808 u60 60) u115 115) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6964,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2756 53),Z7806,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4053 u15 15)⟩,⟨⟨Z734,Z6146,Z734,Z734⟩,⟨Z1957,Z7150,Z1957,Z1957⟩,(R u57 Z3011 57),(R (R (R Z4743 u15 15) u78 78) u109 109)⟩,⟨⟨(R u117 Z1069 117),Z6466,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 Z2173 106),Z7386,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3390,(R Z5011 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5054 u15 15) u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1126 86),Z6602,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2207,(R Z7449 u46 46),Z2207,Z2207⟩,Z3475⟩,⟨⟨(R Z249 u22 22),(R Z5583 u120 120),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1485,Z6787,Z1485,Z1485⟩,⟨Z2585,(R Z7677 u64 64),Z2585,Z2585⟩,Z3792⟩,⟨⟨(R u106 Z476 106),(R (R Z5864 u115 115) u120 120),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1789,(R Z7023 u46 46),Z1789,Z1789⟩,⟨(R u117 Z2846 117),(R Z7840 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R (R Z4303 u26 26) u60 60) u124 124)⟩,⟨⟨(R u65 Z840 65),Z6242,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1986,Z7220,Z1986,Z1986⟩,Z3205,(R (R Z4841 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5290 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1169,Z6666,Z1169,Z1169⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),Z7477,(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,Z3593⟩,⟨⟨Z322,(R Z5704 u120 120),Z322,Z322⟩,⟨Z1553,Z6846,Z1553,Z1553⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),(R Z7753 u64 64),(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,Z3874⟩,⟨⟨(R u68 Z583 68),Z5998,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1836 4),(R Z7067 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2926 57),(R (R Z4610 u60 60) u124 124)⟩,⟨⟨Z917,Z6314,Z917,Z917⟩,⟨(R Z2029 u111 111),(R Z7264 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3261 u111 111),(R (R (R Z4894 u78 78) u115 115) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5352 u26 26),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1270 121),Z6719,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z7563 u46 46) u64 64),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3647⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6899,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2740 117),(R Z7787 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z3976 u15 15) u78 78)⟩,⟨⟨Z654,Z6078,Z654,Z654⟩,⟨(R u53 Z1885 53),Z7109,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2944 121),(R (R (R Z4699 u60 60) u115 115) u124 124)⟩,⟨⟨(R u53 Z1036 53),Z6394,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2100 57),Z7335,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3355,(R Z4968 u15 15)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5417 u26 26),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6751,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u112 Z2498 112),Z7647,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3732⟩,⟨⟨(R u1 Z392 1),(R (R Z5814 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),Z6972,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2785 117),(R (R Z7816 u64 64) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4092 u15 15) u109 109)⟩,⟨⟨Z742,Z6162,Z742,Z742⟩,⟨Z1963,(R Z7162 u64 64),Z1963,Z1963⟩,(R u121 Z3037 121),(R (R Z4768 u26 26) u78 78)⟩,⟨⟨(R u86 Z1107 86),(R Z6482 u111 111),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u106 Z2177 106),(R Z7393 u46 46),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3417,(R (R (R Z5026 u15 15) u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5227 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1134,(R Z6618 u111 111),Z1134,Z1134⟩,⟨Z2223,(R Z7457 u46 46),Z2223,Z2223⟩,Z3493⟩,⟨⟨(R u86 Z257 86),(R (R Z5660 u60 60) u124 124),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1498,(R Z6792 u64 64),Z1498,Z1498⟩,⟨Z2608,(R (R Z7684 u46 46) u64 64),Z2608,Z2608⟩,Z3826⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R (R Z5870 u60 60) u120 120) u124 124),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R Z1814 u115 115),(R (R Z7031 u46 46) u111 111),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2871,(R (R Z7847 u64 64) u111 111),Z2871,Z2871⟩,(R (R Z4501 u60 60) u124 124)⟩,⟨⟨Z859,Z6262,Z859,Z859⟩,⟨Z2004,Z7230,Z2004,Z2004⟩,Z3209,(R Z4853 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5300 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1179,(R Z6678 u111 111),Z1179,Z1179⟩,⟨(R u112 (R u106 Z2269 106) 112),(R (R Z7483 u46 46) u111 111),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3613⟩,⟨⟨Z329,Z5719,Z329,Z329⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z6855 u64 64),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7758 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3878⟩,⟨⟨Z606,(R Z6014 u46 46),Z606,Z606⟩,⟨(R u68 Z1851 68),Z7072,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2930 121),(R (R (R Z4638 u60 60) u109 109) u124 124)⟩,⟨⟨(R Z966 u115 115),Z6330,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2040,(R Z7286 u64 64),Z2040,Z2040⟩,Z3317,(R (R (R Z4902 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5371 u26 26),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1282 u91 91),Z6732,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2413,Z7576,Z2413,Z2413⟩,Z3683⟩,⟨⟨(R u68 Z365 68),(R Z5790 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6922,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u117 Z2745 117),(R (R Z7793 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4008 u78 78)⟩,⟨⟨Z660,(R Z6098 u64 64),Z660,Z660⟩,⟨(R u117 Z1909 117),Z7128,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2977 121),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z6430,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7353,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3375,(R Z4977 u15 15)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5539 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1447,Z6764,Z1447,Z1447⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z7651 u64 64),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3738⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5829 u60 60) u109 109) u115 115) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,(R Z6981 u64 64),Z1712,Z1712⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7820 u111 111),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R (R (R Z4112 u15 15) u60 60) u124 124)⟩,⟨⟨(R Z753 u111 111),Z6178,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1969,(R (R Z7169 u46 46) u64 64),Z1969,Z1969⟩,(R u57 (R u53 Z3123 53) 57),(R Z4782 u78 78)⟩,⟨⟨(R u86 Z1114 86),Z6538,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u106 Z2181 106),Z7405,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3424,(R (R (R Z5032 u15 15) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5043 u15 15) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1119 86),(R Z6558 u111 111),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u106 Z2186 106),Z7426,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3441⟩,⟨⟨(R u65 Z212 65),(R (R Z5562 u109 109) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1472,(R Z6775 u46 46),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7663 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3757⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u106 Z1749 106),Z7009,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2810 53),(R (R Z7831 u64 64) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4198⟩,⟨⟨Z758,Z6214,Z758,Z758⟩,⟨Z1974,Z7195,Z1974,Z1974⟩,(R (R Z3179 u46 46) u64 64),(R (R (R (R Z4796 u26 26) u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5260 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1153,(R Z6638 u46 46),Z1153,Z1153⟩,⟨(R Z2236 u111 111),(R Z7467 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3536⟩,⟨⟨(R Z302 u15 15),(R Z5694 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1510,Z6823,Z1510,Z1510⟩,⟨Z2635,(R Z7740 u64 64),Z2635,Z2635⟩,Z3833⟩,⟨⟨(R Z540 u91 91),Z5966,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u4 Z1822 4),Z7053,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2914 57),(R Z4522 u109 109)⟩,⟨⟨(R u86 Z895 86),(R Z6282 u111 111),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z2016,Z7251,Z2016,Z2016⟩,(R Z3235 u64 64),(R Z4870 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5308 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1202 32),(R (R Z6698 u46 46) u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z7502,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,Z3633⟩,⟨⟨(R u4 Z335 4),(R Z5726 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1568,(R Z6877 u64 64),Z1568,Z1568⟩,⟨(R u53 Z2728 53),(R (R Z7765 u46 46) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3883⟩,⟨⟨Z639,Z6042,Z639,Z639⟩,⟨(R u68 Z1860 68),(R Z7079 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2936 121),(R Z4674 u115 115)⟩,⟨⟨(R u68 Z1002 68),Z6350,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 Z2058 112),Z7297,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3331,(R (R Z4929 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z5394 u26 26) u60 60) u109 109) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1335 u92 92),Z6739,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u112 Z2491 112),(R Z7604 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3696⟩,⟨⟨(R u68 Z373 68),(R Z5802 u115 115),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6940,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u117 Z2752 117),(R Z7802 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R (R Z4037 u60 60) u78 78) u124 124)⟩,⟨⟨(R Z676 u46 46),Z6130,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1948 u46 46),(R Z7141 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 (R u106 Z2982 106) 121),(R (R Z4739 u15 15) u78 78)⟩,⟨⟨(R u117 Z1064 117),Z6454,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2167 106),(R Z7366 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3384,(R (R Z5008 u15 15) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5049 u15 15) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1123 86),Z6578,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2194,(R Z7433 u64 64),Z2194,Z2194⟩,Z3470⟩,⟨⟨(R u65 Z219 65),(R (R Z5574 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1478,Z6781,Z1478,Z1478⟩,⟨Z2560,(R Z7672 u64 64),Z2560,Z2560⟩,Z3786⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5860 u60 60) u124 124),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1782,Z7017,Z1782,Z1782⟩,⟨(R u53 Z2820 53),(R (R Z7837 u46 46) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z4246⟩,⟨⟨(R u112 Z793 112),(R Z6230 u64 64),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1981,(R Z7201 u64 64),Z1981,Z1981⟩,(R Z3183 u46 46),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5283,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1163,Z6654,Z1163,Z1163⟩,⟨(R Z2240 u111 111),(R Z7473 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3575⟩,⟨⟨(R Z307 u15 15),(R (R (R Z5699 u60 60) u115 115) u124 124),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R u86 Z1535 86),Z6841,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2669,Z7749,Z2669,Z2669⟩,Z3866⟩,⟨⟨(R u68 Z574 68),Z5982,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1831 4),Z7063,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2920 57),Z4550⟩,⟨⟨Z905,Z6298,Z905,Z905⟩,⟨Z2026,(R Z7256 u64 64),Z2026,Z2026⟩,Z3246,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5334 u26 26),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1235,(R (R Z6708 u64 64) u111 111),Z1235,Z1235⟩,⟨(R Z2320 u46 46),Z7546,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3641⟩,⟨⟨(R u4 Z345 4),(R (R Z5740 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1595,(R (R Z6882 u64 64) u111 111),Z1595,Z1595⟩,⟨(R u53 Z2736 53),(R Z7781 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3930⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z6062,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1871,(R Z7094 u64 64),Z1871,Z1871⟩,(R u121 Z2940 121),Z4686⟩,⟨⟨(R u68 Z1015 68),Z6378,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2071 112),Z7305,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3351,(R Z4935 u15 15)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5414 u26 26) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1339,(R Z6744 u46 46),Z1339,Z1339⟩,⟨(R u112 Z2495 112),Z7644,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3727⟩,⟨⟨Z384,(R (R (R Z5811 u60 60) u120 120) u124 124),Z384,Z384⟩,⟨Z1659,Z6966,Z1659,Z1659⟩,⟨(R u53 Z2758 53),Z7810,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4076 u15 15)⟩,⟨⟨Z736,Z6150,Z736,Z736⟩,⟨Z1959,(R Z7157 u64 64),Z1959,Z1959⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4745 u15 15) u78 78)⟩,⟨⟨(R u86 Z1103 86),Z6470,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u106 Z2174 106),(R Z7387 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z3412,(R (R Z5021 u15 15) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1127 86),Z6606,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2210,Z7451,Z2210,Z2210⟩,Z3488⟩,⟨⟨Z250,(R (R Z5584 u60 60) u124 124),Z250,Z250⟩,⟨Z1495,Z6788,Z1495,Z1495⟩,⟨Z2598,(R Z7678 u46 46),Z2598,Z2598⟩,Z3801⟩,⟨⟨(R u106 Z482 106),(R (R (R Z5866 u60 60) u115 115) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1796,Z7025,Z1796,Z1796⟩,⟨(R u117 Z2847 117),(R (R Z7841 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6246,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1995,Z7221,Z1995,Z1995⟩,Z3206,(R (R (R Z4846 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5291 u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1175,(R Z6670 u64 64),Z1175,Z1175⟩,⟨(R (R (R (R Z2265 u12 12) u42 42) u48 48) u60 60),(R Z7478 u64 64),(R (R (R (R Z2265 u12 12) u42 42) u48 48) u60 60),(R (R (R (R Z2265 u12 12) u42 42) u48 48) u60 60)⟩,Z3594⟩,⟨⟨Z323,(R (R Z5705 u60 60) u124 124),Z323,Z323⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z6847 u64 64),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z7755 u46 46),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,Z3875⟩,⟨⟨(R u68 Z587 68),Z6002,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1837 4),Z7068,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2927 57),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R u27 Z935 27),Z6318,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2030,(R Z7271 u64 64),Z2030,Z2030⟩,(R Z3263 u111 111),(R (R (R (R Z4895 u60 60) u78 78) u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R Z5360 u26 26) u60 60) u124 124),(R (R (R u4 Z158 4) u12 12) u20 20),(R (R (R u4 Z158 4) u12 12) u20 20)⟩,⟨(R u121 Z1271 121),Z6721,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2388 112),(R (R Z7565 u64 64) u111 111),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3649⟩,⟨⟨(R u4 Z352 4),(R Z5748 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6900 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2741 117),(R Z7790 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z3982 u78 78)⟩,⟨⟨Z655,Z6082,Z655,Z655⟩,⟨(R u117 Z1900 117),(R Z7114 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2945 121),(R Z4702 u115 115)⟩,⟨⟨(R u53 Z1038 53),Z6418,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2102 57),(R Z7339 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3357,(R Z4970 u15 15)⟩⟩,⟨⟨⟨Z175,(R (R Z5529 u60 60) u124 124),Z175,Z175⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6752,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u112 Z2499 112),(R Z7648 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3733⟩,⟨⟨(R u1 Z398 1),(R (R Z5815 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1698 65),Z6976,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7817 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R (R Z4104 u15 15) u115 115)⟩,⟨⟨Z743,(R Z6166 u64 64),Z743,Z743⟩,⟨Z1965,(R Z7166 u64 64),Z1965,Z1965⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u86 Z1108 86),Z6486,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2178 106),(R (R Z7394 u46 46) u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3418,(R Z5027 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5231 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1135,Z6622,Z1135,Z1135⟩,⟨Z2224,Z7459,Z2224,Z2224⟩,Z3495⟩,⟨⟨(R u86 Z264 86),Z5661,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1499,Z6798,Z1499,Z1499⟩,⟨Z2610,(R (R Z7686 u64 64) u111 111),Z2610,Z2610⟩,Z3827⟩,⟨⟨Z520,(R (R Z5872 u60 60) u124 124),Z520,Z520⟩,⟨(R Z1815 u115 115),(R (R Z7033 u46 46) u64 64),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2878,(R Z7848 u64 64),Z2878,Z2878⟩,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6266,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2007,Z7232,Z2007,Z2007⟩,Z3211,(R (R Z4855 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5302,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1180,Z6682,Z1180,Z1180⟩,⟨(R u106 Z2270 106),(R Z7484 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3617⟩,⟨⟨Z330,(R Z5720 u115 115),Z330,Z330⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6859 u46 46),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u53 Z2721 53),(R Z7759 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3879⟩,⟨⟨Z609,(R Z6018 u111 111),Z609,Z609⟩,⟨(R u68 Z1853 68),Z7073,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2932 121),(R (R (R Z4639 u60 60) u109 109) u124 124)⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z6334 u46 46),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z2042,(R (R Z7289 u46 46) u64 64),Z2042,Z2042⟩,Z3319,(R Z4903 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5372 u26 26),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1319,Z6733,Z1319,Z1319⟩,⟨Z2415,Z7591,Z2415,Z2415⟩,Z3684⟩,⟨⟨(R u68 Z366 68),(R (R Z5792 u109 109) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6931 u64 64),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u117 Z2747 117),(R (R Z7795 u64 64) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4016 u78 78)⟩,⟨⟨Z663,(R Z6100 u64 64),Z663,Z663⟩,⟨(R u117 Z1913 117),Z7131,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 (R u106 Z2978 106) 121),(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z6434 u46 46),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u121 Z2123 121),Z7356,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3376,(R Z4978 u15 15)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5540,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1450,Z6766,Z1450,Z1450⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7656 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3739⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1734 u42 42),Z6995,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2806,Z7821,Z2806,Z2806⟩,(R Z4113 u15 15)⟩,⟨⟨(R Z754 u111 111),Z6182,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1970,(R (R Z7171 u64 64) u111 111),Z1970,Z1970⟩,(R u121 (R u117 Z3136 117) 121),(R Z4783 u78 78)⟩,⟨⟨(R u86 Z1115 86),Z6542,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u106 Z2182 106),Z7409,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3425,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24464 ok24464)
