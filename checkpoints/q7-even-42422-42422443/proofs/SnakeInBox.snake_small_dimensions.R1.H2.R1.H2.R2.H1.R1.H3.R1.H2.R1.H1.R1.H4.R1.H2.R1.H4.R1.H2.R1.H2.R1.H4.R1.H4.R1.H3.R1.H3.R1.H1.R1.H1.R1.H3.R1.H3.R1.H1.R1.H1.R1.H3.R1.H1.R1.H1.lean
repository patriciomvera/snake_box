import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26800 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102263507337270) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 102262098313274) (lf 1400995) (lf 1400995)) (node (lf 122609573945543) (lf 140752253534230) (lf 122609573945543) (lf 122609573945543)) (lf 7986798679)) (node (node (lf 11476770955) (lf 126452763590758) (lf 11476770955) (lf 11476770955)) (node (lf 12148170915) (lf 124805308383252) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573217476) (lf 140750643003460) (lf 990910679573217476) (lf 990910679573217476)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100905971885) (lf 1022431477910601798) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 990906279982137406) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457359)) (node (node (lf 1319056) (lf 139652339056726) (lf 1319056) (lf 1319056)) (node (lf 5973286981) (lf 7674638246268285353998) (lf 5973286981) (lf 5973286981)) (lf 1859787) (lf 113258757996572))) (node (node (node (lf 1597579) (lf 102262098051077) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 8412679181188222074958) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 747687708834709540) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2072701)) (node (node (lf 112711552835723) (lf 16912449564) (lf 112711552835723) (lf 112711552835723)) (node (lf 103916265447589) (lf 1022413882771505178) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 127558114082920) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 954862087049461892) (lf 12482723894) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475344432) (lf 140752723886174) (lf 21475344432) (lf 21475344432)) (node (lf 128108474179749) (lf 1153043563685855302) (lf 128108474179749) (lf 128108474179749)) (lf 3408225)) (node (node (lf 95119098552483) (lf 16912449648) (lf 95119098552483) (lf 95119098552483)) (node (lf 5302231115) (lf 103364831641620) (lf 5302231115) (lf 5302231115)) (lf 15906676941) (lf 13691297868))) (node (node (node (lf 581639) (lf 1135020364855738446) (lf 581639) (lf 581639)) (node (lf 11879669927) (lf 9371972926716181774420) (lf 11879669927) (lf 11879669927)) (node (lf 114912858316945) (lf 828759099197292592) (lf 114912858316945) (lf 114912858316945)) (lf 14093884496544902529086)) (node (node (lf 1187857) (lf 1144027563506122780) (lf 1187857) (lf 1187857)) (node (lf 93696104703966975552176150) (lf 1022413883442593828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384969) (lf 8560118003799113007142) (lf 14564384969) (lf 14564384969)) (lf 3424565)) (node (node (lf 5972893717) (lf 12482986042) (lf 5972893717) (lf 5972893717)) (node (lf 97926681079912863791333380) (lf 882793497290637324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071983720075411622) (lf 3457393)) (node (node (lf 15503532199) (lf 1144013269854765108) (lf 15503532199) (lf 15503532199)) (node (lf 12249124496039062568972) (lf 1153022669609173012) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17114718415) (lf 917511))) (node (node (node (lf 1384581) (lf 125353386082394) (lf 1384581) (lf 1384581)) (node (lf 1071961176328683662) (lf 124805308317708) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1744981) (lf 104466222415934) (lf 1744981) (lf 1744981)) (lf 3260675)) (node (node (lf 14027202705) (lf 139646433230876) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559987) (lf 1022424879364341808) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034775) (lf 140750106329144) (lf 53332690034775) (lf 53332690034775)) (lf 3440961)) (node (node (lf 50031738724379) (lf 117661569302606) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 8191029986742780477454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 893003) (lf 3506557)) (node (node (lf 12416524455) (lf 7516979254) (lf 12416524455) (lf 12416524455)) (node (lf 130306960629901) (lf 972865490509299734) (lf 130306960629901) (lf 130306960629901)) (lf 811059) (lf 1035922481221517356)))) (node (node (node (node (lf 548875) (lf 117656670355510) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 9371972912422530613306) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 828750302701617178) (lf 122609573945487) (lf 122609573945487)) (lf 17248886969)) (node (node (lf 13624270987) (lf 12080021532) (lf 13624270987) (lf 13624270987)) (node (lf 837768498751226002) (lf 124809334915092) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 990910679573102740) (lf 999907979665588294) (lf 990910679573102740) (lf 990910679573102740)) (lf 3277077)) (node (node (lf 46732801155093) (lf 12080037940) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551150149804) (lf 140752723689542) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 990900782826569796) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 11208532131) (lf 917594) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 8191327224318187470862) (lf 7047159881) (lf 7047159881)) (lf 1941613) (lf 11543814188))) (node (node (node (lf 7158066364012550996100) (lf 927853682484691020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 9371909873022863589454) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412365) (lf 120957286219812) (lf 53331750412365) (lf 53331750412365)) (lf 208915598884972)) (node (node (lf 918828891447050372) (lf 112155286749212) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846777897163571364) (lf 124806919094328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 999917878962176198) (lf 140753058922600) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326245)) (node (node (lf 10256777027746147745798) (lf 14362001462) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 990869992742436876) (lf 13356277955) (lf 13356277955)) (node (lf 1062975421309026468) (lf 999920077514719312) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375461)) (node (node (lf 99517413531813) (lf 837764095133827116) (lf 99517413531813) (lf 99517413531813)) (node (lf 6107521035) (lf 936836693356052500) (lf 6107521035) (lf 6107521035)) (lf 15906480301) (lf 14228185172))) (node (node (node (lf 1630343) (lf 116557158940756) (lf 1630343) (lf 1630343)) (node (lf 11879637135) (lf 117655261102166) (lf 11879637135) (lf 11879637135)) (node (lf 114912791167120) (lf 120958091526192) (lf 114912791167120) (lf 114912791167120)) (lf 141304358887647)) (node (node (lf 3288473613) (lf 117653784674332) (lf 3288473613) (lf 3288473613)) (node (lf 3825655833) (lf 1022431475628900388) (lf 3825655833) (lf 3825655833)) (node (lf 977398781112287384) (lf 8560118009296671146032) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277113)) (node (node (lf 12416393367) (lf 12483166266) (lf 12416393367) (lf 12416393367)) (node (lf 125907840311491) (lf 999887087602483212) (lf 125907840311491) (lf 125907840311491)) (lf 62129454243913) (lf 3424627)) (node (node (lf 2751782949) (lf 963869283820683316) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849541) (lf 1153035863748902932) (lf 121509793849541) (lf 121509793849541)) (lf 62129454063665) (lf 16912539772))) (node (node (node (lf 1646737) (lf 139647037456474) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 124807187365900) (lf 7583703057) (lf 7583703057)) (node (lf 12544308436063486623812) (lf 14765490336) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3383707)) (node (node (lf 1812111379) (lf 138546787516444) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648923) (lf 124809335144496) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701911) (lf 990906279579484216) (lf 69825498701911) (lf 69825498701911)) (lf 3195205)) (node (node (lf 102264984453258) (lf 13825343566) (lf 102264984453258) (lf 102264984453258)) (node (lf 118211393151171) (lf 738678309348737038) (lf 118211393151171) (lf 118211393151171)) (lf 909355) (lf 3408255)) (node (node (lf 15637749925) (lf 1144052852273938486) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 140748227002390) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1859763) (lf 98964972421172)))) (node (node (node (node (lf 1204357) (lf 126452763508790) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292748) (lf 9371900864724097204300) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609439694991) (lf 891800697484918810) (lf 122609439694991) (lf 122609439694991)) (lf 17181769912)) (node (node (lf 1155085) (lf 13825064988) (lf 1155085) (lf 1155085)) (node (lf 11363716797751741530132) (lf 1022413882503069718) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106488855) (lf 120960239009872) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 83418980840614172431630340) (lf 116560312827956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341879) (lf 1044959922079203408) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 8560262135479863541828) (lf 1859779) (lf 1859779)) (lf 3359067)) (node (node (lf 12013887651) (lf 16912449632) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 1153043559927758862) (lf 15638012103) (lf 15638012103)) (lf 7584194605) (lf 12080701492))) (node (node (node (lf 565253) (lf 1026932874152804428) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 1026933971449806926) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 828753601639153702) (lf 53331750395977) (lf 53331750395977)) (lf 141304224522429)) (node (node (lf 9961593089371192508422) (lf 112156629106716) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 846777897163456660) (lf 124807858618438) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 999917328870719638) (lf 7231952429390097743908) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260711)) (node (node (lf 963853893275631750) (lf 15435874358) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 14161600707) (lf 7231790286609372577804) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1153043564893814872) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359079)) (node (node (lf 8412490009117514285188) (lf 963864885774172204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893198019) (lf 1044923084413141012) (lf 13893198019) (lf 13893198019)) (lf 8523751535) (lf 737287))) (node (node (node (lf 598033) (lf 117656804655190) (lf 598033) (lf 598033)) (node (lf 12819194023) (lf 8486529212276024311894) (lf 12819194023) (lf 12819194023)) (node (lf 6107603027) (lf 103366442352696) (lf 6107603027) (lf 6107603027)) (lf 140754603065566)) (node (node (lf 10805715087) (lf 1144031961552699420) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 1022413883576811558) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 7674728336952530599984) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3440955)) (node (node (lf 14563877013) (lf 116561923440716) (lf 14563877013) (lf 14563877013)) (node (lf 125908377247941) (lf 6789194529629104635916) (lf 125908377247941) (lf 125908377247941)) (lf 15638257893) (lf 3449251)) (node (node (lf 3288670245) (lf 1144013269855240244) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 738678309885607958) (lf 130306155323589) (lf 130306155323589)) (lf 13577312605488242360368) (lf 810742499852582956))) (node (node (node (lf 7379454317793767374980) (lf 9060614240) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318323159184) (lf 1022435872064864268) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307530389) (lf 936853186835775550) (lf 119311307530389) (lf 119311307530389)) (lf 3260681)) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844221098) (lf 124809335210040) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451407) (lf 1044956072177893432) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)) (node (node (lf 102264984453258) (lf 14227865684) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 891800696679612430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 109412288176133264657432618) (lf 3539327)) (node (node (lf 8560118009301034123428) (lf 927843783860142138) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784583) (lf 846777895082197014) (lf 52232238784583) (lf 52232238784583)) (lf 8389566549) (lf 954862085975212084)))) (node (node (node (node (lf 1335431) (lf 954865384510095418) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1144026463994773580) (lf 97318390292621) (lf 97318390292621)) (node (lf 131406606491791) (lf 1044923084815794202) (lf 131406606491791) (lf 131406606491791)) (lf 1024123)) (node (node (lf 81000833945388945089052676) (lf 786460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 1022435872735952918) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 120960775880792) (lf 119311441748167) (lf 119311441748167)) (lf 3277083)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (node (lf 17047216314) (lf 124809469722718) (lf 17047216314) (lf 17047216314)) (node (lf 107598678076773038304280644) (lf 1153035867104346182) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490139)) (node (node (lf 55528894308389) (lf 139653278580836) (lf 55528894308389) (lf 55528894308389)) (node (lf 14564335817) (lf 738678309751390228) (lf 14564335817) (lf 14564335817)) (lf 8389501005) (lf 1105974))) (node (node (node (lf 1613957) (lf 1026933973664432206) (lf 1613957) (lf 1613957)) (node (lf 8707655931444491223180) (lf 1035941171509903438) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843418129) (lf 120957420437542) (lf 62127843418129) (lf 62127843418129)) (lf 140754468700348)) (node (node (lf 113809185431691) (lf 1026933971449659420) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638307680279) (lf 124809469231198) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287348761) (lf 1044956070835716132) (lf 53332287348761) (lf 53332287348761)) (lf 3457325)) (node (node (lf 1677910037) (lf 112162668904506) (lf 1677910037) (lf 1677910037)) (node (lf 55530505150531) (lf 792721504743063564) (lf 55530505150531) (lf 55530505150531)) (lf 131407143297191) (lf 3457387)) (node (node (lf 1368103) (lf 1035922479812231212) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 990882087907393556) (lf 44535388921869) (lf 44535388921869)) (lf 8523735119) (lf 15301910628))) (node (node (node (lf 1384583) (lf 1144031962157006934) (lf 1384583) (lf 1384583)) (node (lf 1071961176731369638) (lf 9371981942711529554020) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14295916691) (lf 120958628397112) (lf 14295916691) (lf 14295916691)) (lf 17249067261)) (node (node (lf 11879456909) (lf 125351037239324) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909018) (lf 1044959919260631078) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16913244372) (lf 1153043562209460272) (lf 16913244372) (lf 16913244372)) (lf 3244351)) (node (node (lf 1269787) (lf 13691125836) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 720657313769357326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241449) (lf 3391869)) (node (node (lf 7046832169) (lf 113257214492726) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323533) (lf 103364831658006) (lf 130306155323533) (lf 130306155323533)) (lf 958515) (lf 954857687928700972))) (node (node (node (lf 1812062219) (lf 1035953267681312868) (lf 1812062219) (lf 1812062219)) (node (lf 3557187619) (lf 1022413881966198798) (lf 3557187619) (lf 3557187619)) (node (lf 121510599237829) (lf 891820489096872004) (lf 121510599237829) (lf 121510599237829)) (lf 3244301)) (node (node (lf 12013723795) (lf 117659287601196) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 17181728956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17047478486) (lf 120959031279678) (lf 17047478486) (lf 17047478486)) (lf 3342663)) (node (node (lf 156132597465100) (lf 14362034262) (lf 156132597465100) (lf 156132597465100)) (node (lf 5436416071) (lf 1044923084010487822) (lf 5436416071) (lf 5436416071)) (lf 1941675) (lf 1105948)) (node (node (lf 1417387) (lf 963872580879171642) (lf 1417387) (lf 1417387)) (node (lf 100949364644900102929465414) (lf 8191246163922941165590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852433461) (lf 1035926879268028468))))) (node (node (node (node (node (lf 548871) (lf 112159112134710) (lf 548871) (lf 548871)) (node (lf 1532075) (lf 1135009369000984634) (lf 1532075) (lf 1532075)) (node (lf 131405666967751) (lf 1153043560464629782) (lf 131405666967751) (lf 131405666967751)) (lf 7986798647)) (node (node (lf 13624254603) (lf 138547391594608) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 1022413882368851988) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573217428) (lf 936857584882286662) (lf 990910679573217428) (lf 990910679573217428)) (lf 3260687)) (node (node (lf 1220629) (lf 11543642156) (lf 1220629) (lf 1220629)) (node (lf 103916332548268) (lf 1022435875957178438) (lf 103916332548268) (lf 103916332548268)) (node (lf 193520556818520) (lf 8191291221909447508030) (lf 193520556818520) (lf 193520556818520)) (lf 3244369)) (node (node (lf 10805772432) (lf 786522) (lf 10805772432) (lf 10805772432)) (node (lf 7047028805) (lf 990893082621181966) (lf 7047028805) (lf 7047028805)) (lf 1859755) (lf 125353251864604))) (node (node (node (lf 1335443) (lf 102263507779642) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 8486466157483194499150) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 792723705108496420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1711436586065756268)) (node (node (lf 112711552868493) (lf 17046683676) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447573) (lf 124805576917028) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 17181671584) (lf 122609976631495) (lf 122609976631495)) (lf 3227941)) (node (node (lf 954862087250813060) (lf 13690830902) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 21475295280) (lf 140753059471464) (lf 21475295280) (lf 21475295280)) (node (lf 1062977070778040516) (lf 990910679236673616) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473761)) (node (node (lf 99517413499043) (lf 17046683760) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107537483) (lf 855771900063236116) (lf 6107537483) (lf 6107537483)) (lf 15906676909) (lf 13691314252))) (node (node (node (lf 1171591) (lf 1144027564110495822) (lf 1171591) (lf 1171591)) (node (lf 12819243179) (lf 9371981933915436531796) (lf 12819243179) (lf 12819243179)) (node (lf 114912791199944) (lf 103365905481776) (lf 114912791199944) (lf 114912791199944)) (lf 14093884496544902398014)) (node (node (lf 1140973581) (lf 963886874261880860) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 1022418281489170468) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 855787294433984550) (lf 14564384921) (lf 14564384921)) (lf 3473717)) (node (node (lf 5973155865) (lf 12483035194) (lf 5973155865) (lf 5973155865)) (node (lf 97926681115941660810297348) (lf 891800696545394700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 3482023)) (node (node (lf 15503515811) (lf 9371783757939645825076) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 1153025968144105492) (lf 114912724082885) (lf 114912724082885)) (lf 2089199) (lf 1106032))) (node (node (node (lf 1646725) (lf 8926396506) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1022407284762116108) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 107764757299268) (lf 48933972369429) (lf 48933972369429)) (lf 3416479)) (node (node (lf 7674638256168252850316) (lf 1035953265466703900) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105016045559979) (lf 1022425978875985968) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 7674728341350577111096) (lf 53332690034767) (lf 53332690034767)) (lf 3473729)) (node (node (lf 50031738707987) (lf 13825163342) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 1153003977508569102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 892971) (lf 3539325)) (node (node (lf 15637749927) (lf 1144039658134208566) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 120957017702422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987) (lf 94566926385196)))) (node (node (node (node (lf 286739) (lf 8926216246) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 927853679867445324) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 103364831690778) (lf 131405666967695) (lf 131405666967695)) (lf 17248755897)) (node (node (lf 11476885643) (lf 442396) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1044959918052671508) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1044943975939375174) (lf 1761367) (lf 1761367)) (lf 3293461)) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 1022435876628267088) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 7969930296323065118788) (lf 811043) (lf 811043)) (lf 3227993)) (node (node (lf 11476967587) (lf 16912449626) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 1153040261392826382) (lf 13490512069) (lf 13490512069)) (lf 7584194661) (lf 11543085063))) (node (node (node (lf 106501) (lf 112159112249420) (lf 106501) (lf 106501)) (node (lf 130304007577741) (lf 113256140849230) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434573) (lf 1044925284241702948) (lf 62127843434573) (lf 62127843434573)) (lf 1711436586065756268)) (node (node (lf 918828891648401540) (lf 139646432886812) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 846777897163571348) (lf 15235252384) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 999917878962176150) (lf 846773497975144484) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162407)) (node (node (lf 84023517546404981246148614) (lf 737334) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624713411) (lf 5682263784414951669772) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 140752254009424) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 125905692598437) (lf 9371783753541599313964) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893214411) (lf 972865490375082004) (lf 13893214411) (lf 13893214411)) (lf 1135037413527748780) (lf 14362386518))) (node (node (node (lf 139271) (lf 1135023663256404052) (lf 139271) (lf 139271)) (node (lf 12819243151) (lf 1144031961552732246) (lf 12819243151) (lf 12819243151)) (node (lf 114912656949392) (lf 999895885037682736) (lf 114912656949392) (lf 114912656949392)) (lf 141304358887615)) (node (node (lf 5435957261) (lf 117654187327516) (lf 5435957261) (lf 5435957261)) (node (lf 3825639449) (lf 124809335046180) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844703002698) (lf 855787295105073200) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309881)) (node (node (lf 14563877015) (lf 138550948364346) (lf 14563877015) (lf 14563877015)) (node (lf 125908377182403) (lf 1044923083876270092) (lf 125908377182403) (lf 125908377182403)) (lf 62129454227529) (lf 3506547)) (node (node (lf 3288670247) (lf 98963563429940) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 1044956069761974292) (lf 112713566560397) (lf 112713566560397)) (lf 13577312605488510992464) (lf 17046741118))) (node (node (node (lf 1384601) (lf 125353251864672) (lf 1384601) (lf 1384601)) (node (lf 11216124826914660876304) (lf 1022424876948422668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486623764) (lf 122058408460382) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178761)) (node (node (lf 1812127763) (lf 139646433361948) (lf 1812127763) (lf 1812127763)) (node (lf 103916399583387) (lf 1044959919931719728) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 8191291218610912624696) (lf 69825498701903) (lf 69825498701903)) (lf 3227973)) (node (node (lf 10403070090) (lf 138552290541646) (lf 10403070090) (lf 10403070090)) (node (lf 127008023109831) (lf 747685508603494414) (lf 127008023109831) (lf 127008023109831)) (lf 811083) (lf 3441023)) (node (node (lf 12416589993) (lf 7600977394952135344186) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 846767999477399574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1728691) (lf 837768495663366196)))) (node (node (node (node (lf 1335429) (lf 126452897726518) (lf 1335429) (lf 1335429)) (node (lf 11068532857727317475340) (lf 1026932871938179148) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131406606491847) (lf 936836693758705690) (lf 131406606491847) (lf 131406606491847)) (lf 17181638840)) (node (node (lf 42333143965709) (lf 14227767324) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716796102272647188) (lf 1022418280549646358) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232641372183) (lf 999913477223727184) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 83418980840616371656237060) (lf 117659824472116) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823216705591) (lf 140752723771472) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 140752253911108) (lf 1859747) (lf 1859747)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 17046683744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399365) (lf 720658413683654676) (lf 14027399365) (lf 14027399365)) (lf 8389501029) (lf 442373))) (node (node (node (lf 1155205) (lf 112159112429644) (lf 1155205) (lf 1155205)) (node (lf 130304812884109) (lf 113257214640206) (lf 130304812884109) (lf 130304812884109)) (node (lf 62127843418185) (lf 103365234393126) (lf 62127843418185) (lf 62127843418185)) (lf 139104127525053)) (node (node (lf 9961593089371192508422) (lf 954876376337989660) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930791) (lf 124808529707088) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 990893084097576996) (lf 1777753) (lf 1777753)) (lf 3309863)) (node (node (lf 117657945956486) (lf 917558) (lf 117657945956486) (lf 117657945956486)) (node (lf 14161633475) (lf 720658413146783756) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 140753059414120) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 94565516918828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893197963) (lf 140748226986004) (lf 13893197963) (lf 13893197963)) (lf 7584211023) (lf 1106010))) (node (node (node (lf 79791760605869320014184452) (lf 1026938371710943318) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819193999) (lf 7516979290) (lf 12819193999) (lf 12819193999)) (node (lf 6107619411) (lf 855785095008075832) (lf 6107619411) (lf 6107619411)) (lf 140754603065534)) (node (node (lf 11879456911) (lf 6443188252) (lf 11879456911) (lf 11879456911)) (node (lf 101716906541208) (lf 1022418281623388198) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053717709) (lf 990906279042613296) (lf 139103053717709) (lf 139103053717709)) (lf 3473723)) (node (node (lf 12416458905) (lf 117661435084876) (lf 12416458905) (lf 12416458905)) (node (lf 7822338331541218279556) (lf 7231952416195958210572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257865) (lf 3187075)) (node (node (lf 3825541157) (lf 102261024309302) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 747685509140365334) (lf 114912724033677) (lf 114912724033677)) (lf 13577312604388730732592) (lf 94566925910060))) (node (node (node (lf 1138699) (lf 138547391594592) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 124809334849548) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 120959031050302) (lf 121510330785989) (lf 121510330785989)) (lf 3293449)) (node (node (lf 12013707411) (lf 112161729380396) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221082) (lf 140752723574840) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418639) (lf 140752253812792) (lf 69825364418639) (lf 69825364418639)) (lf 3227975)) (node (node (lf 102264984453258) (lf 14227996756) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489772093574) (lf 936836692953399310) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1958125) (lf 229381)) (node (node (lf 1400875) (lf 927843784262795322) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 990893083158052886) (lf 44535523106831) (lf 44535523106831)) (lf 8389566517) (lf 98964972716084)))) (node (node (node (node (lf 1597575) (lf 102263507599418) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 9371900865823608832078) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 140748227035162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1040507)) (node (node (lf 81000834017446539126980612) (lf 15301640220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996995749) (lf 124809334931478) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441748119) (lf 999917875270238296) (lf 119311441748119) (lf 119311441748119)) (lf 3490077)) (node (node (lf 810731505810817156) (lf 12080513076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228325425) (lf 127558584336488) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280612) (lf 8191327255104513048646) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539291)) (node (node (lf 55528894341157) (lf 15435956326) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 747685509006147604) (lf 15638077641) (lf 15638077641)) (lf 8389500973) (lf 12483338298))) (node (node (node (lf 122887) (lf 1035941173053407310) (lf 122887) (lf 122887)) (node (lf 8707709976289488486540) (lf 8412679184486756958292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 999890387479543846) (lf 62128917192777) (lf 62128917192777)) (lf 139104060407996)) (node (node (lf 13892722831) (lf 1035941170838618140) (lf 13892722831) (lf 13892722831)) (node (lf 34638307581975) (lf 127558583844968) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 6789194543922755797030) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522861)) (node (node (lf 3825410071) (lf 113262180548666) (lf 3825410071) (lf 3825410071)) (node (lf 55530505183301) (lf 828750301762093068) (lf 55530505183301) (lf 55530505183301)) (lf 1071984270166999238) (lf 3285391)) (node (node (lf 10846928731713944436742) (lf 9371981911925203976236) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535388872717) (lf 6789194534027151147028) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439) (lf 15436144742))) (node (node (node (lf 1646727) (lf 8926265434) (lf 1646727) (lf 1646727)) (node (lf 1071953479747289230) (lf 1144039658134306916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14430134467) (lf 999900283084193848) (lf 14430134467) (lf 14430134467)) (lf 17249059068)) (node (node (lf 14026940557) (lf 126450683084828) (lf 14026940557) (lf 14026940557)) (node (lf 11585104751532957843482) (lf 140752723427366) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16913244364) (lf 855787295641944120) (lf 16913244364) (lf 16913244364)) (lf 3350935)) (node (node (lf 50029725442067) (lf 138552156323916) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412670172896167501956) (lf 6493920524759159963662) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1049465172316979368) (lf 3416479)) (node (node (lf 7046897705) (lf 1144030862041055286) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629957) (lf 855771900197453846) (lf 130306960629957) (lf 130306960629957)) (lf 974947) (lf 94566926204972))) (node (node (node (lf 5033385995) (lf 125353251962980) (lf 5033385995) (lf 5033385995)) (node (lf 3959873587) (lf 1022431474152505358) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237781) (lf 936856485370658884) (lf 121510599237781) (lf 121510599237781)) (lf 3260685)) (node (node (lf 14161207443) (lf 11543461932) (lf 14161207443) (lf 14161207443)) (node (lf 103916399665325) (lf 124809335308356) (lf 103916399665325) (lf 103916399665325)) (node (lf 17047478478) (lf 1044939579771912254) (lf 17047478478) (lf 17047478478)) (lf 3375437)) (node (node (lf 10805772432) (lf 14362083414) (lf 10805772432) (lf 10805772432)) (node (lf 5973286983) (lf 140748226936846) (lf 5973286983) (lf 5973286983)) (lf 1958115) (lf 98964972404764)) (node (node (lf 11611234467) (lf 963872581281824826) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465358) (lf 990906277297782806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523800679) (lf 98964972896308))))) (node (node (node (node (node (lf 155659) (lf 113258623778870) (lf 155659) (lf 155659)) (node (lf 1400971) (lf 1026922976333529146) (lf 1400971) (lf 1400971)) (node (lf 114912858267791) (lf 738678310154043418) (lf 114912858267791) (lf 114912858267791)) (lf 7986667575)) (node (node (lf 10403045515) (lf 139647037456496) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1022425976996937748) (lf 12550824099) (lf 12550824099)) (node (lf 972894631594852500) (lf 972886381901316166) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195157)) (node (node (lf 29139004497941) (lf 138550008840236) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551150198964) (lf 124809335324742) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556818512) (lf 1044956072580546622) (lf 193520556818512) (lf 193520556818512)) (lf 3375445)) (node (node (lf 10805772432) (lf 15301640282) (lf 10805772432) (lf 10805772432)) (node (lf 5973352521) (lf 1153030365788028942) (lf 5973352521) (lf 5973352521)) (lf 1663147) (lf 126452763508764))) (node (node (node (lf 1597587) (lf 102262098051079) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 963883577471844430) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 828752502127525924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1711436586065756268)) (node (node (lf 774698310208405636) (lf 918828887084204060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716973625493) (lf 124805711134758) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1044957170078908510) (lf 118211661586583) (lf 118211661586583)) (lf 3260709)) (node (node (lf 1237015) (lf 13825065014) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 720654015100207116) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 8191327260602071187536) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490145)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107553867) (lf 882793497827508244) (lf 6107553867) (lf 6107553867)) (lf 16980484301) (lf 13825531982))) (node (node (node (lf 1237127) (lf 116557293027412) (lf 1237127) (lf 1237127)) (node (lf 11879669903) (lf 1144030862041284692) (lf 11879669903) (lf 11879669903)) (node (lf 941365585509941392) (lf 882802294725836848) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884496544365527102)) (node (node (lf 3288473615) (lf 116555749425180) (lf 3288473615) (lf 3288473615)) (node (lf 3825655861) (lf 124807187562532) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 8191291208715307974694) (lf 14564368585) (lf 14564368585)) (lf 3522869)) (node (node (lf 10268893333) (lf 125356808634426) (lf 10268893333) (lf 10268893333)) (node (lf 97926681115943860034904068) (lf 936836692819181580) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 62129454243941) (lf 3359091)) (node (node (lf 1035920284480454790) (lf 927840486801653812) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301387) (lf 990899680093700116) (lf 121510062301387) (lf 121510062301387)) (lf 1958095) (lf 16912523388))) (node (node (node (lf 1253521) (lf 9060614234) (lf 1253521) (lf 1253521)) (node (lf 7583703085) (lf 1022413881831981068) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 114361827065936) (lf 46734814781461) (lf 46734814781461)) (lf 3514795)) (node (node (lf 1204243) (lf 125351842578460) (lf 1204243) (lf 1204243)) (node (lf 105016045559963) (lf 1022431476434206768) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 990899682509619256) (lf 69825498701915) (lf 69825498701915)) (lf 3522881)) (node (node (lf 50031738707979) (lf 13825212494) (lf 50031738707979) (lf 50031738707979)) (node (lf 98531217821732469624815622) (lf 720660612304289806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 909411) (lf 3359103)) (node (node (lf 11879653541) (lf 1144040757645852726) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 999887088273571862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395718072385586) (lf 94565516541959)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926265398) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8412643151291691417676) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439695047) (lf 855771900465889306) (lf 122609439695047) (lf 122609439695047)) (lf 15638143161)) (node (node (lf 13624369291) (lf 12482723868) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 124805308399638) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232775721031) (lf 140750777221190) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 83417800140907063963435012) (lf 112162266251316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228341815) (lf 124809335406672) (lf 4228341815) (lf 4228341815)) (node (lf 1876195) (lf 8560226106682844512324) (lf 1876195) (lf 1876195)) (lf 3277145)) (node (node (lf 12013838499) (lf 17046683738) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 999920073085534222) (lf 14027399367) (lf 14027399367)) (lf 8389533805) (lf 11543830572))) (node (node (node (lf 172037) (lf 112159112298572) (lf 172037) (lf 172037)) (node (lf 103915460010125) (lf 113257214591054) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 140748495519780) (lf 62128917192783) (lf 62128917192783)) (lf 141304224653533)) (node (node (lf 1171471) (lf 918836583665713180) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 124807321747518) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972895731106496662) (lf 990888686051000356) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211559)) (node (node (lf 118207768879251) (lf 786486) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161584323) (lf 720657313635139596) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1153043564356943952) (lf 57731273252903) (lf 57731273252903)) (lf 3424613)) (node (node (lf 125906229502117) (lf 927836088755142700) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980291) (lf 120957017686036) (lf 13758980291) (lf 13758980291)) (lf 1957999) (lf 14362402902))) (node (node (node (lf 204817) (lf 117656670388310) (lf 204817) (lf 204817)) (node (lf 16040583345) (lf 117655261151318) (lf 16040583345) (lf 16040583345)) (node (lf 1728595) (lf 1044931881311469616) (lf 1728595) (lf 1728595)) (lf 141304358756543)) (node (node (lf 5436219409) (lf 1035945568885194780) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 1044959919126413348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696389844703002650) (lf 120958896963632) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3359035)) (node (node (lf 10805780629) (lf 139650460008506) (lf 10805780629) (lf 10805780629)) (node (lf 117111747322053) (lf 140748226920460) (lf 117111747322053) (lf 117111747322053)) (lf 62129454227497) (lf 3539315)) (node (node (lf 3825541159) (lf 1035926877858742324) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849485) (lf 140752253517844) (lf 121509793849485) (lf 121509793849485)) (lf 13577312605488510992432) (lf 17046683655))) (node (node (node (lf 1646745) (lf 126452897726560) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 1022425976460066828) (lf 11879686313) (lf 11879686313)) (node (lf 121510599237843) (lf 127555966599272) (lf 121510599237843) (lf 121510599237843)) (lf 3211529)) (node (node (lf 3422773267) (lf 98967589650476) (lf 3422773267) (lf 3422773267)) (node (lf 105015911276715) (lf 140752723509296) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 990910677626060856) (lf 52232909938767) (lf 52232909938767)) (lf 3342661)) (node (node (lf 12483518610) (lf 139651802185806) (lf 12483518610) (lf 12483518610)) (node (lf 7896134315035445444742) (lf 792721504877281294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 811051) (lf 3473791)) (node (node (lf 15637815465) (lf 918836585008037946) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 7305658333195195957270) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15168323762) (lf 918833288956182580)))) (node (node (node (node (lf 1138823) (lf 8926396470) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 1144026463994642508) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609439662223) (lf 120957017735194) (lf 122609439662223) (lf 122609439662223)) (lf 15571026104)) (node (node (lf 42334217805837) (lf 14362001436) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447603) (lf 1022425977131155478) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038389123694614) (lf 1044949473497514064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293463)) (node (node (lf 117108257235091) (lf 12080332852) (lf 117108257235091) (lf 117108257235091)) (node (lf 1432213954964701238) (lf 1022439175700070488) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1876069) (lf 990906280519008326) (lf 1876069) (lf 1876069)) (lf 3440987)) (node (node (lf 1351717) (lf 15301738596) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 990874391325884436) (lf 14564270277) (lf 14564270277)) (lf 7315693645) (lf 1089590))) (node (node (node (lf 1220741) (lf 963883579015348302) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 1144027563506270286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 855775199403425830) (lf 62128917192781) (lf 62128917192781)) (lf 140754468831452)) (node (node (lf 1216014781417381894) (lf 113255738097692) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 34638441930775) (lf 124809066578008) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 855787294299766820) (lf 53332287348821) (lf 53332287348821)) (lf 3375405)) (node (node (lf 117657878806662) (lf 16912449590) (lf 117657878806662) (lf 117657878806662)) (node (lf 8338874188302428700867) (lf 738678309214519308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407277777063) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 1026915280557473836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 6789140490831622602772) (lf 927853687049044106) (lf 927853687049044106)) (lf 8523735143) (lf 1089632))) (node (node (node (lf 1187975) (lf 1035945570965700694) (lf 1187975) (lf 1187975)) (node (lf 12819161231) (lf 139646433230938) (lf 12819161231) (lf 12819161231)) (node (lf 14430150867) (lf 936849888300892216) (lf 14430150867) (lf 14430150867)) (lf 140754602934462)) (node (node (lf 14026940559) (lf 7516930076) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 1022431475763118118) (lf 1531963) (lf 1531963)) (node (lf 138553297895628) (lf 999920075367235632) (lf 138553297895628) (lf 138553297895628)) (lf 3506491)) (node (node (lf 14563942553) (lf 13690945612) (lf 14563942553) (lf 14563942553)) (node (lf 8412634141899923931268) (lf 1153035863212032012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257833) (lf 3219847)) (node (node (lf 7046766629) (lf 102262098051126) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 792721505414152214) (lf 130306960662733) (lf 130306960662733)) (lf 974965) (lf 837764097616855084))) (node (node (node (lf 1006739467) (lf 139647037456480) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 140752723214348) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785941) (lf 999903581619077182) (lf 121510330785941) (lf 121510330785941)) (lf 3326217)) (node (node (lf 14161191059) (lf 113261241024556) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844155546) (lf 124807724630084) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 140202699579599) (lf 1153043562746331192) (lf 140202699579599) (lf 140202699579599)) (lf 3260743)) (node (node (lf 15944730714125) (lf 138552693194836) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 120957017636878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941731) (lf 1089564)) (node (node (lf 3959791659) (lf 927843785336537146) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 855787293360242710) (lf 52232238784527) (lf 52232238784527)) (lf 7852564565) (lf 98964972765236)))) (node (node (node (node (lf 1204363) (lf 102263507648570) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 963883575995449422) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 6789194537325686030362) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1007707)) (node (node (lf 81000834017453136398098436) (lf 15435874332) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915996995733) (lf 1022439171270885398) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110881991) (lf 140751985180760) (lf 122610110881991) (lf 122610110881991)) (lf 3522845)) (node (node (lf 954846693886673028) (lf 138550545711156) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926021652528) (lf 17181728988) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 999920076843630662) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)) (node (node (lf 88253503491431971867082756) (lf 138553901154406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 792721505279934484) (lf 15638143177) (lf 15638143177)) (lf 7315497005) (lf 12482723847))) (node (node (node (lf 188423) (lf 113258624057422) (lf 188423) (lf 188423)) (node (lf 8707709974640019669132) (lf 9371909876321398472788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 1044926383753330726) (lf 62128917192721) (lf 62128917192721)) (lf 2089087)) (node (node (lf 13892706443) (lf 113257214492700) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 17181728928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 8560081975002093977638) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3309873)) (node (node (lf 5972893719) (lf 116560715481146) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 103364831576076) (lf 55531042086981) (lf 55531042086981)) (lf 1071984270166999206) (lf 3375473)) (node (node (lf 10847144904496058220550) (lf 1144008871808729132) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124497688531386436) (lf 846773496901402644) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16040911055) (lf 917509))) (node (node (node (lf 1187973) (lf 9060483162) (lf 1187973) (lf 1187973)) (node (lf 1071961176731369614) (lf 1144040757645934694) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 14430134419) (lf 1044936279357980728) (lf 14430134419) (lf 14430134419)) (lf 3195139)) (node (node (lf 11879587985) (lf 7516979228) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 1022418282294476848) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 138553297895628) (lf 936852088934760504) (lf 138553297895628) (lf 138553297895628)) (lf 3375425)) (node (node (lf 32437539397643) (lf 139651667968076) (lf 32437539397643) (lf 32437539397643)) (node (lf 1630279) (lf 720658413281001486) (lf 1630279) (lf 1630279)) (lf 909421) (lf 3441021)) (node (node (lf 11342766245) (lf 1035945568885194806) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 882793497961725974) (lf 121509793800333) (lf 121509793800333)) (lf 974931) (lf 94566926254124))) (node (node (node (lf 9597722763) (lf 1135032459349426276) (lf 9597722763) (lf 9597722763)) (node (lf 3691405347) (lf 1022439170734014478) (lf 3691405347) (lf 3691405347)) (node (lf 119311307415701) (lf 120959433703492) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 12013756563) (lf 11543511084) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021045) (lf 1044959921273897028) (lf 139100906021045) (lf 139100906021045)) (node (lf 139652943757518) (lf 120960239239248) (lf 139652943757518) (lf 139652943757518)) (lf 3440973)) (node (node (lf 10805772432) (lf 14362214486) (lf 10805772432) (lf 10805772432)) (node (lf 7047028807) (lf 7305658328797149446158) (lf 7047028807) (lf 7047028807)) (lf 1958091) (lf 98965106622492)) (node (node (lf 12550774955) (lf 963872582355566650) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945547) (lf 8191291199919214952470) (lf 122609573945547) (lf 122609573945547)) (lf 8523800663) (lf 1135006071070359604))))) (node (node (node (node (node (lf 286731) (lf 116557158711350) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 102262098362426) (lf 12550758563) (lf 12550758563)) (node (lf 131406606508239) (lf 792721505682587674) (lf 131406606508239) (lf 131406606508239)) (lf 17248887001)) (node (node (lf 11476787339) (lf 11543085084) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1022431474555158548) (lf 12550824083) (lf 12550824083)) (node (lf 990909030104334484) (lf 120959567921222) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227925)) (node (node (lf 46731190542357) (lf 139649520484396) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551150198956) (lf 1022439174492110918) (lf 138551150198956) (lf 138551150198956)) (node (lf 827491) (lf 1153043563148984382) (lf 827491) (lf 827491)) (lf 3424597)) (node (node (lf 2617548835) (lf 15435874394) (lf 2617548835) (lf 2617548835)) (node (lf 7047094345) (lf 1153035863346249742) (lf 7047094345) (lf 7047094345)) (lf 1071986468854513834) (lf 8926396444))) (node (node (node (lf 1597603) (lf 1135009369605242938) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 9298122896727891165262) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 103365100175396) (lf 1712209) (lf 1712209)) (lf 208915598884980)) (node (node (lf 918813498284261508) (lf 94565516541980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 124806382223408) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 140752387833950) (lf 122609976533143) (lf 122609976533143)) (lf 3309861)) (node (node (lf 10256632912558071889926) (lf 14227767350) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5570601027) (lf 6493893502061884063756) (lf 5570601027) (lf 5570601027)) (node (lf 1044961022799544484) (lf 8560262142076933308496) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3514795)) (node (node (lf 125906229436579) (lf 1144008871808253996) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107521091) (lf 891800697082265620) (lf 6107521091) (lf 6107521091)) (lf 16980484269) (lf 14228168788))) (node (node (node (lf 1368199) (lf 1026937272199315540) (lf 1368199) (lf 1368199)) (node (lf 12819243175) (lf 117654187360342) (lf 12819243175) (lf 12819243175)) (node (lf 114912791199888) (lf 936845490254381104) (lf 114912791199888) (lf 114912791199888)) (lf 115457101795695841518534718)) (node (node (lf 5435957263) (lf 1144030862041055260) (lf 5435957263) (lf 5435957263)) (node (lf 3825655849) (lf 1022425978070679588) (lf 3825655849) (lf 3825655849)) (node (lf 14564368537) (lf 846777896827027504) (lf 14564368537) (lf 14564368537)) (lf 3424567)) (node (node (lf 10805780631) (lf 126456320278586) (lf 10805780631) (lf 10805780631)) (node (lf 117111747289283) (lf 120957017620492) (lf 117111747289283) (lf 117111747289283)) (lf 57731273498665) (lf 3391859)) (node (node (lf 1384489) (lf 9371900851529957670964) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 990906277163565076) (lf 114912724082829) (lf 114912724082829)) (lf 62129856913489) (lf 16912449543))) (node (node (node (lf 1384593) (lf 138547391594586) (lf 1384593) (lf 1384593)) (node (lf 7583703081) (lf 1022418279878557708) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 118759873577048) (lf 48933972254741) (lf 48933972254741)) (lf 3547567)) (node (node (lf 1543675923) (lf 1135033558256893980) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648939) (lf 1022435874480783408) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690001999) (lf 990900782021263416) (lf 53332690001999) (lf 53332690001999)) (lf 3547567)) (node (node (lf 10404224881745549475850) (lf 126457662455886) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 127007486189767) (lf 6493947546356924235790) (lf 127007486189767) (lf 127007486189767)) (lf 909387) (lf 3383707)) (node (node (lf 12416524453) (lf 139646433361974) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1044923084547358742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859795) (lf 1135001673023848492)))) (node (node (node (node (lf 1138821) (lf 125353251864630) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292772) (lf 9371873843126332932172) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 113813078204559) (lf 882793498230161434) (lf 113813078204559) (lf 113813078204559)) (lf 17181769944)) (node (node (lf 7453250302387237781643) (lf 13690830876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716797751741530148) (lf 1022408384944848918) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52232775720983) (lf 972891879459455056) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 83418980732527781374738436) (lf 113261777895476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341883) (lf 1022439175163199568) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 1153035866970128452) (lf 1892579) (lf 1892579)) (lf 3342681)) (node (node (lf 12013854883) (lf 917600) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 140752253468686) (lf 14564270279) (lf 14564270279)) (lf 7584194637) (lf 12080685108))) (node (node (node (lf 303109) (lf 112159246516300) (lf 303109) (lf 303109)) (node (lf 130304812884133) (lf 1144027563506221134) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843434513) (lf 792724804620124198) (lf 62127843434513) (lf 62127843434513)) (lf 141304224653501)) (node (node (lf 1215980696489771014) (lf 927853678659469340) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 846776247694688404) (lf 124807724400708) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917878962077846) (lf 1153018272636338212) (lf 999917878962077846) (lf 999917878962077846)) (lf 3227943)) (node (node (lf 83573018345606) (lf 15301640246) (lf 83573018345606) (lf 83573018345606)) (node (lf 13624729795) (lf 6051198665889813790732) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 140752254074968) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 9371900847131911159852) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758980235) (lf 999887088139354132) (lf 13758980235) (lf 13758980235)) (lf 7584211047) (lf 1089626))) (node (node (node (lf 335889) (lf 117656670437462) (lf 335889) (lf 335889)) (node (lf 16040468623) (lf 1144031961552781398) (lf 16040468623) (lf 16040468623)) (node (lf 5839167571) (lf 140749300826160) (lf 5839167571) (lf 5839167571)) (lf 140203773386943)) (node (node (lf 9731956877) (lf 117655261069340) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 140752723410980) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844702937114) (lf 990896383437815856) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3391803)) (node (node (lf 12416393365) (lf 113263388508236) (lf 12416393365) (lf 12416393365)) (node (lf 125907840344261) (lf 7231862344203410636812) (lf 125907840344261) (lf 125907840344261)) (lf 13282160193960348811304) (lf 3252619)) (node (node (lf 7046766631) (lf 9371981916323250487348) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 720660612841160726) (lf 121510062301381) (lf 121510062301381)) (lf 13577312605488510795824) (lf 17046757502))) (node (node (node (lf 1646761) (lf 8926396512) (lf 1646761) (lf 1646761)) (node (lf 11879686289) (lf 1022431474018287628) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 17181409440) (lf 119311307530437) (lf 119311307530437)) (lf 3227913)) (node (node (lf 10134659219) (lf 11543167020) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276699) (lf 1022431476971077688) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 999920075904106552) (lf 69825364451415) (lf 69825364451415)) (lf 3162439)) (node (node (lf 12483518602) (lf 14227816532) (lf 12483518602) (lf 12483518602)) (node (lf 8486430125394151096454) (lf 882793497424855054) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 614443) (lf 3506559)) (node (node (lf 15637881001) (lf 918836586081779770) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 846773497035620374) (lf 1695823) (lf 1695823)) (lf 8389566565) (lf 927840488210939956)))) (node (node (node (node (lf 1204359) (lf 138547391594550) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 9371972922318135263308) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532684431) (lf 999887088542007322) (lf 131405532684431) (lf 131405532684431)) (lf 140753059381432)) (node (node (lf 80999653353768227677749252) (lf 737308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 1022431474689376278) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110882003) (lf 140751448309840) (lf 122610110882003) (lf 122610110882003)) (lf 3326231)) (node (node (lf 117110136283283) (lf 12080382004) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325179) (lf 1044959922616074328) (lf 17114325179) (lf 17114325179)) (node (lf 57731139018789) (lf 8191291226307494019142) (lf 57731139018789) (lf 57731139018789)) (lf 3473755)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012101) (lf 7674539170375017906196) (lf 15638012101) (lf 15638012101)) (lf 7315693613) (lf 442375))) (node (node (node (lf 1351813) (lf 113258758094926) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488486564) (lf 1026933972255146062) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750395921) (lf 936839992696242214) (lf 53331750395921) (lf 53331750395921)) (lf 140754468831420)) (node (node (lf 1216014781350232070) (lf 113256140750876) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 31339772698647) (lf 15235514528) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 990906278237306916) (lf 53332287348809) (lf 53332287348809)) (lf 3440941)) (node (node (lf 1253401) (lf 17046683702) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 747685508469276684) (lf 1613893) (lf 1613893)) (lf 128108608413863) (lf 3359083)) (node (node (lf 8412526040113757855876) (lf 9371972904725949218860) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679437) (lf 7231862348601457147924) (lf 1679437) (lf 1679437)) (lf 7449927759) (lf 1106016))) (node (node (node (lf 1253511) (lf 117656670568534) (lf 1253511) (lf 1253511)) (node (lf 855780697633505422) (lf 138546787516506) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14295916739) (lf 972878685319921720) (lf 14295916739) (lf 14295916739)) (lf 140203706269886)) (node (node (lf 10805715085) (lf 139646433181724) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909034) (lf 124809335062566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832795852) (lf 140752253747248) (lf 14832795852) (lf 14832795852)) (lf 3522875)) (node (node (lf 14564139161) (lf 13690994764) (lf 14564139161) (lf 14564139161)) (node (lf 8412670170696942895236) (lf 140752253452300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 3375485)) (node (node (lf 3825606697) (lf 1026932871938015286) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301325) (lf 828750302433181718) (lf 121510062301325) (lf 121510062301325)) (lf 958547) (lf 918828890909671468))) (node (node (node (lf 1812045835) (lf 1035953267547095140) (lf 1812045835) (lf 1812045835)) (node (lf 3959857203) (lf 124805308334094) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 140750240350270) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 846779546229620890) (lf 127558584074344) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967029966) (lf 882809993186279486) (lf 14967029966) (lf 14967029966)) (lf 3293511)) (node (node (lf 156132597514252) (lf 139652204838996) (lf 156132597514252) (lf 156132597514252)) (node (lf 4899528773) (lf 999887087736700942) (lf 4899528773) (lf 4899528773)) (lf 1941707) (lf 229383)) (node (node (lf 3959775267) (lf 954865383100809274) (lf 3959775267) (lf 3959775267)) (node (lf 52232104501263) (lf 990900779739562006) (lf 52232104501263) (lf 52232104501263)) (lf 7852564533) (lf 1026919680013271092)))) (node (node (node (node (lf 1335435) (lf 1026922978548154426) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 963883576398102606) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781587041621250719886) (lf 990906277566218266) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1007675)) (node (node (lf 112709673787531) (lf 917532) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517816152213) (lf 124805308432410) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 122060555944030) (lf 122610110881943) (lf 122610110881943)) (lf 3178789)) (node (node (lf 7822230218758660702340) (lf 139650057355316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 21475344440) (lf 1044959923018727518) (lf 21475344440) (lf 21475344440)) (node (lf 130307766132933) (lf 140752253927494) (lf 130307766132933) (lf 130307766132933)) (lf 3375457)) (node (node (lf 88255274378863047984037892) (lf 139653412798566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 828750302298963988) (lf 1663051) (lf 1663051)) (lf 16980484325) (lf 12483354682))) (node (node (node (lf 319495) (lf 113258758275150) (lf 319495) (lf 319495)) (node (lf 8707709976289488437388) (lf 116555749474388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 140748629737510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 14093884496544902529118)) (node (node (lf 927820697673220230) (lf 1135020364117164060) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730989123407855638) (lf 1022408385884373028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 846777896155938854) (lf 14564384981) (lf 14564384981)) (lf 3375413)) (node (node (lf 3825410069) (lf 117660227125306) (lf 3825410069) (lf 3825410069)) (node (lf 97926090784102505085681668) (lf 855771899526365196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1044962122311188646) (lf 3408241)) (node (node (lf 88859811120682653817520134) (lf 954862082686631988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124497688531386380) (lf 990893083023835156) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1958119) (lf 1089648))) (node (node (node (lf 1253509) (lf 125353251864666) (lf 1253509) (lf 1253509)) (node (lf 1071961176731336846) (lf 1022398488668962828) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 963886882651390098) (lf 140749837697080) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227907)) (node (node (lf 14027071633) (lf 138546787385372) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 124807187660848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 120958897029176) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 50029725442059) (lf 116562057658446) (lf 50029725442059) (lf 50029725442059)) (node (lf 56630687948871) (lf 6124994650483552600078) (lf 56630687948871) (lf 56630687948871)) (lf 893027) (lf 3473789)) (node (node (lf 11879653543) (lf 7516930102) (lf 11879653543) (lf 11879653543)) (node (lf 130305886822541) (lf 936836693490270230) (lf 130305886822541) (lf 130305886822541)) (lf 974899) (lf 1026915281966759980))) (node (node (node (lf 10403029131) (lf 1144039658604183652) (lf 10403029131) (lf 10403029131)) (node (lf 12550840499) (lf 140752723230734) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 1044942876427747396) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021037) (lf 140752723673156) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690018385) (lf 127558114312296) (lf 53332690018385) (lf 53332690018385)) (lf 3457357)) (node (node (lf 1319064) (lf 138552827412566) (lf 1319064) (lf 1319064)) (node (lf 5436416069) (lf 1153012773601722382) (lf 5436416069) (lf 5436416069)) (lf 1958059) (lf 8925921308)) (node (node (lf 11611234443) (lf 102261024571450) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 1153035863883120662) (lf 114912858300559) (lf 114912858300559)) (lf 8523800631) (lf 1144013270325116980))))))
set_option maxRecDepth 524288 in
private def p26800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16400c81b29d2b2d94592817516b1387600a801702d51d66262860e8c57186431546cd9c3a1d62334c6690d993a4e2f785930c4b18643124e9186220c3c4004e8f851e083c36186b98e861ae2746c3110fa53a2e1d28d3a9d1305d454f4e87806a00dc6af4e858c0a35aa741cc07173a05d459c4e819a720c7a313c6190c4d39fe10b85869cfb2ecc5a68175183533ee22984ef099933de67b8cfa8e031d0c3804cf78a2e33da73dc4ef0c7d39e659e8175181518ae31586cc9cef1d8c333831c9ceb12642f64e7383720962738c05f1cdf01740c24e6d851217b2735c28f0e5f1cbc3a186c29cd307d471346b78e5a1d4435b4e6784ea0b1415e4d699ad21792732c19b1589398e0e48ad89497292c0294e61848a092c17c4e5f9ac61b72388c7110ece1c7c2804e5d897e12a233ec7430e5d02c601d87530cfa02c2059c03b016519be3a7866f00a5390672080529c8b014c722819c9cb717bc2c98507055a065428d86251cb31cb43a8875c8d1b1d4c3464e578e661c5a3a3c75b0e8e179272ac3f3149f124441a46858eaa1a12525c6770cd9291e07381289453291c27084e309ca28a2523ca47146a13b45274a4789de13c450f4a2b945613cc5234a2f9496139c5174a1d89d213ac50e4e53829604ba728c37108491b1e3a886c69c9f17dc3a4c7510e921792385c74f0e1539363a9867c8cef1d5433b4e4b8732183a724c6770eaa1a3a430c86110be01c2723c053033e3916350866c9c87037c0c24e418cde1d3c3814e3f8d021a8e3a786a29c7b03540384e3b9a720c7271cc15700e105be25f84d882db05bc00e816c9ae334ec2f88d709c6f0cc419484809c6b0a1c1428de89be3170c6f846d78dae1b9c38d4e338b76194a718c61f06261c92384c7510e1138be07080709c5b1b9c36b47338e861cca6e2c61f06263712320c61b0c82177c16b4e2b8e42140a714cd630ead389e30f830d1b89389622984e10995388e070844b00de09c2710c5e90b0d387e0bf8abc9b9f16446e74e1d8eb61c8270dc5fb0b6a18fa70cc2630641371e1af852e8ecb0eac1f146718ce2014a365c71d0d9519a633486b48e271c4c31f47398b6218fa2b8c7390ae1198e33187588e2718743b287690cd2198c3ab87131b8e15843144e178406161a70ac35107c5384e2f584829c230c5c707c5c30cad383616183229c171d9c3884e098c62329a322c61b0c89381e1908e058eb21d6c36f47258bfe190a332c6650e49380e07b81349c0316c42ff863e9bff1c44334871f0a0937f622b8459005137ee2cc86229bf30ecc1d880288c47186c3118dc11bef186c2fd85b50c8137d628785bd06d615026f9c3ab1ba937c618b86528e6f19a439b85708e33199438c4def89e2186c6f686230eae19a438887651aa937b627883a50b72186c2ea85d70c7e111c2654deb8eb61c4a6f4c3af075a00a2223c4470e25379e012816a9bcb17b4199c08d066603fc0144de384ca17326f0c5110a2600a26efc5fd09e618fa6eec75f0dff1d0c37f4ddb8b9a37663ac875b0e7d375e69b873c9bab16a46d04dd38b62374630d86409b9f09942e74dcd8b42161a6e5c50d0b3e14926e4c20304b937066e087649b8f187426585d70c4d371613d82d68c7f186c31f46fb89960efc38887670df5370e3888dc18ece1d5a338c73b0ce136fe194836e9b7b00dc0ee8189036536ee06e8184814b00cc11380a49b7303d407985ec9b6709fc1784c8f892e17b2642cdb3190a0de46474db79b6e31040ed8c4c9b6f075c0ec8c5c9b6b0e241c28c949b670dec1c28c829b6300d40a780709b5f14dc1c88d908a73143c29c85869b5b06240d8432f80920cbc1d5836c9b57143428883549b47368c63f837f192936a62d0855a9b4f2ac41bc8ab298f331e4645837718fd31e61be838318f13696206832f06d9368e1c3838318f50dd620683749b4307f42c34d9f8b7a36761d585869b37366c61e81c91855366e0e781d5184136460238d90984707640ea8c229b33011c0f080709b2f03c408d4d958b860c626c9c0f1029e046a6c8c1c5004e0dc26c7c4a30bd936361c684010891362e024839100e1362665485c9192d361e11382709b0b312c3268c4e9b07143c2f64d81845a35e26bfcd79014e35f62d482369af7035c0bd4d7980660292350c7550d4135d60ee8d749aef054c0c14d75808e06240e246ef8ea61bba315c6690eae18aa6b9c6190d9a1b5433486650eae1c6426684cf0bae35c62b0862a9adf167c31b4d6d873601c26b5cd6b0c561d5c33486cd0e8a0b5c2b685e49ad7157c2b185e505ae35a63a487510da1359e03284c89acb17142124d638ece1b326a8cd510a01111e33187688887110c03484469a87141c2fb85971a853586162831e9abf09fc1574d5d896a1402291c50d0a45356e17a8d598af218ea6abc6910e9e1a026aac61b0b720e9431f85dd09951b963b883210ccf199c3724d53872a183a6a8cd370e3d353e0bf8c689a9b06b46a5c50d06a214a26a4c5f30b3618926a3c61b0c8619142ea855d0c49350616c85d91a8135163b486cf8eb61b3a6a1c19b0a39350616d85630c4934fe30d87110e2619a433187570ed2188c2ae863e9a7b080c1784d3b8c3a11442654d398dba34de3b387648303166c3144177812a05da0bfc17f00ca06021bac32f06e934d6032806b04e1) (q (ReplayFast.packedGroup 6 0x3e0e2f986269c0704d470180f905e53e0633987569eff19bc3404f7d8b0a08ea7bdc27b05b135ce6b982d89ef3052c0994f7781ae0f9a362c6c50bc93dd61d584f69ee7019c035817c9ee315cc3294f6f80d20d526f2c64b1bca36827b6c06903053dae22a84829ed301942254f6784fe0aaa7b2c2e502d93d8e11785869ec3051c0974f5f8d0a19aa7aec1ad1eb7168c2944f598b420d5a7abc5f11daa370c5234f5585fa18ea7a9c5c50b0d3d460fe82f09e9f09fc2f64f4d8d9a140a720ce41087d3d2e1b584ac9e9317bc3124f478bda0ba40b64f459db616647a1c7190ec218a27a0c1fd1b653cfe1038f3d841237f279dc0811af11d3e228874e9e730dac20d4f378aa23b4a79ac32d06a53cce2dd86509e5b18946e0863e9a7f17e43a4474f8be21d3c69f84cb0ed23cb2798c7210e3e198c69b86250aba18fa797cd3709963cb62b3863e9e57150c3074f0d8a1e0dac22a8ea7097e3c32794c5511e453c9e38c84cc9e4b37043124f238b7e14ea790c18d035d3c7e194836c9e3b189478dce2905b13c662dd838f073a14ea78bc45509013c561aa84809e27154c29d4f11992e32341f98b7a9e1f36e414c811a9e1b17b425680f91df93c2e6f584ca9e1317c476a4f07867e1b6c0294f058b3e18d277fcc9d191a12445f44759898201bc036806908aa1d646c583971dfd0d3e2d0834f0a453c0e10182608ceb1c6433a4d87867a361a780c611073a184a77fc485095a03bc0974efd829204ba77dc1ef0ab53be625a8e2a9def3b442654ef583d60b4a779c66d1de31acc0dd4eef829e046a776cdb9023535562ca8d549b0f361c5234eeb835a0aa2774c7691bd6291a773c59b0c4938ae715874f9bd6198c3a74ee58d1a1982771c4c30c2538562d08e149dc3169431a4edf810a02fa76ec4b30c2d3b6e1d187309db3170c3284ed789ae18d276ac5990c493b4e2d083510a453b466e186269d9f12cc3094ecd8b323ad4765cdc30c493b262d286369d8f169426986349d731dbc33285049d6b114c754c3a30995396e26983569ca3382c38f85029c4b07b42ad4dc7874a132a6c3c4691aff1c1c38a4d718746133a6b5c4af095211740974d55867a14626a0c5c10ca110762be841c99f70ca41b84a47874634ea3b3c6191cb51bee30e86fa8eb718646b5475584de3ad23a9c50d1d511d4600a8e508e9f18646b8474d806635fa3a5c6191a811d163008dc68e8713c46aa4741878a3ae2298c5090a611cee01e8a468e6b186c67d47318c3a38920c0c61903011c9630d87248e5703646c342db8c3e0b6a28cc5070a310436016810c8a5f1424297419f805e067a0cec02f03390d060188340867f00c419f434380620d0a04dc02b0135025e0158096813300ac04c409d80560272095c03d025504a601e8128824f00f40934111805a0442057c03b015d02de01d80b6816b00ec05a41bd807e06f20dfc03f037d06ee01f81ba822700b4089434580620d12087c02d021d0d8e020836286cb01041b2436180820d82321c61b0c851c9e3ad872a8ce71d9c33946f58ece1cc2006c73b00191ac639d86b08d4b1cec352467b8e7619ea341c73b0d051bce39d86f48cbf1d3c32f46eb8e9e1baa357c74f0d5d1a463a786908d0f1d3c34346e78e9e1bca362c6e70d891aee37386ba8d3b1b9c34e469b8e4e1a6a2b8c7430ae11cb63a187408d831d4436047078ea21c1a376c7510e591b6e36d86ec8e1f1b6c38746f98db61be238ec71d0e691af638e86bc8d671c7435946a78e3a1a9a32ec7550cb91ba63aa86e88d571d4c35545e58e9a179233ac74b0bc919ce3a285e480a719d4029466d8ce6014a335c66d00a519863358052801b1984006465f8cbe003232ec65d00190b5e30f82d685bf187c16f42d98c3e0b6216ec61f05b918a630c86288c8f186c32344cf8c3a133a265c61d0995133630e84cc89a31874268451b8a0e146a28ec5070a393ace0218eb29ca7011472940a581b202926dfc0491b7d380e0228e029bbf16e46ef437580920dd26d2c0491b4936b60ee8dac9b2700d46c94daf83c636ba6cbc0351b2d360603f8d80838b011c0e2437180920dc21b7c04906dd0db6024836c86e701241b941b1806e06c2054c0330151029e01980a68327144c0c943358a220cd2090c0350241047601a811c823700d408d45418a1e1502098c045026104d602281348267011409940bf808602fa055c0330155047e01a811e825f01140974123806a048a292c50d0a49149e28685268a7f143c29f453d8a1e14f229dc50f0a7506be01b81ae836f00dc0db41b3806e06ca0dac03703690d5601c835486a700e41a9435980720d621abc03906ad0d6e01c835a9a9318646a445298a1a14a275bc0431d6d280e30c8a029d2f00dc74b4dab807236aa762c17f189d3b0e1b88511066217b25e7cb33172605d45e74ec18bda040475d4ebf8b06082410385ed1d7b116c22e80289d77160c2c0808f1bc13ae61fe84448a6316d42984eb781aa0ffc7594eb583f2035406d825b1aea08e2759c089017d3ac6021804704b5280e30e861f14053abe2cb819b041d3ab64c884e513153aae02484ae9d53144c2c181b304713a9e25f86129d4b31f428b8c289ca300841d98e509d4705540c24ea1898612b274fc60f0c22055c1694e9d88e617b274dc3ab08413a6626184ae9d2f) (ReplayFast.packedGroup 6 0x143428883571d8e36aa738d0df0c620c042d390fd1ce143fe286851108f20d5a87ec05d0ea62af2738c5a70602437c3188e7115791c7638e866ca1d7143c288849d06e139c673890ea8efb121426b477b8ef61df403850fb879e0e4c1aa50f9856e2a3286dc03521b5437e86f805d00be061455b50df8b4e0c0486f50f7829e048a1a2c0530db60d1287ac39301b60f4c22550f38a1a143c5208a450a8a290a876c50d0a1e016c02c855a9cdf39bc87650dfa1be2adc876c75321da43c60c290efa1b21852876c7531d45437e55b8e6fa1be054c73750eba1be3a8c309444581b61112874c1e70365439e1eb90e581b6112a515c63d145228aa871c50d0a1e3bea870caa915460a345404b158a1a143c2ad4a9d960e2c542488a9ca1bf1d4c6bb50dd83de0b4a86dc0f100fe378286cc50d0a1e435e036806b0ab51d4e03380dd01ae1d4a86ac47b1fbd434e3188abca1a31c6c71682d8a0c30e942674edd8616195a72fc39b16ff03842244b63861a39a472f8320894b00f42528b6294ff15cc2bc825c894b29fc020803f170a2dfc25285370c1e184425090609b2336f48628b8b8b46148a252c03f16fe01045c28a7f17160714011818f094a36440984b8b80822e14037806b1dba2e2c2508371004a04c276ec03f16fe07840f18edca19f03bc08d50cd86520d5a252c4a50bd93646036806b1b21432e0f081c4a19303bc0a28130a18f14dc30750c5831206ba861c0d91af14306142820705e142fe29481e90a4542f62d4823ca177036407083e69eef037c7bb50b981ba3a8a85bc5ff1ba142d624283dd090542ce22a85eca163066c36250af88a642b23a2c5090e8942b63128dc31b8d42ae3888dc6a1533b9c6ec8de2a14f09d430286728a9307542a44c71988e31c4852c31b18a9428e0a48132a1430dac2544e7b8bfa39ea84fc4d30c75367e2878d9ea13b38b43b88dd0a1370c446e850998a8a16bc6f150979ba215a416b509584ca083a6f1c5911bc51b167fd82750d89424e79a8353065212a2848c67d0e2d354e1ad83971aa5423e7778612a11b0e5c1aa508b8b620c3c80250899e86371a767c2c31d9d421e72f831ca10b099418e50838b62163c21a85caa10307d416b507f8a86098c2e6507d8a863b4a79ec5eb20aa3cf417b4d4d8b52353283dc347066941b62a18dd104ca41b43b650798dca374283bc27f1abe0aa40a7811ca0eb163431447278e4e1cfa839c1551c8541c611f823b034607fc014506f8a8a1462836c72d0b9941ae6eb863ea0d30d442434f878b463e1a833c5f10c494196221844b01aa1092096c023003a04b47f45063851a0672830c14901f704c407cc0fb01f217b282fc07d019e35e405380bf20bb0eac2e28e46a0b7039c08850598ae615f41f343ed8a82156a1f2c3ed0aee0f9282bc3e1079a161a82ac285040e0bda829c52d037936761ab83530b423672828c02b0196198235ec39b08951aae33b86e901360d141058515036d108e37c8696883b1074211469f8b76195a135c66d0d7a09aa2a4c03f005e061c2a481bd0d561a7c330854b033d402e03a900b015d392e1cd8e4aa09f0384225504d81b61122825d02d08954126093800b0375411e1c883729d37170474d50458ae615f41f44e478b523e822a4c02f0a921514723504380de019c22450418a8a0d0281fc0f71ca540f606b8ea2a07711ec81ccdb902393ffe2c68ffea06f0df433750359ac23814819c58d1f1940c62bb8585046d40be2d3863aa05b0f1c1ec8586a05711bc2f6502981fa01fc1748170a04f1a1c340502581fa17b2811c0e7021d40860c681b2a03f0a7c08d501d8b42149280dc48b09914066078811ca02f03a40ba810ea017402c04d501580fe029a809c08b02d51a9e353868aa0230adc0c381bea01f0ca467d855106ad403603a80b30132402e33b867ea01304343478128a00f19dc04c40bf80fa033c05f46419a6e358c32050058c3e176c2b886d30eda19022edc5db0bc2400e6e88d4505ad40060f281b29fff376c3124fd59bf23f527fec1e703613fee13a8ff9858a0a3a7fbc6810d2204a27fac55d1ba13fce2ef82d69fe303146234fef80f202ca7f6c0c716d93fae0168031005e2eda7f4cebd095533ee1c58cfa9fcf061c0ce4fe5844606c2710c2030b8a388417b4fe384fe3f8610182f69fbf05440914fdd9b8218a27edc09502f13f6614382f69faf035c055468f8d0a1a3a7eac5bd0b0d3f4e03f816a9fa302140b54fcf8d820a427e6c5f9058a09d47e5c10b05213f261468b3a9f8f0b0c18f4fc583aa19c27e1c5f11dcd3e762ca8f9c9f83025c33dc67b0d113efe10182f89f7b0e8c1e0470d8ce21c327ddcec909ad117e07f845f004205aa386c70d09753ee675f82f09f6f169c17f86369f6b19646f84fb38b3218a27d8c0f7026127d62b384ca857f0b1413a82be93df27d421489ee9f5f169c31b4f2b89663caa7d6c5bd06d614ea7d5c19b0bee146a7d4c5f10c4d3e9e2b186249f4b07e411d4fa383f209727d0c1f90b0d26d62c9859b13693e7e22884cc9f3b0cf428e4f9b835a0aba7ccc27f1d7e36ca7cbc2e90bd93e5611e83dd0a5135ce0b08d729f273afc17b4f39875616f479c4f918ad6132a7c7c07d00513e362f986249f1709d42f98f849f1305140974f87835a14927c2c5090c061d223acc0630eb1))) (q (q (ReplayFast.packedGroup 6 0x48468f582f6a41f0e541ab4d599ab20bda906c5510a79379e0108de6a41737ac36f411f82a2047a904cdad04b2481e130920583ca47ca901c58b0a8a42643938faa8deb1bd439e520183da09c28ffc23f02d533b66768bbf08ce33928fec23b22da3e8a8fdc0e104e147e614291dd05f147de2c88210a3eb18742288746a3e7034c13851f18a5242fc0d751ef862242da8f6ce7b08a613bc7858768a3d747746af4ffd80fe02a26afc27f23d603c46af8ffd055547ae13f9077036201ac0f3811d055547a6046816aa0ff16fc12c907f0a79479e2a185cca3cb080c6d94dd18bfe34dc6b18dd10ad2389a8f1c5930bde146a82ac5a907d528fe8ee9054918b27dc4628161147d47862d882652281477e31287571ac60c3c2ff8e270ad23c928ebc7570ad2475a8eec01f004605aa8edc6bb0ec53c967928dd0a10309dc840504b81b6412a7eac50f1fa9473e2c691da9f2b16847ca4ef183a63bc28adc37722b51a5609d8694a113138c8444ec380923b0a37dc3a30df542762ff909ca34b16348d2412d80be04b27c4c0ef1f11176e2b285da9df3138477c4d878bea361a85bc5b1216d46d609f91b4821b04fc086513d819244f28acc38b22b14036061900ca0a7073c829506383a6418a807c397201d42ae06c91ce8a670e442994d25875e34927f3c1c91fcd1d4e2ba87528e8b15d485545b78b6e1d127f2c1e51fc93fc60638ff09fdb03347f649b58b1a26d2298c5fb0a611cee09c873a8e5707ac395514d80fa4532252c03b094943361c590cca1ff0e5487f509f8b4a427a78fc38b1e3d36fe1c58dbe9b5b00dc6d6509d862642746e251ab850646aa8edcf25216d476672383cb0471475e6b182d6a3ab058426751d3860218da8e8c4f1099d400e2ae8563200538e60f58e38a39f07941118270a39b07940d751cb829e40e28e4c353203a0d5a8e3c385019a19828e2c0db015511de23b85eca38700f409e866ea383148c0d851bf80de01a4138419f839e145c0c3819ea37b002405940b587ea02d28ddc0d508123b7a8dcc5c5083d0cfe0a1866e800700c4375866f00060cfa8cdc0d9233546de2bf8585084946d61468112a3670194224501581b60f5c80a51b184a6161a8c6c151231a04728d7c01b06a935b60f68d6ca35b023404585868a6714cc201836ea243036c89051ab850200a28d4c59907460ef28d3c281050637e21d0c3a1077946961328ee7234737642e75187871a0dba346cfef01d6461a12fce4d0d1a02cc002812684af097c2bf82568e6f14242d78736a343167c31d519f8ed21b3c7bd5199a3320f8a7accf5907d14676288850d06ad41be2c5906ea33701fc6bc4d258142346e0ff808e97132e2469283f31a3546662d48d7907c9043e073810ea04704e481151978d0244d234ac2cd0d2a049a8cac36d22ae0dc28c9c0752325352e2d08d4aa327030c04c5191843a161a8b9c32522e5463e81680a6a31b005c0088151073201c28c5c38f00e145e60a68e429997332c15a8cc6a2430f4c053502581b64482525c17500ee032c5259178847f03fc8124235846a15e411f5189880a1122095c12b08460d928c3cd57024d461600e8d78a2ef05d48bb5183872e0d5a8c0c39106e145fe0d78b8b036545f61ee80a6a2f70ca41c58352a2f3032c1dd8098a2ef01dc04c517589ea45128b9c37906c144c60f780708d2b1b2c34a410f8272043c89851718aee10928b7c075018602ca8b6c07d019e029a8b5c0ef026145a63e787cb00e140de0209036a2cf09fc64751658022005c0385163831a0a228b0c00f002a01c214bc2970bd9457e0328067052a0b4a8aec32b06a9456e02083251e0d45661948cfb06da455e2de853ca2ab0a8c6c951538102020c2c351518732052c24f84c8a18b0774862413380d604ca896c02d2259453e0a58fb0a29b033c6bc514b88aa12c28a4c03301ae01c21ffc3ff0816161a8a3c39908951bc61bb832506c20cfc37486f0a28b170432b514389ea3842320c30f03ea19026a0c4f51a8145062ff8311058a38ec6e8502f860240ba20bc40f082e161a89fc245049e161a086c0e9051a043289ec20d01353bc60c38ef0837f1acc0df513b88223aca89cc41506d9359e0348d66a26f07bc0f385248d1f115425f8484821f1a3c0874d6d81c235b289ac079015d449e11b823d01b2029a88fc0851bc142ae2c191369ce311448554e6f8b4e39c42c185e9226a39bc88f9127055539be2c1912b1cdd44de11e9001047544d67388aaaa2671724559513181ce049a897c399209d398e3968716957f2afc7318acca25b19c4344810ea25700dc019823ca00314342899000a25306145544e5b9cb60d520a2c14501de0472893d123029a36ec11d5125829a0612891c14d1af544861eb80a6957f07540e78abe9c8b061c722511f82a6061406e80d704752bae23f83dd06b12b6600a8055014d0a9615290e895a32b4457581cb15b12b460ec81cf15a143ae1c790eaa23b2ad455c84ff1565446e3498128a2332c3488bc5c915d11d4e02e8752a22b03c409050cf828a433a874c50d0a2643a2889c40506dd444628b8aaea21f010401e8a94a21b179c2878511095a12ac200836ea217143c28981c4a2130b74883c56f09a14416286851303d206ca6bfcd7f08d5440e5578467156944060b090fd89c2437e22984cc9b57) (ReplayFast.packedGroup 6 0x4c2e0e991e29e5f141406680cb042116e67058f2e888f49cc22385b8a3530c4449a4ff38622222a7abc3110e49371632286430ad23fca207c585081e0982234ce930eba1c1c3af86ff08a20cf47ab91a909fe11a267bc44f1b8932d667b8cb49b8b12d423446a58d4a1b226b4c61b04f635a46e24ddd8b160cf46ee8f089c6317fc718474f8bfa1d3a94bc5b10c8937766ee83a0a0cf4a5c83353098a8a4b2a856c45109c642b2942c5ff25094c1e2c69066a43f487c6e18f08a5ef1ccc29745b98b7213c431f471d874a4bda2a7c71d0a9d4c162218c96a60719646a053018b82106a97fc41b25fb0e3c1b852fb897e13da33dc67b20454be62f78ee6a2630e6c89852f78b7247b237dc59d012a1bea97ac4e90bfa1ce2979c42d0b1a140436686249aff49cc08584511afd4bc621685048323161c0c882888e8f09d42fc8746a5df13641f1509b8bfe426a824c455097e12aa722c5d70c491abe32c8ed88393072472246918d221abc82452ed80ea02ba975c22723354ba607c812ea5cf0e5401c804301a638e2972cc81193a119c5d94fbd8746167404a83bf06fe3ef27afc14101d23d7a971c0d904e138167028e92a5c3077c13052df84fe080c17b92dda35a05aa34cc0a91ffa082417b4675803a019408d41678c3a3b6c2298674801b003434c81669ea7080c7a952db88a613b46e352d9a3c63964749506182c2138c83052d78e5a1b4a94ac0e72259497692e8e689f4f1b3c3318fa71c4d48fe2f4929486830e0c1a051f98b4248fa89ac20723f102d606380b49f57031489a412d80ae04b27cec5f51f3935562fa8d549de7165c7d54d8b9b1601c4021841c9cd700fc7794d3b8b2e3eac0cd8e6a8e9315cc328455f88a23e44312855f0ac21d2438a8d3aa5ab109c1f452d38ca2365432a52d189c205847cf52cf8b3e49d2966c5b3085a172a965c5af0b95402607390089e373c6c31352c99cb21892963c32906a94b163439022a58710b42e752c1886a163c2e752bf8902120c1a692be9c6309ec30f84e508a238c2506c42d086a2832959c395090d3ba677486468da34acc27886d0a57f046403851fd83f247f295ec337090d474e2d391d2a57717147d14f5f9ebe044295cc1611ef54ade2e2825aa56b0dac25852b38b7213c4323528584f60c4c94252b183f2096a339c5bf0a79089610a82250b0d142e49d8fad128d09f6285827d0ce54abe26b92109e4b400c792456588a21592956c5c51f414aae0b089829feb18ac16b45659fea157c2b28f24a39f16c48e74fc384f63f0a954c58d0c494a9e0f58db0a54b09fc15780f120ed4a1e2838f811d25441e1b483349f9f3f3c3ae509d83ea42727c8c75d0eae1d247058f90826b03e409a42df82c2441c16f4e319c624a1c3b585650e913f0e0fa8fc31c520b5a7fac6190e8e1d243b4875d1fe91cd639a84471cf53e6617e8f98a54746b40b852878c3a18fc3b592870ed115c60fa85910ae11ade35b8eae8e53358c39452a18ca6195494fc5c109ed4a762bf823aa5371d74383846a9feb3fd431250979a6e358c84b529989de25ea765cecb1d154a5e6e18f9ea52b14346d682a8a52706342f652918c821ad2947c039006a33b2946c29b0bd94a2e1b58d64a51313c47454d459a8a4902943c7491bd63e422f2c61b0bc94a1680191de8e9f13bc3a748df8b62163479248d991be3a4c46c5283a506250a368c4471b8d176e36885da8bcb15b42f287491c5a176e3b590968adb15b42ed5283861e264a940c993130613c44b2527f8b86385a702ce05063d49be93782f885d70bac2c3527d87560f9a93dc5c31f420bfc71a927882e746b40b9521185fa468481782fd04fe18ec2bc9210a4f30c5c69e52778b7614ea7d0c5a71cde3e821adc39506b51c8e3968722a4eb00e401b8528a4e7138c7454d878a863eb2631c4511b0d2cf659e8c650776318a938d15301513a1630c830d04f63a123adc27b0be21d6a937c1fd061115c62b882dc8eb7113c3ad526d85f20bd4935c27f061149a62d083e68683145c1a0526782ea2d1a932c5c5084142161629084a4c7180c2975261936e15144dd525f8a86407292ece291dcd1d6e302875aa4b70b141485259832a083a92bcd631c1611440b082daa4ab011c02485408d63161411c41bb83761ac4349525382b21332928c3a3077d493e13f8fbea10b3b9c7029084a49b0c6c639524b8b42148a924cdb902411cbe3978ffa9cdb00940138e6c874310ac1d052478c3e09ec73486051ad1490e2cb867d0d72490c108833701220f92922c4671931490e2cb8518a4830c347bd472f8e5e147291fc027069247c216dc4d10ade0b6a91cc5b3247148f61ab83e4a213382c6b19108a477007408e52398856172a843d087210148de0b0898ca46b16ec29e5233a10e389a918c421242f15dc2c2823ca3b307e48ec9216a45b09945b151d98b5207e42868f5d035a476290bc50d0b463d7490b922ca45f099419043b98772173a916cf5d1f0e0e5c1a9500787560fa22f0d0070cd505ce11f81728ae317842b8522b86560ed2914c2b7185d489e0a79018a44b07f413f82fb05ed3d0617d8f40a4470c5c910c20305e90f7e1e583df0b0d3efe18b8fbea43f114490ec3a309a1486e8a980a6a38f39348e35219a24e01fc11e52178656161a90ac0d90155484e2b9857d07c5)) (q (ReplayFast.packedGroup 6 0x17bc28789e526c6279a576cb3d1cde2b7c2868513264223ac4d38aff0c62278c5658ae90336270417e8aec95ff2cf4475850d13c603742f48513161227a473789a726420aa457f4b098a86143c4f2850d13c617bc96c81951612098c4f385af1ffd2cf628788eb13ca14344f18b3d1b5715144f34b3d91d62cf452d89e8967b188432d4b098a1a278c06e85830bd215d411b82a9134e2bfe73289c095fb16042ba90bb07ce45840524af981ba2bde286850f26aa18424dbc50f0a26077c0e248eb936e23aa57ac4d9156d2bce9b7861495e303448924adb858a2aa2566c0350a26144404280f1005129ae172830494b348dc45149b794d62b6c17e8e6f01ba17a4286850f0a262bc452c81c51aea2b340378067055a18549b78ea315762a9c43f935304ca26da52cc57b0b062962578c2fd1cde03742f4935d055a2b7c1318e6f01ba143430a936f21722bc45b1887f136d2bc6286887f14112bb6131857b0b062b3452c4ae181ba184256dca6b15b6037457980dd0c622bc256fd36524012b6e162891e959b143c2898ac383c60712535c17f155529762d785cc94b30c6412c49d1955243e455249cf858a066c56149bb88a618147c0472f80da01bc16940dd94d6037484085e70a1a14445668e6f0e5e0e2c8668dab06aa396c84f89cf1376182c5518abb09062744534926104ca07ac55349cf8a1a4334288838b15bd1cbe56680dd143242042f3850d0a2229746d5919d06aa396c84f872f15162b6c4ddc15305a6019c6bb472f81ba143473783370a1e279452c89bb0b2e2b844e785f703361cba570c0dd233a14342888adf86aa427c72d8dab0bce2b6e151860b090529765668e6f01ba2864840850f00d201bc1c982711aee2a2c8998a5c95172a2c5584acd81ba2b3487f865b16392b36840865b0c1d2b16286851121f52a2e552852d1575285e50b8b2294d729ac87482a115f129ae0f385130a1a06c4737865a94d3053c8b84a198a1e144c8654a1795b614b458440dd8a26143406e81e7036239bc475c65b1c3d1d560f591fa81bb1d5432d875514d628644758a690a1a39bc84f926104ca2b1457a8adf0a2e07ac13880e1242a285c06e8b3c94d71d544758a690c1643cc32d8e6f24c209945358adf03d609c406e8aaa94d739bc4de935903d609c406e9103150129a63aa865b2102296e57b86311635286650c8a458c62196a50cc5e70c1612024dec2a321ed23ae3aa90810a1a196c737860b11d626f45228acd15fa2c5c4e88467059e0b44545917115ed26f62868a5b15f642042868a5b10fe1d5432d86310eaa196c73789bd0a1a296c6bb80dd01ae2b145358ae091d739bc4de850d14b6179c24084850c62134c50c88eb012a29a4891887e959f2c8c57f8517159d1d563aa90810c1e055c9b6487fa2222aea3aad0810af6160c28685750a1e14445918aff159e2bb428b887f14b629642e482650c1e2c4c4db81571c961d546cc8adb04b614b48898b08a6b34da457349d194b64d644e850818c122af487180691aed1ca6779872921014e0606c937fa2c235e29bec50d0a264d6a535c51714d54dee85a8354a6f32984553820d15454dde0d882a104753a267448a80a6eb0cdc2424ae19582145c570537387a60d529b8c50f0a2212841b8536f88fa4d829b6cdbb157929ae1068a6a9cef39dc7495111a2222a8a9b5c39d07d94b269648518851f09dc14753699506119c5705117a22e2c6a53acacf15da083453a5367830a2a9a9b2c50d0a1e4d3e034934ea6c716bc85446a5859a1a947f353158a1e144498a52618a1a143c9305361872a46729afc5c915d94d76286851304424d6e0f281b0a233446458d5133957644cc5535359833626f257dcacb0a2e2bea9abc5810bce14342ba851107260e541f4848306b14d56309839d1c49447e07b911ea6a7143452d85e91546145c557919d08fa0ab487089d0a6a30e742ad534f80ce156a9a6c39908914d2e26c8ca29c7b0e6471e5349985a2d341068c4e9487271c52189af148a480c520526fa4de0bca9a3c26518913b961c18ee4a68b168c2a88524a68731cc3188c609f9f3f3c3125341897e183a99fc4bf08aa053c0a4868f095a396c1b48dbea6674ccc61d517185460b4a68ec57322e12e366948b8d07e6347299ecb8707ee34625c8cd2d1a420fcc5c8533b8b820eac212533980aa016c22553379bd6198c75485d71da91c4621a87111db54cd62dd9254a66732942968c889ccf17fc1888e66a663011402484b09bf721242f88dfa907f20fc41e80289bf720cc6fd8880980712342488c02a31701248c5532f87560d1c883532d861e42028dec0530cde1be434091bd06c54cae2d382ff0c7549961d59264a6530e341b8532784c6095a227c44f0bfa179269fc4511a7d18ae31582dca64b036c35e4f9d9e1239647ce50b78bde477a7a4c313216d16562ca8f48a6471c643b7871b1c5a0c3c6e2532183d206c2913c285040e0be28e8d153014944561a584869fb30e948e84f9b824244547ec4ce1858a3382775c2fb244a09fc7cd8eeb1a9a489a98fc07f0051475e2f185dd0bae3c9618790031e4a475c312531d806e00d41564a2f945228ba98dc2a923960aba6bec1fd05f635f298cc03f03914c5e651864d193d4c561c8836ea627164c76553118b0a0f8a987c6cd1d254c3610980c9041d) (ReplayFast.packedGroup 6 0x36fc056857b0b0210842538a8d0f0222e61ee8ab68f030edc23085810aea29841f4919308fe19e49628a80867f14342888ab107162c0a0bdc0b5015a22ac2bd85810a1a143c1ae88bf160e0cfc0bd841f162222ec57f88b88cff04e494a433f86ba0e5c19f80c3018a19fc0a38a3914c90cfe2868511072e0d541db835d067e19e48c9817b0cff1434288839706aa02b42bd8581083e29bc1ee8a230f0245240f68a9a867f0d740568b09067e01d454d817b958a037c0bd433f815a0d74584850d0a220e5c1aa83b7007602cc33f867701322a6c0a386870a2214348c18461072e143c2ad8efb038e07a45338a63005e46d419f8a5f26de29c254dc50d0a220e5c1aa857b0b02160c20f8a6f07ba1e045118a9b22912c261cb8a38867f0dec19f4b078a1a144455983931607051c1aa8a61076e403245fc35d016a02b42bd8581084e107c0bf88ab156e143428888b91606150c1cb8e5b153222fa581c50f1176143445c8abb15ff151445e4aed8bce1434288835906aa0e542414a9d8c9a13ea54dc1e304b505ee511817a816b22ac05a817f15362adc0a38ab3018e00ec286851121fe2bac1ee8ab50e1e2a041aa8db502822aec0168069155602ac105822d044e2a9c611913304d52a6e286851114c23a249b78ab7155611fc4de91830c292a26591935f1625288e01c85e70a1a1444036806b00ae01940aa919d14460d52513cd570e75288e95f85e7069a120c0a691650235151e6bb8614828f1434288839326e502d657685471612051c4f2850f115615ec2c080ad00fe44842108dbf15fe02d4510cb19160a124c54d40b595122c645868a9b0e761a4c34180b4828f22ac2c085e70a1a15d4288814726ae46741aa848320e60fa250eca1d1455051e05688ab0af616042878ac5084236fc0a386978d2e2c3c1f98b06828f22ac87f850f1b7e179c2548147091a14345108a23143e289c2a28a24944f22ac87f85e70a1e36fc254850d14422b142888a9d072e396c5138a998bde2a6254ecb1f162213fc58b4a998b264b22246ca9d153212342478a9495332c0c2498a98828f051c7d84b098a8e02b4455857b0b02179c2878ab915c210845598dbf07ea2ac455b90ff156a4474254848d143d2bfe286851100fe0f747b7917c93cb011407b89e495c32b1455b454795da22ac2f3854707262b148ce848320e62ada2a3c17f0a8d28e6286850f1c49151e455854721fe2ada2a3cab3018e2bb454080ad115615ec2c085e70a1a143c2888ab50282151c1f7841f071633ec86683550916129c85a8a8d14c2039c03a8ff70165151e5598ab515da2b8445585e70a1e36fc55883f30a8e279407b84ad151a1244511870f1516286430a470f8bce1434288839726f6460a2a3c50f115636fc5588ab515da14342888aab156e2bfc8ce835508c20edc559838515020504063802d0a8e2a04016850d0a1e38942ad8efb03c607a45528aa321c24de498c454795660fcc1c280c700762aec2a3913326ba2a8c0ea80530e1e12ec51bc48b09ed151e286850f146e28e42a38e4095ff2bfc1a68abd160318c426c4aff957a2be631884da95db22ac0788aed08fe2be457f8ab695c32acc55a80ad0af61604022804915c22a3420f8e5515612bfe0788aed08fe160428685750a22053457f83551af60fa257fc14d1ed92be60788aed08fe45e455b4aeda33a01b408e469787ea0fdc58044bd82521a5c38784bc95c3179c56fc045009212b256dc0431f1d2b4e0778de0959b48ec6bc4aaf88f626f2549c28b219d29761eb91c494b73ddc0c24a0981b60f5c0558e6f09b527a60218acc93cf143c288932893cb144c2888033263d278e03b80c9012d273e0ec9036938703446bb49c181a607ac13849ab807e073c33549a78bd24d741559000915705fc55740a580fa029234dc57b04b3160c13089b704b905e63728df681bb096434d80dd0a1e144c0bc81c500ce01ac0c18adb123d05e60bc830b0af6160c13088ab04b21a6c06e85e911d61f2c48f82f9058a447c54982bb15a522ae2bd85830ecf010c023826084b31d9c0bc830b0af6160c28788ab1aea096432d8af891571a6c0bc830b11563d0447548ab81ba17a415682a90ece05e4185857b0b0622ac02389b704ba2b3417c8306915703742f482ad05521d9c0bc830b0af6160c12c8261008622aa475c30d12991d9e737876711d6269c17e894c934f247c2898e6f0a1a06d434d80dd134e273c48349a78a1a2662475c69b02f20c2c06e85830bd2143428982f1141226ac47581b5139e270a475c57b0b0617a491f82a926fa09623b3c179061a1a6e34d87670cb522ae5668e61060d1a6e57c869a8ecf1a6c7378adf0ece296c59147678a1e27942868dab13c51a6e2bd850f02f2144c185858304b20714035806726ce03740bc850f0af60c2c2c182590a2607140358067063644a20bcc0dd02f22af434d861326ca3a8a34dcae102f3143c47589e50a1a278c59e854315da27a42c98e930ebe1cb40bc826314ba279a0bcc767020623ac45585830aea14344f18aed13d22cf42a18e930ebe19f48f18195134e08e404887610d3605e23b3c8eb1156160c2ba850d13c62bb44f48b3d0a863a4c3af867d23c606544d3823901221d8c33387610d3603742f4876713820c7c1468178934f143447589e315da27a459e8543134e)))) (q (q (ReplayFast.packedGroup 6 0x1eac3d78453006e3b6470887950f7e19643cd87b50f8a1384742858d0bde18a43dc87571a96382c75a87a090bf17ac24348559f420c0a356c5eb0909003e00786ac8fff434426647a78be21634765400f8f4e017c02e8011001e1ebc0c2877502d6215426c86591be23b643f284df1f3e1c6c71687fe90ab00d4019870e8fff1e6c92087948fcb05843cd4781806a00e4385470f975a499c60a470b98fa49145d646f7830a2eb236dcea519411ade1f583e50d670eac22446ad80be0174030806322d11aa617e8e868d4f207c96788268d47203c96788168cef0bfc1a0465d85f63a1a311c85309de217a2a7c36f0961151e3f784f10fe514de3ff87f509ca1fca233c6b71de5101697b875e871b1634311434183f2169c895420d808e010c2c2857d04c1067e3d284f10f65026e064820d033e1aa435186db0cf20d04004809a87170c94029915b0df2118480d8360837f078c1c885370ab506f61c592c6825703541c69188816b418c353810c814b11c42f6409384323cea026c4f12625012e026804b151a030405a404d80962a340608ea300962a3406085468097012c0608ea301820134878804a809f39bc26c404d809603046bb404b809a024c0958a9f01d6029454f804d0066030405683370a1a144c0288a77018a01e45538fe5069a2a8c43f89b7009601244f3838d094e38e44e8892e809702b455883250096013c0188aa51516061c32e86ad037904ae02681bf02562aca0dfc04d018e033453b8aa700a227a4385412ba02a2ada052c04d003a409455b40939566031c0668a77154e029455540518066144c2888ada809b1014064854f08ce129c4f3804d15c62a440648ae709222a9c06091250192030c53c80c1015a0cdc2f3848515064d64461817501262a8437883ef1dbd013620280c3018219dc02689b71aee2a3453b87811549013633b84050186030402682491aee29da026c67708ce0d342a784a713ce0134028804f018202b43598d77156a2a945458ab1064a12441b2812b0dee002c0df46b38cee03046bb8a8c8cef119c1a6854f0c29129e2f384a70959119e2a784050192030c06580c1015a0cdc2f385e915662a5c53d8ae51616092456a8d7715de0adc0c1814d090a2a1c4d382ad08ce2b2414689be8a9f10142a780cb1566032485c8ae48a9f03047518399080a032406180c114ee2a9c2a7866d881211222a7c359069a09245458abb1562010c5468399018202b419b85e70a1a143c55c84b10926294442a91111c7207944d381511c79129e1c6910c880b05fc5304359880a143c2889186869b0e6c51c41bb864a0d82093c1bb024d07260e381d903b607540e48adc84d7181c55e41dd86fa19c20e4c5830a1a15d42898ac126ee43a2074c0e9225903be0228ad2815b05fc05640b5a1b20612056c0b5015a22ac53b80ef072e28e43048ae1115602b453b81dd0a1a03bc1cb850f0ab62aa455381d715660334540813f005a1444286918308c20e5c1aa8043007216042ba851303c607a45528aa321c200fc0e48ab521fe0fa403e802901ca0444344868b0ce23bc46d382b726e22a320e4c03f154e0334540802d09660e1438784a703910776288850d01de153c8c140ef95c22aec0ee8aa303aa00bc02180390a1e144c559838704d64dbc55a834d154e22fc06683590d46470c54680ef1bc201f49bc90cb154a2a4c7f3435993d22a7c33c8ab70a1a144423f8aeb06b229841db807722790d36135851115660d340658a610a1a2bac55b434d83ba2a8c1248aa5030e034c135936f156a2aec559838703aa00bc02180390a2614441a68a6100fa00a40778a8d027a1f921a6caa5007e2aec559838715460754017850d0a220d3433686b3114e2aa433b8091154a2aec0ea85810a1a15d41f4847f219a051454590111519229e55d838715460754552803f005e0d3433686b3030e07ac6d8838b20a62ac21a6d36f156a050c09e8aa9151a07ac6d888a7069a0512453c50d0a2219de1ac854f88fe2ada135cabb15660e1c540854f14c2032c1358677027e050455492e7156919de0ee8aa304922a940c3803f1576075401780390a1a144433586770d0a22e454f9177114e405a45cc249154a010c88f8a8d0fcb39ac3c0c2bb04962ab2135cab30a9e29840658a8115760e1c0ee8aa303aa00bc02180390b0615d4553913326f208e43f28781223e2a3409c826a914f11841db83588f03298474488a68e17179c2f4810125d62aaa2a7c8b922d9077655d80430b0215d4570870b1552076c3c088bb1502269c576802d027e0fa406788bf156a4d841ca8ab3154e03348998abb070e00e428784bf098e33ec0388ab103ba0104545854e917f12cc30a48bb8e162bca3c0c70b21fe1852385d0e905422aaa05ac0b5157912ee0f78db0894f1434289820b26424de205ac8ab094e12ec1cb80b48977183c253c1551c8643fc9b78aed0b0215d481e83e8828f38e430840b5a1c6184a056c8ab016a02b40bf8146821f0adc087437b8272402219fc3ef09d64a020bdc3ef09d628aa0a3c50f07de36fc286851115620fcc1fb8ab315720e4c5628147233a0d545308461076e464c33c86870e1605ec9b78ab506f63e245468491027a12ea0bdc4610bce2a042419023151a127c27b40ad816a22ac0bd817f15620cfc286851107160d54866850f19f6) (q (ReplayFast.packedGroup 6 0xeac396804d0b62173a026c6230bea003c431804d107916ae04a8623006a00e419e8bc50b561fec08587868b57188c0bc8f090eae34dc01a8039012a0cf45e28f9d001e017c03091ef05a61fa41468ce48a8f003c2a3883320661d5c69b91ef100516762d885cc8a8f188c2fa800f006600e43e887ed0b520fac1d587f30a8e4c4c3f74179871a0254311805f00ba00dc01c81790fa21ff42d38635030a3a9465086070f0105e604a81791106205c31185f50a0e003c2ff831104ea374c223c76923ea219a0bcc62300be017401a803902f2111c2d386350c0e18240c28ced058a1dfc0858bac888f05e41c6862300be018416987d3058a4a3c3038cf282f305e42df850f071a0254311846100be01740198011002600e403080630a760b4c30a84c909323eb42f6844905120f9416a86770f6a1f4c3eb87dd058a0cf421a8ce282f3025428a862300be017401a806100c6156c0bc87f90f0a042c37b4179871a003c0198037088e1f443fe81f90b4e19dc11c87eb04c60c3c0bc4447888e003c2fd8623012a17d401a859d1106209c2c58545061e09dc2f285db0dda14642328bca8b3b003c2da838d012a017c019803700c20b4c2ce85450fc620540fc85a7114e08e22cec0351796188c0858cf1058a1dfa223c38d012a017c03082d505a6167433b87b5088e1f4a2cec883102e111e2a282c519e10e361c680950336111c31185f50a0e003c30d805f006a00dc01c806105a620542ff82c50d8a2ed42328cb08a6f34dc35f44478416003c31e805d006e01841328271195e32ac5228cac871b082c04a800f0c7a017c02e8033006e01841c687fd04e21fec13284470fda169429b85ab0b3a06149a445ab80ba00cc01c806307ca0fac3d08cd48b3b017c02e8631030a310a223c7fb0c46017401c8063076e0cf43fa844b086a33421c6c0950ff6188c2fa8ee70eae34dc00791ef0fd10256311800f006e00e404a87f7259e149c35b87fd0ff6150c3e885f10b6242a204ac00f006600dc04a838d0fbe21ec0fc85b1088e21f42d3823904c645044074447801e1efc819438d8c4617e4007803700724b3c29385510d6e1f943f087e71d1a0e3204ac00f0b560254967888323c2205a04ac5ab10fa003c223873f0d9e4cb440f8deb04161f642ce88310c46017c02e8035006606143c1810b012a2cb22cec5a51055111e2d5820b0c46003c02f805d00c2018c3e2887d0fe21674418886110d613943e5881f0fb220ac38c876f1c3621dc6cf8839088e17fc407482b80be018c030805d10c2188c435800f09ca11441058033006e00e49398f9f099620e40ac839f0b8a38841f5858704e218c453a47cb801e188c2fc8e31101d16762d587c50b3a1f2a3f8c5890b4a20c43e5c00f10f616c413285cf086a21aa3e2c00f006e00e496785271106150c3dc45ab806e00e46a4875f0e661cb42d585318a52168429845ab801e21ec8f0880e8a6315e42b986210416188c230800f00ba00dc01c806104e216ac29385510a861ee46fd8881061639cc29847b98b62378a3d0c3fd08911ade01b80391eb5188e007805f00ba00d401c806100c61e843dc868f0f961fc4967885310c2188c35b883108a6003c3e28ea88f9700e401a868f001e00dc40788091a961f2a3f8c7b90f421fc4415887a905b1d5c0c0482b801e00e401a868f006e149c6a5855110ae20cc44085b50f5e218a3f8c03700721fc4415887d1eb61f9a415c00f10331634403cfdd23dd1fc600787f123de1da433181808fe316442d885ff006e00e443e8527062241b23f2c037007221ec29485a30fc519fe01e867e8fb3004c01c8579040647c440f47b98f42003c01b8039100e211c42485270a52150c2d187d90b62378c6eb91ee8f431f943dc87a1001e00e401a868f10123a4c40b86b70f97200c40583a323da16c440a47a1807200d4347800f0f42213c74988730d6e20b4426885b0746114c26587c58e321dbc7ab47a1801e00e401a868f109a1f2c3b4876f1bd6199474987c50d6e1fc401c80350f42121425985028f43113475487a08fe31adc4158505086a218a3e5c00f007200d4347884d10dd1ee600788070f96201c3f2876b0ed21b0436787b90fb222ac3f888188f731ee497c884a8f7339a43dc819b04ea17dc7fc48ab8cee3a4c42547f1801e00cc01b8e690fb207e442485b10b1642dc42583410b4e0c0411c87f1114f098c8a0486f9eae003a3f2c7e5001e229c2ff8039006a1a3c3ab8d3710de16c4426863e90df003c2ff87571a6e215c43784e911712136455884f09ca213245cc3110c8522ae27484ef10b5229e01c80350d1e1d5c69b800f101220542d88e7b10151f963ab8d37001e201c3e5c5ff10920c446e947b98fe220643dc8e868f7f1d5c69b91ef101d1ee63f882fd10311ed641186770fc51ebe1d191ec8d6f0174019803900c6134c2d286b68d671acc1f541678a0e393a007c00f02ce1f2a3d5cdff1db51e6e2168dff25b51e3e2c485930b1a49d443d478988a642223bac58d2111059e3df84df0f5e00e401a868f0f561ed43ba87c5259e19643dc8df11d8e141c3ca879b0f4209ec3028edb02ce1c6c2fb8e2d0f1e39a48e987888eeb00dc01c877503023a4c3c48f5b0f711dd6229803500721d5c3b08e0b0cca13340ac87750fca140c7df84b30d591efe01c80350d1e) (ReplayFast.packedGroup 6 0x3c93d4815801e469a408c00f2355203e0078e38901b003c6b6480b801e41c2404c00f1e7d20160078f3c9007003c7ea4801801e3e4a3fec00f1fd11fee0078fb88ff3003c75e47f7801e37923fac00f1d7d1fce0078ec08fe3003c75d4333801e0cca3f7c00f1c691fb60078df88fd7003c6f447e9801e37f23f3c00f1bc11f960078d988053003c0144071801e01c23f1c37707151f8611d81ff03fa05a23efc5e7257a02b23eec00f073238ba3edc4e1215d11a62fa84688abf18642af47d98c3a34fa3ebc15120711f562f88eca8fa717c485647b58bde1ed23e8c39b16290cfe31e833e8f9f0c44475440f8b8a103a3c7c5f90f1d06ee1bb81ba817b0ecc05e47cb88b6441a3e2c45b265d1efe06192ec8ae3187c2b847b58c324a1a3d0c61d1f211e568ce8d9c8f1f09dc7e547878b2242523c2d24d18910e861888dd080c700c48ad4009861a4ae2001c58f074100061dd80030cf20264000800900c511ce290832d08e6460a3c1c13901ce124c1b0911a8f03198c36782771f1a158c16b477f85fe46823bdc00f06a211646fe8de901420faa3a7c5fd1e491ca62d28d9e833f196c6534183808601240cf841d09f21ca43a787a300ae01543e18183086a32423a7c729033e1f3c417887110ba010c024841d09be16c42e291b9041a0c2c92a886d0bf63ba435b88448e53067c02480430def0eac8dc46b788aa1ada379c455097e120a376c5730aee107a36ecb4719220eec63e46d785fa468235bc049008a12fc256468389222e220cfc4fb033e1a0a354cbf907e62ff2353c05700aa060a0cfc05700aa060c0cf8c9e8d4701240218c9316ee0fcc644468389f621d4434884309c601240218b8c8cef291c8488d548cbb054481d4187843608bc20c40b5830e02d220cc4190822161a311c30706120ba415645df893e3de22eec0d50891176e1f7833f2502138c4c645ab801e44c22cbc2710416402a052c151014a40e21b0c6830de602cc004836086870c941bb83428adb00ac06186608acb115472e4547801e34d46b64531805a00ac596451982a211c481c428f810a1d42109c45902d503a60fa8277033617dc2cb875f0eba1d5c33e86b90d82358c6a1820f261a084c147829305ba0e0c0eb8175027e03a2233c5f703ea119c69d831b0e5113460078e351c2d1196010802502e1113e7f38e3f1f55111e06280c916510e362d481ff014208e20a4c14925d10d060178fc485bf04f409440bd840a02f40474179886a10ac4f941678daa38b438c876309a2051e2b08628821b003c0388e3903da1842084c00f01c235b40a3409ba5721b5c90e409582ea0432031c03107760dfc78340618ae615fc11e405d8b0a0f9a026c42d06be346201cc3bb013500de31a85a7060500ce2fe84e91e59004e13a816680233704954400f8c46003c01c801100263d7432e8033006e205c441887d104e17fc8f785070bea09ec22340378022004c32e8623001e17c43c780371046477c40a403780260044007865d1d22188c98387571c1634dc6b191ef1ba620042ee85df0efe0b7c40540338026004418083408027004c0088623001e00cc2fa85f10d4600dc35386a904fe220c98e82c300bd00de00786a3062242746e885b10e7a1f1443d40338022003c02e827f1d220174026801300ba09cc008827f0066018c01b8061259e188c00785ff213a47bc40f87690a0e47d440d40638022003c031909d10290136008800f0b62018c026881480c709fc411404d801e17fc2d882730c4601342f240618066003c40b8827213a16c4441405d801e004c008931d058600cc01b805f00ba220a02fc31104ca38ec8f7405d80224c741618033006e1aa400783110bfe017c2b6805c80bf188c007881b103a1144272831f0b721b7202ec00f0bfe188c0fa909d1ad216c4026c45110c500de0088623001e205c35488010efe202c406803588a205842729323099900ce019800f10160c448e7886280673b9c3af87330e5a00d40078033101e0c448e7887a806b00dc01c85308067188c77387571c16003c944874f0ebe1cb40198809100a205484c87b91b0e2042019c623001e3b9c3b18667002217fc188856504e63f1c98e40138c46003c3e9831100261f9c2f891cf0fc5004e00886a90faa1f4c3ed827b0c464b3c3ef85f5001e0c442ff84510bc90046311800f012a141c2fa838d00221f443e985ff04ea1f6c8fa876923de1f8a008c1f902f201341c68623012a17d4007805f006600dc03082d3002600443b6876b0ed21dc433e86c10d8e199c01a88170b4e19dc11c880104c60c3c19040358d9e003c02f805d00c2018c18880350ffa19dc3bd87eb25721fca01ac00f0bfe162c2d886230bea141c30d8033006e00e413a82c51cce1d1c1488465021232c428c8b530a9203248a040138c4600d43fd8883102a0b141a087870c62042c5e0401183f2188c007803500660044009803723de205c3f48e6f0b4e19dc1a0877f04720a24400863102160c3c13b8bc31bee113c1268247102220242a085ed0932184a0bcc623012a17d40078e930eae34dc0bc91ef0f2905e6311800f0ff620542ff831104ea1594431404d871a05e4007804d0fa21f8c81987571a6e47bc3e9404d812a05e42c9838d0c4617d40078033006e00e40fc85ab0a8e16a41f2862504720fac213875f04c6))) (q (q (ReplayFast.packedGroup 6 0x17b25afc1c71b22072a5aecb9d0b922ec228bc42715c6172458f4345805e145c1c1834496b715b4726916e9617368c58541918bda49fc0c84b53808200fc5f64b51807e00ec5af4b3783aa309259accb303aa33c2599c1d303b632e24d5c1d303b630aa365d00103ca4a4c8bf468b807a2d42166c04703be01c20e6cfc91669044e569802d02261a2c34286cb059a032c0e642cd96662cec1668b368d93109c6d1838706f24564645434198a20a3461341cd8cfe2b8c4d58bd2818f031c5c98b9f17622e645cd81cd02760e1c1a086c90599031e0638b589417109c5918be31942282c62c4829886a10b44144b5180762d720e7cb9d185e31340e78b1e9593368c0e68ac90cd52b4e09f813917ad2b265698ac8969f04ec0004a2b808628aa59ec0c11646010c0384b2f9b4a49da427c487109e46bc0384b2d8ca613e2595cd9523610b3615b82cc94170e1c0ed867e887307940f582b0885f10f421c842f14152ca659c80cb188d2c963f68d6481872db40618b3896472c945914b27886a10b44a74b258196031c5924b23968a030c5b94b1f988e31345ea83870cfd2c5e8a3881f267611222e9c043019e01c22e8cff11fda2e022aec5d30aba1742194c397065206f42a8836e80ef01dc7e046b38d66112a550c44b08020ff402a8aa0962b02ec0714b1190a6398c76d4b0f818a2dca585c67f17bd2c260668c94960f03140648b2496070df433f436d9e3e0db4198848695ff00ec57f86811c9a19bc2b6803116612bfe7f7916f16552bce0a0813917c12bbe28985750bd2470415641dd80820772576c0d5150d2bae02c81b095cf439c87a839909092b9630a84c7097e04c2571cbb10cfe2f9a570c4e909c2235a56ec0311e0d292e1bf8a4a95b715d42c083e695ab0a74052429f853e17b20e6c03f00762daa0e5c1cd15aa07640e58cc095ab073465d81cf199107360e681db03ae32f2569c1cf03b630c2564cc3d039a3172562cc39039a31621f9c03b07e60de48de48ad87aa215a454c4510ced229645288ad0cd222a23c1ce7917411a961fb878287172cdc5968b3316762cd409c82b7039a0a343524069818201940348b37164a2d245a1853116722cb45998b41007e0ddc1fb81cb02720e2a560c07700ea2d9255dcd671d452a9e5938b5b02ea2d9a1f8c37907e21e0a33dcb51177605d460e40978cf6025a551c5a704e10eee6958b570776344a550c33510210fd65c883f507e22e1254dc5c30ca52a5e2168dfe919313944644a938cb2474a334c1f51cd219a43c34a91868e00a2543c39308952a0e30885570ab201c253dca79061a222a53cc27f111916ae3f58dd482a7054c06f85aa904707e428685a30b0d13462f484d08dd703c47e946e78086208a1b1c3250dce1bac820836294eb0794110827094e3062c0d744bd81d60e1425e4a6f8b0215ec20f4a6788ea1362045c085011609720aac15509911d3e13b85f30e9d191e2dc87570c8d29962df920c8513007c144418f831e071219fcec3067e0dc2531c5750c69297e0b0894894ab29644a64a5180da046c42748cb919613bc46948a79d8e229a51cc4350df528be0ba8ba29457034c0384a29856a1a32511cc2116d22f4460282b70d19287644c92ab128523ae45d88eb132527be19b908d015a39b24f6c3ab0b7a107a144c01d051127ae02381e300e111ae13b845102c2442423549d1a1aa423a4dfcd51252d06360c681b4936f3eec31c48eba532260a461c435085222f2458c8dd116210ac45b48bf8bea146a0bcc17913de281a0bcc17913da10b44f548bb917626342708980917713a427289788f7f2e1c3df8b54917315e42b98766915700c4017802b169d229e2868f05114e135a15ec5ff0579229e782859f0c2611b423c85ed23e206342944883897e135a440ca2b09d613a44b0487d945221f219fc025004e0a22037c33f09ca258a035c06f00d6132243eca1d145e2952417c6cf1bd605848ea84cd0ade20ba43dc27f05fa356243bc5610bae132a43ac4351d7121ce2fc8d7e90e30a040d8486f84fe0bf469e486d9a8a47ba435c27705ad21a621a86cd8a0a1b3431448678bda120419b80ac8f3713b43cd48638cb23b22430d19f1e91217698d806b03ce40e4155485b80ca0b4a1dcc5b103ea099418786411096401439e83b890af01b47b441ef83d207bc15648538b1e10d4965401180224bd2427d2b30905213615190ce8f1f454c8c744bd827a12f23a3c0cb22ed1c961888e811ead1c168ba81308d2314342f646778e0a139479346478c52189c2ae85d50e2515c633b8f2b18c5049e38b871b1c5a15c2057c1db2615001e2d18524800b072c3488681015e001400381268c3717fc382871909ca186c22884cb0ace15ac32387470ed11c163b786bf89ca4a5c392893285b3178c16c446b8e0a1afc2fc810b0f1e3b3c235484b83ea16c4132929123ed21266ab916e908f140439185ca908b038472f834f0891008e08d8023035d20f62d085871baa08248fc8028907300ac0178031005a2ee459783dd176d20ce2c68fdd25e91b4618886d08a43148461648318586185a417c5e305b920ae3148dc325b5209e2d181fd05f648940d68eeb243114762c98e931cb200bc01885ef0a3903be09e81411729003e00780ee9047003c71e481f801e462a40ec00f1b15206e0078f98902f) (ReplayFast.packedGroup 6 0x3e92000c60b00d205fc26387df030e170432b80fb0cb2131430383ef08c20ed4000912f044208a410b824b1462161c591915d036a2d2c0e689ab166d00060c384c50fbe181c32c80690b82195c1da860b000201240de885f090e3b0c22c915703120ab410dce11060907365948ad30d163a545e78c7d07062bfc338866f01ce1a24340811122de07320c4c22f043606244014001830e13143ef86070cb201a42e08657098e03ec305817f071600043588465a0ca4c02000c7df076a1704117821b17be28c41ff915d184600021dacf8717160c142378b028717181c93b8069030e170432c84c5083a10948db8751228e1ac402a838b22ba121c3f4818917450e2e3ef8f87171606944588305050e40aa1aad0eb14dd063e1d59054830f01a41aa90c9031e061c263860b098a181c326817f180a455c6508c1917c62e24639436d911e10d444c435580d205fc2e0864d098a182c32c8187031e31a43ef82210452085c2c383b30756457442f8487055a084c56a418f80d219342e0818f08123e8a0c7c60b0c9a181c0bf8bba830f181c2d18525171601a47c3864d02fe0db42d185250a1a31a42e081871f4501a61c5818f0c9a19241aa838b0c0e2dac0c7864d0716181c0348ed30886182c638418f82fe0e2c303806917163c7c93b8ed30886001c0d5850d205611bc23e8f870c160ed405f818f08c90ed61da8c68885f22bc63243b58c0e3b4c221850d0cb2182c1828b0305d210bc61290a519a50e2e30380691f0e2e2c85c800706db2c2463443559d4603447d1406989ee01a20e5c0a10146466206bc2ad15a901a61c584c7098a01a423e836d03963a8c06b83550b2e15d42c18753071b0a9c11c436d888641342d4835507d616042cb41cb8716072c3038bbc86ab08d45f78bec8397131c0348ab70b2d01a61c584c50fbe01a41aa817f03950d5682184490886413402a85a9046a2ed411d83eb031640ac1a381b30506202a0e5c607071601a45de40cb80fe084a034c17f0fbe383c3258607098a0e2c034821f209602266248c21194101a6707864b0fbe0e2c32c84c70c16131430380cb043608bc2c38069251a06a40d1845708b211bc0448449088601543f540698fbe03ec569836d08c229ac6de8e9703960ed41aa904308921b9c22183b701822ca45a9806918f231f456086ab0cd50d561f28c268197131c3ef8e0f01f6192c262836d0716182c30384610d6230ac17d82ad05060a0442f80cb0892419402a838d1521032e3588bc306aa30941c780ca98571ac43ef864b0cb2181c1828a6b1baa110c613cc91184b22bc62485c91695308e6248b4b184317246484c1d84da01c260cc9310a8a24ba1c5c4f70715301613782cc97f3077c0c74bf19b2e2b521dad02b22ba0cac3f783af07692b569378304871742e463484c70c0e08841148227071611f42cb858107d6110c58d8b0d15f628322cbcad51dd90e2e3ef8e0f0c9608a4262860b2172088426380fb042e161c1258607044e082c518824704de09b49a6807122c22cf400d8b5d076e1de41c585971d2928c611f82e52545284e286847d17da14a2506ca0d146228342158a12977b32845de8c6497df15d42c1823a97db05446dc901f01492f868cc80a69797310c2e48c64976b15dc7be48c38ae64a72458c7e9176922be45888c3085a22ba5a5cbb1169605d460c438f97962ea21b9c38f06e52f7e10d8f6297a740ac1f24bcb982605d45a24bc5829603ea5acc1511dd911960e58b6b16b10d565e1846506a92d3e10f83df169d2f0e2d483e8876b2044182408987ca0ed40448bc181c645825dec5c918912eee5b58c709773312c18d8c74976f07b48f947cf8f9e24841878936976b44540144ba38b86096a146ccab198e0a345de4b9b99962fba15dcbf119b60aec65f423184624642358c5770d610cfe19f8b672676451a5b9c0290fd20cd2391c7230b9d2d665988b59192a31546418b7316fa174461b802d027e0df429691bc86830d045d04b95851a33a25c6c13f22592df66498b7307ee320a5b2c67923252cc6020803f00762df2594c02d006200ac5984b0ba2fe40845b241cf9416073a584c337015a08840f28f21205519b6060866d01852b4e5698b9302762e7a571cb2712ad282e59480cd01922d120dacb23175a282c64a8c5503b62c2a000c4611b462c2457185c918f62d145ef80c90001032e0da80ca95c736dc5948ae318812c266d18c4d18fe2d2c5f38b0900012cd61cc86b2950f10741c78b66885f2cd466741b59b6e06d42178a86966b34142e48d00819736dc5ac8c4701962ce2599cb3316692e2615a82bb18612e065c0836e970b15e49884433887610cc4ab47e782021f9a5c0c5111cd92db613288fc96d731242e48ca08a2f145c5ac4b51807a2d4228bcda31b6e145c5854b678b82108420e83b106e12d4e01e8b5296bb465420e83b496b32d745d44b0f85662f4a2e8cb0f0ba1073e0da81ce969f0cdc056822d0466087c292915d0b0d2c0e17085ec836b06d46418bdf17522c0c64a41b58b9206d2587c0cd161d00066db84610cfe000409d8b9f08f63162000c4610cfe00f40008b1f228e110c06a83ef16b62d6423d8b74963f2ea423d8c9095c72ce46228bd51b462d3c6234a87818203245438b44836b2b8c1bc8c8a8197109c0658b1e831b06340da8b658a26)) (q (ReplayFast.packedGroup 6 0x27a412c40b589ee02d40d9844302fe1e0c21741b389ee196400081ab9c220c1a06bc30701ae160c93640d7860e0c2413f922724da3d3c81580d70af220242918aea834317a42f387e6833b2044155414b80b6015c26440e7964e2b8c215896480170adc00240018002196426c80010016359c7518c688017000400580e71cde4d842c08d6700d6052c0a8811d231a06720a5c00b1cde15ec0d086570c160004287860701ce08b428892fd0b02179c2f482ad03560e6482684c9084a052c0288a6b020106ae1138e6f09b244620d0c0010016039c73793610b0219346b3860b1d4606ac0d08151023a067600e819c8357451c1eb8ab6834308b473785810bd2035c03f819d89b22f820c4c50f15722aa45588a8d154a2a2c24982b713b9039e00580011ace39bc9b085810aea3a8c073811189ba2ada073c4d907d503968ee816d05f606ca03bc395065a4722005c077001602d6708816c80ef002c3268649047e3f447d1822925b9002e2e180011ace002c10f82330b0e01dc8a98ea30c0e089c05a83cd011102d60008d67014d01de1e391468017170c00086591ace002c03b9147269a13640c740778002002c32c807709b20f9203bc00100ee195c30386590c16359c3eb8ea301ca137410580e7048e02d2073c4dd011103960008d671d46196426e86070442022203bc001001619646b380770b521364063cb3507c901de000865909ba01da060c2291cfd01de00580010c0e182c3268d67228e01dc45587d71d462eec11482170b0e031c59980c0818f3c6459740c186ea2eb45a38c591922305463e8c87027e010452540779ace08847518bba8017000432c8607072a002c264805700ee47241d68e46816b2eb46148b4718b2305461c8175016901de5ef832b06ae3e1c18287ef1f7d002e1ca835b06a6001c1958bde800301dc00086590016136c0518ea315560004005865909b60f34060864b1c8d030670780770016039c0518ea31556000400580e7079a192472340778cb2182c303800108f611b40058ae7045a01dc06090290bda0ab42bd8a6b0cad0306000847b001611b45738607043e089c07280a31d460304325913320ad0306000800b08da11ec23c8ae70c0e182c32c807701ca0f34050822d0d3e451406b8373066a0444408821a80ef087c113864900ee05fc8994077a0ae2be2030c0c1018e01840ba8077202d01866038c0f1812018460840c7973a2e9c5cf8061174903065a08b4316762ce4030c1d700c5002e000800b0c0e48d493b86591e32136c2d4832f03f214e2005c0c10002002c23c847b098a182c32c818900c20ac415581a30506269c07380c70c9608941d587eb02231f243d287ad0f66163441540618312000423c8607001611b43a286cb00c2485c088418980162fbc5da88c30223391c07340c18c0e0304324864d0016000423c846d08f6039c305811105620aac4d38225042a068c14187670fd504463a286cb242e391a073c00101cb196426d40c18002002c5f78bb50c92196472384da8017000423c847b1652118410586310356030485c82210452085c303860b098a131c57c80c70c96086c14582ad0bd20a0c1408bf901f6161c1e287eb00b2010c59e800a818f195c8a28b7f20b1002e5698d9b15921a14350800b018e2ea2060c1ab000211e4236847b08c206242d480e70c0e182c26284c70716195c08885110bd216041b882ad07ce06a483986e7162e01540608f650a2607343f880e5038a2b44598821882230e2c94686b11c8d039e0c481ab000216a41db863108f211b423d84610416181c3058305098a2e2c0fe823916162d7c0d08e971ee6039c5818a6b05c2160405681cd1ef23b0c0258ad302022dcc0318073150a2a5404b8a6c81cf195c8a2904320b1002e088800b01ce06745e8438b8ae615fc2bd928d047106ae26286490c9a0004318847908f611840d5817f09b60edc1d585a907ce100422083b50442085c3b3880f0c0e161c26380ad059a2afc7bc838a876b06ac000863109b60eac23c85a907ce1024324864d1f450e2e569804b045d06ae324864d035611245bf80d51f4508be0318ab0843331e45548b8d150107367448a608357192432680010c6211e423681890b520f9c2c28581075e0eb42f6876710221fbc182418995f200020c3c0a5053a2d62034c2b106822222000c001030e01a40bf84c5098e06240d58ab720b906ae2e090e522da06ac210859717da15dc2c283b3224d06260c380690b82131c2628607000205fc3ef818901420eac2d480a30b0e087c10c81fb039a11bc3f481cb00b2010c58b41cd890e0f4c5de4189830e01a42e084c50c0e00040bf90e522da10841d980a701b22ef40008069098a43942e0818722da10841d9860716ce455c56c87df169e121c0e187e8800301a4000847d031e061c0bf84c502a206240d58bed0b2e301411a41ab8a22143c2c08371035506260a88607031206d62cb8c68831314442c09195035500063ef806920ba0002087cba117b231440878c328003131c30584c50c0e1f7c0c380690b8200040c481b5225e07340de885f05563b0c8ab81df1b7a28ac91841cda602107490b81e5145506d611a8bb5035606f442f82ab1d8636f48ab41ab8b8211920c4c5c10cae131c26286071716001c0d5834b031244bc1128a2b0766091c5ae41898b46) (ReplayFast.packedGroup 6 0xa6e5918001040a09941028ad316f6317c5118c1b089e30fa102cad3040a19ec9148bce851b000408942299be20c1a04bcbff1792025c5aa421981c608643f2861083e33de427b80d7000207c47db8e6f0b4e08a4136c411165508a600084c5098e035c32784f703e2169c31a846d08f205fc1148fa107fa325a12fc61100b20fb2114ce6f0bda169c180864f09be3e841d9840d0452088477a826d048e3d6c1f68610845307e4213817f1d62096c114822d014e3fac7ad806722be3a7c2ad8ad30a5605fc7f68d8516f6317c64681d707e508a60fc8b1504721f945418dbc840b2a9c5ea868d180d07c600081df89b6044e0bf8ca281af00049504081a4da0c1a034cd89189d0176114846d08f22b6c2f6402585363c82000c05d02a20004217806901021704000805d02a2047401280f501e6360c97e841b0b021f5a040c081000301740a8847b08e205fc0008d9702da2adc7a7400180ba196423d817f0002035c0ef40e982363bb400e8d79021d035e32c847b08e21934074926d0b063d3c5ac405d80ba035c0b6405d8226196426c805c83bf3844074405d80ba044c0008e111ace196475180e88227196402e80690b8200040898e11060e07c41cc91fb01c2181c0ef8439246a195c125833e83e34514123824b150e181c91a41139ef205fc00080d7060e044c262820521ce1e0c034805d09b60f5430383ab0b82195c263860b017a07c402181a1165507c602e806908820eac2e0800126762c5c4f3858704a207c40ca81ce840b000406b83070c0e044c034805d09b611e4305817f08c211945058adb0f062f1428b41cf911a221c334888a811305fc044411382fe000406b80e9860e31a206bce1100bb01a406b80011ace01ac13886590c0e017432685c102da136407484091b9103a688c823f011605aa06bc65900ba01a40748409073205b432685c10002131c06b84db088237241668f0281af17043ef823f2026035c97091fa81af035c0b640e98cb2017403491dd02da19342e080010c0e182c089835501d208fc809826103be073c236847909b617b47a7924b22fe09cc174817f0682246448a891d1226242428385ef1d2618744dd41cf82fe3244000806900ba044c074864d2336182c30383ef02fe2c8c0b6914f039e08a41748c68839f05fc569843318e604ce3458ca118b22f8c5ba8b4703b60ad412f856c82273f44208914d047e15d405687df066e03ee1f384da81d301a402e816d0c9a035e2e08dc880bb193403485c107de00040bf805d0cb2359c26c806b0c1609c406b840922a20e6422580e9268e221a074cc4918e603a41ec8d791e760dc2074cad318b2111c5e78e951452305206bc05d010300046b3806b04e21964305860709b205fc3268bba80bb01a4000805d084e10041cc808121ce11e40bf864d09be12cc303860b0cb2035c93b84db0f06492c4508899113a226c2c685af0a8a211a040c7df00ba0e640348409080205fc32685c10002181c263860b0cb203ec06b927701d2413c8fd80811da610e43c1889b1112221c901889c81d305fc12e8257040a080402387e9090e43d4146846e80bb1184034817f0c9a000430384c5098e182c32c80d7071611b423c84db1da6073c02e914d145648141248783038e04cc089405da44605fc2e08355010217b43c1805d04e6482444d888711421ddc44682b111123a4c0748466839f05fc0e7438b8002193430586590c0e035c0349223098e13142e087df0716149c0bf878304c6124a089cc6506821b240898ba08a4f417c0404493910e222c5b1888c8103430c040938087171964303860b0002193406b838a88df221c4458265173511968a685c108423a6c1d980a8885f0e6426443e1875613521e9d1190fad0e2e67e8ccd0b9233fa005c13b001501a6034865909b20e2a02ec57900b90ed69b082168717000403486071576359c0358271269a02221bac3e500420ebc7ac4373875e023a1b8d15324da0c1c555428d8f061fcc935830684b309fc34c421993d6095407141b582da1e0a0c8c03d17ed02d66098b4502ea2c7a034c4c5098e02d4034847d08f60644826903d036a085e2ba858107c506460348191016906ce18d8c42832311f423d810f098e165c1f2917918d1043e2ba858107d501a6034832f02d901a6303860b098a06cc034904d207a043c15890ab039d043e03481b30c0e02d4262810f08da0f341f08001207a41340e790c3003a170c5558190839f2f2c636410f80d240f40d98c6880d306cc05a86071da6182c230800100d20ac415582191b5a085c91a8067038e10e482183731d461e0c0e740698002181c30580b503663b4c087846d02fe01a20c6c5f3210901a63c1818d00d1043e00086070c1602d427b81b31c1e11843ef8bc502fe1e0c12c8247021d09663c18ed304b2410c0db8889051a0d4e132888684b309641f2432f89ee3842195c7eb15222dca12cc47918d108a63ef8bd284330aac1418ae481030204970421790e20ac205ac001016a3f5c221865925f6039c0d58c64838b0b9418340b5816a11ec6a780010cb206ac0008659016a11ec3268649038a11f4221821718ca02d423e847b0002181c32c864d0c92071410b8ab717da149c36d8a0c842f1934221860b0c0e42e467e911717da149c5068cb519be085618d8ccc838b0c1c0c3858324da))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec336407782fe13040aa80770896110c06a8ab702da0b9430383ef02fe3e5c24d849915a604ca03bc155097e0dec11f8fd1097e0dec0aa817f0c0e017403b830514d63e5c24d8497093206be3c2837c80ef12fc1bd81550c5e01dc1d58f5302d901de31784bf06f6055430384c10892410c02a816d23ba3e5c17f8333035e01dc1f5415582fe055418284bf0cb61c3c70884f509be01820aac4bf0c5e0ff475b851701aa451c1bd8f5302aa0c0a1fec6590c5e05fc387842708de10041fe867a81af16042bd856d01ad0ff62218497093e0ff420387f301ae161c17381f9060511be32c862f02fe12fc213837b08de19c433dc67b112e226445184e508cd19ee259830b0cdb225c44c88a309ca19b2338c3ab080e323c2c382e720ba0c0a237c42709f611bc233846f09660c2c336c899137e228a327cc8d0de232022cec60b194515b62508424832301040c843d38c0e0f4a2afc6290be24a6a1bdd361021d097e12f837a8a73483c866845b0961037e06f844886f72f1c1bd8bfa8a572d5c5e68b8f1802212439d45278aa247e41b7451781aa4d32249c41d1cea121e2c0857b084111c61bd8be288df11bc23888c109ca22d2238c4e309d6235a237c8e1116e13c446943f1989e2dec0628004872b2ecc5bd8be9194e325c1f88c8c86fb2fcc5c18bbf19e2339c677837d0d4904ce650805d18e6321c1be813284db09b46bc41938b0a064c3f6435b8bd2061a05acf05072a02d41ad431b9a0e33d418d8cd888cf2ee462d4465817e45b48a683ab2559111e6e98dd70b391066288850f0b0215ec97f426f84de3072208c41111c22b84468441191962b84464440180aa451c0c143f5a0d6173a1f9c58b0b2223fa146c3d7088508161fa933d1721073e1838305045a0ab2061c1a50a5100de01b830480bb2c1c061400180ba000476c418f8a5238920aad05d26c2063a063cf651add01d65918074800b313c5bd80c717d2001461f4137850a00a202ec05d000237c40b6409780ce0b4a03acb8716aa01d404b40c798be2fa415b8c3e816b0f942d28f0507d20eb41ab40619142225c44987a71121017605a84df00020174063839902aa01841eb83f280c3017406383990992055c0008d6700d602d4200805d0296031c1cc84c902a2359c9a6840922a2035c00092a102ae04dc05a83ab0b820fbc0aa8d8d084e01ac1db84df096611bc63786111be2417418385a50c6a161c1e7825126d614a40ca81cf040a2db4280872104ca37ac03088fb11f24b44478426d8b52087c2c340c780ba00042e186531ace01ac05a826d02ae207c14680c707bf1bdc27b428d80ba09b40ab84c9072a02d41f284d90b4a49f427b426d80ba00042e18d671d4601ac05a8401051a09b49a585a509ee454c82e8d7884db000402e806b016a359c200828d0b86194c6f883df0b4a184427b826d075646e480783e688032bdc138905d09ed0f7e02e8d671d46137c00092a109b24c5a1b9c4d90715072e30181a18be2157a06bc5e90bce1fca063d05f04960a3202ec0b509ee0eac2e0800100ba11ec06b84010812110406383d90342045c58e8a1308fa131c26284190396184402c804726d5072e82591531e7607ec5b941a188f6131c77680011639031e23d847d098e1314063810f0af2168477684191b7202941b9861105022dcc4f5805926d5035e23d847d098e13141d585c107ca085c0e58b85229a106420f8611009236bc208825a80bb035c05a84f700020174200840907be3de423384c7088205f41d585c11d8e0684223828305021e0c05e87790655068626384c508ca0dcc0be81a10c220b3c0388779039a161c1ea870e834327ac0f781a10a8236a42c343df816a13dc02e840907bd068687681a088df2c1c33643df88820f7a233c441075617041eb83d90fbe454c7238d7887bf170426380011d8e0eac7bc83df02fa31ba232c5790b0640ac2f6846d018d0f7e18283090b52368469281a100b243b474f42298086417c03e81a080bb05fc02e800118dd01760bf80d7016a13dc2e080011d8e111c227805d000208a4306872b00d108a602e8ec707be08a2227cdf10609111e1d585c10bd20b84723830687bf08b410f82ad0bd2415c1ef885e821b016408640b5816a0004219c17f18dd10be1aa92fa88333bb414c80a48823036408643f3a62e4a821f6c11b01e62fc21b8c411227d02d605a800106e2054423d8aaf1e0213221ddc2a30c210dc605a800106e10e2e6958cd70b9234ca1b8c151163a165a1a9c22724290cfe26f93168563170c7d0429b8bda184414a8e9e851b143c2869351151102d614680b50002135c651428d816a2aea12fccb7172a2f1a10cc1e91e4107c6069810c816b00040bf8abd09ee02d400092a1051a136c31981df84a6106205ac00109ee4a842e081f1098e131410c8f7903be413c6dd9215045237c412380bd04860c0c05a846d08f218cc2f6928d0a52161c14a840d04be205205ac3ef098a18d478286ed009206f4243885f08ae1fa48ca81930c1a065405a83bb114902d65698b51016a10cc74a8b47158a2d6a0efc001098a13dc0ef82198bd2179c1aa844b21ca4d9402a861121461fca0efc00109ee4a842e081f11ef2077c146846d08f218cc2f682e106064a3414a927105160004262817f25420fbc26380bd1542086414d83531d89) (q (ReplayFast.packedGroup 6 0x6ae02181f080c312fc03081ab22ea196c12141ab80c202e400282430496196c32681cb083a12640d5436186d200a20e5c65b0c9609b2030c4bf00c106ae581830480c3001485c84b30486196c30384c30b2e06ac26f8497093a19246478f4724ee09cc26c826300c2072c387858923a106ae121865b0986165c26c80052172170c32b80611eca1c3c11381aa8487136408941cb86de0d840e5842d048626420e5c963039625aa1b9c5c304062fe413041cb92be24940e5896686df16bc2d9896686c30a6c4ba829b12d6262c1b18990818f2c8c0634087810e0dcc2168a0e86370eb491e4251849a091c2a0424393061f544b841338b1a376c83a40b9800a0e648278b7f075602e42d2913f20e600141cc8b7f209e0eac05c85a503b245d40708243092e101c6478f47030e030406b858723f60b9c02c8303021218c43878132848700141cc8b7f209e0eac0aa80b90b4a075c121880d0fba07946e581090c6212fc29c83eb23a2100c1284243809235920ecc243049a161a0ebd2ad1a6902e6002839916fe109c0eb917503b2137c05c41d9800a0e645bf81d722ea196c0ec8043021107661cc8b7f22ea41cc82783ab2516109c0ec40b984c612cc05c89a5132246a44df4109898604220ecc0770cb6098c14d855f194d075e0028399209e2dfc1d581d90cb613d40eb81aa853716348d1907484a344fc6b241d9a0e605be0b78ca283af350432580c081731634314875f0ec21cb433285cf0a0216c44c940778b6216bc4cf400580ee11c4002409594321842002c005012a2a248398abc812b001486c9365030a2af2043c43506e501a65e487bf144e2ffa002c17f000a12fc0ec400580d2183430384c3097e0e7403b809501720f543eb80050ab61b9c04391ff235a14d481f829a810f055405c8069073a130c002807721ce1b9c02e84bf0fae075a002c4bf00d21f5c3068607000a47fc042903f03c60a6a002c0770172410c034860703c6016425f87d7073a439c3068155010e01745698004817301a4261839d063602e426192e9012a01a41ce831b0ab601dc30384c306c2174c1b7849d13da13ec71985bb20ae09449b5436f9e663ce41b2c06f194d0d8603484bf0fae0edc303848b1416031a18dc15500ee0c6c25f80690fae183456981e30c0e0d842e8800486c3119426c431b941612fc03487d70c1a2b4c0f18607000a12fc3eb831b010a47fa18dca0b00d2075e1db86070916031a083c3ab1d65031e5d98b4d183616745f440b9a3fe01fc1b0409582aa01a404a8559073a130c2d0807707ba14a411683d70ba617441e686070172197406381d70729031e24b85ed251a3c8205cd1b9093a499204ac15500d2025403b8427073a154405c865d0c1a181c25f84b306ca39f42ed91ff00420dbc08380c70caa01bc18d436591262264448889706c7138c738409580ee01a41ce865d0ab20edc3068607098602541b0d1ff010a2f02192c42d192d02e603485590c1a181c26184bf073a02e4373844113d6463414dcad307e102e603486070ab20edc30684bf01721f5c04a40b989860e742ed881d047e038c05c816a83af0e7424c928d0a4d02565698531192e313c5d98c5f169a306c5f4874703ae00f433c8a4b0d0e320404a8520810f0f3c1d883d507560ffc043905d1ea608043fc802906060a0c08041d989ae01da09fc63109b9041e8a584d880d305fc034409d8e760d8434940698a9e130c2608077091619b424d849f094201a414d83bb00d2439c1db83cf013a017463c8531169a2ecc6548c4f194e32346408b7b03b20fdc192864f06c6041c5b2409d80d21b9c0e3851707de31e42988b4d176632a46278c8d1902193c064836306ca19e409f810718be02740f393488537451c033829a864b010433580530dd21be4192436580821f8a192c32520820d92336c0770a9e0eec260848b00d22fa48738883079e14c401e8b4d176632a46278c8102721cec0ec80c91dc90eee1dd90d48bb7125c7a3459d8e7639248bb456d9282138c49d455f9d5a26922a7c07708e318c40b7446f8b42401a200cec7016a0f92037c5db250201bc4b643fd83da2a8a1dcc58f07710f662c692cc87a704e482d435586aa121a1d8c3b10f950f1e17787f682130e64084438b80da4cfa1bec02d1ebd0dee2f98fce86e728d42158a1481eb225c45184e5113101de03b860d0c160dec07a84bf06e50dee2618e430b3a01da07ac0770c1618341c580770c163b8431a85770ae6298c30684c10896019c14d84970932419203bc0f5163a061c03b40f5897e01dc07a83d286b713ec2a740f580ee41cc26184bf023a0d6c07a8ab70bd9018644888971132138c030407780ee044a136c41d092610840248814811301bc94040778c0e02242618e4300ee328a0d7c03702da023c408410f8b1a1f4a03bc07701cb05fc55b4077898201dc82690e507b20f1c06d85c501af454c1364077897e181c260807701ae043c2ba850d0bd24d8415686b300ce0394577410f81ae08fc03b817f0c0e0554087816d02d63d3c1728085093201740d7410fa2ce05b206bc4bf09820dec2ba85e90bce4d8408786b30886015406a80d7093e1fca1bdc17f0e1e01dc145817f097e12cc245837b02aa224c44b88a108a21634238855e86f705fc2138659026619ea0aac4c325d104ce21384b3191e) (ReplayFast.packedGroup 6 0xb96172846687e3327c3188c6a872b17ac1ca400b818a002a1c6c7ed16e502065f8838d01010fa65798baa818303044e043e3a0ea3ea44b943cd8bce4dd405643bb815a0cdc56d439590120be21bcc5e90bce219a1bac8f1061a23ba04bc72f10ae025c225437180da46ca1b7d1fb0eaa0d6e0f68614804b2c9c0124041808232721abc35708de3cd219ac0e10d79010665384ff192d00ee020803b16e106ce63081b318a1030e2d180c285bf036c8e28f3b205909b66978c010922347a0ebcc1519322f8c0eb8c8718fa03ac0dd842305bd091e42284428487070c12d41d797c6321c2488c98835f16c439a418f917613e464f4175a69e1af20b7c2d103ad055664c8c9f09fe3242088c1fb005104360d1931a80c702b41a28063158d039682c81728193028419540c7975e2d240ba8c1681731e1462c409586f20dfc6844039989203245a340358172025401a8a630c0e39bc056850d0a26130c06390b9207a06148398067221606c458d8ae914e62c3456b80391595031e05c8ab7006902e626180350aea160426084bf233a025426b8a5b21a5025601a84bf09b20392043c0430092107201ac243006a021c06390b905fa12fc3eb8005022218c40d74087818e130c25f84c1000a021c11387d709b242e444f870f1c3a09ba043c035010e38448b38308810f031c32d8086806b00d405c8005260612fc259810d06020252086c659018e12fc26083030b863b64329849d191e091c14a861103da4dac782818f09ad02e606384bf000a1f5c85c8307044e13640b6870f113d021e85c816e806b12fc0028973018e021c85c84bf0fae130400289a302da00d444f860b0c6218bc387810d2156089c86191d102aa0ab401085c50b7e17ac1ad4087897e00144b98005134212fc25985f10172021c9428932818f031c121c005131d031e063824304da0bf498184bf000a12cc04ac09512e509b625f800504da25ca18dcdeb0cc607c2136c243018e0014259831b04da38ac4d0431b89be3842136ca571e9a3ea212fc98909c625a2121c243000a12fc4b94243818e090c32c800504a2137c64782731292262422885c30ca60c2c3ff8161113d094632c92d2848712fc00289731406031c00282511f521d743ab89491266090c4c44251800a2682122d2731311090e13d8e0b0be211449398f8512d2266c6a086071f5908862cc84290d9907c631488770c4d07962ff86d0828f475c18784e50d7e4c8c3b484cb0cc6051a0ebc2cf00e1072e6f686270eae382c0c9cd370e85031e25f8005018e196c31887d703260bf40bf81af92e604360868bac832705fc063865b0c62182c6248c5906324932063c0b9097e031c3eb800502fe00d417e8111976604344b9403582fe12fc002898f02da306c462889f129200d44c4410d913e042c48d4109858a1c92069c82f061e02d2063c4bf048502e600289a2816b1da435f4095913e246c4b488731311021e4fb8a071f521d84332850309ca2802030c4e5131100964ac842912d1001603080250aea001426084bf0986025405a80870cb23b5a043c005004a018426084c3012a02d41a9850d0a1e389485c80ad066e4d7406e80870c6202e41aa824b10fe1b74556831113ad02e605683370a1a2c3443f8a0c816b02b419b85810aea0f8c85d8afd0c62043204ac025000a12fc85c8061022202b419b85810aea4bba043cb13015a0cdc286850f0982130c0d58e2506aa2b3c5064061800a0e645bf8061260600140708399004a179c5bf806109ea4cc440780ad066e4d742f48575097e130c26c86b3044e2b34156830880c300141cc8b7f004a0d340708427015a0cdc9ae857b0b02160c28685750a1e098c06e85b100c239bc0eb875507e6184416686310b9e1acc39e914d1a6e09841858dd31bee17fc4984061869a02b419b865b159e0d34286850f012a04240248a1710f1009625f808700c24c0c04380b5000a42e403080b9091613042618597018e0d4c0698497093e12746478f4703061c3c1378025032606ac317837083271bb431a836d0c16097a069c0610986130404380b9000a06bc02180d3048a09240d58a750c5e44fc0aa8417096217ac22e8192835f1714249841d04da1084024836b04de2fe418182e1081d031e0e580b580c218c400280870172130426181ab016a127437b84d6816b00140308633010e02e426b83ab227e4992043c4bf000a07941a98061010e07c485c87d7018e127424b80b90982130c32c81ab191e3d1c31a80b50e1e15cc2bb85790ca60cd41708779035d0796002806103e2031c05c85a50b86474432c8400818f12fc0028061010e07c426b8c8f092e3d1c31890b9093a127c05c848b0982130c0c781ab030e089c1db80c6831f18c431980251be2170c1818653052a076412886110792063a012c1e5004907c627d808681131d2431a4087897e018435780b9000a42e40f881cb1922327c04480868397130403080b9000a169477086070636089c110800703950c6e0308ee10c0e169426080b9000a0c6c6e581e5215629d4012837500aa0dbc0d387f90d210dbe05c800500c2130c77086070982169418d8dcb215641142cb90b90606080c862920714620c2c38788971126228c44488990c36222a18dc1cb21864744010920f242507c603086311db20014030863121720d920e5c31b07d1))) (q (q (ReplayFast.packedGroup 6 0x194406e813d02eb00d4555413d88322204590405d807e0e7402e8151027a00fc303860d0aea19d47538af4827b132423d8ab681f7009458640f1a1aa2ada040c081007e045c028842e810300fc056833721aa3f7c97d821722da0d5202ec03f0c0e15ec02e8aab039a00d403ecf651659017601f860d0bd2143428981ef007e181c306857500ba19d4753808109b20ed202ed105007e181c1ce858300ba131c0408ec709ee13e41aa81ab019e01f4227874c810300fc8b68355004a2aca02ec03f0a1a143c0359350807f05fc007c3cd0af6143c289851100ba003c07889e9007e185404087d1073601648218029051e3e2425340818bce44742439315095243242468a1f0d2e29da01fc3cd001e4554555400f810201741e685810bce160c55c8ab5156e2aac09e863109b613641dd846102ea18543e881c703c600fc007808f06b212a4864403f815a0e042f3850f0a2212ac025803f2302123407d41758b0615d40a782a505461afa09ec3cd0af6194430982a3025a23aa040c05d079a15ec2c085e7010227a486d89e500b6012499886a5091a10941bc8851088a4472040c05d079a020430a813d05f22ada09ec5e7027a003c864807d0952121c98a413da23a179c287851109564604246897a81032adc504808100ba44742c185e90d5d020655b85e700ba0f340568337109a26f41518685204a4474040860f0c62086c32d40818bce12ac2bd85810a1e144430491810ca2106c24680dd017e05ec50f405d879a17a404086eb0d7a185402e8ab702ea136c1dd87d121b207a409e41758bd214342898e6f2642436409ec2a91b2d017635e8615079a184c04086eb13d203c405683370a1a15d4287813d07360d343e8936521b23634224817500ba071c3599019076e134c7b284610cb61c141e9822e827b1af430a83cd0c26020437580f1015a0cdc2c0857507ce2be41bc90d9023903ee0568031027a1c32040c6bd0c26097455b8aab0c6218541e685830bd215d407d834d21b2196c326808081f71af412e8ab70c262aac31880fa84bb2adc35e86150c260f342f4850d0a260974737863126420aa4091425d84ba2aaa17cc3d72649097635e8613079a15ec2c182f909b2045c02886b10c9a0d6c12e46b18d7a196c30942f98d7a184c2c185e9060a1ac417c46bd879a160c2ba814f054a2af455b86bd15560a8c31886bf86123bd411c46bd957a0f342bd85830a1e144c35e8e6f0c62453409182cf21964b8c12d46bd957a0f34555814f0bd20a8c5f886b18c9a2912357c2f7143a2a7a1e6c17f079907be0f782ad0d5e0aaa274c4e909d620d21e6cab7157a0f345808aaa8d5f08b40d841cf8b0617a432682f9039d05ee34b817b14f904f609e8a8c807f00fc01e8a8e8d4b005c02b811c8a4f05b48098db281f702b419b85810aea03ea1e9caa902762a32073d02707a5009601280e688ef11dc81c41238a4e427c09143d587aa0ad458743d58d4a2f6a175c3d5078a0baa20fcf75083d1aae62986a5856e30d204eceff01391a860bf8e7c8d3f3b1c34f444587ae111234fcf051e29039e073898e8d33136c06484d88d1b001400046898fd219b223fc5a90882401c23f927c836f29c46e681b68d0f136c2414685803a3bbc24245338fea0be2291c3cf0a66148a340c68f0652159204ecc8517662dec5f48f11013a323233dc4551d8e1a3c1948ea08ceb18dc338c0350c250aee7538613006a26da159c2b305762fd415b8cc28cdb0d44242465586e2046a327c5e708aa49221c8c4a30721191e2938ec70245189606c86248c5712b40de848085670aec15a82b317d51896049921a868b07541a2412382460484032918487970f2c915461b81b61e3a096d0cf209204b22f1c45509591586633856118d508ce10f82330b0d0d8604383610839176e25780490ff90d6e113872b06b64b8a017c5a70b4a3ff2005cb7518722f8c62c800b189100b6016802f1731174e5f28c4b18b630ec0058b7687d32bcc1f4813d17250e0e2ed85d31a4e0e0c68545db870a0dfc1c38d108ba70e041c48d0c8ba3130c26080708b9f2c3c5eb459d837a12b22cbd0f702463f7c87792488abf39bc2af41fb83f61fe22c4c8751c3504b609181211fbe04b21c8c3911701158627f8c648abf07f42d388c3176a161a049c0d90126415a1e4c483079212122adc06710b51566182830924de489c2f482870b55055e0ab84c88aab32443188c64897312e4281454f89c210d43d5452185fe14822a0c2650b2215020c9c42d0a0a1c8438f8deb0325150639185048a7334542488bfa8a6f150c5c545358a860f62298c45309c21e821a7c557069d14a60fd81a51f29149e05486750155119e00f801d08ce0482290d2ad21821fb2121d08b0b9e02441cf92d48137058404d42018402090a1b3c5bd06ce3c4a04dc30d013507060e085550a79145e2fe84ef09db114c32344dda3ae0c3c0b3874b1b860b62267c167001112c62df81c30a8112860d69344893f16a43bd449382b23efa16dc2db0b6d11c6768847085b7395c96d42d985b20b6a238c16108e2158426744678b42119a238c6250eae382c0b084cf099a15bc2f1862a88df1bd42e5446786a247c2211d1ef0a6e3f3201bc0370c711086213855c881f39f4200c70f0c621e0a1ffce2d0ec641d21fbc4ed14650fce6068a2f167d) (ReplayFast.packedGroup 6 0x184a07dc2d31a8203ec131860f0a860c5c49d8949129616cc09942d39a82092c24586130c1e03ec0f5805d05a6156c39792a71cbe34d418b8faf1276250c4a4835b0b5503ee6a0824b04c60c2c16a92d31b2a137c1e483fd04f603ec4b989690a1e262207dc3e30eae1d8c6b1866705ae15a407d813287933a9c9a0875908aa07ac02e82d30ab64a9c256868f1a6a0ca41e481c087fb0ff44b9891b131211ac44f43fd9a82122c13185830c26183c0f5805d05a6156c39792a707fa397c69a8637044e161c48785ab122d161e6a0848b0b0e16ac4b8889908d6260a2d5c42d00d1161e4b1889108d6257a2c1c97512d6264448e898b058a0c749059272856f2ff467582b719890f3699d8856812703e47294063879a024c031458182ea27422bdc59b1dce476c1074575808a3aaa08ec4bf01f20474299cefd0c2914661db833722f60ef41cf842515da106a289c44d0455144624b80008a1f3a2c3ea871b0ac638b4713450d9a7248ba135c5c503de09aa277d34318ed034e27280d2885f19647db41a3834610ba26ec455097e1bcc09e84ad053a433a1b1c42d06c5132632c92a0894f16343ed448d88ea04f2243c5eb08ea0aaa23fc299027911de18888ee87a33b9c1328e06822307fc08843c387a20f0c09f444f83de05aa222c05d0c2510be3fc822a883305647f0441782162e82208c91111ee478449342eb82c2252a007c00f05d5077e00781de87db003c30d41b7801e06da1e9c00f08ed024e0078092879b003c3124233801e08ca060c00f01810a7e007829e826b003c09a410d801e043216fc00f05bd039600780e4830f003c0c341d9801e076206bc00f01ad0f2e0078f46878f003c7cb43bb801e486a1dac00f24e108c600782308733003c5ac4381801e16aa1bcc00f25190dde007885c86b3003c41e4355801e3d4a112c00f04490d360078518814b003c0524343801e197217cc00f0fad0a9600791d0852f003c98d428f801e4ba2135c00f25bd05ce007817284bb003c6f9423f801e46b2117c00f24fd08ae0078f4e8453003c8b3421b801e454a10bc00f227d08060078eec83df003c11f41e7801e105a0e7c00f052d073600790388393003c85941c5801e417a0e0c00f1c8d03e600780f88353003c82b4189801e0f1a0bdc00f1d3905d60078db88293003c6c7413f801e161a09ec00f0bd904c60078ea70292412208ecf890d0103ee2a18831063903c613f853281d309fc8f58fe081bb003c82e40cf92fe13bc4c540bf82c20b62056c16109b9020e007814f1e1e17b2040c00f1e9e3bb203ed1ef124901ae00791ca80cf0c3c44640638456485202ec00f02910146051847e809f020c1e5404b8b7e080201fc5bf0381003e0bf800f155500ee0358270801f2adc55e8631001e00fc01a84270096013c01d800111ba233c27088d4809f109c01a8631009600ec208404b896600ec286804b01ba000446e88e511d24c3c280404b8a1a012c2878e1b11c6236c46688e70a0217f42f78f3080971da43b786630cca140446c403f8096003c01f8611006a18c4259803b0a1a013c00088dd11ca23a446785930bde3a4c3b0866500a2106446a87db1179014626f8502809f00fc0258a450c21012e135800e807f143c288800f006a4bf4306860b007e00ec05683370a1a286450b8acf11c500fe05683370bce14340f382a1161500ee01d803f217215ec2c18ea300ce0344885825a80772aac01f805d02a2013c1cc8035099203c408b8131015a143c288803f006a4bf402e8151009e0e64264847b00762c141bb80f1054e0a8c19b85810aea0fac23080310096443c1e9807d0c0e44bc58d81c900a219ac374834280a302b419b8afa8077017401f8151009e0e6401a84c908f61184287851125fa02b42bd8581007645ac826906507de0edc5828a210de100ee02e803f02a2013c1cc8035099211ec06d84610a1e144497e80ad066e01f4305860700a239bc8a680ab26fe0edc07481c7054e2c6c864804b07a600ec0314051807e01f402e8151009e0e6401a84c9017e045c028808109f102fe27c864d07d901f602e803f02a2013c1cc8035027901765558ab700ba01f455c81cd007e00d42bd8f650cae23aa03ec05d039a013c7b291bb0d3501762878511007e00d497e804f0a26409452e8015003a39bc34c404f807e05d4555804f007e01f402e80bf015a0cdc10b841901f502fe23d8b0080bb013c01f841900fa01742bd86110ca22abc43e8b18809f013c55540818c9a1a6a027c03f00fa013c05683370b0215d41f38abd156e11ec09f404f807e01f40a880ad066e1604040811d1ace0074566804f17c101f601f817500fa017401f857b0bd2143c28892fd083202fc5558ab7039a2ae48a7888101ba194432b860b0c6229ac0e282ad0352442c0c440bf807e01f420c80bf0a1e144497e8a770d2e2ae4475800104be28ca03ec03f00fa05ec0ba80ce82f702b419b85810aea2aac55b83e715f1033e01f807d02f602b419b805d0bd214340b684f709f20d54000864d019e45347a88d8110fe26520bdc07d02f6196427c417b955600fc03e860b039e196a03ec05d007e15d403e9341006a18dc9a5407d8af605ec555807d039905ee02e8611007e05ec0b68df109f105ee0bd835509ed05ee8518228827b132423d8b1c80bb00fc303857b00ba)) (q (ReplayFast.packedGroup 6 0x4cac873855e89331f0c02b805500b2016c3e485f3041a45a48e78798892f1f0c3bc8055002a35e43c682651d050e2e3e1805500b248943c6827104ca310c17e838b0f91124e7db932b21ce1002155c049008a14e469140a5814a0aaa241c049008a32245f28c9b0d46293a23ec4e90249103e352840e88f30bfc17b43f58b620fd2237c58b261111ae27287b2883f01240228d311806348220dc02109f1083618b820c84db0124022826c881b13d43d2420d841a22e411744098092010c20f84f687ff40cc2f982750a610ff639e92c087931a0c68b423783f208dc11e824d00c50e762d992c28553138c6e3423b8cb205fc0f1868d18dd078e32c861282d319643074137922e245448f87911112037440b890f12160386216906109c637fa049c0fd026e05a2018c03101264ad2018cfad073a37d40f185bd24aa0f2403886070732183401a849b08aa17ac1f7848b0062038422086e701b634748db823b0cea36b426a82a91fbe14aa1e4c49b1d3100c6018841c876718b43178c6886970c348434009861a09ec0048161069507fe1d581fe8763204409e408780860124043933b26710e661b58f2883ff16a409f41fb8b5204fc0ff81fa872f07d41ff82d68717381c83a43859f5a000430a437b88de14ba1adc42d0b6615021a6c6d30eda37121a5cf1b0bae059a121c5b10b2209940fa864110961cf412141919f120e642554021837a06440bf84d300420d2c27a81c9088600946328555052a3a9a1a5c31905cf1f3c27741bd83220d2c3168455039212fc32c84fb037a0d3430a852500ba44dc79082e709590d360de834b0cb2064431884d30042137c2a8812502fe302c1a6894d127225242c48946869b2964187831918c106f61a5865909f612fc0c884d3004211540de8f8901f214cc4f7868e837b12fc2698455095a3d2c0de868f04020e2c86b8614869706442698455069635bc25f8ea70b0201742ce868e869700840c883030c66134c22a84bf0cea4d042c0848500ba12b419481bd05cf104c2068822817b086c05e419183220b9c2d384bf1ed60084181829d03910b9e25f8f6b03220b9c27d8021039205d414e86b7060613742098369081a044409f4191897e468484f819085cf0b9c3268ec71e0a12fc0c8cf6b1f120642173c65906990afe1868948804300840e482bf05ce0b841a5834d9ee218d21a5c65900410b9e6ad864d0c710afe010922308aa008411584f50c624d04753858100ba19ec86e402189f600840e48287050a0afc31882e70c66115425f86b71d4e1fb402e813f082612b215fc1c9050a0a1c13f802109f61adc3f685c51f420d5415f862d26823a9c3ac8f0d1df50afe22a859f23e2388423c8adf0fd900860e4887b0042427c8d086f31f120e640c8c4550c5500860c8820909f60ecc010828710f6115426e8a510826127409f862f0d3d0646142828709f606443e286b7005106461428287265621ec27d845503220afc01483b106d21bcc7c4847d09590afe02c805500ae02044274191850a0a1c2cf91f106960644014422985fa3f8a0c4c2fd147e169c7a092251c3a06220eec0f91ec104964c1892d024a137c44c82bf0452250c13d830d03ba35cc4c84229857e37c411442bf8452260c496812509be263c44c8659132241d43ab8e0b1ac600244a182bf122e09fc115844d0926133215fc899130624b44c782290cb2264483a87571ac600244a18e0b0eba1b042c681250c92193426f87b704ea0b147e6837b12e2040c19282bf089a494c1ca42bf857e04f2192c4bf00010afe242848309b60f6c2684229925a263c4c985b121360c443b486cf0452250c50e8f7a845324b44c789930b62426c3b6872d024a0afc47e8de323c2017c2a18917058613e41148614857f080c496898f132616c484d87690cc61dac3638125057e245c81991411cce264413181b905fe157c0e292b709f50afe9128159125a263c4c985b121361da46f5812509be260c27d8d7101ba255a0eec2d5024a137c44c8983143a002436a87191ae2255c7638f9f12e104960ee88fd064a0d3417f85a7130624b44c78899085e264c2d883110bfe47bc3b587690d821b1c6f5835b122e3f3415f8971024a427c82489570f5e25ea1adc993244a05647ec826b12c90d364968325131e26442c686290eae34dc8f78e1113250c964c78943064a264c9418a1d10c224b2192c943125a22649698659064a1d5c6b1800913050c964c89075131d07764c781dd128607d44968e271c5a1d8c3b891ef13264b4c32c9075132107764c78e1113261644132892d0bfe017c8f0831103ba0b0c48b844705fa08ac2a18f67069a18520eec9911032263a0edcf5d1f0e0e5c3039092838f137c09888ea83770e6c032874106e222b4203813e83570e14828419180aa016c22581828277123c27f84bc827310242ee411f83b60772068c6a916c103364a381611139031e0638f6518d5025601a861480a72b0c86586148063126c24c845b08ba125c26084c3035600d425f848b07de106c2bb8585075618dc3ca84d51a56335c68f8d131802064404a80cd037600c437c80d1038e014c09c813b179a33cc167811e81a3010c2e880d119450b4e11f816a81f7350407d80352172130c2608ef516fe0b4c670891a85a735041698ce1121d0b4e1928ce1122d03ee07d80571dea) (ReplayFast.packedGroup 6 0x17c476588968097227c092804b0b8601a432c823b11163b64449806b0b4e16942cf888706da223c6a9889b04ca0cf476287551a1d01ae09e86590ca6017431a86370d1a0b8414a915f02d20c0c42a913b09ae3dd406e84ad01f60e4486392b080d3012c09e86591db2170c11d805d11163ed4446817f08c20c94763816906da150c041806b1c26121431b829522be0c0c42a8097051244ec8be820b00e9012e2e1823b058619644458fb5111a2a6c76c84df089a17ac28881690a8601ac31a806902e6134c0e4889709ee223c754809303be02f438b826300ae1cb40258853113901ae2d385a5110e0db41328e6925ae1572034c44d024a196411d8ed90ca618d4161806b00ba137c44b84d70126099444391d301ba07e47d0855b112213dc0d483c5020e10b4245806881270c2c762831d03b21b7c1cf8f0a802b00540494333802a0ec20fdc01503f5044600a8110834700540d140f1802a03c20a9c01502a50cae00a8688862b00542ac42b7802a1482155c015071909c600a839481930054064416f802a05ba137c01504dd067600a819c84db00545b94257802a0caa10fc0150701083e00a8358841b005424f4205802a13420c2c0150a8d060e00a84ba82fb005440d4171802a20520a5c015102104de00a9148824f005440540d7802a2022069c0151009034600a8802814f00544004099802a1fea043c0150ff101ee00a87f480e30054199405b802a1fb202cc0150fd5015e00a87e8805300540144055802a01c2026c04d17121aaa026c5cf17b501260e484d8808f17cc76689590be6189c3ab8e0b25b6253c00c80458c0a0ffa00dc56f1ded006600b893502fe049432c9303000224a44958019124e12d464e40199d8e006a00bc621002e00644454043802a37d47d6836b04aa070c30384a908ba2c9200bc12509ea24a449580170037153c4914017925613d4494845309be24d4092858d0f261e5c31e83b701ba23bc13281810ebe1d5c3b087630d72382c3328667099a1cc42b7856700f6083c8fb8f2f02660a6c0ea843b097219bc33c86d9245e026400b8314803317044958657002e0c5c490401785aa005c18587cf061a45d449a812504e224a200bc017126a0b5400b816102da05fc9168c15120a037426d401782c2163431487571c16358c16c401580860124043804d083a1e94092801500b6005c27387c30002016200bc05b0f59005602d801500860124043804d083a216423e805b00860124043804d083a20d435386a2802b010c0248087009a1074022884300860124043804d083a006c00c8015002e20fc02a805b08fa011c02d80a6808f010c0248087009a107402386070a7e1a9c999883a80ab01540218049010e013420e805b024a11f420f8d2d02963b1c4144045809a021c0248043040a0344442812500ae0112068cddf0ed237ac06892db10c903462798045809a021c0248047008a049421680591a2e182c303835f056e14fc4094055824a1f0c02a80430092021c026841d00b6034441a842d0d4e2df2068c0430092021c026841d01a21384273883681a3016c00080a780860124043804d083a1a9c2414059809a021c0248043008a10b41e480d080af010c0248087009a107402d847d10b2139c42140558f86010c0248087009a107402d8055106a210c419884080ab013404380490086196c102404d81a6013432c8126809b016c27c8125266a1eec02a804d0f4901563bc805b024a015c02a817d010e1f0c00080d30092005c00a804300b21bb42e0840902d618dc05387a3086a078c534838e81a70494093933501ae1eec02687a50b82034a026c05b0f5a1f0c04380490099049e02d84f881af1924069c0d300b6021c20484da81a7016c09287c30f5a021c0c1800104da0aac324843508121e8a02dc0d30d6e08343d981250f86021c02b80550092010c02c805b030645a426b846b03261bdc3d240d380ae015402c805b01ae45a43cf81250ef2034c3d940d7802e00543bc8171266a18f435b86a50d4e021c3e181250f761ecc3cf87a90b5e058422880d709be10346e3842d074a049c6328b97183e1e3408584d909ae0c0409b40d7810e005c00a801900860d842ba87a509660d8a043c05700aa061404393390b4a087c02a805b08920eac3bc8017002a095c203816b00421a9424983ed01ae1c3a12bc0872672169410f8017002a15d43e180050c7605ac1f6421fa672015402d84490756021c2d283550f5a1f0c02b805900aa016c10f91690ef2049497a87691bd61e7c88087b2843f021c10f84c8810f1f0c02a805b0892095c043821f084e015c023804300b21f248b485b1264e0a6a043c779010e13d43e181250f921e7c3d987ad04e316347a1910084af083402a821f008e010c02c840f1e8209c412b440f80aa016c224840f26720374184440f8d4e0e2e32d8c6e843f3874353821f0716015402d84492672103c63780dd060d103e02480430cb6193499d421f8ef2015400a8059043e4ce42d283ed205e3b8431d8d7904e2100415180450086011c00543ed8ef2005481284d3081d087e1c5877900ae005c08d84930606169c24b870f043e36541f6449789261de400a90250c6239f21c5c30b0715124e3bc878318d20f5c56c438b8ef2015c02a801700b2016c1c5811b0f22126424b849304e1125e02d849705fe)))) (q (q (q (ReplayFast.packedGroup 6 0x4262a881078c1e00044a440fb876e05fc0bc930481eb150c1bd40ed81da0c640bf82e681db0bfc84f80ed01ea03ec4958423122903ee17f909f03fa3e6c0bf841708a224240f280dd121d03d64b8896f09ca249c084891081db0bfc84f81fd1f3605fc4bb8417123d025e42b815480b7016c956409398ae315427f8c5a80d319647d74067983618c460a404b8312474a018c36b0061003604b806711420034451804b0eae34dc7ab888a80cf003407a8067110e024c446806911120034451830f265a38b43b89297113d019e04b8067113d025e00680f480cf003445185b1012e07e40498069111203b403386450ed61b1c44583191ce6399a076c125001a228c2d88093111a01a4444826300ce0d34322872d0ed24b04367888f10d603742b1839d1121025e04985ad0b7e22742e28891113e003445181250bf613ac31f87690d9e1dac363876d0e5a1c0421680691112223413b888b062621ac73390030ade4b3429683f88127049400688a30126221c2d382ff02fe3fcc04b877f113e03b42be85c5112213ac21680fb1f4a0a3463240fb8b4e076412384fb1a0503b6049888705fe222c034888904ea0b1400688a31fe6025c44f91ef0ed61b1c15e81b90eda1cb42d8877f024a169c10180ed04c64b04447820505ee04f407f852900d503b62d38fa508ca096a04bc89b113e01a444485f70126221c17f888b058a00344518ff304ea169c2c591ef0eda1dac33e86c70c760af40dc8097046e065428d85430a8a19cc44e40978126221c17f888b00d2222413a82c5001a228c7f991ef0ed61b1c15e81b90eda1cb42c581250b62169c1018097112241fc21693091139024e00688a300d2222444591e1113d01a600688a3012601a4443889f024a0c042d3888b063247bc3b6872d112e03d404b81931121025e00688a30b62171406e91fd111e098c9604093801a01a4443889f0602169c451922502b2222c8f7826b0ed222446f58fd9112d01a6092820b001a228c034888f113e16c413292c10e7a34dc8f7888a80d3221c034800d1146227c53c85b1213a222a034c8870b4a024c2698069113d024e4438093012e224c092888d001a228c44b8e311115025e17e909f024a224c44b8097061634f204bc00d1146106445440938126164444f4093913e17542eb800d114616c4132809300d2025c2698893112e03d42fa85b90e72226c35a873d0ed2378c6f58543099614942b79258812f09942ea800d11460db407a83f48127099400688a30b6217542bc85a5111e0ee444682fd1b660c2c83c4069801a228c7aa888d04860ee4447404b80963ecc447404b83023a4c443889b009635347d4889280973e0c444404784f60b5a006c069001a19341858047110e012c45080930bb2227c70883971119024e44f8047110e012c450800d06160f42006c1250096228402388870b36024c8a284f5112e137c44a8f450c52223c3af875d0eae1d8435c87071c161994398856f001a224c26c85f119ee357419b842707ca227c04882650421003602588a1008e221c2cd81250126225c314875f0d72451426f87610cca13d444a87571c161cc42b78f2f0752159c7a2888f0ee61ddc006889d012e3cdc44d889f04ca12e48d290a923ee10ec2a685e0812f17bc79b889a801b024c8a284f5112a049444b804b1142011c443859b0c521d5c70587310ace1d7c3968f45111e114c300800d0f6a226c76985431bc6227a006c093228a13d444a804b1142011c443859b024a225c31484df0eae382c39883a9074e114c266800d04f6222a006c0ed02b21dcc3bb888d001a09c413c822b1111024e4488125008e221c02588a1113e09942d98075885a0a6a023c075008e09fc17d9278808f012c4508889113e40cc3ae86c70d821d7c396858d024a17cc03a820b0ee61ddc4458275058a3fec1488e1109be024c0238891012e4bca023c4df009622848a180dd112e011c44a409782824b341ce81d5071209a42a4867f0e1a1814160409380ea012c44488a1113e384426f8317058a17cc819875d0d8209d414887610cca1634092809308c612d444a9175112e42244484093824a012c45092f30a02224406e836c80eb223402588a10b8601d444483050be6227c2c692a90ebe1d743ab87630dfe1b046b1866711160c341628ffb1c4e0c740ca856f04c608d481880910382223c1b683be80eb024c44b81f90b86012c450813d089a01d444781ff112204943ba889e80eb024c09e844d112e170c02588a1076e3ecc3ab8e0b1d52137c32b830b111609ec03a4093912e170c1398283050229ec0358075911e082c02588a10ee61ddc092889f0b1a41d43af87570dfe1cb47058d6305b20b5c0b281630ad215bc0fb836d24a24b041de89e3066e19e47ae865f0672226a035c059038101a6034806b01ba012c450888703021d5c6b18df1111a39a4445406b9db201a4092804b114213d444a88971e8a223a034c06909ee3b62034c07500d6150c034804b1142115475384bf01061a3c3368337012501d6034804b111e01d444a84db08aa3a9c04186f280eb3b64448806b0a86137c03a889681272a6444d4075809622842cc8eb50e2e1cb491c889e80d701a40359341112901ae51b8ed880d3049444f806900022254449804b096a136469740699db2137c6a088910096228444f858d1126) (ReplayFast.packedGroup 6 0x243448785a500c1022664f8015123e196404440e988c24cac07484610b2e05fc5d6420f88c2042c908891481d30bf436b80e882cf189c31485d70bb2158c0b382dc8417006449242098b863722103c02b16e907de14a813c83cb170c3e740a58c160292020ca5d008107861ce89cf2599077e09d81af1c2902f62e280bc83af26140b0894483a71614104820704d90626079817f136e071c63540f39bce35bc27c89b71d4e07240c49341097e3b24079908d0d59071627192f08357150c2d79262825700847b5812b0259068e2d2886309920b8c09f418783be099405c415182fe38442af838a81e7364c77780f305e5053e0a78a2d09c228920a7c4e709c62922067c0cf1349050e72681aa82773b4c1a885a11c2a0fac1cd904c82731514223412b83920a7437941298bfa13b205ec23f0179047e1d6907a823700c4850410d9bea0dac2de8255084903ae18b8372812b15cc291406d80b2083a01ec4c5098e0152015c1c5005500e60a5833303920434043402b8056079460a402b83460794634819b0346046c01580eb007204e403683931e2e073201cc0eb09160794634802b012a316408d8c990286068c7c48be3007a324408f8c87095a178c309864f03820a9c54e806d18520fbc01c81d318fa45cc37781ab168d047e20a8a9d194503ae0f2802b012a0cfc27c4039865a0d5a015c1e518b2046c64c8143034602547c48be301d6327c09d848f025232443498b47005604ac643811f0736092c01c411f81aa3e24225844907de102c0eb8253078500e66508039023d04ee5f1813b193d046e0d181e5030e31a205cca5f1311025608d8095034602e40f08a688173025412481e50171046e0a780950492046a0a7c9c318d1046e66f821519f102560d18af10346025463482a318b20a9c61481d305163e245f183d501d61a5204ac1a3219e07946348be3023601b40a8814f03ee326462c812107aa02e4105809509ba04b478b841500420ca41278314841724a42478491193e321c71b91388237068c08d81f782ea068a0f2caf10345077e478816111f5070622a81cc836f0bac4c541a382fe1c3a0c2cfbb09b104de02c926880cb061419a80dd1cbd008e01181a309a616846a583ab026e01b403281b7034e05bc263866d0656121c0e085c1027e082418341c1836e04dc036806502de068c263861309a6196a0dbc5a106a242fc6a583ab036d04de2d08351217e352c1d58137036f17140db413786a2168476990bf026e06be1cd844100a904de2d08351217e3b4c93e81af0aae04da0d7ced30aae0d442d0927d1a96069c01190bf1da6015404f832b00ae181c1bc8c6e8047068c0118d4b1da60e6c2d08351217e110402a811904321232011c1a308ea16841a890bf1a9649f40d7829f004506be032811908ce35e20d1c5a106a242fc76983ab07d61d9406d8d7907364dfc00f84c723e20464244419b829e0a8c10041938c6211120c4c2ef1eca07244db417984560c620bbc65902250596165831e82c71684030414184fe072208ec5c104b9042654b927281db1724191409988b20a1c09e404b92e60264217804b0132169c17f896f12e218ec26b80ed118e13940c980dd1165012e04c85a705fe25bc0258f41244a40bc4b8830b02b24a9426b8109023a28f40d181ef014208fc12687e0823b1e6c06e8a1a8213144c33b40999f6a0262083cc9f1c1231aa04cc977082225bc17e827f01323f8408389af12e20bf42cf886f06161644132922f0dc61cb41ce826b1435041e17e897104fe08a40ac810706164792083c677089a1a4204cc96f020e09fc17e88ff148225c4272809902b20bcc185850d252d02664b8827f05fa06bc51d822b013211341858676820f25c47da8203020e26bc132858b0a2a276c0848a43138e17dc0cd82c504ea3fec74786c30ad21cb41ce92c114361ca450841098a2a0bf4074410792de25c42c581070eda1cb408489510b4a23dc132839d00c2257a084c5b1086a373c47b410789ca380449340fb85fa09fc14b406187560d5200bc01500c2294a00ac4e50249004e11f80148007000c4a586590025000e083801701f627ec1db8a07021205044f981790b6646944d4800312e2047482440038b323c246ee875f140a1bfc396800324720cdc29b4141876e004c00b80fb13f6041c0848a070b86195c4e98043128e16bc301814112e227fc50e921e8283412425f856500ba0d7430a8543080a3b52084c6210be225c422a9049097e0502083c01701f627ec31083b709ea05e4221817f09b6324200bc0fb0026170c08384df0cae0c2c2b6893f1292005c02189470b5e042481a890a8213250431083b702120c94824845502833e243434109886a0edc49e85f108d246944a281db11e1041e1db810702f20884282810913e1041e07d810709ea27f44fc84350a0a042699b8720820f170c32b830b01f616640838fb30d9a1d5c3b08763086e10c421a8e0b0cca199c41288210a060c7c16482c70e1a291c50041078b3221a44ea40fb824a3d144a040138b86194c185865109be03ec6a081070f3a0494490893f1282251476d86050c3a114c38b87150e361c6470580130ae21bfc34e86670ec21c7c4858e9312962a4c478800d1f7a140c37d8177063e3f6c21b82c706f9041e07d8d410212251c0838543024a24fc4a08b111291)) (q (ReplayFast.packedGroup 6 0xbf4006802f000a00d4016801f04b205fc01c88eb0042031a01cc01d0282002a01ac01d005a002c13f84f90392007c00e92af001500be005886f003900b67da801c8043046423a8080803f002c00e822b003a080c005801d04fe0bf400f909f08be0bda00fc00b003a09fc17e8ec9014e427c00285a51eaa28fc6af822b01fe0b4c22d807b01f60ddc052801f079e02548e086091ece05140e081bb095d007e005801d04fe0bf476480a7213e00142d28f55147e357c1a780a502fa08ac03881d9089e01fc04280fb02fe0f9c071847302de185200ec17f02da007400f802118d20d0c00e801f0042001469a81cd003a007c010802d024a016c84f904f08361582016c00b0cb205dc0c2847508f611fc309402180160034002878308724b8a00fc125003e0074006802d0042044c387862f054a09343e78c728043007c00e800d0c620082016c01f003a003432c8021807239f200fc00b0546007c0bb834303c5007e00e800b0546007c31883430c25007e0028d3500160a740c781c10279007600e8c43003a3b143188c48803b0074002800d030e019a00ec005005e0032005c00b0cb2007a005c01d001600340bf8005003e100401683030c62165c20d802101d100b6005800d02fe007400f84010b2e0034005817f003a007c20090cf08364124016401f82261604006801d00161a8200ec01d1f6a05b200ec035003e07bc0b5801d09f500d600f84f903de3f440b584fb02da002c0bf80f305d219c401a82110292364c02e810b047e101c591809c803f05b40bf8005003e365c6c9812d1a6a23ac1728c6a803f05fc00f8ca7003e05b40c488eb00de071c01a85c5021608fc046401f82fe0fc403781ef02d6007605e817f0765002e005807f089d002e0058659003a01042ad80aa803b001406c80a90b4a018c00f80fd0016013400280d90152007400f817f024a041c31881a91fc20bb40d94107800a036405485a500c6013416f817f0c76055401a80e991d6327a06cc04d001605fc1d9821a815700140558d790b4a086a031c6590015013600586590083002c0bf80410b8a2a7403781068083002c2bf801f05ea18c40bf85c5024d007600f800502fe34d402d90ab242a430c06c82cd25c6169400e83af043607ac0f6812f017a076411785bf1b96013403784fb12663064652401f801a05fc002830302da048c6058c69030e310c86192e300c6007c0f5824d0b8608d40748c60801700340bf80050072002c181816d188600be0c38c0a8017010401784f909ee170400580050ab602ac7ba81a2805f0104002864702fe00bc1818211006a012c085863509ae0f74972410b800a0c0c025817f0b3e16943198d530e1500be02089b70c6e00bc0de400b857600e4020810b01b600148a6817f09f213dc0f185c10bbe18446b38ec7114e31bc1da86ed0c6606fc005410b800a02ac6bc85a5043619d494f84f88073001490a80d9240216947638ec90e56185c33a80388083049476c800d000a05fc0858ca70866071c45d804b006a0104044402188aa1bcc1e3802081fb018427d40f784ca07d411440698a0e01a2062c4b509c21c42050c72d0842490a043c42d07f60fe40f0919680f310ec2a585ca80d318142fb90b080b700148df403b8dca190a01cc03b000b05fc002403782ea458c09e402d91d631aa002c02d000a13e44758106805b0014549842f0cb205fc01b800d02da0ac476c8f7509ae00b415886591db22a4c00680051eea170c217816d006e16040bf85a703c639f42ad83ba805b0c9405c8c1a804f17040ff4005801a00140b68fb5007200140b680fd0bd60f1c177817f004e31ac15b806e804f00e4002816d01fa0bbc15b84fa800b00e40028027005a05fc18c87cf18c100b67d7817f03fa0a1c14282f500b62a740378c6a804f01a4002c027007217ac010817f01ee39f401c80270bd6008407b8087024a169c31a82ff02fe11941168227005a02845bd84a5185a3b140e88079018a350414680b9192e00142168193193a02cc1f491c6814305fc60d408785fe05fc0908227010e048423280a0824305fc18c87cf07e500860c880210b2d03de32c863105fe009c0bf80350256165c2008465044e05e4050c319257502368ee816b01ee176a01cc0270072072432c813d085e00dc22e84d704a2128c04685bb03f612c402c408d804e00e4006842f0392165c2d386590cea01a401a817f0e5e05a401b84d702da39f411683dd1eb63bea01cc03908ba04f201cc1c9004e04842d3817f0072028426b808d0c6a18ec0bc800d080211941a992ba811b00e4046831882f305fc093c4fb00de327a050c039011a0c643e780dd048d02360fe8478810f13ec1b240398b4e05b40b5808d05fe3d4403f81d90fc1009e2d3902f060202840e48027027a135c22e845b0072021c02c8127042e34940ec85268143474c32c827f0bd605e43e780a1048f05fc27d806f18e90286140828300b500e6180902f08ba115422d80270052028426b4027804e007c01c403b9ace00ea121cd290c9a340211dc2bf126508de17e8c68846b0a2c0d991cd068103a6074891e827317ec09c42298b5e1cdc1fe4215858a0d2a108c45507960082107c5451aaa1c9c237410b860610ca074c30f12150226092846101d248440bf932b041e1144085808909be246c4768a3906b6) (ReplayFast.packedGroup 6 0x1a6046848b010a384427b8073009a01a404e408580e60034017816d02fe03f46054073814a016c245807302da003407e812502fe1e6c605802501ba02a2039c05b0002170c0668e1104060c5c6f8827f045602649278f4109ee3dd40bf813f226a05ac0458085019600e401183ef00264d6c0398d3506de2dd45a38b23006a04d41f28c9918523244059819707a603bc0a140a5824a138404484b5013a394402d80b1004a037401c82650b2201a402684530e6243f42b3856b02b2493c0338669248e39a40ca85f50da600d439691e7203901a6229861d00b6037401c826500d2085401a816300cd026e04d800c80df44040064011804a13f400880a7130216346f78978802300940378011024a0094273842d0bde0294221801f1a5102962c680a51bbe26344cc80f31da61cfc29a40a58b1a1db43b4872d01e60f6483e898480230494012806f094e00444c6406f80f61c74046402580de01f40b883170b860092037c96902f6029495487571a6e25b40378e01124901f603e817d12d901f6052896912be4c1c3ab8d3700f905f60be80951a9d05f6052896912be4c1c3b1866702e205f417d88f5245e0c2c0bc417d801a02944b4895f260e1d74360890f1f9a24920bdc96902e202942f8895f0be6243c13f81c912c20494419832f12d905e62e1801a82ef3f3400641719276258c0528925001300240064169815a00320b3c63d012a03fa05ac31b01690546112823102a101e603c80a881db1c6c3b181f080f308ac00e401582e223cc0b488f702ce23e400a8e9311fe3b4c79b80230a86240447a85b71cae05da00ac903002a241c47d87571c16059c47c817711ea049439883a70ace05c4479816911ee008c47f85ef09c21d8433284b9136a1d8c333875f0e5a19f43c5817902f601e456e906f153224042a18385058603b447d816711f2049427086cc82f710f428241798bde099c2a68ffe82ef059c47c92db11f505c60b388f911f63d14092416991f6059c47c8ef90249059e0b3858d1205059e092890311f618a43af87610e6619940b388f702d2071447a416988aa240c00a890709ea412408d84bf0aca017447789010c2a0d740d54167802a241c47d86290eba18642f884510fa623d46a084f522ea23bc0b380431201059e7c28e1104f623c200ac8fb0a2e23e40e588f511de11dc2ff8167120216d400a871282cf23bc2ff8399120623fc2f788de829f0074219414583de3f42095c2431a5503ce6f586631c8a0aa2071cdc302cd004e324864d0af2004c2f582f1003e03cc00e85a1001e48240714013812a08ac04c813d078e1924326801f02fe3f4400683db14fe34d477a812f04022f6463080130d1e314415a80011265043e01481170339042e00189388213353401140c386a2030c106848081e31e043b48dc51c52351a00dc01b09be195a00dc02502160034092810912d20294492895f12c6006c2c683e320ce1d740ac86c101e23f34487410982120f8c3ab87611c161994282842d048a25ca084c05b01120424046410b89ee195a040c93300b625cc4be823b0eb5006e4928081127602944af896304f616342f8845100363fd2040c30d0216019c49d810f1279009632b802512d2016c49984df024a0034110895909ee26240e48455097e00240408948804b0c9432b84df09ee072422a8025025602061428099043e08ac006817f003a31a40098eef010234d40d94013890a42d41a383db00261e0a095c12502da00340bf812b015200bc140828300d504ae6308c0b021603f40b0858d0d9a10b449d4025804a049e221812382fe007c64841218a8a214c6ec8594822300bc219410784ea496a07fc0ab0225039e12f812481af053c52983f7149902c625a8362809f08ac22a8094801f02ac0bf82d1051e1924326828b0c16182407f85eb009e479415182a107d2025400f804908c205ec06b827104260edc007883909ee06a4042807316460e0c1f7868b020e04440588bb101ce2de2088cb691732039e07380b2816307541a2866101622dba083cbd117ce0d145ee404f81fe013c3248609015217ac16782c302da007c08384751da60abc01681b1031606a2083c1070222019c01c809d03ea099418692328223041c1f187630cce0c7c1ba82650645042e495830d1281041e499897300b62524481823b1f8503fe305822b027a07dc14c801f012a42d40da800c809f182c07f85770b0a041c09e81cf03ee0a0414c828302e208f402c804f0ef9041e2f5801f00923dd207fc64901fe042c0fb40ff81fe1924083810b812a007c22c84570b52044409f41078c1604f40e782990506025400f8485068e044485e40ff8c92182c119823101fe04f414c8095216a007a07fc5eb01e60aba067c6191f15001600280ce81fb00140db4049800a012207dc00507c103ce0028a6681d3001493740e3800a188a06cc00524d9033600287c68157001432d40a9800a0c1a053c00512fd0296002896a813b001449a4095800a1362046c00513150226002897480f700144d24067800a252a031c0051339016e00289a0809b001448e404b800a1352020c00512b500e60028904806b00144cb402f800a0c12016c783001900860668986803f001426d401d800a0c22005c4f911d6067c002c01f003a0034002804b09ae0222002c17f0016007411b801d0016))) (q (q (ReplayFast.packedGroup 6 0xc5c000868d1a6a388c6dd8023003e01142bb8e1109ee080c2e1863d04c2004c034812300ae3282022c5eb1f7e07bc70884f723d20d52011c31700f2000200ecbb70c29005618b800f003e05fc31e801700d2006c9a38014801f011c00781450045003e708817f002e0c5c000868d1be218f4131804500a6007430a836f001e01a46508c9100af171c0284053862e006a023c2030b860c5c7df80d90b520812022c065062e080c70885c3008e006c5db82611b5e0f7a00dce11003644d47a0804501d22a6c32481ef043d0116143807f043d006e7a0863d002e170c32b84df024a01a401e801b0b1a00643668435121a254c0228954802709246d791b88003488c2e180010c7a005c329865700a6353c009812500d2163483a804b0ebe0994396839d00c20092029d0c11ea20a1c10f4001a3ca00042ad8d77003e31a2000c1790c7a005c8a284f50032049403484df20ea1d5c705800110ae488c0ac8073122a2554162843519b9000600b8019228a13d470182b30b82194c00090c100a6012c1328b9b048209246dd922124f203ac634828700260342029d0c10c2a014c2a989eb04de02ec7d140318062049202acd6b079a0dc2028d07502661d8c2a186671c1a1852018c06900ea0092016c58b0271008e18b8208802f00b44998031024a097c00b897308aa137c08d90491f1212fc0e485650d1e0a3c02e81dd01f214cc1b490d70a3e008c42b80bd0126052c162891a805b016c4c4802d129200dc006402d8062016c4c48125005a0c2c05a8317134500b602d898906361da401680250396268c023c5c3007900b68ba802d134500c64be8125008e00344a4805b1312297c018404780b62624092897d09c2011c09489a2808f25f4092800d00b6262427084530f7a1f0400b89730c323d14076831b12b21aec39080230a0614144ca84b70b2617bc749882b0eae0094705811d099a1cc400a815b02be15bc1d38f2f126610fc302870304fa197a01bc47102c2175c07184cc8063038c880402f86fe0e1c54c401780b611841f1875d005e17c430c893304f6005c4cd8f8508a2262200bc017006e170c01e805b08c204941f187571ac624cc01782d50476011c2b1803100fa1f4c4c4403da2ea006a01bc461006e00be4a48017007a056402d8fbf1c220c5c2e1898904e6137c0d08933003618148a1897c802f016c2f886270eae005c01789a2807b262402d812508c225241f187571c1643f47cf897d01ce450c00b403785aa0202017cd37005b3d5c49940239e6e3b4c01180370a8625f44b4898905b6266a011c02d1a963b4c0f483510b420d3c01181a5005e131c05e832a805f01540d780a324f900b601680371a963b4c0f483510b42015c03d90cf1e6e008c0d28051030601540a68115005e49f41168223043a0324375803d001a02e4605403d834a1684036811d03ce104c6ba88eb0ba500be02b85a1005e01840b6402f80ae008c6a58ed303d2014401e80c307ae01ec02a8115029a069401683ab06a2020c12e800d017200ba041c4030816346c155402f805e302a03dc5571da5015e01b8ed31e6e411c016805702ea352c0d283510192195409b40579da63cdc01b854300ae26cc4dc89ad05b626c202bc02d1da63cdc01b854300ae27244e589cd05b6271202bcd4b1da600b410c81950206016c2f9859b027a3524226875d0d820a4c13a89e113b242244ef402d9a9601640168475053d00b66a68023006e3b4c79b904700f600b40418d4b034e3b4c0f4835100ae121408f81cf06f200f404f810e80af0d3c02c8d4d00f6352c0d38057013e05bc05484868107352c0d383510b42039409b828308b203e4080402d80b2353403d8ed30b420e6c1eb810901be020c0b9802c81073b4c1cd80590212112406a83d7078a01ec6a5808308da181c1bc8432810715fc6a581a7065605b4047407f8c922a6a016c0a9005901666a581a71da607a41a885a100fe41a4244845900b238541f580db007901fe6a581a71da607a408b811900b2077a03dcf37006e3b4c6a68023208e352c0d383510b420264115805903a604fc03d82a1027611b430980ab0c92192c707407b9a96069c79b80371da6353401190470132095c1a881d300b208ac13f85a101a60bc403f83eb026e0034243847502a6035c27b80c6806f00dc0a0803708aa0d4434781c9040204b404c8083050a3b8c0368649015500de03d845506a2352c01b868e80f711541a88d4b053e1a3a018c4f5006101ce6b890df12a5005e00b89a280d3010c03d404b802a00e2018c11b06d600c4086845508ba12bc09780fb07563d8404b404380b601a4020804300e60494053854f0119010e04e80690082016c0338085061a049421a8043004a110c04684e3009604aa021c05b00d2010404280890b860274033809b024a10d413d861f0b1e350427a91750086018c2848603041e00d404683a308a2029401c81db009a17e43ec86c50dfa065428c8f5a814b187c2c780f681370224034804100b6029c09280c501190216042802500b601a422180410856048a042c09d00b601a4020858f010a115427a81250236159482484bf086a018c1ae80f90a6616bc30180f4810b02740348041014e019c0468453013501a6006809d00d2029c0398067024a016c916803901ba0094070808c80e7170c18b91430035) (ReplayFast.packedGroup 6 0x1514237906f00220c9c2e6802f04d22b72009c00900060004005891f000a40cc3ae875f0e5a24dc2f986c11ff606540838103001e001c4cc8507058a1d5c30c803f1d3e150c54c83370d1e2604853844d090a05fc3068c5e802300140908124800f001c9a28d4b0a86267c4ae88530249003e005814e801300142c6800b001217cc4038908801300140018001015610cc09285b10b1a002c95480330ebe1d5c3968d3723de24a40b3934102623a9c0cd854309f6437434790831e1a435c1a889228007002c00180ab0221000e0058009121600142e189210006012c0c6800f1db9000e004800312720494002800b121640cc3b0866501ba25040e28024801f00240018939024a0014005890b20661d5c705875f0e5a1ae42f9858d04ca0e7401284f5128224fc398856f0ace1e1c75790a9032a497c4a2400b8012003c008894d0216002c02580050012003c00989451d261d843328011129a005c092894103f20714013802480170014004800f0026251400b800b0032150c00a812480330994749875f0bde02842b490a8802b001400b858d04ca00240078013128a3a4c3af872d073a0094008894d2132251c2dd875d0e1217bc490853b0a160e141ae893f0586181473b894108a613843d082b90929004e004800f0022253400b800b000a004c2a18f870096099400a8059069e492c80e893d069206542f8857b03e615a401885c10f290056004800f0022042c4a640138012003c008894d0026251c2a884a10096042c00b82650012003c005800500b2407449e81950be242a42b4857a802700240078011129a005c00580050b5e000c49c85c300b224f42f88fff26c6098c8ec804a8023005c0078009000a2064490400f8016000407f400b8016013c00880050012253409287cf001e2502008c00b0012001402482810506005c83a87630cce000c49c85c300d600f4025830b245d002e0bf80110002002a008c1250012001449f894108a6138418d87210a0612cc008804b0302005c3ab82651c1627d40284011801200144a08125012a007c6a689450b261e2406e80248013004c002801b00220c347d386df0012358448a40138022006c16a8005121209dc00987cf126e475c3a780f10bca24a426f85fb02ce24c422a811b004a13c44954013802e0494008890904ee1e4c00d80050b1a40cc00c875f0eae1d8c01281790e021cb46b186670b660c2c1ce8f1d10d609a42b78165010e138c49540118036001400886270eae382c4958013125201bc092401380260044493892b08a2001400d80150c4e1d5c7058125055200948ba830b24ae003200ac0130022059c49b401180360b540029285061a09ec0088a551e35004609280050036004402580130c4e1d5c6b18e2703e60c3413d8f1b02b23e9c36f82d5001a02540bf81611a9e044c0158321063e31cc4b7801704c60b0c6ca864d0eb61a348ec825b0c2a05544bc81bf00a9004e00d80110096004c2d18f5d035a35340068337003a09ec18680050c4e3c6c00a816112a90076008804b002600346a682d5000a248c7d987571c16358c49580ad006e02fc01089368027006c00e802304f60c34006801305aa00140eb8f1a80270b540b6800d000a3e9c36f827b061a004402585931d263c743ab816102ba358c71385c30ade00a409e8281050601ac0094029800a113422a8e8512f1004e3d88955002600940928429024d004e0028e930ebe1bfc33e851d0b2600341f7812502fe007c70280130642081c00b80af059209a47bf80b68047007416a8005125624bc74987571c16358c0068161006e0b64010c4df0616079432b401d803600740028e930eae358c16a8021126e29549204021800a0e840b4892a803b001449792851331006e00285f10036249c004896e803700142f785d705aa006c4978985001a075c267401b803600440258d4d003600440258f870a86128400b800d000a41d43af872d05aa05b4092817f003e30540b0802110a6255200dc0050be624240048914802b1d5c6b18e270ac61d8c33387571ac61d7c37f830d1c4e07cc2b783c10122386411c4011800a07d40088015126e389c7168763030100560028125061e00542ea85d9212e20b200ac005028e49744954011802e001409281810eae358c734859b04ca1d7c396839d0415001600b809d000a01a402685ff0622374c1628e80800b01a404e85ff0622005413f801b0086072400880a700d216c404680050f5e010406e803904ca00ea00dc069013a17fc1888dd30eda1cb433e801b006a162c00a8089003a00b403180230a861ee4014402d8b1642642a28029809622fc6aa81951afa0102011c01d002a09fc034809d003616fc011853d244a00e46d6805f05860ab417c8614804707bc13f813d0b7e3c8c29e8331038600a4038808b08be3d940a48d5f02a241da00ec04300d202742ff83111ba61db4396801b006a162c131802d088e018c2a18125073a02ac01286110c1e0d9c7d681568037027400b801b007201a42ff83110a1a374a00dc09d002a209c02682c500d20c4400d86c71cce06e453280631d0237da00dc06906221b8418f4015802e0274033806910da03f4006401388620cec1de400f89ca02d2000c3170036170c18b803d002a005c18b80010d1a170c01180450aee003c060801c801f005c007801504c6)) (q (ReplayFast.packedGroup 1 0x25da003c00500060004004800b123e24dc819875d0d8217cc0838ffb032a1d7c396867d0f9a1634230800f001a041400389990332004c03b899f019e) (ReplayFast.packedGroup 0 0x5c00180010156001400580030002002448f90330eba1b0449b800702ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26800 : (runProg 6 (evenMask 217) (s26800,get4 s26800 0) p26800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h30 h32 h46 h64 h78 h79 h87 h91 h96 h109 h112 h120 h122 h123 h124 h125
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26800 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4314 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5562 u109 109) u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2008,(R (R Z7289 u46 46) u64 64),Z2008,Z2008⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z207 65),(R Z4694 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1270 121),(R Z6110 u16 16),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u122 122),(R (R Z7467 u16 16) u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3385⟩,⟨⟨Z436,(R (R Z4916 u15 15) u79 79),Z436,Z436⟩,⟨Z1544,Z6630,Z1544,Z1544⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7783 u46 46),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3684⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z5028 u15 15) u79 79),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1833 4),Z6976,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2747 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4405 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z5719,Z1113,Z1113⟩,⟨Z2027,(R Z7398 u16 16),Z2027,Z2027⟩,Z3158⟩,⟨⟨Z264,(R (R (R Z4749 u15 15) u78 78) u79 79),Z264,Z264⟩,⟨Z1325,Z6246,Z1325,Z1325⟩,⟨Z2224,(R (R Z7484 u16 16) u46 46),Z2224,Z2224⟩,Z3489⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4952 u15 15) u79 79) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z6706 u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2602,(R Z7831 u64 64),Z2602,Z2602⟩,Z3759⟩,⟨⟨Z891,(R (R (R Z5052 u15 15) u79 79) u120 120),Z891,Z891⟩,⟨(R u53 Z1874 53),(R (R Z7072 u16 16) u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2785 117),(R (R Z4074 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4548,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1156 87),Z5778,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2060,(R Z7423 u16 16),Z2060,Z2060⟩,(R Z3233 u64 64)⟩,⟨⟨Z334,(R Z4858 u78 78),Z334,Z334⟩,⟨Z1365,Z6354,Z1365,Z1365⟩,⟨(R u124 Z2276 124),Z7586,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3566⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4971 u15 15) u79 79) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1735,(R Z6785 u16 16),Z1735,Z1735⟩,(R Z2665 u123 123),Z3829⟩,⟨⟨(R u87 Z950 87),(R Z5326 u91 91),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z1949 u46 46),(R Z7127 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2846 117),(R (R (R Z4107 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4628 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1181 87),(R Z5970 u16 16),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2136,(R (R Z7444 u16 16) u30 30),Z2136,Z2136⟩,Z3323⟩,⟨⟨(R u68 Z379 68),(R (R Z4888 u78 78) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1474,Z6462,Z1474,Z1474⟩,⟨Z2402,(R (R Z7696 u30 30) u64 64),Z2402,Z2402⟩,Z3616⟩,⟨⟨Z609,(R (R Z5003 u15 15) u79 79),Z609,Z609⟩,⟨Z1787,Z6914,Z1787,Z1787⟩,(R u53 Z2724 53),Z3878⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1970,(R Z7197 u16 16),Z1970,Z1970⟩,(R u57 Z2927 57),Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4334 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z5576,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,(R Z7296 u16 16),Z2012,Z2012⟩,(R u124 Z3096 124)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1282 u91 91),(R Z6154 u46 46),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2188 u122 122),(R Z7471 u16 16),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3417⟩,⟨⟨Z456,(R (R (R Z4937 u15 15) u79 79) u91 91),Z456,Z456⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6650 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7799 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5032 u15 15) u79 79) u109 109) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z7028,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2753,(R (R Z4050 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4472,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,Z5724,Z1117,Z1117⟩,⟨Z2032,(R (R Z7407 u16 16) u46 46),Z2032,Z2032⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z279 u78 78),(R (R Z4801 u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1336 u122 122),(R Z6306 u16 16),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2236 u123 123),(R (R Z7488 u16 16) u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3496⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4957 u15 15) u79 79) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),(R Z6727 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2611 u122 122),(R Z7837 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3775⟩,⟨⟨Z901,(R Z5108 u112 112),Z901,Z901⟩,⟨(R u53 Z1891 53),(R Z7076 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2789 117),(R (R Z4084 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4574 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1161 87),(R (R Z5792 u109 109) u120 120),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7430 u16 16) u46 46),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3245⟩,⟨⟨(R u4 Z346 4),(R (R Z4868 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1400 32),Z6378,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2290 u112 112),Z7641,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3585⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1744,(R Z6790 u16 16),Z1744,Z1744⟩,Z2672,Z3837⟩,⟨⟨(R u4 Z973 4),(R Z5386 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1955,(R Z7162 u64 64),Z1955,Z1955⟩,Z2878,(R (R Z4116 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4648 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),(R Z5990 u30 30),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2157 u46 46),(R (R (R Z7449 u16 16) u30 30) u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3341⟩,⟨⟨(R u1 Z392 1),(R (R Z4899 u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1479,(R Z6478 u46 46),Z1479,Z1479⟩,⟨Z2407,(R Z7719 u46 46),Z2407,Z2407⟩,Z3633⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z5008 u15 15) u79 79) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1802,(R Z6932 u16 16),Z1802,Z1802⟩,(R u53 Z2729 53),Z3882⟩,⟨⟨(R u68 Z1012 68),(R Z5508 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,(R (R Z7201 u16 16) u64 64),Z1974,Z1974⟩,(R u121 Z2943 121),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1100 u30 30),Z5671,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2018,(R Z7300 u16 16),Z2018,Z2018⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z228,(R (R (R Z4740 u15 15) u78 78) u79 79),Z228,Z228⟩,⟨(R Z1311 u30 30),Z6186,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2198,(R (R Z7475 u16 16) u46 46),Z2198,Z2198⟩,Z3425⟩,⟨⟨Z464,(R (R Z4942 u15 15) u79 79),Z464,Z464⟩,⟨(R u32 Z1560 32),Z6666,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7810,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3733⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5040 u15 15) u79 79) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1854 68),(R Z7035 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2757 53),(R (R Z4060 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4490,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,(R Z5732 u112 112),Z1121,Z1121⟩,⟨Z2041,(R Z7412 u16 16),Z2041,Z2041⟩,Z3200⟩,⟨⟨(R Z303 u15 15),(R (R Z4842 u78 78) u112 112),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1340 u122 122),(R Z6322 u16 16),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2241 u123 123),Z7514,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3503⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4961 u15 15) u79 79) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1700 65),Z6740,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,(R Z7847 u64 64),Z2635,Z2635⟩,Z3784⟩,⟨⟨Z913,(R Z5161 u120 120),Z913,Z913⟩,⟨(R u117 Z1909 117),(R Z7080 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2808 53),(R (R (R Z4091 u15 15) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4596 u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1166 87),Z5802,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u57 Z2089 57),(R (R Z7434 u16 16) u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u68 Z365 68),(R Z4875 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 Z1436 124),Z6402,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2320 u46 46),Z7661,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3593⟩,⟨⟨(R u68 Z587 68),(R (R Z4992 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1755,Z6818,Z1755,Z1755⟩,(R u124 Z2694 124),Z3861⟩,⟨⟨(R u4 Z982 4),(R Z5414 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,(R Z7188 u16 16),Z1962,Z1962⟩,(R Z2884 u64 64),Z4126⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4660 u112 112) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1234 u96 96) u120 120),Z6010,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2166,(R Z7455 u16 16),Z2166,Z2166⟩,Z3355⟩,⟨⟨(R u65 Z418 65),(R (R Z4907 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1495 u125 125),(R Z6518 u46 46),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2415,(R Z7728 u46 46),Z2415,Z2415⟩,Z3644⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5014 u15 15) u79 79) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1815,(R Z6939 u16 16),Z1815,Z1815⟩,(R u53 Z2736 53),Z3886⟩,⟨⟨Z1018,(R Z5534 u109 109),Z1018,Z1018⟩,⟨Z1982,(R Z7238 u30 30),Z1982,Z1982⟩,(R u57 Z2952 57),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,(R Z5704 u120 120),Z1105,Z1105⟩,⟨Z2023,(R Z7305 u16 16),Z2023,Z2023⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z250,(R (R (R (R Z4744 u15 15) u78 78) u79 79) u112 112),Z250,Z250⟩,⟨Z1317,Z6214,Z1317,Z1317⟩,⟨Z2217,(R (R Z7479 u16 16) u46 46),Z2217,Z2217⟩,Z3446⟩,⟨⟨Z482,(R (R Z4946 u15 15) u79 79),Z482,Z482⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6690 u46 46),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2581,(R Z7822 u64 64),Z2581,Z2581⟩,Z3739⟩,⟨⟨Z879,(R (R Z5046 u15 15) u79 79),Z879,Z879⟩,⟨(R u68 Z1862 68),(R Z7068 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2761 53),(R (R (R Z4064 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4530,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1125,(R Z5743 u120 120),Z1125,Z1125⟩,⟨Z2046,(R (R Z7419 u16 16) u46 46),Z2046,Z2046⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z311,(R Z4853 u78 78),Z311,Z311⟩,⟨Z1353,(R Z6338 u16 16),Z1353,Z1353⟩,⟨Z2249,(R Z7562 u46 46),Z2249,Z2249⟩,Z3531⟩,⟨⟨(R u4 Z548 4),(R (R Z4967 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1718,(R Z6781 u16 16),Z1718,Z1718⟩,Z2658,Z3806⟩,⟨⟨Z917,(R Z5183 u120 120),Z917,Z917⟩,⟨Z1928,(R Z7091 u46 46),Z1928,Z1928⟩,(R u53 Z2820 53),(R (R Z4098 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4620,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1177 87),Z5856,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u121 Z2119 121),(R (R Z7440 u16 16) u46 46),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z372 68),(R (R Z4883 u78 78) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1470 u30 30),Z6442,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7686 u64 64),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3609⟩,⟨⟨Z599,(R (R (R Z4998 u15 15) u79 79) u120 120),Z599,Z599⟩,⟨Z1763,(R Z6886 u16 16),Z1763,Z1763⟩,(R u124 Z2707 124),Z3874⟩,⟨⟨(R u4 Z989 4),(R (R Z5460 u91 91) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1966,(R (R Z7192 u16 16) u30 30),Z1966,Z1966⟩,(R u57 Z2918 57),Z4150⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4676,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),Z6054,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2173,(R Z7461 u16 16),Z2173,Z2173⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R (R Z4912 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1499 u125 125),(R (R Z6566 u30 30) u64 64),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z7737 u30 30) u46 46),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3651⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5021 u15 15) u79 79) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u4 Z1825 4),(R Z6944 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2741 117),(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨(R u117 (R u87 Z1053 87) 117),(R Z5551 u109 109),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1998,Z7275,Z1998,Z1998⟩,(R u57 Z2956 57),Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4322 u91 91),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5564 u109 109),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2009,(R Z7291 u64 64),Z2009,Z2009⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z208 65),(R Z4714 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1271 121),Z6122,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u122 122),(R Z7468 u16 16),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3386⟩,⟨⟨Z440,(R (R (R Z4917 u15 15) u79 79) u120 120),Z440,Z440⟩,⟨(R (R Z1547 u78 78) u96 96),Z6634,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7784,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R (R Z5029 u15 15) u79 79) u109 109) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1834 4),(R Z6988 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2748 117),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4406 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,Z5720,Z1114,Z1114⟩,⟨Z2028,(R Z7399 u16 16),Z2028,Z2028⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z270,(R (R (R Z4750 u15 15) u78 78) u79 79),Z270,Z270⟩,⟨Z1326,(R Z6294 u16 16),Z1326,Z1326⟩,⟨Z2226,(R (R (R Z7485 u16 16) u46 46) u64 64),Z2226,Z2226⟩,Z3491⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4954 u15 15) u79 79) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z6710 u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2607 u122 122),(R Z7833 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3761⟩,⟨⟨Z895,(R (R (R Z5053 u15 15) u79 79) u120 120),Z895,Z895⟩,⟨(R u53 Z1879 53),(R Z7073 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2786 117),(R (R Z4076 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4552,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1157 87),Z5782,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7424 u16 16) u30 30),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4859 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,Z6358,Z1394,Z1394⟩,⟨(R u124 Z2278 124),(R Z7588 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3568⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4972 u15 15) u79 79) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1736,(R Z6786 u16 16),Z1736,Z1736⟩,Z2666,Z3830⟩,⟨⟨(R u87 Z956 87),Z5339,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1951,(R Z7144 u64 64),Z1951,Z1951⟩,(R u117 (R u87 Z2847 87) 117),(R (R (R Z4108 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4634 u109 109) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨Z2140,(R (R Z7445 u16 16) u30 30),Z2140,Z2140⟩,Z3331⟩,⟨⟨Z384,(R Z4889 u78 78),Z384,Z384⟩,⟨Z1475,Z6466,Z1475,Z1475⟩,⟨Z2403,Z7706,Z2403,Z2403⟩,Z3617⟩,⟨⟨Z618,(R (R (R Z5004 u15 15) u79 79) u109 109),Z618,Z618⟩,⟨Z1788,(R Z6916 u64 64),Z1788,Z1788⟩,(R u53 Z2725 53),Z3879⟩,⟨⟨(R u68 Z1006 68),(R Z5498 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R (R Z7198 u16 16) u46 46),Z1971,Z1971⟩,(R u57 Z2928 57),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4338 u91 91) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5656 u112 112),Z1076,Z1076⟩,⟨Z2013,(R (R Z7297 u16 16) u30 30),Z2013,Z2013⟩,(R u124 Z3097 124)⟩,⟨⟨(R u65 Z218 65),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1288,Z6162,Z1288,Z1288⟩,⟨Z2189,(R Z7472 u16 16),Z2189,Z2189⟩,Z3418⟩,⟨⟨Z459,(R (R Z4938 u15 15) u79 79),Z459,Z459⟩,⟨Z1553,Z6654,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7803,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3727⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5034 u15 15) u79 79) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),(R Z7030 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2754 53),(R (R Z4051 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4482 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1118,(R (R Z5725 u109 109) u112 112),Z1118,Z1118⟩,⟨Z2033,(R Z7409 u16 16),Z2033,Z2033⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R Z280 u78 78),(R (R Z4812 u78 78) u91 91),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1337 u122 122),(R (R Z6310 u16 16) u30 30),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2238 u123 123),(R Z7502 u30 30),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3498⟩,⟨⟨Z517,(R (R (R (R Z4958 u15 15) u79 79) u91 91) u109 109),Z517,Z517⟩,⟨(R u65 Z1692 65),Z6732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z7839 u46 46) u64 64),Z2613,Z2613⟩,Z3776⟩,⟨⟨Z903,Z5114,Z903,Z903⟩,⟨(R u117 Z1900 117),(R Z7077 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2805 u120 120),(R (R Z4086 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4582,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u87 Z1163 87),(R Z5795 u109 109),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7431 u16 16),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3246⟩,⟨⟨(R u4 Z347 4),(R (R Z4869 u78 78) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 Z1406 32),(R Z6386 u46 46),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2316 u46 46),(R Z7643 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3586⟩,⟨⟨(R u68 Z581 68),(R (R Z4977 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1746,(R Z6791 u16 16),Z1746,Z1746⟩,Z2678,Z3840⟩,⟨⟨(R u4 Z976 4),(R (R Z5393 u109 109) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1957,(R Z7168 u46 46),Z1957,Z1957⟩,(R Z2880 u64 64),(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4650 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1205 u23 23),Z5998,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2159 u46 46),(R (R Z7450 u16 16) u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3351⟩,⟨⟨(R u1 Z398 1),(R (R Z4900 u78 78) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1481,Z6486,Z1481,Z1481⟩,⟨Z2409,Z7720,Z2409,Z2409⟩,Z3635⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5010 u15 15) u79 79),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1808,(R Z6933 u16 16),Z1808,Z1808⟩,(R u53 Z2731 53),Z3883⟩,⟨⟨(R u68 Z1013 68),Z5521,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R Z7217 u30 30),Z1975,Z1975⟩,(R u121 Z2944 121),Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4352 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z5687 u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2020,(R Z7301 u16 16),Z2020,Z2020⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z243,(R (R (R Z4741 u15 15) u78 78) u79 79),Z243,Z243⟩,⟨(R Z1313 u30 30),Z6190,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2207,(R Z7476 u16 16),Z2207,Z2207⟩,Z3427⟩,⟨⟨Z466,(R (R Z4943 u15 15) u79 79),Z466,Z466⟩,⟨Z1566,(R Z6670 u64 64),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7814 u46 46) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3735⟩,⟨⟨Z859,(R (R (R Z5041 u15 15) u79 79) u112 112),Z859,Z859⟩,⟨(R u68 Z1857 68),(R Z7038 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2758 53),(R (R (R Z4061 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4498 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1122,(R (R Z5734 u112 112) u120 120),Z1122,Z1122⟩,⟨Z2042,(R (R Z7413 u16 16) u30 30),Z2042,Z2042⟩,Z3204⟩,⟨⟨(R Z304 u23 23),(R Z4849 u78 78),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1346,(R Z6326 u16 16),Z1346,Z1346⟩,⟨Z2242,(R Z7518 u46 46),Z2242,Z2242⟩,Z3505⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R (R Z4962 u15 15) u79 79) u91 91) u120 120),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u65 Z1703 65),(R Z6749 u16 16),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,(R (R Z7851 u46 46) u64 64),Z2645,Z2645⟩,Z3789⟩,⟨⟨Z914,(R (R Z5168 u109 109) u120 120),Z914,Z914⟩,⟨(R u117 Z1913 117),(R (R Z7081 u16 16) u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2809 53),(R (R (R Z4092 u15 15) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4598,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1169 87),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u57 Z2095 57),(R Z7435 u16 16),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6406,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2391,(R Z7674 u46 46),Z2391,Z2391⟩,Z3594⟩,⟨⟨(R u68 Z589 68),(R (R Z4993 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1760,Z6831,Z1760,Z1760⟩,(R u124 Z2700 124),Z3866⟩,⟨⟨(R u4 Z984 4),(R (R Z5424 u91 91) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,(R Z7189 u16 16),Z1963,Z1963⟩,(R Z2885 u64 64),(R Z4130 u91 91)⟩⟩,⟨⟨⟨Z175,(R Z4666 u112 112),Z175,Z175⟩,⟨Z1235,(R Z6014 u46 46),Z1235,Z1235⟩,⟨Z2167,(R (R Z7457 u16 16) u46 46),Z2167,Z2167⟩,Z3357⟩,⟨⟨(R u65 Z421 65),(R (R Z4909 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1496 u125 125),(R Z6530 u64 64),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2418,(R (R Z7729 u46 46) u64 64),Z2418,Z2418⟩,Z3645⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z5017 u15 15) u79 79) u120 120),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1816,(R Z6940 u16 16),Z1816,Z1816⟩,(R u117 Z2737 117),(R (R (R Z3973 u15 15) u78 78) u79 79)⟩,⟨⟨Z1023,(R Z5535 u112 112),Z1023,Z1023⟩,⟨Z1984,(R Z7244 u46 46),Z1984,Z1984⟩,(R u57 Z2953 57),(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4390 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5716,Z1107,Z1107⟩,⟨Z2024,(R (R Z7306 u16 16) u64 64),Z2024,Z2024⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z251,(R (R (R Z4745 u15 15) u78 78) u79 79),Z251,Z251⟩,⟨Z1319,(R Z6218 u46 46),Z1319,Z1319⟩,⟨Z2219,(R Z7480 u16 16),Z2219,Z2219⟩,Z3456⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4948 u15 15) u79 79) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 Z1611 32),(R Z6694 u46 46),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2582,Z7824,Z2582,Z2582⟩,Z3741⟩,⟨⟨Z882,(R (R (R Z5047 u15 15) u79 79) u120 120),Z882,Z882⟩,⟨(R u68 Z1863 68),(R Z7069 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2762 53),(R (R Z4066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4536,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1126,Z5755,Z1126,Z1126⟩,⟨Z2047,(R Z7420 u16 16),Z2047,Z2047⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u87 Z317 87),(R Z4854 u78 78),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1358,(R Z6342 u16 16),Z1358,Z1358⟩,⟨(R Z2266 u60 60),Z7567,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3534⟩,⟨⟨(R u4 Z554 4),(R (R Z4968 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1724,(R Z6782 u16 16),Z1724,Z1724⟩,(R Z2660 u123 123),Z3823⟩,⟨⟨(R Z938 u23 23),Z5186,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1937,Z7107,Z1937,Z1937⟩,(R u117 Z2843 117),(R (R Z4104 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4622 u109 109) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1178 87),(R Z5859 u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u121 Z2123 121),(R Z7441 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u68 Z373 68),(R (R Z4884 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1471 u30 30),(R Z6446 u64 64),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7688 u30 30),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3613⟩,⟨⟨Z606,(R (R Z5000 u15 15) u79 79),Z606,Z606⟩,⟨Z1764,Z6889,Z1764,Z1764⟩,(R Z2715 u120 120),Z3875⟩,⟨⟨(R u4 Z990 4),(R Z5472 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1967,(R Z7193 u16 16),Z1967,Z1967⟩,(R u57 Z2920 57),(R Z4158 u109 109)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4678 u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u57 Z1248 57),Z6078,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2175,(R Z7462 u16 16),Z2175,Z2175⟩,Z3376⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4913 u15 15) u79 79) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1531,(R Z6614 u46 46),Z1531,Z1531⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z7739 u30 30),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3671⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z5022 u15 15) u79 79) u112 112),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1827 4),(R (R Z6945 u16 16) u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2742 117),(R Z3986 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R Z5552 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2001,(R Z7279 u46 46),Z2001,Z2001⟩,(R u57 Z3010 57),(R Z4298 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4326 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5566 u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2010,(R Z7293 u16 16),Z2010,Z2010⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z212 65),(R Z4720 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z6142,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u122 122),(R Z7469 u16 16),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3413⟩,⟨⟨Z452,(R (R Z4919 u15 15) u79 79),Z452,Z452⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6638 u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7792 u46 46),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5030 u15 15) u79 79) u109 109),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1836 4),(R Z7021 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117),(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4407 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,(R Z5721 u120 120),Z1115,Z1115⟩,⟨Z2029,(R Z7400 u16 16),Z2029,Z2029⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z275 u78 78),(R Z4756 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1328,(R Z6298 u16 16),Z1328,Z1328⟩,⟨Z2230,(R Z7486 u16 16),Z2230,Z2230⟩,Z3493⟩,⟨⟨Z493,(R (R (R Z4955 u15 15) u79 79) u91 91),Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z6716 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),Z7834,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3762⟩,⟨⟨Z897,(R (R Z5056 u15 15) u79 79),Z897,Z897⟩,⟨(R u53 Z1885 53),(R Z7074 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2787 117),(R (R Z4080 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4564 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1158 87),(R Z5785 u120 120),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R Z2078 u112 112),(R Z7426 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z4864 u78 78) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1395 32),(R Z6362 u30 30),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2282 124),Z7620,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3570⟩,⟨⟨(R u68 Z574 68),(R (R Z4973 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1738,(R Z6787 u16 16),Z1738,Z1738⟩,Z2667,Z3833⟩,⟨⟨(R Z967 u91 91),(R Z5369 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1952,(R Z7148 u46 46),Z1952,Z1952⟩,(R u117 (R u87 Z2848 87) 117),(R (R Z4114 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4636 u109 109) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1197 32),Z5982,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2145,(R (R Z7447 u16 16) u30 30),Z2145,Z2145⟩,Z3337⟩,⟨⟨Z387,(R (R Z4890 u78 78) u120 120),Z387,Z387⟩,⟨Z1476,Z6470,Z1476,Z1476⟩,⟨Z2404,(R Z7708 u46 46),Z2404,Z2404⟩,Z3619⟩,⟨⟨Z619,(R (R (R Z5005 u15 15) u79 79) u112 112),Z619,Z619⟩,⟨Z1789,(R Z6917 u16 16),Z1789,Z1789⟩,(R u53 Z2726 53),Z3880⟩,⟨⟨(R u68 Z1008 68),(R Z5502 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R Z7199 u16 16),Z1972,Z1972⟩,(R u57 Z2929 57),(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4342 u91 91) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,Z5657,Z1088,Z1088⟩,⟨Z2014,(R Z7298 u16 16),Z2014,Z2014⟩,(R u124 Z3098 124)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R Z6174 u16 16),Z1302,Z1302⟩,⟨Z2194,(R (R Z7473 u16 16) u64 64),Z2194,Z2194⟩,Z3422⟩,⟨⟨Z461,(R (R Z4940 u15 15) u79 79),Z461,Z461⟩,⟨(R u32 Z1554 32),(R Z6658 u46 46),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7806,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3729⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5035 u15 15) u79 79) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R Z7031 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2755 53),(R (R Z4052 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4486 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1119,(R (R Z5728 u109 109) u120 120),Z1119,Z1119⟩,⟨Z2038,(R (R Z7410 u16 16) u64 64),Z2038,Z2038⟩,Z3198⟩,⟨⟨Z281,(R Z4814 u78 78),Z281,Z281⟩,⟨(R Z1338 u122 122),(R Z6314 u16 16),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2239 u123 123),(R Z7508 u46 46),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3500⟩,⟨⟨Z523,(R (R (R (R Z4959 u15 15) u79 79) u91 91) u112 112),Z523,Z523⟩,⟨(R u65 Z1694 65),(R Z6733 u16 16),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7841 u64 64),Z2623,Z2623⟩,Z3778⟩,⟨⟨Z908,(R Z5144 u120 120),Z908,Z908⟩,⟨(R u117 Z1903 117),(R (R Z7078 u16 16) u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2806,(R (R Z4088 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4590 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1164 87),(R (R Z5798 u112 112) u120 120),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2083,(R Z7432 u16 16),Z2083,Z2083⟩,Z3247⟩,⟨⟨(R u4 Z353 4),(R Z4871 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1418 u60 60),Z6394,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2318 u46 46),(R (R Z7648 u30 30) u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3589⟩,⟨⟨(R u68 Z583 68),(R (R Z4978 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1749,(R (R Z6792 u16 16) u64 64),Z1749,Z1749⟩,Z2679,Z3841⟩,⟨⟨(R u4 Z978 4),(R Z5408 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1959,(R (R Z7169 u46 46) u64 64),Z1959,Z1959⟩,(R Z2881 u64 64),(R (R Z4119 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4656 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1209 87),Z6002,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2163,(R (R Z7451 u16 16) u30 30),Z2163,Z2163⟩,Z3352⟩,⟨⟨(R u1 Z404 1),(R (R Z4905 u15 15) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1484,(R Z6490 u64 64),Z1484,Z1484⟩,⟨Z2412,(R Z7723 u46 46),Z2412,Z2412⟩,Z3641⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5011 u15 15) u79 79),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1813,(R Z6934 u16 16),Z1813,Z1813⟩,(R u53 Z2732 53),Z3884⟩,⟨⟨(R u68 Z1015 68),(R Z5525 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,Z7220,Z1976,Z1976⟩,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4354 u91 91) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R Z5692 u112 112),Z1103,Z1103⟩,⟨Z2021,(R (R Z7303 u16 16) u46 46),Z2021,Z2021⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z248,(R (R (R Z4742 u15 15) u78 78) u79 79),Z248,Z248⟩,⟨Z1315,Z6206,Z1315,Z1315⟩,⟨Z2215,(R Z7477 u16 16),Z2215,Z2215⟩,Z3428⟩,⟨⟨Z470,(R (R (R Z4944 u15 15) u79 79) u109 109),Z470,Z470⟩,⟨(R (R Z1579 u15 15) u23 23),Z6678,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨Z2560,(R Z7819 u46 46),Z2560,Z2560⟩,Z3737⟩,⟨⟨Z864,(R (R (R Z5043 u15 15) u79 79) u120 120),Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z7049 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2759 53),(R (R (R Z4062 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4520,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,(R Z5737 u112 112),Z1123,Z1123⟩,⟨Z2044,(R Z7414 u16 16),Z2044,Z2044⟩,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4851 u78 78) u109 109),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1347,(R Z6330 u16 16),Z1347,Z1347⟩,⟨Z2243,(R Z7522 u30 30),Z2243,Z2243⟩,Z3527⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R (R Z4964 u15 15) u79 79) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1706,(R Z6779 u16 16),Z1706,Z1706⟩,Z2646,Z3799⟩,⟨⟨Z915,(R Z5179 u120 120),Z915,Z915⟩,⟨(R Z1919 u109 109),Z7084,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2817 53),(R (R (R Z4094 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4602,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1172 87),(R (R Z5822 u109 109) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u121 Z2112 121),(R Z7438 u16 16),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,Z6426,Z1447,Z1447⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z7682 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3595⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4994 u15 15) u79 79) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1761,(R Z6873 u64 64),Z1761,Z1761⟩,(R u124 Z2701 124),Z3868⟩,⟨⟨(R u4 Z986 4),(R (R Z5427 u91 91) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1964,(R Z7190 u16 16),Z1964,Z1964⟩,(R u57 Z2914 57),Z4134⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4672 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1239 57),(R Z6026 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2169,(R Z7458 u16 16),Z2169,Z2169⟩,Z3359⟩,⟨⟨(R u65 Z422 65),(R (R Z4910 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1497 u125 125),(R Z6538 u30 30),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2444,(R Z7731 u64 64),Z2444,Z2444⟩,Z3647⟩,⟨⟨Z657,(R (R Z5019 u15 15) u79 79),Z657,Z657⟩,⟨Z1817,(R (R Z6942 u16 16) u46 46),Z1817,Z1817⟩,(R u117 Z2738 117),(R (R (R Z3974 u15 15) u78 78) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R Z5538 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,(R Z7248 u30 30),Z1986,Z1986⟩,(R u57 Z2954 57),(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4394 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,(R Z5717 u109 109),Z1108,Z1108⟩,⟨Z2025,Z7332,Z2025,Z2025⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z254,(R (R (R Z4746 u15 15) u78 78) u79 79),Z254,Z254⟩,⟨Z1320,Z6222,Z1320,Z1320⟩,⟨Z2220,(R (R Z7482 u16 16) u64 64),Z2220,Z2220⟩,Z3458⟩,⟨⟨(R Z488 u78 78),(R (R Z4950 u15 15) u79 79),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6698 u46 46) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2585,(R Z7827 u46 46),Z2585,Z2585⟩,Z3756⟩,⟨⟨Z885,(R (R Z5049 u15 15) u79 79),Z885,Z885⟩,⟨(R u68 Z1864 68),(R Z7070 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2763 53),(R (R Z4067 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4538 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1127,Z5760,Z1127,Z1127⟩,⟨Z2050,(R Z7421 u16 16),Z2050,Z2050⟩,Z3211⟩,⟨⟨(R u87 Z323 87),(R (R Z4855 u78 78) u120 120),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1363,(R (R Z6346 u16 16) u64 64),Z1363,Z1363⟩,⟨(R Z2267 u60 60),Z7576,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3550⟩,⟨⟨(R u4 Z555 4),(R (R Z4969 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,(R (R Z6783 u16 16) u30 30),Z1729,Z1729⟩,(R Z2661 u123 123),Z3826⟩,⟨⟨(R Z940 u23 23),(R Z5189 u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1945 u46 46),(R Z7108 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2844 117),(R (R (R Z4105 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4624 u109 109) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1179 87),(R Z5865 u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u121 Z2125 121),(R Z7442 u16 16),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3319⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1472 u30 30),Z6450,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z7691 u30 30),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3614⟩,⟨⟨Z607,(R (R Z5001 u15 15) u79 79),Z607,Z607⟩,⟨Z1765,(R Z6902 u16 16),Z1765,Z1765⟩,(R u53 Z2721 53),Z3876⟩,⟨⟨(R u68 Z999 68),(R Z5476 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R Z7194 u16 16),Z1968,Z1968⟩,(R u57 Z2921 57),(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4686,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1250 57),Z6090,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2177,(R (R Z7464 u16 16) u46 46),Z2177,Z2177⟩,Z3382⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4914 u15 15) u79 79) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1533,Z6622,Z1533,Z1533⟩,⟨(R (R Z2452 u79 79) u112 112),(R (R Z7755 u30 30) u46 46),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3674⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z5025 u15 15) u79 79) u120 120),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u4 Z1828 4),Z6964,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2744 117),(R Z3988 u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z5555 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2005,Z7280,Z2005,Z2005⟩,(R u57 Z3011 57),Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4330 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2011,(R Z7295 u16 16),Z2011,Z2011⟩,(R u124 Z3095 124)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z6146,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2187 u122 122),(R (R Z7470 u16 16) u46 46),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3415⟩,⟨⟨Z453,(R (R Z4920 u15 15) u79 79),Z453,Z453⟩,⟨(R (R Z1550 u78 78) u96 96),Z6642,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7795 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3710⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5031 u15 15) u79 79) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z7026 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R u117 Z2752 117) u125 125),(R (R Z4034 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,Z5723,Z1116,Z1116⟩,⟨Z2030,(R (R Z7401 u16 16) u30 30),Z2030,Z2030⟩,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4764 u78 78) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1331,(R Z6302 u16 16),Z1331,Z1331⟩,⟨Z2233,(R (R Z7487 u16 16) u64 64),Z2233,Z2233⟩,Z3495⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4956 u15 15) u79 79) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u1 Z1668 1),Z6719,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2610 u122 122),Z7835,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3763⟩,⟨⟨Z899,(R Z5101 u91 91),Z899,Z899⟩,⟨(R u53 Z1888 53),(R Z7075 u16 16),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2788 117),(R (R Z4082 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4566,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1160 87),(R (R Z5789 u109 109) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7428 u16 16),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3237⟩,⟨⟨(R u4 Z341 4),(R Z4867 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1399 32),Z6374,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2284 124),(R Z7633 u30 30),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3575⟩,⟨⟨(R u68 Z577 68),(R (R Z4974 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1743,(R (R Z6789 u16 16) u46 46),Z1743,Z1743⟩,Z2670,Z3835⟩,⟨⟨Z970,Z5381,Z970,Z970⟩,⟨Z1954,(R Z7159 u46 46),Z1954,Z1954⟩,Z2865,(R (R Z4115 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4642 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1200 32),Z5986,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2151,(R (R Z7448 u16 16) u30 30),Z2151,Z2151⟩,Z3339⟩,⟨⟨(R u1 Z389 1),(R Z4896 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1478,Z6474,Z1478,Z1478⟩,⟨Z2406,(R Z7714 u46 46),Z2406,Z2406⟩,Z3620⟩,⟨⟨(R Z620 u15 15),(R (R Z5007 u15 15) u79 79),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1797,Z6920,Z1797,Z1797⟩,(R u53 Z2728 53),Z3881⟩,⟨⟨(R u68 Z1010 68),(R (R Z5505 u91 91) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R Z7200 u16 16),Z1973,Z1973⟩,(R u121 Z2942 121),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4346 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),Z5662,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2016,(R Z7299 u16 16),Z2016,Z2016⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z225,(R (R (R Z4739 u15 15) u78 78) u79 79),Z225,Z225⟩,⟨(R Z1310 u30 30),Z6182,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2196,(R Z7474 u16 16),Z2196,Z2196⟩,Z3424⟩,⟨⟨Z462,(R (R Z4941 u15 15) u79 79),Z462,Z462⟩,⟨(R u32 Z1557 32),Z6662,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7807 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3732⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5038 u15 15) u79 79) u112 112) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R (R Z7033 u46 46) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2756 53),(R (R Z4058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4488 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1120,(R Z5731 u109 109),Z1120,Z1120⟩,⟨Z2040,(R Z7411 u16 16),Z2040,Z2040⟩,Z3199⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4838 u78 78),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1339 u122 122),(R Z6318 u16 16),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2240 u123 123),(R Z7511 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3501⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4960 u15 15) u79 79) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u65 Z1698 65),Z6734,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R (R Z7845 u46 46) u64 64),Z2634,Z2634⟩,Z3780⟩,⟨⟨Z911,Z5156,Z911,Z911⟩,⟨(R u117 Z1907 117),(R Z7079 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2807 53),(R (R (R Z4090 u15 15) u79 79) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4594 u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1165 87),(R Z5801 u112 112),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u57 Z2086 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3257⟩,⟨⟨(R u68 Z361 68),(R (R Z4872 u78 78) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 Z1435 124),(R Z6398 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2319 u46 46),(R Z7656 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3591⟩,⟨⟨(R u68 Z586 68),(R (R Z4991 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1750,Z6798,Z1750,Z1750⟩,(R Z2691 u60 60),Z3854⟩,⟨⟨(R u4 Z980 4),Z5411,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,(R Z7173 u16 16),Z1961,Z1961⟩,(R Z2883 u64 64),(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4658 u112 112) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1211 87),Z6006,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2164,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2164,Z2164⟩,Z3353⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4906 u15 15) u79 79) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1485,Z6510,Z1485,Z1485⟩,⟨Z2413,(R Z7727 u46 46),Z2413,Z2413⟩,Z3642⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z5013 u15 15) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1814,(R Z6938 u16 16),Z1814,Z1814⟩,(R u53 Z2735 53),Z3885⟩,⟨⟨(R u68 Z1016 68),(R Z5528 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R Z7228 u30 30),Z1977,Z1977⟩,(R u57 Z2951 57),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4362 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,Z5697,Z1104,Z1104⟩,⟨Z2022,(R Z7304 u16 16),Z2022,Z2022⟩,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z249,(R (R (R (R Z4743 u15 15) u78 78) u79 79) u109 109),Z249,Z249⟩,⟨Z1316,Z6210,Z1316,Z1316⟩,⟨Z2216,(R (R Z7478 u16 16) u64 64),Z2216,Z2216⟩,Z3430⟩,⟨⟨Z476,(R (R (R Z4945 u15 15) u79 79) u112 112),Z476,Z476⟩,⟨(R u87 Z1594 87),Z6682,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2576,Z7820,Z2576,Z2576⟩,Z3738⟩,⟨⟨Z877,(R (R Z5045 u15 15) u79 79),Z877,Z877⟩,⟨(R u68 Z1860 68),Z7062,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2760 53),(R (R (R Z4063 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4524 u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1124,(R Z5739 u120 120),Z1124,Z1124⟩,⟨Z2045,(R Z7417 u16 16),Z2045,Z2045⟩,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R (R Z4852 u78 78) u112 112),(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨Z1349,(R (R Z6334 u16 16) u46 46),Z1349,Z1349⟩,⟨Z2247,(R Z7553 u46 46),Z2247,Z2247⟩,Z3530⟩,⟨⟨Z546,(R (R (R Z4965 u15 15) u79 79) u91 91),Z546,Z546⟩,⟨Z1712,(R Z6780 u16 16),Z1712,Z1712⟩,Z2649,Z3801⟩,⟨⟨Z916,Z5182,Z916,Z916⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,(R u53 Z2818 53),(R (R (R Z4096 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4606 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1176 87),(R (R Z5833 u109 109) u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2117 121),(R Z7439 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u68 Z371 68),(R (R Z4882 u78 78) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1469 u30 30),(R Z6434 u46 46),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z7684 u46 46) u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3596⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4995 u15 15) u79 79) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1762,(R (R Z6880 u46 46) u64 64),Z1762,Z1762⟩,(R u124 Z2706 124),Z3873⟩,⟨⟨(R u4 Z987 4),(R Z5448 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1965,(R Z7191 u16 16),Z1965,Z1965⟩,(R u57 Z2917 57),Z4142⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4674,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1242 57),(R Z6042 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R (R Z7460 u16 16) u64 64),Z2171,Z2171⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R (R Z4911 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1498 u125 125),(R Z6562 u30 30),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z7733 u30 30),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3649⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5020 u15 15) u79 79),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u4 Z1822 4),(R Z6943 u16 16),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2740 117),(R (R (R Z3975 u15 15) u78 78) u79 79)⟩,⟨⟨(R u53 Z1041 53),(R Z5547 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1995,(R Z7274 u46 46),Z1995,Z1995⟩,(R u57 Z2955 57),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4398,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1110,(R Z5718 u112 112),Z1110,Z1110⟩,⟨Z2026,(R Z7384 u46 46),Z2026,Z2026⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z258,(R (R (R (R Z4747 u15 15) u78 78) u79 79) u120 120),Z258,Z258⟩,⟨Z1322,(R Z6234 u16 16),Z1322,Z1322⟩,⟨Z2222,(R (R Z7483 u16 16) u46 46),Z2222,Z2222⟩,Z3488⟩,⟨⟨Z490,(R (R Z4951 u15 15) u79 79),Z490,Z490⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z6702,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2598,(R (R Z7829 u46 46) u64 64),Z2598,Z2598⟩,Z3758⟩,⟨⟨Z887,(R (R Z5050 u15 15) u79 79),Z887,Z887⟩,⟨Z1871,(R Z7071 u16 16),Z1871,Z1871⟩,(R u117 Z2784 117),(R (R Z4068 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4540 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1128,(R (R Z5764 u109 109) u120 120),Z1128,Z1128⟩,⟨Z2053,(R (R Z7422 u16 16) u64 64),Z2053,Z2053⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z329 u79 79),(R Z4857 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1364,Z6350,Z1364,Z1364⟩,⟨(R u124 Z2271 124),(R Z7578 u30 30),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3563⟩,⟨⟨(R u4 Z560 4),(R (R Z4970 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1734,(R Z6784 u16 16),Z1734,Z1734⟩,(R Z2663 u123 123),Z3827⟩,⟨⟨Z941,(R Z5317 u91 91),Z941,Z941⟩,⟨(R Z1948 u46 46),(R Z7124 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 (R u87 Z2845 87) 117),(R (R (R Z4106 u15 15) u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4626 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1180 87),Z5958,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2131 u109 109),(R (R Z7443 u16 16) u64 64),(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3321⟩,⟨⟨(R u68 Z378 68),(R (R Z4887 u78 78) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1473,(R Z6454 u30 30),Z1473,Z1473⟩,⟨Z2401,(R (R Z7693 u30 30) u46 46),Z2401,Z2401⟩,Z3615⟩,⟨⟨Z608,(R (R Z5002 u15 15) u79 79),Z608,Z608⟩,⟨Z1782,Z6904,Z1782,Z1782⟩,(R u53 Z2722 53),Z3877⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1969,(R Z7196 u16 16),Z1969,Z1969⟩,(R u57 Z2922 57),Z4166⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4690,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1268 121),(R Z6098 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,(R Z7466 u16 16),Z2180,Z2180⟩,Z3384⟩,⟨⟨(R u65 Z431 65),(R (R Z4915 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1535,(R Z6626 u64 64),Z1535,Z1535⟩,⟨Z2459,(R (R Z7764 u30 30) u46 46),Z2459,Z2459⟩,Z3675⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z5027 u15 15) u79 79),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u4 Z1831 4),(R Z6970 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2745 117),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R u117 Z1059 117),(R (R Z5559 u109 109) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,(R Z7282 u64 64),Z2007,Z2007⟩,(R u57 Z3012 57),Z4310⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26800 ok26800)
