import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s31536 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 963869282075574279) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 113254932594734) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929465358) (lf 1022435872064864268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181769944) (lf 1153035863748902932) (lf 17181769944) (lf 17181769944))) (node (node (lf 9597722763) (lf 139647037456480) (lf 9597722763) (lf 9597722763)) (node (lf 11879678096) (lf 7822347327737772490804) (lf 11879678096) (lf 11879678096)) (node (lf 103367511432038939215151126) (lf 1022424878559035428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 1044925284241702948) (lf 3195157) (lf 3195157))) (node (node (lf 83418980840614172431630340) (lf 102261024309276) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389091381) (lf 1144052852273938486) (lf 8389091381) (lf 8389091381)) (node (lf 57731139018789) (lf 17181728988) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178841) (lf 7674638259462424887334) (lf 3178841) (lf 3178841))) (node (node (lf 14966546583) (lf 7896017206044386557996) (lf 14966546583) (lf 14966546583)) (node (lf 8486430125394151096454) (lf 116554675732564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 972865489972428814) (lf 1663147) (lf 1663147)) (node (lf 9060073500) (lf 140752253861950) (lf 9060073500) (lf 9060073500)))) (node (node (node (lf 1335435) (lf 126452897726518) (lf 1335435) (lf 1335435)) (node (lf 3154468899) (lf 963883575726948398) (lf 3154468899) (lf 3154468899)) (node (lf 8781587041621250719886) (lf 1044959917650018318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140754468946156) (lf 1153012774138593302) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 11610988683) (lf 954857684640038940) (lf 11610988683) (lf 11610988683)) (node (lf 3825639461) (lf 8486466143189543338036) (lf 3825639461) (lf 3825639461)) (node (lf 1777753) (lf 1022425978875985968) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 140749300826160) (lf 3195173) (lf 3195173))) (node (node (lf 118207768879251) (lf 116554273030172) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 9371900854828492554298) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 720660612170072076) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 1153043561538371622) (lf 3375461) (lf 3375461))) (node (node (lf 11208532131) (lf 8486340038001930223660) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 1144031961552732246) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 7674701296663068655630) (lf 7584211023) (lf 7584211023)) (lf 6442680325))) (node (node (node (lf 188423) (lf 1026922978548154426) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 126450683035694) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 1022424877619511318) (lf 6107619411) (lf 6107619411)) (node (lf 9445881521099197104318) (lf 855771900465889306) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288473613) (lf 6442827804) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930775) (lf 9298185932829023305780) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844702937114) (lf 972881979761164350) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3424565) (lf 120959433703492) (lf 3424565) (lf 3424565))) (node (node (lf 12416393365) (lf 126450683035676) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 1144016568389992506) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960214593576) (lf 7010555458514021908492) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3441009) (lf 7969930285327948841008) (lf 3441009) (lf 3441009))) (node (node (lf 99517413499043) (lf 8412679162496524402732) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663115) (lf 126451354222682) (lf 1663115) (lf 1663115)) (node (lf 13577312605488242360368) (lf 828750302298963988) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 837764097751072812))) (node (node (node (lf 1646727) (lf 1135020364721520718) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 954862082686631988) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510599237781) (lf 124805711134758) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 7674701303260138422298) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 1144013269854748700) (lf 1812111379) (lf 1812111379)) (node (lf 4228341787) (lf 113257214492726) (lf 4228341787) (lf 4228341787)) (node (lf 140202699579599) (lf 1044959921408114758) (lf 140202699579599) (lf 140202699579599)) (node (lf 3342661) (lf 122060555944030) (lf 3342661) (lf 3342661))) (node (node (lf 1946378261) (lf 139646433361948) (lf 1946378261) (lf 1946378261)) (node (lf 15369674949) (lf 963883577471844430) (lf 15369674949) (lf 15369674949)) (node (lf 1007659) (lf 1153043559793541132) (lf 1007659) (lf 1007659)) (node (lf 3416479) (lf 8191291218610912624696) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 9371981911925203976236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 1144040757645934694) (lf 15906414733) (lf 15906414733)) (node (lf 8389566565) (lf 7010555462912068419604) (lf 8389566565) (lf 8389566565)) (lf 113254932529157)))) (node (node (node (node (lf 286739) (lf 1026919680147488820) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 138546787041326) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 1022398488803180558) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753059381432) (lf 1153043560330412052) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10403045515) (lf 1144040758115811430) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 927840486801653812) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 1044959919126413348) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 936839992696242214) (lf 3162391) (lf 3162391))) (node (node (lf 810731505810817156) (lf 1135009369000722460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 434221) (lf 927843784262795322) (lf 434221) (lf 434221)) (node (lf 107598678076771388835266596) (lf 140753059471464) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 1153018272770555942) (lf 3359067) (lf 3359067))) (node (node (lf 12819030159) (lf 810742498443296812) (lf 12819030159) (lf 12819030159)) (node (lf 1646665) (lf 1135023662652145748) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 990883187016384526) (lf 7584194605) (lf 7584194605)) (node (lf 98965106622492) (lf 8191327255104513048646) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 1597603) (lf 139646903238710) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 113257214492718) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 1022413882368851988) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529118) (lf 1153018271696814102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9961448974183116652550) (lf 1026915279751708700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7852171285) (lf 98962489688116) (lf 7852171285) (lf 7852171285)) (node (lf 53332287332377) (lf 124809335144496) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162407) (lf 120958628397112) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 116555749425180) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 963872582355566650) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 747685508469276684) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359079) (lf 7231979457584931782704) (lf 3359079) (lf 3359079))) (node (node (lf 12013854883) (lf 927836087681400876) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1135024762163822678) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 1153025967741452302) (lf 7449927727) (lf 7449927727)) (lf 125353251864604))) (node (node (node (lf 1237127) (lf 102263507779642) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 126450683084846) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 124809334931478) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 999887088542007322) (lf 3162371) (lf 3162371))) (node (node (lf 10805715087) (lf 139646432821276) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 1135006070466281524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16913244372) (lf 1022425980218163268) (lf 16913244372) (lf 16913244372)) (node (lf 3178809) (lf 999907979665588294) (lf 3178809) (lf 3178809))) (node (node (lf 14564139161) (lf 125351037239324) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 9298194943326812946490) (lf 13624729795) (lf 13624729795)) (node (lf 15638241481) (lf 7010591487311040937996) (lf 15638241481) (lf 15638241481)) (node (lf 3539313) (lf 1153040263674527792) (lf 3539313) (lf 3539313))) (node (node (lf 125905692598437) (lf 1026915279752085548) (lf 125905692598437) (lf 125905692598437)) (node (lf 14832771275) (lf 1135032458745249888) (lf 14832771275) (lf 14832771275)) (node (lf 974947) (lf 120957017686036) (lf 974947) (lf 974947)) (lf 1026915282100977708))) (node (node (node (lf 1646725) (lf 1026937272199315540) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 1135006070465806388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990910679573217428) (lf 124807724400708) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178765) (lf 990906277566218266) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 117653515976732) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1035945568885194806) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943757518) (lf 124809335406672) (lf 139652943757518) (lf 139652943757518)) (node (lf 3342663) (lf 140752387833950) (lf 3342663) (lf 3342663))) (node (node (lf 10805797015) (lf 927836086473179180) (lf 10805797015) (lf 10805797015)) (node (lf 98530627489893313900199942) (lf 113257214591054) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941731) (lf 990873291411587086) (lf 1941731) (lf 1941731)) (node (lf 3539325) (lf 1153043562746331192) (lf 3539325) (lf 3539325))) (node (node (lf 1035920284480454790) (lf 837768490630152238) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062963874826322060) (lf 1022398488668962828) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7852564533) (lf 1153018271562596372) (lf 7852564533) (lf 7852564533)) (lf 117656670355502)))) (node (node (node (node (lf 1204357) (lf 1135006071070359604) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 963872580610506798) (lf 12416524453) (lf 12416524453)) (node (lf 113813078204559) (lf 1022408384407977998) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007675) (lf 855771900197453846) (lf 1007675) (lf 1007675))) (node (node (lf 7453250302387237781643) (lf 139647037456496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 954862083089530932) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1022424878693253158) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 140748629737510) (lf 3293463) (lf 3293463))) (node (node (lf 954862087250813060) (lf 113255738097692) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1024045) (lf 9298086856935755857978) (lf 1024045) (lf 1024045)) (node (lf 1044961022799544484) (lf 7010402336126691033100) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3490139) (lf 7969849215037097885734) (lf 3490139) (lf 3490139))) (node (node (lf 999887088542466190) (lf 94564040228908) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028807) (lf 9371972926716181774420) (lf 7047028807) (lf 7047028807)) (node (lf 1941733) (lf 7969786151448175050766) (lf 1941733) (lf 1941733)) (node (lf 102258473926663) (lf 1153043564356943952) (lf 102258473926663) (lf 102258473926663)))) (node (node (node (lf 303109) (lf 927843786880041018) (lf 303109) (lf 303109)) (node (lf 837764100167843978) (lf 116555749425198) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12396644407632502259728) (lf 124809334915092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 115457101795695841518534718) (lf 990896381692985366) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 9961593105863866925062) (lf 1144008871808172060) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 1135006070466101300) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384981) (lf 140754334122032) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 891817190561988670) (lf 3309863) (lf 3309863))) (node (node (lf 3825410069) (lf 117654187327516) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 1035930175722438714) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 936836692819181580) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539303) (lf 990896383437815856) (lf 3539303) (lf 3539303))) (node (node (lf 55528357437477) (lf 954857685043019820) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143177) (lf 1135024762163953750) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 1153043559927758862) (lf 17114718439) (lf 17114718439)) (lf 138547525812252))) (node (node (node (lf 335889) (lf 1144016568994218042) (lf 335889) (lf 335889)) (node (lf 8707655931444491223180) (lf 1144039658134208558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1022413882771505178) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 7010510430214329516058) (lf 3416479) (lf 3416479))) (node (node (lf 11879456909) (lf 954862082686615580) (lf 11879456909) (lf 11879456909)) (node (lf 3825655849) (lf 963872580610506806) (lf 3825655849) (lf 3825655849)) (node (lf 69825498701915) (lf 1022439174357893188) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522875) (lf 120960239009872) (lf 3522875) (lf 3522875))) (node (node (lf 50031738707987) (lf 139646433230876) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 990896381021896716) (lf 893003) (lf 893003)) (node (lf 3473779) (lf 1153043562209460272) (lf 3473779) (lf 3473779))) (node (node (lf 8412526037914533249156) (lf 94565516967980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832722061) (lf 1144040757645852768) (lf 14832722061) (lf 14832722061)) (node (lf 111830139851395718072385586) (lf 6493992585651732906004) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1135001673023848492))) (node (node (node (lf 1384601) (lf 117656804786262) (lf 1384601) (lf 1384601)) (node (lf 7583703087) (lf 7896044232040197341236) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 15235514528) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 140752253567002) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 126450682740764) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 7516979254) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193520556818512) (lf 140754334384208) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457359) (lf 8560081973902582349860) (lf 3457359) (lf 3457359))) (node (node (lf 10805764239) (lf 94564442816556) (lf 10805764239) (lf 10805764239)) (node (lf 118210990497987) (lf 1135020364117311566) (lf 118210990497987) (lf 118210990497987)) (node (lf 1958115) (lf 6125012664882062114830) (lf 1958115) (lf 1958115)) (node (lf 3441023) (lf 1153030369009254462) (lf 3441023) (lf 3441023))) (node (node (lf 1384489) (lf 98962086723630) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1022407284762116108) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 8560117993903508357140) (lf 8523800631) (lf 8523800631)) (lf 8926396462)))) (node (node (node (node (lf 1204359) (lf 117656670355510) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 1035930175722176558) (lf 15637881001) (lf 15637881001)) (node (lf 131405532684431) (lf 1022424877082640398) (lf 131405532684431) (lf 131405532684431)) (node (lf 2072701) (lf 1044923084547358742) (lf 2072701) (lf 2072701))) (node (node (lf 9887652990688889487364) (lf 810742494416699420) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 9298113875234985246772) (lf 12550824083) (lf 12550824083)) (node (lf 999917878962176150) (lf 140752723427366) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244315) (lf 972874287273410608) (lf 3244315) (lf 3244315))) (node (node (lf 10256632912558071889926) (lf 113257214492700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8388976669) (lf 954865382027067450) (lf 8388976669) (lf 8388976669)) (node (lf 108203214782563847118798918) (lf 7231790286609372577804) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408225) (lf 8191246172719034187814) (lf 3408225) (lf 3408225))) (node (node (lf 999903581216882830) (lf 7600896322462261133356) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5973352521) (lf 9372081013107238862932) (lf 5973352521) (lf 5973352521)) (node (lf 1941677) (lf 7305739393590442262542) (lf 1941677) (lf 1941677)) (node (lf 116557158711324) (lf 1153049062854688862) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 1351813) (lf 102263641817146) (lf 1351813) (lf 1351813)) (node (lf 3288702989) (lf 117655261069358) (lf 3288702989) (lf 3288702989)) (node (lf 114912791167120) (lf 124805308399638) (lf 114912791167120) (lf 114912791167120)) (node (lf 140203773386943) (lf 8191291199919214952470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187857) (lf 113254932529180) (lf 1187857) (lf 1187857)) (node (lf 828761849185206420) (lf 98963563479092) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368537) (lf 1044959920468590648) (lf 14564368537) (lf 14564368537)) (node (lf 3440943) (lf 999903581619077182) (lf 3440943) (lf 3440943))) (node (node (lf 10805780631) (lf 1135024762163740700) (lf 10805780631) (lf 10805780631)) (node (lf 4228325425) (lf 1026922976333529146) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243881) (lf 1044923083876270092) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457387) (lf 8560172052492199690288) (lf 3457387) (lf 3457387))) (node (node (lf 88255274414891845003001860) (lf 954857686519414828) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107521091) (lf 7516979290) (lf 6107521091) (lf 6107521091)) (node (lf 62129454063665) (lf 990876590349172756) (lf 62129454063665) (lf 62129454063665)) (lf 94567060062252))) (node (node (node (lf 79791760605869320014184452) (lf 1026933973798649934) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349391) (lf 139646433361966) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530389) (lf 1022435873004388378) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 8191147086930162090010) (lf 3547567) (lf 3547567))) (node (node (lf 14027202705) (lf 1026919677798285340) (lf 14027202705) (lf 14027202705)) (node (lf 12416622761) (lf 1035930175722176566) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938767) (lf 1022431477910601798) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522881) (lf 120960775880792) (lf 3522881) (lf 3522881))) (node (node (lf 12550627475) (lf 126451354222620) (lf 12550627475) (lf 12550627475)) (node (lf 14295802051) (lf 963883575995449422) (lf 14295802051) (lf 14295802051)) (node (lf 909387) (lf 8191291194421656813580) (lf 909387) (lf 909387)) (node (lf 3187075) (lf 990896383974686776) (lf 3187075) (lf 3187075))) (node (node (lf 30239724199971) (lf 9298185928430976794668) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906611409) (lf 9371981942711529554020) (lf 15906611409) (lf 15906611409)) (node (lf 1859795) (lf 990882087907393556) (lf 1859795) (lf 1859795)) (lf 8925921326))) (node (node (node (lf 1138699) (lf 9060614234) (lf 1138699) (lf 1138699)) (node (lf 91882494582086001678942224) (lf 8486340042399976734772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 65426915254343) (lf 17181728928) (lf 65426915254343) (lf 65426915254343)) (node (lf 3244303) (lf 855774099891798052) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 927843783054671900) (lf 1220629) (lf 1220629)) (node (lf 483381) (lf 126451354222646) (lf 483381) (lf 483381)) (node (lf 1892579) (lf 1044959922616074328) (lf 1892579) (lf 1892579)) (node (lf 3342673) (lf 8560118002699601379364) (lf 3342673) (lf 3342673))) (node (node (lf 14966595727) (lf 810742494550982700) (lf 14966595727) (lf 14966595727)) (node (lf 127007486173379) (lf 1135020364117442638) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859787) (lf 747685508603494414) (lf 1859787) (lf 1859787)) (node (lf 94560953008133) (lf 8560226103384309628990) (lf 94560953008133) (lf 94560953008133))) (node (node (lf 7046766631) (lf 98963563118638) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784527) (lf 1022421578413490188) (lf 52232238784527) (lf 52232238784527)) (node (lf 17248887001) (lf 8191210134026410508308) (lf 17248887001) (lf 17248887001)) (lf 139646903238702))))) (node (node (node (node (node (lf 155659) (lf 98965106982964) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 116553870131246) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 124809334849548) (lf 114912858300559) (lf 114912858300559)) (node (lf 17181769912) (lf 8191327227616722354196) (lf 17181769912) (lf 17181769912))) (node (node (lf 10403029131) (lf 1135032459349426276) (lf 10403029131) (lf 10403029131)) (node (lf 11879645328) (lf 7896134304032744914996) (lf 11879645328) (lf 11879645328)) (node (lf 103367511432038389123694614) (lf 1022425978070679588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227925) (lf 140748495519780) (lf 3227925) (lf 3227925))) (node (node (lf 83418980840616371656237060) (lf 1026922976333217820) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3959791645) (lf 7822347331036307374138) (lf 3959791645) (lf 3959791645)) (node (lf 107598678076773038304280644) (lf 17181925596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227993) (lf 990888686185218086) (lf 3227993) (lf 3227993))) (node (node (lf 12819062927) (lf 810742496966901804) (lf 12819062927) (lf 12819062927)) (node (lf 8486466154191170060422) (lf 1026937269984641108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224444023323630321834) (lf 999887087736700942) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 98959536390149) (lf 1153043563148984382) (lf 98959536390149) (lf 98959536390149)))) (node (node (node (lf 1597579) (lf 9060614198) (lf 1597579) (lf 1597579)) (node (lf 3959808043) (lf 113255738097710) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297806) (lf 140752723230734) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140754468946140) (lf 7010555464011580047382) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 11611021453) (lf 963864884028997660) (lf 11611021453) (lf 11611021453)) (node (lf 3825639445) (lf 963869283820683316) (lf 3825639445) (lf 3825639445)) (node (lf 53332287348821) (lf 936845486160740400) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227941) (lf 855785095008075832) (lf 3227941) (lf 3227941))) (node (node (lf 14429659287) (lf 116554675683356) (lf 14429659287) (lf 14429659287)) (node (lf 4228309039) (lf 963872580879171642) (lf 4228309039) (lf 4228309039)) (node (lf 131407143297191) (lf 990876589812301836) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 7010591507102250238000) (lf 3391845) (lf 3391845))) (node (node (lf 11476967587) (lf 837764096207568940) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 1026938369496318038) (lf 14564270279) (lf 14564270279)) (node (lf 7584210991) (lf 7969849201842958352398) (lf 7584210991) (lf 7584210991)) (lf 6442680327))) (node (node (node (lf 319495) (lf 1026922978682372154) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 7516930094) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1022425977131155478) (lf 14430150867) (lf 14430150867)) (node (lf 1148555359906676926) (lf 936836693758705690) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5435957261) (lf 125351036829724) (lf 5435957261) (lf 5435957261)) (node (lf 31339772698647) (lf 1035926877858742324) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 124809335259198) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424567) (lf 999906880153960516) (lf 3424567) (lf 3424567))) (node (node (lf 14563877013) (lf 7516930076) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 8486529196882861523002) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 990888684440387596) (lf 15638257893) (lf 15638257893)) (node (lf 3457393) (lf 8560226095687728234544) (lf 3457393) (lf 3457393))) (node (node (lf 125905692565667) (lf 963864885774172204) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 138546787516506) (lf 13893198019) (lf 13893198019)) (node (lf 13577312604388730732592) (lf 855771900063236116) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 927836090298646572))) (node (node (node (lf 1187973) (lf 1135020364855738446) (lf 1187973) (lf 1187973)) (node (lf 91276186993368266130636814) (lf 963869282075590708) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311307415701) (lf 124806382223408) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 990896381961420826) (lf 3260681) (lf 3260681))) (node (node (lf 1812127763) (lf 102258474139676) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 1135020364117164086) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038159) (lf 140752723689542) (lf 14967038159) (lf 14967038159)) (node (lf 3162439) (lf 127558114082920) (lf 3162439) (lf 3162439))) (node (node (lf 1946378253) (lf 1144052852273938460) (lf 1946378253) (lf 1946378253)) (node (lf 8412670170696942895236) (lf 9298122896727891165262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 614443) (lf 1153049057351761932) (lf 614443) (lf 614443)) (node (lf 3441021) (lf 8191327247407931654200) (lf 3441021) (lf 3441021))) (node (node (lf 88859811120685952419553286) (lf 1135001672419770412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906611341) (lf 9372081023002843512934) (lf 15906611341) (lf 15906611341)) (node (lf 8389566549) (lf 7674638249566820237332) (lf 8389566549) (lf 8389566549)) (lf 113258623778862)))) (node (node (node (node (lf 548899) (lf 1035926879402246196) (lf 548899) (lf 548899)) (node (lf 12416524455) (lf 139646432886830) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945487) (lf 1022399588314824718) (lf 122609573945487) (lf 122609573945487)) (node (lf 1024123) (lf 1153049057888632852) (lf 1024123) (lf 1024123))) (node (node (lf 11476787339) (lf 1144040758250029158) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 9298086853637220974644) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881991) (lf 140752723410980) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211543) (lf 972868789715271718) (lf 3211543) (lf 3211543))) (node (node (lf 954846693886673028) (lf 1144016568389681180) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 434205) (lf 8412643141396086767674) (lf 434205) (lf 434205)) (node (lf 128108474179749) (lf 720654015100207116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391835) (lf 7674674288259443916838) (lf 3391835) (lf 3391835))) (node (node (lf 14966841495) (lf 9297969755648862617644) (lf 14966841495) (lf 14966841495)) (node (lf 4899528773) (lf 1144030862041104468) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 1153012773601722382) (lf 8389501029) (lf 8389501029)) (node (lf 8925921308) (lf 1153043563685855302) (lf 8925921308) (lf 8925921308)))) (node (node (node (lf 7158066364012550996100) (lf 139647037456438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1135020364117164078) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 1022418280415428628) (lf 62128917192783) (lf 62128917192783)) (node (lf 14093884496544902529086) (lf 7674674279463350894614) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9961593089371192508422) (lf 1035922479140667420) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568007182266614972436) (lf 1026919677798596660) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103971162662587912732344344) (lf 1022439173015715888) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211559) (lf 999900283084193848) (lf 3211559) (lf 3211559))) (node (node (lf 1677910037) (lf 1135023662652096540) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 9298122885732774887482) (lf 69823216705591) (lf 69823216705591)) (node (lf 1044962122311188646) (lf 792721504743063564) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408231) (lf 7305766433879904206896) (lf 3408231) (lf 3408231))) (node (node (lf 12013887651) (lf 8412643133699505373228) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1144031961552781398) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1153030365788028942) (lf 8523735119) (lf 8523735119)) (lf 125353386082332))) (node (node (node (lf 1368199) (lf 102263641997370) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 7516979246) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 1022439171270885398) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 1044923084815794202) (lf 3195139) (lf 3195139))) (node (node (lf 11879456911) (lf 98959670804508) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730988573316399126) (lf 1144013269855240244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 1022431477776384068) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 1044943975939375174) (lf 3277113) (lf 3277113))) (node (node (lf 1269787) (lf 126450683084828) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 9371981919621785370682) (lf 14161600707) (lf 14161600707)) (node (lf 15638241449) (lf 990893082486964236) (lf 15638241449) (lf 15638241449)) (node (lf 3359091) (lf 999920075367235632) (lf 3359091) (lf 3359091))) (node (node (lf 125906229502117) (lf 94565516918828) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027415693) (lf 1144039658134208608) (lf 14027415693) (lf 14027415693)) (node (lf 974931) (lf 999887088139354132) (lf 974931) (lf 974931)) (lf 94566926385196))) (node (node (node (lf 1253521) (lf 1135023663256404052) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 1144013269854765108) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 124807858618438) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195149) (lf 8191291202118238208026) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 6040240156) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 6443188278) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 1022439175163199568) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359055) (lf 140753058922600) (lf 3359055) (lf 3359055))) (node (node (lf 10805797007) (lf 954857684640055340) (lf 10805797007) (lf 10805797007)) (node (lf 98531217785703672605851654) (lf 1144027563506221134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056429) (lf 6124994650483552600078) (lf 2056429) (lf 2056429)) (node (lf 3359103) (lf 7674737351848366751806) (lf 3359103) (lf 3359103))) (node (node (lf 1035920284480454790) (lf 927840484519739438) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472298791052) (lf 1022399588180606988) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7852433461) (lf 7010591491709087449108) (lf 7852433461) (lf 7852433461)) (lf 117656804573230)))) (node (node (node (node (lf 1335429) (lf 1135006070465789959) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 102260621656110) (lf 15637749925) (lf 15637749925)) (node (lf 122609439694991) (lf 1022413881966198798) (lf 122609439694991) (lf 122609439694991)) (node (lf 2072827) (lf 936836693490270230) (lf 2072827) (lf 2072827))) (node (node (lf 1155085) (lf 1144052852743716988) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 954862083492184116) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1022425978204897318) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 828759099197292592) (lf 3326231) (lf 3326231))) (node (node (lf 1237015) (lf 113256140750876) (lf 1237015) (lf 1237015)) (node (lf 1024029) (lf 9371873833230728282170) (lf 1024029) (lf 1024029)) (node (lf 1062975421309026468) (lf 990869992742436876) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539291) (lf 990896382766727206) (lf 3539291) (lf 3539291))) (node (node (lf 999903581619568790) (lf 1026915279751790636) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5436416069) (lf 1035944470044786772) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 990888684574605326) (lf 15906676909) (lf 15906676909)) (node (lf 102263641554972) (lf 1153043564893814872) (lf 102263641554972) (lf 102263641554972)))) (node (node (node (lf 565253) (lf 954865384510095418) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 1144030862041055278) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 1022439171136667668) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141304358887647) (lf 8191210135125922136086) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 13892722831) (lf 98959536537628) (lf 13892722831) (lf 13892722831)) (node (lf 101716973625493) (lf 1144013269855060020) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384969) (lf 855785090914435128) (lf 14564384969) (lf 14564384969)) (node (lf 3391789) (lf 936853186835775550) (lf 3391789) (lf 3391789))) (node (node (lf 5972893717) (lf 1026938369496236060) (lf 5972893717) (lf 5972893717)) (node (lf 17047216314) (lf 102262098313274) (lf 17047216314) (lf 17047216314)) (node (lf 57731273498697) (lf 972865489838211084) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211625) (lf 8191210149419573297200) (lf 3211625) (lf 3211625))) (node (node (lf 55528894341157) (lf 954857685445673004) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 1144031961552912470) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911055) (lf 720658413683654676) (lf 16040911055) (lf 16040911055)) (lf 139646903238684))) (node (node (node (lf 598033) (lf 963883579015348302) (lf 598033) (lf 598033)) (node (lf 1062946280693907596) (lf 126451354222638) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623764) (lf 1022424877887946778) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3449251) (lf 7010555466210603302938) (lf 3449251) (lf 3449251))) (node (node (lf 14026940557) (lf 963869282075574300) (lf 14026940557) (lf 14026940557)) (node (lf 3825655833) (lf 102260621656118) (lf 3825655833) (lf 3825655833)) (node (lf 53332690001999) (lf 1044959921273897028) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 999913477223727184) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707979) (lf 125351842578460) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953868501719538221060) (lf 954876376740692046) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 892971) (lf 8191210129628363997196) (lf 892971) (lf 892971)) (node (lf 3506547) (lf 1153049059767681072) (lf 3506547) (lf 3506547))) (node (node (lf 8412526040113556504708) (lf 1135001672419639340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14832771269) (lf 138546787516512) (lf 14832771269) (lf 14832771269)) (node (lf 2056419) (lf 7010501419716539875348) (lf 2056419) (lf 2056419)) (lf 1144008872278605868))) (node (node (node (lf 1646745) (lf 1135024762902249558) (lf 1646745) (lf 1646745)) (node (lf 7583703085) (lf 837768492777685044) (lf 7583703085) (lf 7583703085)) (node (lf 48934106587207) (lf 124809469231198) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326221) (lf 1153043560733065242) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 7516635164) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998013082) (lf 138546787385398) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827491) (lf 124809335472216) (lf 827491) (lf 827491)) (node (lf 3490127) (lf 1153018272636338212) (lf 3490127) (lf 3490127))) (node (node (lf 12819112087) (lf 1026915279751725100) (lf 12819112087) (lf 12819112087)) (node (lf 118211393167559) (lf 1144027563506270286) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056431) (lf 6493947546356924235790) (lf 2056431) (lf 2056431)) (node (lf 3473791) (lf 7969930293024530235454) (lf 3473791) (lf 3473791))) (node (node (lf 2751782949) (lf 98962489376814) (lf 2751782949) (lf 2751782949)) (node (lf 44535523139599) (lf 1022408384273760268) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986798679) (lf 7674701299961603538964) (lf 7986798679) (lf 7986798679)) (lf 9060614190)))) (node (node (node (node (lf 1335431) (lf 117656804573238) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 102262098051118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131406606491791) (lf 1022425976594284558) (lf 131406606491791) (lf 131406606491791)) (node (lf 1711436586065756268) (lf 140748227002390) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9887652997285959254020) (lf 94561624227868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 837768498751226002) (lf 9371900851529957670964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 972895731106496662) (lf 855780692867924016) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277083) (lf 120958091526192) (lf 3277083) (lf 3277083))) (node (node (lf 10256777027746147745798) (lf 1135020364117164060) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1564735) (lf 8412670162993851039802) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 8559955859918876213260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473761) (lf 1153030367398641702) (lf 3473761) (lf 3473761))) (node (node (lf 10805772432) (lf 7822257251347178405932) (lf 10805772432) (lf 10805772432)) (node (lf 7047094345) (lf 117654187360342) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 7674674275065304383502) (lf 1957999) (lf 1957999)) (lf 116553869918215))) (node (node (node (lf 1613957) (lf 102261024309253) (lf 1613957) (lf 1613957)) (node (lf 3020201997) (lf 1135024762163740718) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 1022407285433204758) (lf 1728595) (lf 1728595)) (node (lf 1153061709118554334) (lf 1153035863883120662) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1140973581) (lf 116553870065692) (lf 1140973581) (lf 1140973581)) (node (lf 99517749035156) (lf 1135006070466150452) (lf 99517749035156) (lf 99517749035156)) (node (lf 977398781112287384) (lf 1022424880303865918) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3457327) (lf 140750240350270) (lf 3457327) (lf 3457327))) (node (node (lf 12416393367) (lf 1144031961552699420) (lf 12416393367) (lf 12416393367)) (node (lf 466993) (lf 1035930175722487866) (lf 466993) (lf 466993)) (node (lf 62129454227529) (lf 140748226920460) (lf 62129454227529) (lf 62129454227529)) (node (lf 3285391) (lf 1153029268558086192) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044227608580) (lf 9371900847131911159852) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107521035) (lf 138546787385434) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992464) (lf 8559982885914686996500) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 810742499852582956))) (node (node (node (lf 1187975) (lf 1035941173053407310) (lf 1187975) (lf 1187975)) (node (lf 34637904994343) (lf 1144052852273938478) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330785941) (lf 1022439171539320858) (lf 121510330785941) (lf 121510330785941)) (node (lf 3383707) (lf 1153018271965249562) (lf 3383707) (lf 3383707))) (node (node (lf 7674638256168252850316) (lf 1035926877187244060) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622745) (lf 102262098051126) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 1022435875957178438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 999917875270238296) (lf 3547567) (lf 3547567))) (node (node (lf 12550627467) (lf 1135033558256893980) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 963883576398102606) (lf 15369543875) (lf 15369543875)) (node (lf 909355) (lf 1153035863212032012) (lf 909355) (lf 909355)) (node (lf 3219847) (lf 8191210153817619808312) (lf 3219847) (lf 3219847))) (node (node (lf 56628540203047) (lf 9371972904725949218860) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832771213) (lf 1135032458745348196) (lf 14832771213) (lf 14832771213)) (node (lf 1859763) (lf 8560027921910960783380) (lf 1859763) (lf 1859763)) (lf 9060139054))) (node (node (node (lf 1006739467) (lf 138547525812314) (lf 1006739467) (lf 1006739467)) (node (lf 97318323159184) (lf 837768494254080052) (lf 97318323159184) (lf 97318323159184)) (node (lf 48934106488855) (lf 17181925536) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 936838893184614436) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 954865381221548060) (lf 46732801187861) (lf 46732801187861)) (node (lf 483373) (lf 1144040757645852726) (lf 483373) (lf 483373)) (node (lf 1859779) (lf 140754334449752) (lf 1859779) (lf 1859779)) (node (lf 3424597) (lf 1153043561404153892) (lf 3424597) (lf 3424597))) (node (node (lf 14966841505) (lf 6862999537914772619308) (lf 14966841505) (lf 14966841505)) (node (lf 127008023044291) (lf 8412679184486756958292) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 792721504877281294) (lf 1859755) (lf 1859755)) (node (lf 94566925828124) (lf 8191327250706466537534) (lf 94566925828124) (lf 94566925828124))) (node (node (lf 3288670245) (lf 1135006070465789998) (lf 3288670245) (lf 3288670245)) (node (lf 52232104534031) (lf 1022424876948422668) (lf 52232104534031) (lf 52232104534031)) (node (lf 17248886969) (lf 1153025968144105492) (lf 17248886969) (lf 17248886969)) (lf 139647037456430))))) (node (node (node (node (node (lf 286731) (lf 1026919680013271092) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 125351036895278) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945543) (lf 1022439170599796748) (lf 122609573945543) (lf 122609573945543)) (node (lf 17181638840) (lf 999920073488187412) (lf 17181638840) (lf 17181638840))) (node (node (lf 11476770955) (lf 126452897808486) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 927840485325258804) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610110882003) (lf 124809335046180) (lf 122610110882003) (lf 122610110882003)) (node (lf 3277077) (lf 792724804620124198) (lf 3277077) (lf 3277077))) (node (node (lf 117110136283283) (lf 1035930175722176540) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389091373) (lf 7896134307331279798330) (lf 8389091373) (lf 8389091373)) (node (lf 107598678076773038304280612) (lf 1044959923018727518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277145) (lf 8191147093527231856678) (lf 3277145) (lf 3277145))) (node (node (lf 14966546575) (lf 810742497369554988) (lf 14966546575) (lf 14966546575)) (node (lf 8486466157489772093574) (lf 1035944469373599828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194661) (lf 140748226936846) (lf 7584194661) (lf 7584194661)) (node (lf 98964972404764) (lf 8191291226307494019142) (lf 98964972404764) (lf 98964972404764)))) (node (node (node (lf 1335443) (lf 138547391594550) (lf 1335443) (lf 1335443)) (node (lf 3154468875) (lf 113256140750894) (lf 3154468875) (lf 3154468875)) (node (lf 8781650092566125265038) (lf 124805308383252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139105000063196) (lf 7674638250666331865110) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 774698310208405636) (lf 94564040146972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638464533) (lf 9298122882434240004148) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 1022431476434206768) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260709) (lf 936849888300892216) (lf 3260709) (lf 3260709))) (node (node (lf 14429642899) (lf 1026937269984591900) (lf 14429642899) (lf 14429642899)) (node (lf 8523341879) (lf 963872581281824826) (lf 8523341879) (lf 8523341879)) (node (lf 1071984270166999238) (lf 8559982881516640485388) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3424613) (lf 8560118009296671146032) (lf 3424613) (lf 3424613))) (node (node (lf 12013838499) (lf 9297996777246626889772) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1035945568885276758) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 990896381156114446) (lf 8523735143) (lf 8523735143)) (lf 9060483100))) (node (node (node (lf 581639) (lf 1035930177802911802) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 138546787336238) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916739) (lf 1022431474689376278) (lf 14295916739) (lf 14295916739)) (node (lf 17249067261) (lf 972865490777735194) (lf 17249067261) (lf 17249067261))) (node (node (lf 5436219409) (lf 7516569628) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 9298194940028278063156) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 138003474792510) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473719) (lf 1044942876427747396) (lf 3473719) (lf 3473719))) (node (node (lf 12416458905) (lf 138546787336220) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 9298185936127558189114) (lf 13624713411) (lf 13624713411)) (node (lf 15638257865) (lf 8191147079233580695564) (lf 15638257865) (lf 15638257865)) (node (lf 3482023) (lf 1153035865627951152) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436579) (lf 9371909854331165917228) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893197963) (lf 139646433362010) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 936836693356052500) (lf 974965) (lf 974965)) (lf 963864887317676076))) (node (node (node (lf 1253509) (lf 1144027564110495822) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 98962489393204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510330671253) (lf 124806919094328) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 8191210137324945391642) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 113254932594716) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 116554273030198) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 140754334302278) (lf 17114587351) (lf 17114587351)) (node (lf 3211591) (lf 17181671584) (lf 3211591) (lf 3211591))) (node (node (lf 1946329101) (lf 810742494416715820) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 9371909873022863589454) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 6124985643284297842702) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473789) (lf 999920075904106552) (lf 3473789) (lf 3473789))) (node (node (lf 127004935774371) (lf 1144008871808729132) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062970472298791108) (lf 1144052852273938544) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8389566517) (lf 990888684977258516) (lf 8389566517) (lf 8389566517)) (lf 113254932529159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972896308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 927843783054671918) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967695) (lf 1022401787338113038) (lf 131405666967695) (lf 131405666967695)) (node (lf 1040507) (lf 792721505414152214) (lf 1040507) (lf 1040507))) (node (node (lf 11476885643) (lf 138547391594608) (lf 11476885643) (lf 11476885643)) (node (lf 3691405347) (lf 9371873829932193398836) (lf 3691405347) (lf 3691405347)) (node (lf 122610110881943) (lf 1022418281623388198) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227927) (lf 999890387479543846) (lf 3227927) (lf 3227927))) (node (node (lf 7822230218758660702340) (lf 954876376337989660) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1024053) (lf 8486430117691059191866) (lf 1024053) (lf 1024053)) (node (lf 1062977070778040516) (lf 6124958620587021942796) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440987) (lf 8560118003799113007142) (lf 3440987) (lf 3440987))) (node (node (lf 14966841487) (lf 9371756731943835041836) (lf 14966841487) (lf 14966841487)) (node (lf 5436416071) (lf 116555749523540) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 7010555459613533536270) (lf 8389500973) (lf 8389500973)) (node (lf 9060139036) (lf 8191327260602071187536) (lf 9060139036) (lf 9060139036)))) (node (node (node (lf 106501) (lf 927843783054671877) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 1144027563506122798) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 1022424877485293588) (lf 62128917192777) (lf 62128917192777)) (node (lf 14093884496544902398014) (lf 7674701301061115166742) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 81605370723237347941498886) (lf 94565516541980) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 1035926877187555380) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691760790363645214744) (lf 1044959919931719728) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227943) (lf 1044936279357980728) (lf 3227943) (lf 3227943))) (node (node (lf 3825410071) (lf 1144030862041055260) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 9371909862027747311674) (lf 69823216705583) (lf 69823216705583)) (node (lf 1071983720075411622) (lf 828750301762093068) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424615) (lf 7674701315354766327856) (lf 3424615) (lf 3424615))) (node (node (lf 8338730055520019054755) (lf 9298086849239174463532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 8486529212276024311894) (lf 14564335817) (lf 14564335817)) (node (lf 8523735087) (lf 1153035863346249742) (lf 8523735087) (lf 8523735087)) (lf 126452897726492))) (node (node (node (lf 1630343) (lf 1135009369605242938) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 138546787385390) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 963886882651390098) (lf 1044959918186889238) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260675) (lf 140748227035162) (lf 3260675) (lf 3260675))) (node (node (lf 14026940559) (lf 837768490630152220) (lf 14026940559) (lf 14026940559)) (node (lf 1515577) (lf 9372080995515052818484) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 1022435875822960708) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309881) (lf 140750777221190) (lf 3309881) (lf 3309881))) (node (node (lf 50029725442067) (lf 7516979228) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161633475) (lf 1135009369001164858) (lf 14161633475) (lf 14161633475)) (node (lf 1049465172316979368) (lf 7674701295563557027852) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391859) (lf 140752253747248) (lf 3391859) (lf 3391859))) (node (node (lf 6641602578041397330052) (lf 1144008871808548908) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832722117) (lf 126451354222688) (lf 14832722117) (lf 14832722117)) (node (lf 811091) (lf 1044923084413141012) (lf 811091) (lf 811091)) (lf 94565516541959))) (node (node (node (lf 1384593) (lf 1035945570965700694) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 7600896326860307644468) (lf 3288719405) (lf 3288719405)) (node (lf 990909030104334484) (lf 124808529707088) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 1153035864151556122) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 6442893340) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 7516930102) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457315920) (lf 1044959922079203408) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408207) (lf 6789194542823244169252) (lf 3408207) (lf 3408207))) (node (node (lf 12819112091) (lf 963864884029014060) (lf 12819112091) (lf 12819112091)) (node (lf 98531217821732469624815622) (lf 1026933971449806926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 7305586271203111387150) (lf 1941707) (lf 1941707)) (node (lf 3383707) (lf 990900782423916606) (lf 3383707) (lf 3383707))) (node (node (lf 126455112851590) (lf 954862082686615598) (lf 126455112851590) (lf 126455112851590)) (node (lf 1062970471896088716) (lf 1022401787203895308) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8523800679) (lf 7674674278363839266836) (lf 8523800679) (lf 8523800679)) (lf 8926216238)))) (node (node (node (node (lf 1597573) (lf 102263507337270) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 102261024309294) (lf 12416589993) (lf 12416589993)) (node (lf 131406606491847) (lf 1022418280012775438) (lf 131406606491847) (lf 131406606491847)) (node (lf 2089211) (lf 972865490509299734) (lf 2089211) (lf 2089211))) (node (node (lf 80999653353768227677749252) (lf 1144052852877934716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 8486457135990288580660) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1022431475763118118) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 855780696961564720) (lf 3162395) (lf 3162395))) (node (node (lf 47832447000599) (lf 1026933971449659420) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389042221) (lf 7896161328929044070458) (lf 8389042221) (lf 8389042221)) (node (lf 1892455) (lf 720657313635139596) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8191210143922015158310) (lf 3318163) (lf 3318163))) (node (node (lf 999903581619568782) (lf 1135001672419295276) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5973286981) (lf 9371981933915436531796) (lf 5973286981) (lf 5973286981)) (node (lf 2072813) (lf 8191147080333092323342) (lf 2072813) (lf 2072813)) (node (lf 113258757996572) (lf 140752388325470) (lf 113258757996572) (lf 113258757996572)))) (node (node (node (lf 1155205) (lf 954865384644313146) (lf 1155205) (lf 1155205)) (node (lf 3288703013) (lf 117653784674350) (lf 3288703013) (lf 3288703013)) (node (lf 14027448521) (lf 1044959918052671508) (lf 14027448521) (lf 14027448521)) (node (lf 141304358887615) (lf 1153025968278323222) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 13892706443) (lf 3624255516) (lf 13892706443) (lf 13892706443)) (node (lf 101167217918116) (lf 1026919677798645812) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564384921) (lf 1022424879901212728) (lf 14564384921) (lf 14564384921)) (node (lf 3457325) (lf 972881983854805054) (lf 3457325) (lf 3457325))) (node (node (lf 5973155865) (lf 1035945568885194780) (lf 5973155865) (lf 5973155865)) (node (lf 516153) (lf 1135009369000984634) (lf 516153) (lf 516153)) (node (lf 57731273498665) (lf 120957017620492) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309929) (lf 1153025970023153712) (lf 3309929) (lf 3309929))) (node (node (lf 88253503491431971867082756) (lf 8412670155297269645356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 125351037239386) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 7010438369321756573716) (lf 17114718415) (lf 17114718415)) (lf 139647037456412))) (node (node (node (lf 598041) (lf 113258758094926) (lf 598041) (lf 598041)) (node (lf 1062944631225090188) (lf 1135033558256893998) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237843) (lf 1022425977399590938) (lf 121510599237843) (lf 121510599237843)) (node (lf 3482023) (lf 7674638252865355120666) (lf 3482023) (lf 3482023))) (node (node (lf 11879587985) (lf 98962086723612) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 102261024309302) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701911) (lf 140752723673156) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375425) (lf 1044949473497514064) (lf 3375425) (lf 3375425))) (node (node (lf 10404224881745549475850) (lf 1135032458745249820) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 11953940559313576148996) (lf 954876377143345230) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909411) (lf 1153025967607234572) (lf 909411) (lf 909411)) (node (lf 3252619) (lf 7674701319752812838968) (lf 3252619) (lf 3252619))) (node (node (lf 8412526040113757855876) (lf 1144008871808598060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906513093) (lf 139646433362016) (lf 15906513093) (lf 15906513093)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403)) (lf 98964972404782))) (node (node (node (lf 1646761) (lf 1144031962157006934) (lf 1646761) (lf 1646761)) (node (lf 7583703081) (lf 837768493180338228) (lf 7583703081) (lf 7583703081)) (node (lf 52232775721031) (lf 138003608764510) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 1153049058291286042) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 138546787041308) (lf 14161240211) (lf 14161240211)) (node (lf 1126002723126591642) (lf 139646433230902) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 999917871176597592) (lf 843875) (lf 843875)) (node (lf 3178833) (lf 7010591500505180471332) (lf 3178833) (lf 3178833))) (node (node (lf 14966595735) (lf 1135001672419229740) (lf 14966595735) (lf 14966595735)) (node (lf 127007486189767) (lf 9298185947122674466894) (lf 127007486189767) (lf 127007486189767)) (node (lf 1958091) (lf 7010456380421731205134) (lf 1958091) (lf 1958091)) (node (lf 3506559) (lf 990906279982137406) (lf 3506559) (lf 3506559))) (node (node (lf 3288670247) (lf 1026919677798285358) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784583) (lf 1022413881831981068) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798647) (lf 7969849205141493235732) (lf 7986798647) (lf 7986798647)) (lf 138547391594542)))) (node (node (node (node (lf 1597575) (lf 8926265398) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1135009369000722478) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1022431474152505358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141304224653533) (lf 8560027923010472411158) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9887652997286160605188) (lf 837764092583575580) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1482805) (lf 963869282344288308) (lf 1482805) (lf 1482805)) (node (lf 999917878962077846) (lf 1022421580829409328) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3391773) (lf 999895885037682736) (lf 3391773) (lf 3391773))) (node (node (lf 84023517546404981246148614) (lf 1144027563506122780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 8486457139288823463994) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 720658413146783756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490145) (lf 8191291208715307974694) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 837764095133827116) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 1026938369496268886) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 8191183109130111352846) (lf 7584211047) (lf 7584211047)) (lf 117656804573212))) (node (node (node (lf 1105927) (lf 102261024309255) (lf 1105927) (lf 1105927)) (node (lf 90673421184014633310388236) (lf 1144031961552699438) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839167571) (lf 1022408384944848918) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118554302) (lf 1153043560464629782) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3288473615) (lf 117653515911196) (lf 3288473615) (lf 3288473615)) (node (lf 101167217803412) (lf 1144013269855109172) (lf 101167217803412) (lf 101167217803412)) (node (lf 12765696389844703002698) (lf 1022425979815510078) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522863) (lf 936856485370658884) (lf 3522863) (lf 3522863))) (node (node (lf 14563877015) (lf 6443188252) (lf 14563877015) (lf 14563877015)) (node (lf 175926021652528) (lf 102262098362426) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454227497) (lf 1153011673955860492) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375473) (lf 7674737344151785357360) (lf 3375473) (lf 3375473))) (node (node (lf 95119098552483) (lf 963864884297777196) (lf 95119098552483) (lf 95119098552483)) (node (lf 1695947) (lf 139646433230938) (lf 1695947) (lf 1695947)) (node (lf 13577312605488510992432) (lf 738678309751390228) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94566925910060))) (node (node (node (lf 1253511) (lf 113258624057422) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 837768490630168628) (lf 26941189316623) (lf 26941189316623)) (node (lf 117112149942421) (lf 1044959918455324698) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178761) (lf 7010591495007622332442) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 98963563118620) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 1135009369000722486) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451407) (lf 124809335324742) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195205) (lf 1044953871544025176) (lf 3195205) (lf 3195205))) (node (node (lf 102264984453258) (lf 1144040757645852700) (lf 102264984453258) (lf 102264984453258)) (node (lf 125908377182403) (lf 8412679181188222074958) (lf 125908377182403) (lf 125908377182403)) (node (lf 811083) (lf 999920072951316492) (lf 811083) (lf 811083)) (node (lf 3375485) (lf 7674737348549831868472) (lf 3375485) (lf 3375485))) (node (node (lf 88858040197222780681601030) (lf 1035922479812231212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15906513037) (lf 1144039658134306916) (lf 15906513037) (lf 15906513037)) (node (lf 1728691) (lf 7010510426915794632724) (lf 1728691) (lf 1728691)) (lf 102263507337262))) (node (node (node (lf 1812045835) (lf 9060614240) (lf 1812045835) (lf 1812045835)) (node (lf 11879678120) (lf 9297996781644673400884) (lf 11879678120) (lf 11879678120)) (node (lf 52232641372183) (lf 1022408385884373028) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 120957286219812) (lf 3326223) (lf 3326223))) (node (node (lf 83417800140907063963435012) (lf 963872580610506780) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 483357) (lf 138546787516470) (lf 483357) (lf 483357)) (node (lf 1859747) (lf 124809469722718) (lf 1859747) (lf 1859747)) (node (lf 3424599) (lf 6789194543922755797030) (lf 3424599) (lf 3424599))) (node (node (lf 10403111055) (lf 7600869300864496861228) (lf 10403111055) (lf 10403111055)) (node (lf 127008023109831) (lf 963886876006727764) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056395) (lf 828750301896310798) (lf 2056395) (lf 2056395)) (node (lf 94567060045852) (lf 1153040264614051902) (lf 94567060045852) (lf 94567060045852))) (node (node (lf 3825541157) (lf 1144013269854748718) (lf 3825541157) (lf 3825541157)) (node (lf 52232104501263) (lf 1022425976460066828) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248755897) (lf 990906277163565076) (lf 17248755897) (lf 17248755897)) (lf 98965106638900))))) (node (node (node (node (node (lf 548875) (lf 1026919677798285319) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 7516635182) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967751) (lf 1044959917515800588) (lf 131405666967751) (lf 131405666967751)) (node (lf 15571026104) (lf 140752253517844) (lf 15571026104) (lf 15571026104))) (node (node (lf 13624254603) (lf 1135033558861054054) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 927840485727911988) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1022439172210409508) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293461) (lf 828753601639153702) (lf 3293461) (lf 3293461))) (node (node (lf 117110136316053) (lf 102262098051100) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389091357) (lf 927843783860142138) (lf 8389091357) (lf 8389091357)) (node (lf 107598382910851810972958756) (lf 140754334498910) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3342681) (lf 8560081975002093977638) (lf 3342681) (lf 3342681))) (node (node (lf 14966841499) (lf 8412526040109193527340) (lf 14966841499) (lf 14966841499)) (node (lf 8486466157489704943750) (lf 116555749474388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 7305658328797149446158) (lf 8389533805) (lf 8389533805)) (node (lf 98959536390151) (lf 1153035867104346182) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1597587) (lf 138547525812278) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 1035941170838618158) (lf 11611234467) (lf 11611234467)) (node (lf 8781650092016033906830) (lf 1022407285298987028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2089087) (lf 7969786155846221561878) (lf 2089087) (lf 2089087))) (node (node (lf 1171471) (lf 94564442800156) (lf 1171471) (lf 1171471)) (node (lf 3557072917) (lf 9371909858729212428340) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 1022435874480783408) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309861) (lf 972878685319921720) (lf 3309861) (lf 3309861))) (node (node (lf 963853893275631750) (lf 1035944469373550620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 8486466146488078221370) (lf 8523341871) (lf 8523341871)) (node (lf 1071984270166999206) (lf 738678309214519308) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457381) (lf 1153022671488221232) (lf 3457381) (lf 3457381))) (node (node (lf 11476983971) (lf 9371783753541599313964) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 117655261151318) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 8191210130727875624974) (lf 7449927759) (lf 7449927759)) (lf 125351036682245))) (node (node (node (lf 1171591) (lf 1035930177937129530) (lf 1171591) (lf 1171591)) (node (lf 130304007577765) (lf 139646433181742) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 1022435872735952918) (lf 14295916691) (lf 14295916691)) (node (lf 17249059068) (lf 120957017735194) (lf 17249059068) (lf 17249059068))) (node (node (lf 9731956877) (lf 138546786975772) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 9371981916323250487348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353237) (lf 140754334236734) (lf 16980353237) (lf 16980353237)) (node (lf 3522871) (lf 936857584882286662) (lf 3522871) (lf 3522871))) (node (node (lf 14563942553) (lf 139646433181724) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 1035930176393625658) (lf 14161584323) (lf 14161584323)) (node (lf 15638257833) (lf 1153018271025725452) (lf 15638257833) (lf 15638257833)) (node (lf 3506545) (lf 8191327243009885143088) (lf 3506545) (lf 3506545))) (node (node (lf 99517413531813) (lf 94564443177004) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027415749) (lf 1144052852273938522) (lf 14027415749) (lf 14027415749)) (node (lf 958547) (lf 972865490375082004) (lf 958547) (lf 958547)) (lf 1026915281966759980))) (node (node (node (lf 1384581) (lf 116557293027412) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169870) (lf 98963563135028) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990910679573217476) (lf 124807321747518) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3326217) (lf 1153025968546758682) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 116553870131228) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 117654187327542) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587343) (lf 1022435876628267088) (lf 17114587343) (lf 17114587343)) (node (lf 3260743) (lf 1044957170078908510) (lf 3260743) (lf 3260743))) (node (node (lf 1279038238836817932) (lf 837764092583591980) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687948871) (lf 113256140849230) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958125) (lf 7010429358823966933006) (lf 1958125) (lf 1958125)) (node (lf 3506557) (lf 140752253812792) (lf 3506557) (lf 3506557))) (node (node (lf 92370185240710) (lf 98959670804526) (lf 92370185240710) (lf 92370185240710)) (node (lf 990906280788394124) (lf 1022395190134030348) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7852564565) (lf 8191147083631627206676) (lf 7852564565) (lf 7852564565)) (lf 113258757996590)))) (node (node (node (node (lf 1138821) (lf 1135006070465789957) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 954865381221548078) (lf 11879653541) (lf 11879653541)) (node (lf 122609439695047) (lf 124805308334094) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007707) (lf 828750302433181718) (lf 1007707) (lf 1007707))) (node (node (lf 13624369291) (lf 138547525812336) (lf 13624369291) (lf 13624369291)) (node (lf 3691405331) (lf 7896161325630509187124) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 1022421580158320678) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 1044926383753330726) (lf 3277079) (lf 3277079))) (node (node (lf 954862087049461892) (lf 963883575726948380) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 368669) (lf 927843785336537146) (lf 368669) (lf 368669)) (node (lf 1062977070778040484) (lf 6493893502061884063756) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473755) (lf 7674701309857208188966) (lf 3473755) (lf 3473755))) (node (node (lf 855771900466610318) (lf 954857684640120876) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973286983) (lf 1144030862041153620) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 7674638246268285353998) (lf 16980484325) (lf 16980484325)) (node (lf 102258473926661) (lf 140752254009424) (lf 102258473926661) (lf 102258473926661)))) (node (node (node (lf 172037) (lf 927843783054671879) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 116554273030190) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192721) (lf 1022425976996937748) (lf 62128917192721) (lf 62128917192721)) (node (lf 14093884496544365527102) (lf 7969849206241004863510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 9961593105863934074886) (lf 1135001672419213340) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101716973740181) (lf 98963563429940) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438467608) (lf 140752723509296) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260711) (lf 140749837697080) (lf 3260711) (lf 3260711))) (node (node (lf 5972893719) (lf 117653784674332) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 102261024571450) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 855771899526365196) (lf 1908841) (lf 1908841)) (node (lf 3457383) (lf 7969849220534656024624) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 7896161321232462676012) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 9371972927815693402198) (lf 15638077641) (lf 15638077641)) (node (lf 7449731119) (lf 8191327224318187470862) (lf 7449731119) (lf 7449731119)) (lf 9060614172))) (node (node (node (lf 204817) (lf 1135009369739460666) (lf 204817) (lf 204817)) (node (lf 1062946280693907620) (lf 139646433230894) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 124805308432410) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 6494001596149522546714) (lf 3293443) (lf 3293443))) (node (node (lf 10805715085) (lf 927840484519739420) (lf 10805715085) (lf 10805715085)) (node (lf 3825655861) (lf 927843783054671926) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034767) (lf 124809335308356) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 972891879459455056) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 138546787385372) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 1144016568390123578) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 7969849200743446724620) (lf 909421) (lf 909421)) (node (lf 3424627) (lf 8560289146082511536176) (lf 3424627) (lf 3424627))) (node (node (lf 8412490009117514285188) (lf 1026915279752134700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713357) (lf 1135033558256894048) (lf 13624713357) (lf 13624713357)) (node (lf 679987) (lf 140748226986004) (lf 679987) (lf 679987)) (lf 94567060602924))) (node (node (node (lf 1646737) (lf 1035945571099918422) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 7822257255745224917044) (lf 62125695688749) (lf 62125695688749)) (node (lf 990910679573102740) (lf 124809066578008) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260685) (lf 999920073890840602) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 125351036895260) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078634) (lf 138546787336246) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556818520) (lf 140752723771472) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440975) (lf 7010555471708161441828) (lf 3440975) (lf 3440975))) (node (node (lf 14966595739) (lf 94564040163372) (lf 14966595739) (lf 14966595739)) (node (lf 98531217821735768226848774) (lf 113257214640206) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941675) (lf 8191029986742780477454) (lf 1941675) (lf 1941675)) (node (lf 3408255) (lf 8191246185913173721150) (lf 3408255) (lf 3408255))) (node (node (lf 126455045701766) (lf 963869282075574318) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472298741900) (lf 124805308317708) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8523800663) (lf 990893083023835156) (lf 8523800663) (lf 8523800663)) (lf 8926265390)))) (node (node (node (node (lf 1138823) (lf 113258757996598) (lf 1138823) (lf 1138823)) (node (lf 15637815465) (lf 1026922976333217838) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 1022421578547707918) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056379) (lf 999887088273571862) (lf 2056379) (lf 2056379))) (node (node (lf 9887580933094851559428) (lf 94561087356956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550824099) (lf 954862084565925940) (lf 12550824099) (lf 12550824099)) (node (lf 999917878962176198) (lf 1044959919260631078) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3195163) (lf 936845490254381104) (lf 3195163) (lf 3195163))) (node (node (lf 47832446984211) (lf 1035941170838618140) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389042205) (lf 954865381624414266) (lf 8389042205) (lf 8389042205)) (node (lf 57731273252903) (lf 6051198665889813790732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375457) (lf 1153025969352065062) (lf 3375457) (lf 3375457))) (node (node (lf 999903581619536014) (lf 1144008871808253996) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 7047028805) (lf 1144030862041284692) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 1153018271159943182) (lf 16980484269) (lf 16980484269)) (node (lf 116553869918213) (lf 140753059414120) (lf 116553869918213) (lf 116553869918213)))) (node (node (node (lf 1220741) (lf 963872583899070522) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 117654187327534) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448465) (lf 1022401787874983958) (lf 14027448465) (lf 14027448465)) (node (lf 141304358756543) (lf 8191246163922941165590) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 927820697673220230) (lf 102258474074140) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101167217918100) (lf 1035926877187604532) (lf 101167217918100) (lf 101167217918100)) (node (lf 14564368585) (lf 1022425979412856888) (lf 14564368585) (lf 14564368585)) (node (lf 3359023) (lf 120959031050302) (lf 3359023) (lf 3359023))) (node (node (lf 10268893333) (lf 117655261069340) (lf 10268893333) (lf 10268893333)) (node (lf 516145) (lf 1144016568389943354) (lf 516145) (lf 516145)) (node (lf 62129454243913) (lf 999887087602483212) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359083) (lf 7674728336952530599984) (lf 3359083) (lf 3359083))) (node (node (lf 88255274378863047984037892) (lf 8486457131592242069548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 126450683084890) (lf 6107553867) (lf 6107553867)) (node (lf 139654017630414) (lf 720660612706942996) (lf 139654017630414) (lf 139654017630414)) (lf 94566925844524))) (node (node (node (lf 598057) (lf 113258758144078) (lf 598057) (lf 598057)) (node (lf 1062946280693858444) (lf 138546787516462) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530437) (lf 1022431474957811738) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 990888685379911706) (lf 3514795) (lf 3514795))) (node (node (lf 14027071633) (lf 98962489376796) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 1026922976333217846) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701903) (lf 140754334285892) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473729) (lf 140751448309840) (lf 3473729) (lf 3473729))) (node (node (lf 10404368996933625331722) (lf 1144039658134208540) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 11953940565910847266820) (lf 9371900865823608832078) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1007727) (lf 990906276626694156) (lf 1007727) (lf 1007727)) (node (lf 3449251) (lf 7969849224932702535736) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 1026915280557473836) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 1144052852273938528) (lf 14027366541) (lf 14027366541)) (node (lf 2056371) (lf 7674584206371291693076) (lf 2056371) (lf 2056371)) (lf 98965106622510))) (node (node (node (lf 7379454317793767374980) (lf 9060483162) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 8412553066105004310580) (lf 7583703057) (lf 7583703057)) (node (lf 52232775720983) (lf 127558583844968) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 828752502127525924) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 139646432886812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1144039658134208566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 1022439175700070488) (lf 1876195) (lf 1876195)) (node (lf 3244369) (lf 7674674287159932289060) (lf 3244369) (lf 3244369))) (node (node (lf 12819112079) (lf 1144008871808188460) (lf 12819112079) (lf 12819112079)) (node (lf 118211393151171) (lf 9298194954321929224270) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958059) (lf 990876589946519566) (lf 1958059) (lf 1958059)) (node (lf 3539327) (lf 8191291221909447508030) (lf 3539327) (lf 3539327))) (node (node (lf 3825541159) (lf 1035926877187244078) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 1022418279878557708) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 990896381558767636) (lf 7986667575) (lf 7986667575)) (lf 138547525812270)))) (node (node (node (node (lf 1204363) (lf 9060483126) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 1144016568389681198) (lf 3154485291) (lf 3154485291)) (node (lf 8191291231262545068174) (lf 1022439170734014478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153060609606910172) (lf 7674593214670058078230) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 9731940491) (lf 927836086473162780) (lf 9731940491) (lf 9731940491)) (node (lf 3557187605) (lf 963869282746941492) (lf 3557187605) (lf 3557187605)) (node (lf 999917328870719638) (lf 1022424879364341808) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178789) (lf 1044931881311469616) (lf 3178789) (lf 3178789))) (node (node (lf 10256777044238889312262) (lf 963886874261880860) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4228341807) (lf 954865383100809274) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777095) (lf 7010438364923710062604) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 1153040263003439142) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 8412553061706957799468) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 117655261102166) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 7305766415188206534670) (lf 8523751535) (lf 8523751535)) (lf 9060433948))) (node (node (node (lf 122887) (lf 102263641866298) (lf 122887) (lf 122887)) (node (lf 97318390292645) (lf 6443188270) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1022413882503069718) (lf 6107603027) (lf 6107603027)) (node (lf 1153061709118423230) (lf 792721505682587674) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 5435957263) (lf 6040174620) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930791) (lf 1026919678603984948) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696389844703002650) (lf 1022431477373730878) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3309873) (lf 972885282389688388) (lf 3309873) (lf 3309873))) (node (node (lf 10805780629) (lf 125351037190172) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 1135009369001033786) (lf 1597507) (lf 1597507)) (node (lf 13282160193960348811304) (lf 7010510422517748121612) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3408241) (lf 1153030368069730352) (lf 3408241) (lf 3408241))) (node (node (lf 99517145063587) (lf 963864884700430380) (lf 99517145063587) (lf 99517145063587)) (node (lf 1663171) (lf 1144039658134208602) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510795824) (lf 792721505279934484) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 837764097616855084))) (node (node (node (lf 1384583) (lf 113258758275150) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 927840484519755828) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510599237829) (lf 124805576917028) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 990893083426488346) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 1135006070465789980) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 1144016568389681206) (lf 1531963) (lf 1531963)) (node (lf 69825364418639) (lf 1022439174492110918) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293509) (lf 140751985180760) (lf 3293509) (lf 3293509))) (node (node (lf 15944730714125) (lf 138546787516444) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295834821) (lf 8486466157483194499150) (lf 14295834821) (lf 14295834821)) (node (lf 811051) (lf 140752253452300) (lf 811051) (lf 811051)) (node (lf 3391869) (lf 8191246182614638837816) (lf 3391869) (lf 3391869))) (node (node (lf 88859811084653856798556166) (lf 9298194935630231552044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832672909) (lf 1135033558256975974) (lf 14832672909) (lf 14832672909)) (node (lf 137454121795762) (lf 6789194534027151147028) (lf 137454121795762) (lf 137454121795762)) (lf 102263641554990))) (node (node (node (lf 1812062219) (lf 138547391594592) (lf 1812062219) (lf 1812062219)) (node (lf 97318323159184) (lf 9371783757939645825076) (lf 97318323159184) (lf 97318323159184)) (node (lf 103367511432038939215151174) (lf 1022418281489170468) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 999889287967916068) (lf 3178773) (lf 3178773))) (node (node (lf 83418980732527781374738436) (lf 102260621656092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1024059) (lf 139646433361974) (lf 1024059) (lf 1024059)) (node (lf 1876069) (lf 127558584336488) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 7010555472807673069606) (lf 3490135) (lf 3490135))) (node (node (lf 12819062935) (lf 7822230229749414133804) (lf 12819062935) (lf 12819062935)) (node (lf 7896134315035445444742) (lf 9371909876321398472788) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056363) (lf 936836692953399310) (lf 2056363) (lf 2056363)) (node (lf 8925855772) (lf 999920076306759742) (lf 8925855772) (lf 8925855772))) (node (node (lf 7046766629) (lf 102258474139694) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465414) (lf 1022431474018287628) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638143161) (lf 8191291198819703324692) (lf 15638143161) (lf 15638143161)) (lf 963869282075574277))))))
set_option maxRecDepth 524288 in
private def p31536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d404850d5828e066a869c4b509354346300860302920b72867c3bd0845433625a849ca19739fc6e582a51d55432602f801b03a13dde6d38f7707ee3dba863c4b70c01418627a85a90bea431a3afd0610ebd431e0ed851aa18b1ae413246b58e8a1ad27d0c3b71f41430e0af8c4ea18300dc01c8fb6a17f373c69d815f1c9942f622084db097d1bc63a286f0a1770c9c19087dca173136c31450b7890e177a85ac063033542ce14d85dea15709b485550b185120b3c16346b78eda1ada857c1f3192d2e865d08058a15b01645d0809ca157087c13247098e121db438b84ec8e5b1cb43ab86eea15312c424b47278e8a1c9a33ac03f0eb219d405550a78b4a1462330c7550cc2016237bc6f700b1422602c90890369429639287570ec5428e09d8076a143122c24781968e031c04344c7590d11427e397870e8e9b1d843a685d0a13b0fdc84dc47b10a51a063ad8680974319ac32f4b7381be046a5b2cb73099a133c2688b6496e72e845b984d917552e8626d84dd16b52e6e5b384df17352dae5d084d316d52d6626a84d716b142665eb8bbb09b62ea284bc383084d425616487710d871d5c3615093861e262a848c5e90e9f1d5c3a785d08e071d54381508f8eb219d2335c75b0cd542361d68600a117035c03b4b9d89a22e72844c6a10cbd421e0a2908581ae066a331c0590cc61c1237bc6f70cc1420e06a9081828a066a83fc7030def1d5437b46a38eaa1a8a83ec0cd00ed41ee0a48076a0f312c42645077825a04d424050759f42178c2a8861aa0e70a6414b9032a0e31b4436d8712a0df18542d8863ca0db1844195876a97272e4c38446fd8eae1bf2379c71f0de541ae06c8076a0d31b6c3685067875a1272397c7450e5d41961368266a0c7110426684bca02b162480a50618ec21c62375c75d0eda1baa32ac4f50ca9417e2f685a50c5141761b38518a0b714c42de5059877a0f9234ac7590d29415e33180588d9b1c5436650558882120239cc59f0c51159639c85648ca319443af502986c20f9232dc60f0e3a40a438486290cb617143ae861aa0a71db438450298c1e130425f8559205141461918eb88c5f1834317504f8b5618ba3b5c5f10c591c76305876b0ede196c328875d0e16413a32bc6570e39413e26084bf0aa2171c30d504d8e12196c38b84f0a097128c240504982c6354a823c1db06463c52222c445088e00aa140c6170662190a13ec28100da09f2822c0a7084518ae2d6860d0be20cbc3155043878a0f0c01550418c1a17b42d2862a8a3b13d428e503f89f216cc1be852ca07b0ef480d503b841a081c28741e989f213f40f447378cb61cdc2b247118cae1c4281cc4dd0c1a40dc30d875d0cb61c243b58fb0a06f13741db85ab0c1a17142e3862915f212f281ac7610e1540ce1e083bf00552be657c870a869b023c1a680f5005540c62cb824ea05f09cc2de502d8a62146a815d00d0ee140a62e58628a04f13ec27e802aa04b17bc26f8628a04705640ad802aa04316f43af87610e7d407e7cf873ca03b162435d85bd0d6e1db439e501b8b323f6a80cc59f202f1834315501584e616fa809c5910b05404627b858f0a1d3ffe27b85931fb51af67ff876a8cb3196435e50078c1a087c803500f86760b1a35cc6b9201b1d5c396500b8446099235dc21f04de099232ac3670a39194e27a859b0aea18ac3b587710ee6196c32986550e7a1cb435d851d04ca09a41b28553014e107c21485bea01303441415007864e09b4200c6311ff6099212cc5530ac616fc12c8400a00b088c14582e48c5318343145003844609c413250018e123ffe3b6875c9ffb1d1435d4ffb8d761d143b941e78096079a7fcc03501d204227fbc0590d96198e39d86629feb0d0c1c04ff38072081c0d081d09fe303540cd4fef809608240f340e981d603a42ef4fed85220bba7f5c5dd092d3fa624285de9fcf3f9c74982051d3d3f9e10082031d593f9601b814100ed3f4e29083a51fa5148e27c85230b053f8e0d081ce9fc301341a483bd06fd3f761048207049d3b167ee8ec507263b527efcc6b071a31b2207c40f06920dfa7eec39b072e3af27edc6170452160a7ecc5b3077a160a7e9c04b1fa53f5e07381089fab039c0a081089fa707ac01483829fa301341d280769f9f3bac2dc8ed69f9b13e47e5c6150bbd3f2615d82dc9f8f039c15981089f8b02942cc824e814b00d405246a18eb61a827e1c207009606840f54fc181a2034c74b46e38eb21b8a7dfc6130b1e18827dec3af00ed3eee03584ba9f730d945e0c43d094611fa4eec9dd17813e9e306828b0be20b94367862a9f3b3ebc2764b938eda1c5a57cc6510edd2b0e1bb802a93bb256457c814b029e2d1c30b8ac3061e277411482f495f3256457c82fd168d2be657c8fa717bd2be65f089591586185c268860d1f3a0c6c57c876f0ca21c2c25f843f1726131c2ca862495870a441858ac29f6f0a4415d4fb5894613b2286c4f70a193ece34687550cf13ec630685ab076e18a42e584bc8db3196436c4faf9f3e1c5a7d6c35b00553eae0e58fa989ee0d842894af98c1a18b42f88af88d9f1dbc3b086ce9f4f0c4c4ac4fa58c1a1c24385865b0ca21d743b7861b0a9e18a27d1c5ad14a51bd633a87590de93e7630b8f9d05dd3e86307843f09793e7e3b6876a9f3b08a44ee830f12b13e6e03580710509) (ReplayFast.packedGroup 6 0xb3c14482c8a31f0bf44af518d894244b2200c5ad0801462e2d9837d0a4946262d6862ea2b34564310458d8b1616344eb5187887e12fa8c2c1cb0575460e14890e91fd946061078282a2ff186c35e862ca2fb09541ef8512a2f743a417a5179877a44e62d99138a2ef164428651758aba12f28b9c081005545c614882f4a2df072c287516d83b60992815d02b20c145ae14882f08e3b1c743164ff98b5e3fe28b4c22f05e5459e2978526a2cb072c28951638cc219e28b0c1db1e2d412e21e904aa2bf1604129515d819e0fa28adc20b03d945662b3863ca2af0a4415b51558396164c28951538aa2186a8a8c5ef094618b48a7cfaf09dd453611482ee8def0a442ef44338dee10ca8a5c7110eea18b28a4c595228f131c31251458ede194430d51438b16178430d514184523fb289fc22d045e111289ec085014944ee0e0824ea25f10fc897513986fa107289bc54321e144d62d8863a9f4b3e9425e85510ab2186c35e8628a26717ac3a7512f8bc6182c7d284bd0ede44ba898cf9f097a44be2ac8628a25b14bc300512b80420a6a894c5970c4144962a19124a24f1c4425f51258a4a14ac2b39121a07644840f35123834a0732890c1a10a1d447e1a1837ea23b16c41d183b10a49446e22184668a8b15142924ecd9dae3b341fb8d84a23308340f3511782820b7288ac0e9055e0422889d035097944461a986d300b1443e3b790351f4144363a6876e8ba31c442e8510b8b1e1432884c601220f08642a651058aee0bca881c21505b9440632f86b103b911fe23f86fd0e1943fe0fc8660a1fb050408450fb81d204227bec1cb056938d671a847b1ef9182e81a86510c15192e3258676a1f31a2432650f7896a1812814c591205143d61de841ca1e7128c27750f18b220d8428650efa002186a86ec5950c4142f62ca84c70c3d42b63ba865709e1429e2638362a12f3e8483ad05320c71c5c277505d842e153280ec3b70979401e11182e4a00b16d431d46ef8dde1bf423f4ff9843e159220fc575083d3f1e1a183829f63192432646538c1a194a7d3c02d215909662d78258880318342004b7389ee43723b6c017212d182e30590748ed709bc80e4761827e3fe23adc5f320b91d662d690068eaf13747d8475586563e9a3a9c04116e51d4627a90a68e97183485e47458c1e418a3a1c13b05b91aee2d186ba8e77165c7ee473586524012394c60d0ed51c8e0a08fc68a0713cc28140fd805e03f228cc4f50a3106de01881b6837300c40dc41b5806206d21aac03306a90d4e0198352813300b404c409b805a026a04ac02d0129025e0168096813b00b404e411d8082047208dc0410235047e020811e8233010408c4101805e0402054c03f015102b601f80ac815700fc05540b1807e02c2057c03f015d077e02181de83c3010c0f041dd80860772081c02f02050d5e0198356837700c40dd41e38086078a07fc02f01fd0dae022836a86db01141b64369808a0da21b7c04506dd18b6306862c8a3713d428d46b38ec21aca34ec7610d391c7e3b087228ccb1db433246e78eda1ca2006c73b00191abe39d86ae8d4b1cec352466f8e7619ba33dc73b0cf51b6e39d86e68d5b1d54356468d8eaa1a32341c7550d051b1e36d86c68dff1c7c37f45658e8a1592392c7450e851b063ab86c08df71d5c37d46e18eae1c92369c6d30dc11c1e36987068df31b4c37c46e98da61ba238ac7150e691afe38a86be8d631c5435846a78e2a1a9a325c75b0c951b763ad86dc8d2f1d6c34b46498eb21922354c7590d5117463a985d08ccf1d442e846658e96174202cc66700b1197e33280588cbb197c02c464d8cba0162006c64d0019193e327800c8c97192c00646d18da21b6c3bb8630a05b167427a902c8e171dbc3b0870b0989413e306904e85cb1844172461b8c16186a318c60d0c61130630784c0898b183c26244bd8c1e12f225fc60f097d130e30784c28a0b13cc282450789e6141a284c4f30a11438e02690e2a1c3081c0f3503b89ee40ea7fac04d1fe940c61149030a04b16ac8124fed8c2e3fb2207c04d081d3f8e1038fe29fab00dc7ea4fd3841a3f4a7ebc0371fad3f060678fc083d7012c0f541ef809607ba1c1c04d07050e1e0268386870301341c0437f809a0dfa1c2c04d070918fe30a863e8c7b185431e46418c2a190231dc6150c75190e30a864283db012c0f641cf8072073a17bc61705ed188e3098622835b13f40d6434f89f60d3a087c037021d042e01b810a821300dc08440b7808e02da296c4f90a59049e0248126821b00dc0864111806e0442287c4f70a1d144627b85108a5713e4295452989f214a2293c4f90a4d149627c8524839b00e40e641d5807207520e8c03903a1074e01c81d286c700ec1b142ef8c2e0bba178c61705e10bce30b82f285eb185c17a451389ee144a312c6130c49188630986208c3f184c30f50c98c16438269ec039219107a602581e8847308e411a8d3c8c9319240064a5794ae09c4139897494af295c13689e2a1db0e0c27d834b0bbd43ae2ef80f721c943a62bd822f045a177c873c449089600aa872c57b0af2024481350e386920e02870c60f0c1a2f1a86dd0db21bf013424e50dd89fa15ec0e882509b5336a412e8f169d8312c43024e7d9d82140473e509780460f1484b50db893a12641a58380a1b3110c23550d7878a)) (q (ReplayFast.packedGroup 6 0x704115802a8cb71f5c2c3859f09a2196c30d85e10bca27d44fb8361249e0c1c18c896693ef285c182897293eb27d47ff836113ed3ffe2cc916513ef285c0a788c293eb27a40a788b28faf161c2cf925324aa186c2e285e10bca27d43eb87d5226e0d8487885910a9627dc28989f10a5e134481c865b0c5227ac0a58773077a48d43978725039a14642dd82291ffe0d9421482f52476177414c80a12351496639285bca4ab0c4c92a52578be222d292ac291062222d444b85f1064a08a417a814b0e3a22fa929c58724960c4c45d5251a03e18a2927c8b31186455492751d189aa4742927c8b7060a225a926c2ff141d45be2c9916ea307185c8c1524b8bc6186a4eec9dd17990486012801f024247128d5c0e924353f861c1837f1fc246aa924c13b248f049c922c0f101de177a33ec6e90cf9490e230921aa48339cc326523f88a248f606f8100a477159c2ba83e887df14b42a643e787de15b41f3523987c60f442c1523785260b7291ac297045a0bd290dc13f021547d635386de83bf145c0ef519d8b26143a739c689023138ee2b7858107d51f8e012802102b91f86159810c884b1ba4349441f883e109235fc5b10c8509e632f86bf04f119d6193831f06462b7a0f0ce3b1dd21f840f08271200a1f8a0f0ce3b1ce607841f887e1226a0e1433a843901b2033479f83fd1b2d39ce037807505063a820f0ce3b1ce60782775c0d3087139ce75080d10506085c10a860283c338ec0f0842f1d423b5c802822483c338ec73981e11a763bac6c2506780e246727ccc11900120772775c07b015619dc3358099046609f20f0ce3b03c234ea741c5b50b0507860658283042a0824107821703e209f41198e3b1dd63a0c7488eaf03c219b404c807900fa02dc72685b5030619020f0c6a30d5a067c0f04e739d4238ee3f08f99200a18fc91a80d5019244d403783851c7610ac06780b902da419c7398f511ac209cc6d8807f23ea472a833c63f0fc23e64802923501aa032489a806f070a38ec21580cf0c7615c43f182712436419a71dcf911b5a3d147c3827107fa288423e81731c7548d686a90810c0948ce1418215042e1822918c215050548be0fc8fa6a45b0e941c2522b8b6a433a914c06f033543de2b3857507d5419e7a88f491f6313ac7a24f99a00a035c21c807303351f8e3f184cd09a6288a3f1ca35099e28823f0d0050c7e1f843f180d702e610e41d090668fc73ec4138863f200a3e647c883310fc6133c50982fd117d3e667d882710c7e401421587e391720cc417e8a0c8fc33ec4802922b0fc21f8a3f2c5b91f311f86038827304ee09d41388ed71dd23b947e7842b085a13ac10c820d04261f843f28edf1d5e3a44741819f2452197432686a10d5206d416781dc8fc748ac7d88271200a48b476b8ee91f9e10ac27587e30fce3b7c1d885ff21ee01da916d22b1f6209cc138863b0aea15dc2b39005226a01bc1358ed71f9e10ac2a6896901460fa42858250a4573ec4139827704e240148468439019a034c6c28d3b00f60264334908f0151488e03a806d087142361d7908c9f6318fc8028675044a3ec47a483ad0872035c7504675a44619d4217922a8ceb488c33a842b2457489c76b4675a44619d49138ee48ceb489c7748ed7244e09f4119842d09d63b7c915828301a2032c69d8d8500f6026433a8668a45701c40f88215042e083c1048eaf1dd63a0c7488031033e010c914865d0c9a1a8435481e1836e06d429882cf03c148a6098812d1b9e386c07291e0a44f0354141922580e2066a911d135200a18ec2b8863f1ea23d14750842b09d63d2490d9221819e435290dc1471e9a18546a3921b02da396c0af8de9243f118490ec0e90215486e0a38917033622e403681ed11ca076c78450218b0e40827d8c4a11d42035c0b9843907421272112c0d9087201d41414221873616e413282690442089405f8fb0a43315b42c0824ea42f165c31243dd87960f742c1521583fa00c4020812d20ad484e22b85dea423102405b520f8a160d8a906c0f30bbd482e06f80fea41306940e8520785620422902c463021519c602a805300ae06d435386870ce2480e07e8003012947e602a8053000a00248fc5201891e049a8ffc5910a1d47f623884baa3f7039c08551f9812a468407f51f781c2057c07f51f5a3d202628f9ca4f09ba28fa8f8c1e123df1aa434f51ed8586067c0f051eb80f602ac04b91e98cd619da8f3c5930b06090c28751e581fa46b408d51e381de049a8f0c46102152b0e87391c5092e049456151df841e0742810d0210c35477682191aaa3b708440e7471d89a21c728ecca7d23af0bec4c551d586120be44d251d3889a177a8e8c4d11469473e26a84db1769473605e8e96a39701fc05551c9817e35ea8e3c441087a2e2a8e2d0e70931470e2ee84989f8f0e7c7e351c1833e06d28dfc245039d46f60198432975f0be4184830b11392e765d78b9d174546ee18882ff061a25ea856d0ad0c5d46e630b829105ea46de2bd85dea36b050c08851b384520bca8d8c29905e946be07e91ad8d021a2a8d5c5b30b0546a61a7802aa34f16b431851a583fe415a8d1c2f30aee18f28d0c66f0d09467e17e830f1345467603582828e0b415c382519b8b5a292a8ccc26d1d411c1638284aca32f43a417751958bde18b28c9c1d704d146462ac84bc8593) (ReplayFast.packedGroup 6 0x10c6278083262e04043429057018a4c161ed8c6c813b026c1228c630b2e1884322862509ee13e427d90a707560e9c1cf8c7718da31ac7e185b918c2145c4ee409b8b2e1884312857b09ee13e427d823304a62fbc984820f263a026c15985fb0bfa309463b8c6f1f8605941ce92b118d2429c1d3809ca56317641a8845108d64ac204dc5970af6094c5f786210c4a15e42ed84f709f208cc15b8c650136181c82e83ab075e0fa204dc4f709f617e49828461028631dc634930102160e5c1028c3901ce0104627816300fa4c7c336809aa63f00b498c8660a63b176c98d82b718ca04b409a8c3918de1184980531b856617f4612813318dd4c6605c8282a62f037406f9027009230e298ac2a3026203f2989c12b2623037c08c52f58e4a1c3a844d08919a60e4c67650afa5ea42bc644530f854e4702986d0570d0a03fa985c039006a0952981c57b0bb613dc27e8253049e4aac981530989ee13f48ef530780e648a2982c3a9214d4c0e15b81d0a60304dc072810aa5ff4bec09f8ff104a54bf609f819a984f0a8c1508c26a5f704fc97cc0cf03354bde632833b18c54bd60ff81f918f94bce0198031190142261cd839719952e860cf9088813b31dc5f78c2518da3184637802d02ca030c04e804303f204cc5d052038d02480a978c145033603540678252a5df00bc0198c2ca5db032c14152eb85664ae2974c043007e3042973c081016d3f767ee81ea84f316e413c52c787464b1a972cc6f18e613ac63652e38d1e046a970c13f02214b7e073810ea5bb3f5c02e92aaa52b04dc94a52b989ee13f495c52db8a0231a296cc333031d4b5e022804118854b5600f8108a5a7176427c84fb093612642028380a5a302cc21152cf89ee13f410981d0a59b31a42288c6ea597133422084bea59313dc27d845f06c5256628b85b912b11c5638a865ea58f13e427d848b070509e612e82788f0b1e143c480768eff1dfc3c08076a58b0b0c61c52ab806e4aaa961c14102214ac627b84f9256224a2369c0590da60d5a958c9270a62249285ad2b511a12dce85a8b7325624b060cd92bfa552181a957c321255d4af663f850119694ac65b990d4a16b4ac40a290b4a577076c47652b9842207425cdc62716ca2e6a95bc4f709f2441a95acc6518be0a9461252b389ee13e42a64c4b99be33dc23d8c4aa5632dcc84052af864a2b52956c21905b94aae0738083204d4aa627b84f9254f01cc038854c96e701b406a80cf16e54a96036819aa54711848da52a1875e4a7e06c8438a53b136c2688b248cc72c8c26a8b2e8957198c255529b83520a6a94ccff325124a5e2c9850ca40304f4900529581ca0422949d28f055e3b02948c34306c54a3e24985dea51b082c0f5528b81ca04dc093528983420732943c0d101494a160e88ff30426149a941c297045a0bba940c13f021149fe29691190a4949f628982130a1949ee2cc8254a4f3034406c83e8a2bb035c8ae5277819e0faa93ac049008e0662939c0d521a949c62f89016a4df061c17a526d88d649ae1ef8468a4cf19ec34d52638886177a32dc65b11891d6e22092648ccb13d43ad465b917e498c332865b119216d445c84cf1181498e33284cb0cb60a0446446659182199421d865b11921a5493188b90b4210ac93388c70c8a44a444b858904e616fc39f9269a06a4072933c58724cb186c800901ca4c7196c46492618b6a139c14051a98b6a1914273863a91671c942af47098e124072332d261118e161c8d488bd117e498c2ae88c10882183c34a84cd0c361d7482984bf029646e445988b5051217dc3325263a4c2231c2c388bf235222f422086951182133430d90010979498630b92612252225c13e8273195e177c14883091165498632d8645119146a632d88c909ca196c46488bf06621a54321863f235216d432288b91182231c1db84cf0856161c30d87650ece1bc432b83ff09da0d942508496a4bf00940f3525d9d2e3acc19c8ea4a4af0d94214841ca353166c321514786fa125a85cc5ef2171196e32d88c0a05f10a429785ba8cb7495c2cf91a90c521dbc81a86510cb6231c3b8860d0d2a1dfc3c086170b2a451c45d88bf087e12f425f855d02961d3c143902f094645ec45e4fd989f23f6292dcf9f20bd496614882b4a4a70c9480b524d8a6216742af502f8eea195c46084ef235223022afc589205d0b8e2af82e30e99199e2b28666a2cb084c0ea50fda1fa181234ac69511813ffe2a186068d2b1a5446385e51166178446185e311760c447d588968d2b165434a46b383c2231234ac6951192191431046958d2a1dbc2e288c50b3e493234ac69524a622ea34ad0350b8a171c2f185e70bd6231c46188b30b2a22fc2688695097a459428685510ab2225c462852f1ffe18a234ac5e711860d6c2f188c70b2a1acc81a85c709a212f425f85630aa215641dd862507be052c2f188c70b2a17ac45985e7118617143bf87810c5223143b9872524b2225c13985bf0b7a10bc297850f035e071411e82fb012e22dc334829105ea1a54117802b01ba055292cc1cb0a1e095c297826b0b79494e32892532292231a92ac5950c49494e32d88c4a49f0c9445a524d8c5246a626888be9f5716647d54fff84e649643b949f785223edc15a814102151f5e23282bc8cb71f5c2c3924b249a1f5c32d88bf060e284a4fac25704a6))) (q (q (ReplayFast.packedGroup 6 0x500e2a18526a80338fc0b18d2aa7ff238418488b08df3016437c843094b3150c8ff497794b225dc4f253fd9bde397c0af8d4a821b050c08653fb809a0dec01553f981a64dfa373c6e70e794fde10b828494b309cc1368a58811f023c04183ea898710fc26153f58092011c0cb53f381b20a124bbc27112ed4fc61f383eb007640ca9f7c02308994fb6307843f0e993eb62c8850d0a1e07147d653eb8a2649f40e653e9a5220fa29f3c32524e1444e85c844109b6444c3b753e58abe4f8e39b873ca7c30a449f080e71f6e476c15b53e1852227dc0e780710422042c15b53df84460a2c0ed86c5858e09947fe86c4a277089c89d50c58b5209c486253dd8166107a9edc58b0bc2141294ec5a325394f662cc83eca7af07040d653d58452093a862c1db218a4d129e9c30b061222829cac3a506fd416e138905aa3bf166493d91df04a54bc62c2853125e24d162989060957f15a455f52b189424ac28eec4f923b92b0e2718ac2a2f7185c8bd51978c2e465a8a2c587228945f62c8917ca64b07f4992511187164442366c12d0d994cf60a093449857017c61553038ad24c0a8f3c4f723cd454626a9150a1d3185c87450ed809a43b294ec5872729198e03f933c8ac34a74331412180ca0482171c56105c51dae2d1876aa4e3167c93853bd825e4ef2081c1310205422e024908aa65304c49944257817e095a993c0c1264d4cae097932aa66f02fc99b530f83e64c3a8f5c0bb23d548fe097923e83bf07e40ef53d181a24f029cfc3a5273d3e361e08f8ca68f08449a35205828648129b6c20d26d947060f991c0900f15a440347e182821f82332c5a70cc946fe10791bea39b02fc8e651c9818a47222c6c5870b191d4e09587528ea317b43a853cf841207aa39dc2290e751cd630887348e4700dc39148b78cb622da99ac08126694f3609f91faa5230e7c94852e7818e4b9a964c3a92591447e1cf911e9feb0e7c7fa4fe380723f8a8a2d14524e14e7614a939ca797072c8aa83df24f54f2617e89228983053c26053c789ba13029e2caf90c614f0e27286bea0f7085483d53c1841e091414253bf828248728fad1ff06c50d5e1cb8501014a08cc1ab91f5036d10161d084050709117622e85dea77b11ec071811ca77701040978660a77314340e753b780ea01bc14241b783f214040cf81b6a76b01d40378282a767138c24e40ad800e02b29d8c3f9015d4ebe2b68422a75b04d433051f981a24dfa37ac6f5086119c68fc867082070a9408153ab80d610e29d4c083014a406c0ae53a78ace15dc12753a5835608c29d1c0d721a93ef610b8fbca743023c0468582a73f147c2038380a73b0a4c015539b8052073a870c1a121c1422e09c908aa733185c37b539785260a54821539584e216f29c9c3a107014dce8e580e326e54e462d18266a71f163c312538d9fda4e2e2b78624a6fb4df41f25389838606b29c3d0270686177c14b802a8a131d943938508a70b13ec27b8362a7073e7439c5381819e4dfe04180a49f1b02847c4c22b01211d5611187549b5f36bc7c683f71f114df62cc80a507cd4c4606f9310a6ab0e4c1a083f526a9482e095920a8d9b0b5c3668118a6f701ec9bd4fa98b223ea2952c07125494dee05d8096a6f3090c2c1400b801606da99fc19f03b948361d1807684af01fc99f40f581ea4832126c24d0ade095a9bbc40908714dd614e8100a6e73ecc08c5371828e4cca9b7c01f01494db629081eaa6c3057c9b0536b87560d8a9b4c3a507054d9e0e6929703a14d9606780a4a6c70ea425d536180fa025a9afc4e1265d4c5e10c80768d9b1b34348531182564c5c988535d81760fe48f5535b80f602ec055535987460dfa9abc0ed024d4d5623e8368a6a7084c7e8535181ca049a320c5b50c814d3e0418fc4a69b039c8f040118022006403b534b834a0a6a007c00f002e01da9a4c2ad0bbd480e3359202a22301141a09110a68f0ab40e85345821a0abc2ef53438b66149a043c0f502b9021604280870b05483e1d5920ea68309840545289840e4a2299fc3f701554cf612e80a8a61b00bc986533b805e04cc1cc930ca673240c46c830112a948160739204a66f01ec04c5335818e0292999c035019e01da998c403081a160a1a9c38b06820da41a986dd0dc94cbe2da8642a65b13848024411882210642c1532b88f6046a994c0e1054a03f2993c23701314c960cf86b10d4e06d413681dca34b00c40978041073a4692991c385070e01bc990c023016d47860a191e09f7701bc7dd531f83e6067c0dc531d888612c42355317a35a03fa985c39f082e447a7dec0d91f794c1603f80a8a5ff11ec62652f18a0a1c7c3954c7f8112409a403c57b100d1c2621f87089857016c1414c27984e31fc1538c2a96e70f6c844409b8b2e15ec2ed809b157e4bc497f82b6957f15ec9858b72900f095498482528137165c2bd86250136095440383df18d1201e04d85970af6093c12a80d1013a18949188c77072e317c28081ff006215ec12a85db09ee08cc63282b50c0e0a849518abf100e2ad40dd8c250d4204c432e842f2609027610b82828137165c310809b048a318c04e8c770bf64c7204ec09d18d2026c1228c630b2e18842bd930b0c4a4c5c98ec33b18c94c6e2dc8c6ca62f0e5c101803309f24ae42fe931b053a0acc6378fc3184a11449588c6102c2) (ReplayFast.packedGroup 6 0x3ed6215924b0ebe3ed2a15c42b28a54f16a15870ea65b0de493f53178b0e492a929c377093d46862d584dd0c512c3626d93c50e951c561db8b0c8a7f1c5429f512f8c8a4cb25a5c5b508392d1e20e8b3b87460e0a598c0d505092c9e8d0920a963b0ebc98b43b5876a2cea586c5ab22252b663229004920b139c80243b595b2414c5a383b5164e3e7c8678b4b120a0ed45938645217a07845988b1d09ce2c32867c4d5169317bc39c4b0da87a2c3256cc90522920ed45938b1d09461c5c1da8b2709de133459849a18856161c276875f0c3524164828b48876b2cec4d083b5169653c456c84d70be218a45a387750cae135c5a1c42b09e126864d08b3094f313448974a19851217ac3a649a1961a138c4d08b3b15b2189c19284d114320ccc5a382711e66489c75c49a1876a2d2a423c14700ee0e8c1d6841e8df717c492943b5876a2d1c272932f161a2cec2158a1929e21bec2c28b431662133c13884f10e361c6439290350b82513c29790f116391bee2728a190c7e2cec9978b0d08561bea422d0f70ec7117c91d46fb8c8a2d243b19452876b28642728b4729e209c41da81831676078431a86450df62d242c385bf0ec71cfc3288a788df710a421590cf1619114e22184b109310ed659d8a19168e09c418d84e50c2a53c4422884703c218d4a7a8b490b0e2cc41da8a790eca1d8c7fe87250df6514c214842b161a108c20e80a7016a06240bb9391043a087c4d08599082213dc2ed85d925ca409c5a184a1096203dc2f08b1d01f210fc2294a798b0e492c8a18a79163a0d845a143b58b0e0ed41de8b0d099e10ac2df873f206a194425e94f78b8e186aa7acb4729e719140f04a798622450c18689a11686455453c54f1968e168c50c54ef9f8e43d25d0c1f317413e6634686ad1f3153b603d80a8a9d70ea401d8047019641eaa74cf491bd2114479d54e781a20a1234dc30b12c50036006869b02a94f6e22084d9203942969ed90a52285539617e94e385f622c2a70c0df26190d561cb8354a84f1644a13541785fe505a9d8c0bf2761198e05e866282430174090451d8bda14729a3c1a5268d08862d18220a483010c92046538bda194a9c3c04d270d537ea3d80cb032d47fe87091fea9bb163ca2854db8b4210ac2dd51e581be4792a6cc2fd05fe258aa6bcbd309a22f0aa6ad0a50c3540de81b890ca9a70bf417c88d0a9a30bf417c88dea99f1a0c90554cd885616faa65c59f0b7545fe268917e8c9f00c4327931ea993010c02082caa98f1ba41b554c188ce11a41af94c08e671a8439954c58aea0fb2a61c6110b5a088c2b247d783961f5c8aa474f85161844268843f0e9d52e61998194a8fb52e426e947ca983041c03b54bf86a211b2a5ec37d093d52ee26b842b09d952e62d584dd0c6152de11f82470b0552d60b18d3a8eab16b43aa54b3843e09bc11e54b1839645541ef824ca95f0a448bd54ab8ace52aaa56c5870c3552ae87b83ed074e10e2a54c2910576039c4fb54a786ee0d3aa52c59f0b562dba368c049008e063a172c6d105c941b62cf91448e9f41b4a4287710aaa1d3aa51c20d03d952862d6949f8e962be485c53a1a7420572a42c60f0c521dc4a42876ea93b1d3c38684bca8770edca1d549b835e08f2a4cc57704a5454e1ad834e8a3b169428e44c3a06a19448a984c2a1df43bc7d054978b0a1592a4ac1a50bbd45b610f826d22d9524e01c8037057552461be85b324fd5226193948093a752244e98313114d523ea3489d104da292aa46c31305fa2cfaa45c0cf210151c6a398a74957751c455d830b129d5226188830f129d521e26e8fa0a90b1d3c8bad03522e9520e26d912ea297136c8a5874aa90316b480b547fa2862522a3ecaf9203951ee0cb8193011202daa3cd47915760c244e95479861a0c444c2409980f602ec04c5477863e293aa3ac4e50c7d51ce17c82fd11ad51c6189946f861a235aa36c3c90b0551ae1de83e8a8d309cc1388970a8cf0c3c1858984a8cb063c31b8190a35f037c09591aea8c7139c9975461a742459a690c1651a41517e1989140a0eb41d48c3545d85fa516e17d88a68a4b16c4292545984e25012a2bc7250e3551562728642a8a709c42d185bea8a300ec01c8512a89f133c7d0544d80b600aaa25c24505795126186831311c1502e297940aa88f0c8c45b54458b220fa21aac50106a9510e0af8d34a883276c29889e0a87f010c01f8268a87b13647d0543b8b5e15927fbcff705ad50e6025804d0a5950de2c082508d5f0774357868e8d2f1a5c0aa4aed86462bb2a1ac9f904da2622a19c9cb04da290aa18c3230d77076c35d542f86723ada8d7d1af0231464e2d886bf0a4e0c6c8c9490586262412a16c0e9021d42ce0138029216550ae3978664a85313d42d38564a84f00a41ad93eaa84b020c0ae542386c60f9a8b3c0f502b91ae62d18ffd0e4a1aec8b3855e8a37099435c851aa843044c24f541f9ffa1c9413285bd22cf075c8b3464f8d4e193a9ebc29327ad50762d88526a7af089c9eb541b8ada160412a5419807200d4126541785fa0bec4575415866e3adaa09c3f91e6550466f08e5302be3502a07c21504f545c60a091fa9caf08a48b84de59bca395c0af8d42a81b0f3c1f08582a8170b3430354098ace15d41f2540787520d8a9c5d38b05e94ffe9ff830f06162632a02c5a30b79)) (q (ReplayFast.packedGroup 6 0x1a6c04d93fe8d37512434d8acc911730f4626851718851fee0d985db056a13dc27e87fb00be073c04d888a8ff7176c2bd87fb13c20bd45f18a1e93c327845f1d4e5013653624f0c1b30bb6542caa88a1e911331949628c608ff713e427e81ef0ff60ccc64781db11122f8c04d89e104da09f464e488989f213f40f787fb0666323c17f92cc8ff715ec2ed82f509f213f40f787fb191e05b463047fb89f21fec0ed88892aa14f7e955805b26fd32b6a978caca59b0ed40ed8a1e993317d42d4832927bd2f86039807505b906ce0d984f719322f848a4929097c332640d98be122924e12671c14505ba01b48404be19932026c0d987332a9a13e40378075074e0a148408c8b26362f82645cc8b18d532660d98c992592191c6804c99aa9a191c3004c8b98c2145c63b4a5194a23422284c58b0bc214248a14c89872e0e74666473389f213f494645418e661502528cc990a2e338a445d54f11291fee415888b03b61fea0d9c4fd09ee06cc10881cf013613e47e180392a9a15ec2ed86471a123264a8682f514a2145c671804d2aa129465f1831312b9279610a93f2836729444f281b329aa191c04d830f28812e669668c2483672944aa68cd303663224645830f06262e644dd4c8ba292191c5284c8994a2553466981b3125a2f768a4864683675534644857b0bb613dc27e844f17ba191c04d81b329ca238448593e105e92f76aa6844f0bfa33e42288c3522e2317463b816325f6301a4f2ca510c8e026c4f2830f12c12f666848cd50a02322a528cbdd09f213f410a81eb2a9a13dc6848cd5191632642808bd915ee076c5284cafa5b631da5eed54d09ee342466a8c8b195e14045ee827114a155460ac815b204d553e18987b49733026c5cc553baa76329a811c57b0bb649bc19947f98af6176c27e84fb0ff2282c3fd831d143e408c17b554d8bf631e495b806f2101552e00780a4aa5f13dc27e952eaa932fbc631823718bd513627e84fb00c65132aa3cc5f05423192861d0c318495516033806304f5550e1a8846aaa8313e427d848f070531f663e8501192154fe2319532a5b74b6c62f41b3916206cc4ab54d589ee13e44ae853112ad140ea6a8502aa7b031c03b553b9852114464f5539841a07a2a9bc5d90bb6174c0b9816d21d554d627b84f92a4b01bca9254f185ae53c48e0550589f213eca82544189ee13e4a20553387524e125dfc4cd177d54c62dc8caeaa5f083c0e7531b98ee4c6c631552d990a1404667552b8af215a41d383ea98ff03b463f55298c0a549e1d8854caa4b01b42a65493875a10e207dcacd12c603ec5cc5183a926460a9d7c4c91dc941f61d6907c9df73bec7a882371ac1496e2c39038a3230c9c1388f34a29f159c9d750978b26150c28747f184da09cc3f84f87816e063a6d6c4b10c0120e69068e8c8c17182c41f47df9b5a0ff47c3461b9f223e2c1fb8db08c1720e4305804d008e186c26884cf10a220c430fc5b5077a109a30dc60b009a011c250861b1062107c1de8429084e13b42da85b30e2e1f7c428461b8c16128430d952509d9186e1db804d00921c6481a901d0e8a10ec24f88368c17128441f90971062187c42788390996013402383bd1096161c8a78421085213b438d87190e4a40d4328860b0c3620d42e3919124b5453e26585b50b6621441da914f20bd496e425804d0096011c21084290b7614bc8788529298e210a3efd25b0769187ea93806100ba12ec41b861f1086212c2c2883f009a012c85e86450bf2214429590cf076a1dcc298872528b21f7aa93d09709c620c230fc61f098e425c418805d00c2549a30fd09710620174030861f2a4f138c25d461f8b1e187c2fc90f0a12f20fc26584a1212e12c441b952509da1c6481a93db10715496215884aaa471dbc3289142a12f20fc26584a1106a425c41c54c78a620ed2a10c5b128714d4e1d183ad0839483677385171d91480601c9352a3ff0e8c900848f004e0dfa5cfcb9f09aa136c5dc4b9f974e13445cf5065843e4192858c5f1064a42c2890c049009a127a42ec85f10ba00aa325c64b015514762f681db0c560cbc3b987710e5e1b0ca10851ca01f500c2c985432241402e2a191fe8e6313ac75946c788ea11ec71e466189c6064a32cc04d241916be2d7828b063a17dc0ed86550e621964363855ba01e402a056c0590cc21ba433c80ad06d509a6a63805884c709a42ad8262aa430e841c146558be61952333c5e70ccd44ce21f9132aa3f13e41be85b3297a177c2969245253554761e280b5084d525e2799496aa370c7c79a53e58b124f92a8cc32b24e1545e296852706924e52a8ac213039d4f1e14b822d05ed19562d386549f4b110426d85ef1f4946c61db93c6a30b043c96f91b09efb395c14891851efa3eac8b85513810600aaa88c5ad064e18c2a87c1930112065aa86d4d912160c4c5a8550b807200dc15c52d1886e4b425b5cb6516d5542615a93bf057547fe2d891ff0a4d47c60cf91f12381541e0218ba0aa0b0e941c05503834608c2a80c58107c91d7e3af84f0a9ff0d94292475f8ebe450aa7ec4d7160d53ee197906c94070c941938a02a3430c4c4905131a0a644c257cd44f15f24682a7cc377083922ce4598772a9eb0c943945189864e4622827c4dd209d53c635286caa8430b2c1b294208e9f17c43a754838bde520aa1ec59f0c5d) (ReplayFast.packedGroup 6 0x30f202ac1af0a11002627c84fb2a4100066348055193e1a6c65a811d00022fec0678055193e1a6c65a813109f213f40b6817302ee05ec6298c41183233440708b3b02361a3c0cd867b00e207ac3318c9080030024000815f18a631a40b6869b00aa327c65a811d867232ea02ac69b196a077463440098d3632d407c820103fa327c3548c80800314cc665869b196a04c40008c4101be2bdc07e868500121a943fc400981be0104665869b196a04c401784f909f619fc342868920ae0e24844838d19920e0c238811d058654e464840018a66332c34d8cb5026203e40178049105627fc365868515f6000460c803f0cba1a8413c8c81054a4ca407e8c5301ba00240da8be317f608dc64f805505ad2f8e27e84fb006a544a13cc53319962bec017882b0d3632d40988001183200fc32e866b13fe1a1402480f909ee13f427d80390d52327c13c829d01fa037400180e10056314c0418bfb012a08cca8a8fe319a632442dc825d118909e634d80f90d52327c01f8cb5026200bc27b84fd1fe64b3c0e98c9119a608cc13c400193fe1a14024869b196a04c40008c81007231fc62980e1054603f2000c9ff0d0a2f8c64f853319962bec41580490d3632d4098802f054a4ca407e8c530002002463f865d006a1a845fd823703692f8e34d8cb501f21aa4640932902fa314a57dc0bf183205c463449ff8a66332c3528afb0ff303144ff87f9193d2bee0178533199620ac34d8cb50262415c0218c910d3632d427b8afb1fe63204152878695f703e42ed84f91f860ae2415c38907320e344158ccc8a6731a434d8cb503ba14ca3fccc8f192114ce5f18c810a66314c070869b196a04c457b80fd0d0a19bc64f87f917f608dc57d4be38d3632d407c86a917c52bee03e80c101292bde34d82a3196914ce34d8cb509ee13f463480d70a660a741528c81244a0742299c69b01f2176c29982b90ff232d457b805511952bde6408bfb0af615a464f8251046e2262299cc690ff22fec57d869b196a2bdc098802f09ee13e427e8c89259e074c7f98cd30466324490180430cba236c29988d899131a6c2ed80f9056d2bee05d816b18312bde27b84f903e2081466987fb875e153234dcc69210e1a6a3fcc3db199d1a6e634908115ee327c3998c9115f632ec2b8869b0d4227fc335857900de018c02d80cf01922fec60c8cad00f602540af8c5302d255440b78c4119a232243218423058a1fe43fd8cd295f71ccc6488af7193e07d434d86a113fe010c57d802f02da314c0b981771882306409591630cc532b627b84fd046608dc8ed8c8095ef420c63449ff999613dc27e80c5017e030c64f8c1917f646fc57b8c8104664c3a34dc7330d1603e40178c9100861a6c620812b195a27fc32e8ff71996030c8808bfa9fef324434d8c41025632b401780430d1627fc32e80b901be42947fb8bfb018248c464f50a58d160eb41d090a5199944062ed84f709fa031464f8c69042a46fc0a28fc89fef1a6c620868b01be176c2e984f91fee333496990ed214b4cac6644ff78d36310434580f90bb205243a9847109760f6c23649ff988213e427d838915f627fc2ff8cd3072233241c184710ea527fe1c485db0ba613e4666838f25a627fa57dcafb1995335605d94ec8d371a6c65d817318d12bee1cc90890bfe333234dcc9115f61a6c12d8c19193e032c9184afb863615c457d8c9f1fee332c66a90a52202190c0d98325140d44060ba8c68a14b16e42fd8cd29fef421c6344afb99aa08546488043005e17ec57d8cd30bfa07e4666813326321972656c1f91912334a59dc47109f213ec23b847d199a2cec6644c9d808607e432e4c898bf6335202acc2d191e32442ed84f9059a015435481db19020ae415288da83bb077416692730c0d2bfe0a3860683bb035404e405580aa04d46349273199901560ee8aff00aa07dc02184f709fa32248df930917f60a740168ff69913010c64092f3033e440257fd2c518d101560fb84f709f20e2457d8c410586417457d8c4100aa014c1c48cd321120e4406c8cc908720fc42048c19015e3e6433c4afb89ee13e41c48afb20ba334a57dc38919120e44415d54119911aa62ed82b7261107760fb8aff1902067c57d8c9f193a31a4354882b214a077257dc0bd06722bea64ec69f0d922bfc640804f03ee31a464e8c1901762fec6569287003e4b1416b829d054a4a0461652c58586429615f8c4102e632ea656c2330542470264ecc6902ee0cd465d4aff95fe2f8e19d8c9e95ff13dc27e91bf17f60cd405d8afb98d232ec0bb8c1895ef020494349ffa1da3322415c1f705860772414c32513fd1fe634d84f909f60e0466483fd14020cac506469b89f213f413081ef192106ce34d81b3064606cc18d87f88ff713e457d84f7195a2bda34dca0b105220ac0d9831b0af6176c33a955105ed06ce0d9869b18f21fec3028997aa6a43523fdcbe30d3732743fd84f70366176c27e89971602026ca8a82b50d35265e29784f915f613dc57b85e1214a06bc4cb826b15fe16748104c9d89f21fec57d84f715ee3274656c53115fd32763fd8c9d1602026c0d98cb90bb61a6c19d8cad0569327630c8646932f06cc2bd85db0ad2093c15a8997062a29aa647c4f909fa4f3a626d53f0c0d30f601b84fd09f60224073802a97c706cc30149e1aa6a4fda3fdc7fb0d37)))) (q (q (q (ReplayFast.packedGroup 6 0x4b242bc856924420faa256c001036a0f4c06b84ac95f70b0c988470382564792256c5d921aa11a224ac3f109ae2e6a219cbfd07fa3012057c4f907e23fd401d8c6b07ee0ff46368c73074e0f4c1eb938517de113c9bd866d0d061c0c057953f18de0e3c2198c3908f604bc2564433814e0124072818121c902be22785710bb23094234920b187212340c08c4f23ee13a4098818b18ca17f431e4055811e000402a80af18d630b427b929109f23f1c7fa80a70ae215e421184951872315c22785790ad22fbc1f5937b08ca19b4a678c24815f000405783d7086647ac5fe4433874e13e47fa8fc7270a0f5c0538c4702d212c496940af814e000405785790ae2029c21084f7000210cc1d584f90a9a085c1068ca11926097445c4433814e15c42bc84f709f202bc210843319c1245e01d85710af217642ed85d309ee13e40268ff51f8e4a4421192c7092a49b40b790ea815f15c42bc84f91881015604780a7000215c42bc84f709f20d9402a8c33015e2bec2108ced0867245c219891495f747ac57d4bf18256538257dc3d707a6300a057c365075602bc05d80bd15f60f5c34d8bf4815f0eac1b28bf10cda19e49bd8afb07ae1a6c5fa80af04ba54e45f94afb8756029c2b8857915f52fc61d58365007e029c2b8857923d62fc457dc42117fe0f7c57d87952666085c1068c59194a097464a4bf187ae1a0c27d84f726d6113c1d584f90a9a441c0f8821317ee2fc4018810318922fa4a9f8c0098b315c42bc8421117131261c793ac986731b4616c3d723d62fba02ac365011e029c2b885790852108402a800118e213dc27d8915185a14bc1d590a70a06246a616c4f9122e13dc48a8c77086714c448c4055800230b402a41b195f6066a02ac001011e15e41b28571014e10a4210805503624b240b785d9092e05a45f1890e836315e42b483ea80ab15e4214856907d600041b285790ae2029c21484210f2a00ec8728433189217642ed85d321d6015406e80bf007e4b240d88175092e33dc488890f09b606cca9b864283630004964844f02ea227c27b891506ca176427e8497121e11d4619933b03e206c40e78c869893029c2ec87950bb600ec2e990eb2a6624340ba84971892243a219c3650bb254fc072849b121e10cc232890d1893244c25191eb180110ce679847b189101562bc85710842026c48d84f7122a15ec2b4805504a9023e000808f086630f462bc3df18e1312e0b08c24987b313c0b18bee8867023c0008c3d189610cc629c465270a01bc97e4c379a1254c467744338002029c6258c3718a610ca62ac05d0335314e0b0816317d130de1e9803b0ae215e42ec85db09ee13e40268ff51f8e4a44872842308ca125407b443397da02ec016800118960f4c62b92c918b200fc053803b0ae215e42ec85db0ba6108462a83f70866314c24d90eb213630da629cc550af200041e98571084200ec02490e5024a00041e98c5725923164629817518b5314e23a84eb16b510ce62a83d318ae4b2462c83990bb213dc27c84fb08ca4dac9808c5d093630dc097847b16ba10cc5af4c4b95f648a42bc856907d6035c86a85d9270a11a42b48579036a0faa57dc03b0bb201cc038805d00d6051c57d4c478af615e4048803b0bb2176c2e984f909fa01347e390e5024a2b0ca9f90ea98833fd47e384e3084530f60008c2d87be033c86a8c2c98633ecc3a94c2d819e066c01d85d900e601c402e8afba70a53042ec835f08d204fc00881088a6b4204303408f814e00042b8857909f2023c29a8afb187a0f5c2118ff5185a30f457b85d909f200042b88579014e0f5c2118ff5093e0f7c01d8c3119fa337423e8c48986315c42bc80a70846214c6188cfd19d231243a9868f02da554433d864319862c149d8832d036530f600085790bb215a461e952b270a11a49d183ea96b32d645cd4c3d814e00042b8857909f20f4c2118ff50b1630b64158c1999d60fdc66f458b80024b2427c8ff50bb2125c0b48be309ee2d745af8b5b0b162fee2988b608b17000496485d909f23fd424b84f716ba0f4c27d858b0756429c5b185038bc2140a2c5cd0519da13ac67c45038b16140a5f1cc4b17c611d423b8c4297c7336c23e8c4695f714d405380010ae215e42ec84f918e61ccc2118c6d1fea0fe46358c71259231bc972849708ea2d6a57bc04901da2f8a399c3d318e114d6000853507a62bda29ac16f0a691a6e27b84f920b914d60008535259231c229ac08f184a029c00085710af2176427b869b08424a4493685348d3731b4637808f0d3600042ec84f91fea31ac1fb8afb17c603b424d8c3908f62d7c59d8c8b0e66181a59dc5d909ee13ec936936a95f7023c4ffcc250a6b05945f744338a6214d4219408f8002039c4ff8465011e2bdc57d469b98da31bc05385710af20124026869b1872108484e8c6a95f7039c4ff846519f92bde0b78c70811f000407389ff08ca31c40da84cb0af2039c4ff8465014e15c427c84231fea20ac04749ffa70a01cc085408faa7e176426584f91fea125c073803b0ad233cc66e847510a6023c813482b87f20ff466c47f9a3d202523edc11b0d261c1c25746cb873212ba34dc5d90092013424d4663858a1f6a0eec04722e500060008c2d03ba15e42b483e9000230b497d8c688a6703948134279853a4a520eecc69036b04fc842411d808e) (ReplayFast.packedGroup 6 0xca413c80c10176030c6368c1d194a323c64a8ce7188a15c42ec857b0bb605dc65f817902d60b1467584990c860bdc23b8ad1064206ca194c2790652030c63680c124e63292194c0b921aa0ca2205c00106a2140463e92bd058630ea194c3ad04f2030405d80b9181e318c194840b08710ca629f84ad191e322c63b8c6b008e30e41d680b900020d442ec84f709f231cc24f847d175a21b496d907b041e1aa40a1907c84f309e45fe8bef06524b1c0bc8be7017e2ffc004836d87424b4a194c27917fa2fac5f785d909f213ec219849906da0e8c1c0832917ce02f49398bf4865301345f785710af6176c27e84fb02ee05ac19480b517f20bdc321802b217606ca219cc050ae215e42ed85d309f213ec004838721da2ffc2118075074605dc0f48c0117f22fcc23b84eb058a2b9a1b6cbef027e02e40cd427997d617641b2827917d2037c1b684cb093e11f4265800106820d945f7857104f610cc2c58be6892b190c24a81b286db30145f7836d02f22f9a1b6cbef017202fc05e8bff17ea066c256814515fd09e65f58bef00020d442bc8569027e09e4238847d08f63014600836d17ce02fc5ff83ad097611841f6427980020d045f5827917fe02fc5f3811d17da038c32f8c0507ea09ea32fc0bf17ce0db60bc8bee84f32fbc000834117d6013c029865f17ce02f45fa84ad180e19fc602816f17da038c08d868f0db60db428b82788cff12b46038be706ca15c42bc85d909ee13e426583fd093e109c5ae8bfb16bd197e5f7800106820d945f585710bb204745f680e304f605e4602849f0b1712540d981770c8501f610b80350bb213e427d807d031a4da47e88143093109ee027805304f514fe204853389f213ec9c944ad875e1a6a13dc27b023510761a0836886bf1abc08c427b8d1e1b6c1b44279991e2fca0d8cfb32625023e024853280fb15c42bc92e7031a107202accf925fe3382000c00100fa015404780c90361023e03e8055011e000496480c90a690156000805500fa023c13d835f07be0154000807d011e0d7c1e98c1d04f230242b8857909f22f9c0af8c0d02de307c211858b1fea0fd460d427b86be0f4c9648279181200ec2ec9307122e4e1460d844f24da09ec60b84ad027205146058c1505824c42256cc1d184213e40cd806d01aa07a4609895918210d7e13c882b03361764039814708d24e1213cd53f18a620ac29a408f80fa000427b84fb26d6023c232882b25f9023e0008055011e01f413c85f907561a6c60985fb182a13dc27d936b0a5e00ec2ec8b3b08d2429c13d8c172a72304412d82bf1412140c502427b82e605b4a9b877f18a909e603e80c901bb4aa40cd407d811e01540008c0f00fa0eac34d85fb0e66000402a8c0f04f213dc03e83ab09f215346328c63040231b40628c25026200bc27d84f726d6113c1d58047007615e42b484fd041a084c6308c5f256a010c13d8c6f25920fac040802b01ba0404342868720ae4c947ef82c32a8230e213dc04318c60314612802f09420e6459d84ad174109e627d84f700fa1f349b5407d8e6631dc29f8c5f03fe00c4023803b09f213f4636839b0cfe54fc637827b18c63064062807d0d464eec61c80e5204e0204aa4928d18c209e48e0407d823a313c3368c7107be2fbc03e932684f731b413d80c318ae2fba13dc53f18be323c63080cb0cfe54fc6378c7718da0e6c0ff8031008e00ec27e84fb04f62fbc040802b01ba039461c812f24820b0c9188c6484f731840218c7718da0e6c62f81ff00620d7c32f86b104f631940498c6118ee07fc2bc84f70ad20fac23292912602322c8f68c3884f7024c2bd821524f609ea1afd53f18de04d40978c65187208547f2835f26011f362328c708cff31dc636839b184a315c5f780c30cfe1f34098813318ca53ac63747cd8a7e317c6478c61008631dc0ff80310076197433587cd26c2313a3e6cc8f18c2011c27e84fb011231fc0158c3901ba4904162818318cd19fe6368c5717de030c6128c77073614fc62f81ff008e00ec2bd85692636552412887cd0cfe31fc61c816502563e9a33fcbef218622b207ecc6718be323c63080dd184a15ec2ed8c39058a39cc15d82ef0cfe1a7c153930f01fa0c0c52e453f98ee011c2bc85690e662e6c632820517ee300c61286a9005e04c41f580c7183231bca9983a918da318c062931b18ee0e6c01d84f9096212e47e3807718d6081c0228c8b0a7d3066250860698072e6c6264bf797364b243034b9b98ee1ccc63684f709fa084495c92eb039e0a746128b9b18de04cc63883df005e08cc1cd8bef018605949018c9d03d231825cdc047007615e42b483a925920524a9e83ea811f01540478c78895b13dc27e82332a2a5522047c001095a2e6c1d5808e973712b4300482b8af215a406b9276895b051c84292c92a7e00ec2bc856907d613f427d8c23008e020401583298bb2176c0b8816b01ed02be83d8602811f4adc30240558002023c02a80af00020ca49839384865300042bc8569095a0ca409f846525f20faa194c4f907e23fd44158c19014e00ec2ec85db0ba605d40b7877f17ee0ca402e90ea8eff17642ed85d300b6033c87543298af6176c27c83f11fea20ac60c816f02f60bdc5cd85d902ea126c053803b0ba62fdc875806100be1eb43c9879d0efe1e341b3832919792fde2ec926b1737)) (q (ReplayFast.packedGroup 6 0x1d1a20ec38b0839221e0f9933e91071124a53464f833e193a43fc575295521ae2ce905a90d3033c9d4486181f24ac2426c60f28752126a178e9a90830c8c862483380664442412c12b01be11f400392e2903b13ac01d47d186261f4240cc57b05ed20562ca8fd89023191c77447f588861fd2406c443096211a2402c5670ada10823fac04d009212c424d47f188f636ba3f7ce3707ee38e23f6c04d008e3b4c6c183f71d911fa60a1921e8fc3106c20985828e8f058498a46f38de61d1a3eec3ed07d60e9c06684388fb31104a3e47d380262c721abc14306ae48723e8c30d06222262003c67b0db602ac00383688f97118c0a183a9097617fc074933d0fc211248fa47c7888642a23dfc5190e5b1cb41ff47bd9eda36941fb8f748f77050c22c921c8f6f097c12e8f128f67364c6c4825b1b491e66011802702b91c0675d83391d5d197e0669210860b004c2ee9121294e00aa057c295057501a6097811a80cf093412981a303a10196009807720f6085c3014063802603647de80ae807704cc23b84af0e021d4a01cc0130092428a01bc2c1262500d62b3857704a9004e01a82ff002500d60318067050600dc01a94190f7d00de1888012806b430403240159af60984742401380ca00dc01c8fb70cbe2134009803500720bec12687d080270194aa2865f00764554446865f0fea09c403180670506197c18288931106004c03380690f3215342d8927f0cbe0c1444980150f6617ec48247b380ca00dc01c82bc802b197c0318037002a00ec034886106fe4c74435843910fe10ac79b8de31e8a11442fc8f408f33197c41280670026079c3fa830511265074443853103b63c1a3bdc58107d1197e031806705061dec3f8865f006a00e43c5cd4704763bca3bdc035007209343e58035007209343db865f006e09c46f487bd1a8d197e322865e8cff0a841538df08cbf197c18287b3061e1f4a32ac1db0ca90c1603180670506506418282df0f161f64138832700c6019c141879929ba189c01c803b06663bbc794867f0e7a1dec17d87c68ef7161428094588cff0c147cf82fb15fd0c163c587d904e20c9c0318067050616b41828627007200ec03290c10cbe19fc3df8333102a3bbc794862b0a0222ca032c06300ce0a0ca0c80650f760c2c3bd406580c6019c0328069061e0c243c247d980c6019c141879900721f6442490c12062203418487ca8fb3197c17d87ca8fab161419385ad20b6407c82047bd82ca1dea3ccc7bd00c600e403387d505061e6477947d5860a2234138878a8f7b0c14446878b04e21e641828063006e019c1418de90f7a0a9c40847bd80c6019c14180370f160c1444691910c4e00e47db83328f53057c72d47998c4e191a3c5c78b00c600dc01c80671f6e1f7417d8ba10f6d1e2e3ea865f06121eda32fc06300ce2e82182c7990f52197c182878b0fba1f64195906c8f171e2c3ccc7a90cbe1e643f483110fda1ef232fc5e30bc2197c43447eda9f60c123f4c79906221eda3ccc063006a00e4033859904520a0c128478b8f520c143c58833102a178ca7d478b865a0c1c3d48799060a167c2f191450f151ea63d4875d1f3e1fa440e87ee8fd320143d4875d1f3e0c143f487ed09a21ce2402c7a90eba3e7c18290cf0c56206401b803b26391ea61828039295a450c2f28fa9100a1ea4860830710812076315881c8fd300dc01d85ef263a1fa2182c30500c6019c3e58ba185065062182c03700722e841828fb710912e86186880c9737076c8584b5f8e721af635e94ac96bb15bc1f44b3b887e51f257fc7cb27ce1ef2568c59f0b7929e60208bf094bb12842774a0582ba063a4acc4f32121245e2158889a09a4f6a436c2a71ced20ae2ee846c8f9b0bfca68477f8bba11aa399c4511d851a1e2c386868d5f3724a218e468d4739f4771468789a63ed233fc84129ba213232fc59128a101661a0805922221ba422791fd06d1002e280800b06a9162e10683a50a42153229fc0cd07424dda29ac0cd074210249908380892b01b403892d501490d5e22c85de865329e447f42e1848244f206ec5f111c501f6a2c88b6809f01f40278c390172037203ec04f187202e486a804f187202e429a404f809e02e486a80b900fa4b04027427b8032042213cc2ef02b901f602780b92101013e13c80b900020d442bc85d90af6176c27b856909fa09ec0278c4f092a31b405f80c5181e318c0238081191e07748df8c6101ee0f9462f82f506524a8c637853f042a4b0c7f2844f06ae31dc03e83a518ce31ac24d82e1058a11ec568453faa8e222407eca5d060e232a027c279009e10cc636404f84f2013c27b84fd01f909ee13c804f09ee13f413d849518da03f605f80c5181e318c0ee811d237e060c07e427b84f6125613c843387b631c213dcc4f04f202e400085d90af6176c27b84fd18da02fc0628c0f18c6020464781dd266a46fc63080f70136317c17a832904f6113c1ab8c7700fa319c16282e115b90ca605c85db24620ad213dd2c31112551c53441dd806a13f427d81dc84f309e4060832908660db4004853f194230fc0608ca708f600041a080bb1826318c2b8858b023a3144071817902ee09ec24a8caa8b17030405d8c1318c600041a885d908d630a4a9d891f02be05ac628453f8a7e02e4918453f886612b4194860686db17641b6849a8867) (ReplayFast.packedGroup 6 0x10fc25e855100f93c5e1488f6d11c624041ae8909193a191448585930eea195c25088ff09a213ba64ec29106ba43744844767876a023c47e459d86b200aa1aec2911eda238c1ae890b0b261dbc32887730e4a0c448a1889d120645bc2978907253a22da2c9c5f1290222da1aec29112020d7447c88b7120e161c21594530e7e194418893172286227447d8fab12050d764828291120e0a441ae831111390d762da82910f2630642eb85930bc2178c48188fb22aa16ec1ae822b182d164e14885930c6e1e4c60c88e3116e09c42d185870b6a4084a56852f0eca45bc7fe872f0e4a240c2ce9453076a10a482291928b270a4448088b7052223fc4718f6d0526164c2da85b111f20ed40f784cf03b63c543198f168b270a4447f82930c860c4444e8f9911f2164c9ed84e511f9164e45b88e30e1e1c4439787672286240c2c9916f193a14bc830940307693e6627386429edb0a447b6944711c51bae21585a1076e0ffc37594ac9eeb1d04a6d4f6d863a0c7c45a4f418bde23a2794c2af1fa911fe220847f27b539e6068940e9cef09cc4b54e7589a253d42f885e90edd39ce5fc901a8fa7051406b87d28b7713dc2c985828b3b16742fa85310b76495c28c4e6fa05618aa616c047185939b61d481491fd2484c25d4e37848637c60d181cc8fb7038c1cc87da9bb315e42b884209bab116c264467387160d041fb933706d61ba43394daf828e12ea643d0e1041a321a6c9c5f711ed362625190cf09aa3e72677c02119dd07ae0d481ea9abb35fc744825d1d2d332e31389bd1996271a4e6c93109b624f24e2ca3709b628fa4dec9c509a213544de49c5939a13344e24ae98be217b42f78ae89a1317c444d4d05965a133459b4cfd819601da668c0f519a133e66ae8e6f02be381267bc4b108864a5487d84530936138ca824cf3a4ea06640c980c900ed08c60d5823119df007c14d4ced851217c4a424ceb923a168421584cf289e0edc387949728521bc44ab895d07fe0d948924ce98096083403b4ce7a54643f266fc773287933762f3874e99b73e74a1e4cd9834a074a669c0f50bbe3346895815c944f168c2d0859d144d333e1be8373221133360b28dca9997136c4df4cc98ada159c023804d084d330e66184d109aa2a72661caa909b62a7a65fcabd156613345534cbb9a5e05946e1480589d205e44024cb58bce1412656c2932a2a180a5b5c32f116d08ee11d85010f912d9621588ce96b3396c73685b91ce92b5e95794771681276e0a7949e93b317c4163499f96ca267a4ebcea31cf20a946e149cf829e00124e4c02700520a6a4e0c00f002205724dac07500e212ea4cfcb5916d62ef24b9cad703b6285a454c29127151f264e788a90f9226d4189914913b11f264b9831b1112276c4e488a90f9245444e04993a506073a4c3c293039d25ce4eb89731976267a4b9c973195a0a44178928322924f824b9c993130e22244ed83250be2406416787770db225cc4d5c271067922264d589c909ca22224d5ccb5139d1f264d584d10616261c4b982910f922eb460589d704fa05b40c382711d3932ee17e88a8996b275c0f08645195b276418988a89113270444488a89957177c23383510001245e26c8916911322244d5c2fd133d222693089cf13561334444842b13ad329e32290dc994b54240388211243a0ada650c06b05b9327e14c815905e1082e0f3820b041a180a64ed03b03cd325683795290c05324e109821905711af635e90ce8b4b16942cf8fa29923089c9c443ab875632261a38362990f0ad4640c29303cd31fe06f931498fb090c1ee4c6980824ef41c790f88fb704bc3ed45558b4210ac62b435f8ab21554a4e415781c6055a054c4f70bbd001639484d1224d000e0fa8f990cf202a4001800506bd318e0a1846326c53176198863e98b70ccc0c94c59865a469a318c20f056915762f887290e221344306843f097a15642ae863114321dba5c9c48b09d1281e5c984bc8e531dd434bc4d1287a18bc39485ad140d19de34b867698af13b4a2b85ba98a73f1c2104c5184de5012626c3bf069d312608480250399311e2c886170b06406c1179427005531160168031006600bc6ec8d1707be3752620c551097930ce2c48c32987f084416e4c3b864a51f2086c0e9021930ce016803129651bbe0f681ef00ea00a41c0408f8be60d9c2d384d9076e110437783fe8027004c0474c2d802641f2614c0132aa1308e00995368cb3004c32c48478026211a610c013295d307e00993fa983b004c7d64c1b8026422a60cc013272d305e009939c982b004c9c34c1380263ef24fac01313e93046009913e981b004c8ee4ac380262b0a605c01322f5302600991c4980f004c8cb4c058026439a601c01321d1300600990ea869b004c1a64bff802641ca5fdc01320852fe60099032888b004c2224bf78026409a5fac0131fa100ae009802a80ef004c03b4b0d8b5a2c325f9c5d9297e00023a6c1ed22b6083430445e989e617a4144874c97e316c40f54bed80260eb48354beb825a04623adc4cd0eb520761cc881c97d3183c899400b83fe002a5f3c14324392eb61489182974300c4a834b0d8bde2c3258ec5e321dd193e021864e90d71614435486190c200023e5d53f0f951eee2ea87ba95ff0ebc95948b38aea545a449c1f323e122361de92d08987178c261474781c2))) (q (q (ReplayFast.packedGroup 6 0x3d7694492971fe52bee7498e0d1d0a2bec6df46a58d4a170a5e7c041179d3a0e19d853a8d4b3b147f386a51d053ce674b833b1d493be62da8423083e0f0c1c14d2787fa3d722e1d02b1b89080610085c299f7349c67d8ec71c2637147cc8ed499f716e467d4201818a3e720fdc20303f6080481d8ef89e6f3ce479b4ecba07640ca67dccfb071a3b2a66ac42901863352822ccd903a6410e27e85dea07707c494c81f49e730e4c1cd8f38a06707f41028ef0846b08d43e4502b9b7e16e46e646a5885233ec2dc8cd48a773a4c2dc8eac82073a5c7f38e131b8a3b5473d82a502061a1413b82730d4a14ec90a4f0d86920dfa369c0310a020e5c3694e839d8a3c326b5c3431fc10f1e06c861508720f1c7414bcf808600fc6b54bc9979214c41868bce97930c345e45027a612083ca4a93669fef012c104807690db0a8c4364425884a126a7f2d3b9015d349e6df8e851d3e07e466a47479d8a34a43a3865c9a3b04c40958e0e8e8f349c68e466f9e8a3c9c6f48d471cb61d1c06186850cde4d827d6cd851a7601ec7d64cfd808e33f27efc0b91a16011c03b4f43809601da79bcf43072e3cda7e8d4630c8d0b5e16182d69f87083c10a82bc9f7b0b643034fb59a56030c74b4d8f9af602ec6954d0b9b1e030c05f8d0a9b1f34c405d8d7e99ab3a5c74f8e0d073629e2413c6590c3e10e23fbc32319a9170e8e691c91b1d02566f48e291a8e025403d8d968b831fdc41387551129153e2e1854f0b813ece139827112dd3eb669d8dcf012a386a4b4c27304e225a27d1c33b1d5d3e7605e8d7e9e1b29e47094d6d80963c3269cc03f1ad908de69c80c1046d1fe605e80c11a1519c63fc935a846f3a0470c8d3903f608dc3388a789f330e4453c4f6da23e0dfc1a5846c911309cc4444f0d982e00ac0d082ba8f7309cc13887b89e0f1854923453b8a7606ea6b2c25b04be359277ec13d024d341e30384b90962049a67dcdcd14f23862678c4d5099a251a1a9c35319873c1c63d4cbf998632fa672c753235a482a1a9cf0706a5335e0a3936286a733c41a986150afa15cc68384eb133e33ec2118147091f03240cd435399e2184c77e8f071a061324683844f08e213ac67d848f08be339466b83f506a53c1e30a86130c8d3bf630a86130c8e175424c8d0321aa15f42b586130992117c8ae4cf18c2a184c3238cf09deb313c6328c250af60adc17a82a302c22334593809b0f993a3e2b4857907d119f61fb82570cfa1072743cd3302c639126d5c2b10bbd34a6021803f1af107d66948dab040607d47864dab9a523bf40fc8f249a5307dc10282011e0d349e0fc82051d0d347674781f71d59345615182a71de910960c0849686df11ec995842506dd336e8b4802a995b10fc0024c9d95e20cbc5254b618b66185ca1c8c0c964f2ebc46682fb113129760b081631a29000e12e8002944334a468a8d1d1a5a349c09582c303ee0a94a7848c3825636fa412cfbb21a91ea61c683f51049025659380948f4f18ec0bd863c8f17365c1fb8f3e8ef3186c1fc83f51b55054645181511156226c44e85af112d192e322864b22b11c7e11c878a8c9719140bd863b0ace188228cc7a91a8d141e5b082711441138683384ba82a716d427094f882a3241444f411580fa054408a82fb115904560a8807d195a054c3ba86570ee21bf436187730e4a1cbc3938c9d0b3e05442eb85db0bba4d240d7807d1eda0a4c14385f12992192ca8a8fe3039e181c03a807103e2128417d87790f92229c2c294bb113e4d0c45585310a32532c2828507196a0d4c217842d0b8e016426a81150901192e0a98c9d0eea195c3b790350ee61c940a8807d271e131c17d859f0bae176c2ee9349114e2284452843f09a212f42a8864b0b7a14bc52e86068c9709c444b415382a2327403e95191959054664e8f6d02a223b40a9876f0d2e23aa0a9c15111e6072c47785851eda06bc64e88ed0bae176c2ee93490e3e054c2e285ed0bde141447888e90a5e462c30388e50942135c2158cda82a71c7c0e5815111de23cc64e8f6d20321dcc3ba87250cae3e720a8cf6d193a072c90b82870be205444a984f302a61dbc26389291f32250a0a9c5f1290223120a8cc9d0be23db403e81cb242e54643b9876f0eea1c9c39286571f3a25243d382870be254643b886c329921dbc81a87730e4a3ff42cf84c7124a24fc21f8af909a2001425e815302a2158c2a883b9118609c4a29900327220764217864a9f3b327490b85d70bb617749a4828709e6131c7ce893d1f32248a7cec585035e3e7465a945911753e76143852f0a62181c25094bb1f3a3e8c87093429f4713cc4868f9912213e76279892712823e662f393ec99d713444974c9d993a23dc6758f178c8a44a2675cc9d00fa32b617d889a993b175c2ed85dd269201f464e94e30c8a3efc65645938c22088c2c94c9da25219144b08951242e165c263892d128e0a543da829317f2072c4ab858500fa18442ed85d71192088c4208ceb12ba16cc7ec927f296e090c1bc89f48b27168c9f1945286bb0d7ca42407d85220d7448488e31eda17742ed82870bae240464e86451216241c2f885930ee61dc439286c31e2e01f42978607059a4d24163901103ae240c2c28531076a149c2d988b7285623e203ec2911eda238c2c9876f206a1dcc392835d1212452447f88fb09a2) (ReplayFast.packedGroup 6 0x91e3a381090bf2117c2308615096e17f425c853b24e6201c8ab8fc3057a0adc14a8cfd0d52091c68386850c6a5184a3248078a7649cc32284b90bfa12dc084845f0bf2118422a82330c2a201c813803528363c342cc927920363fdca308a2095f70c344844a2190da28847e38a5d02ca36da29dc645097217f4084845f0bf24a5c230861520fa15b4126906b1e1a166480d83e92746518457d81c70a752bee2278f5d15f6275e17e8313076a28745a2853104e23a7a3a3c5f90e8e18cc084845f08aa118430a85fd096e275c15e82b70d5252dc0e0829518562fe24ebc5990c2a409ca0d83e909ce4a7a3a3c10920fa093422f856d0c6618dc25c87472282071c783859907d240cc9d1853a8e8f18540848455049a117c2fc92970ada3a042cc83e909ce488a342c643265e4a7c91d453b985a5192022c5c31fce34740c181ef0e8e0114340923d1c3100de68e853b1c32010406f90570d0a1a3c080803713ad35764198c6a870713ec2bc8382904f085c67e41099caa3f740848d5d0b6a185425c882708c64d4405083bd0a4631c42cc83bd08c612e487d835701d240f414993a10322011c2048130904f3f7408485b5097217f425b85f91caa357430a8bf301420ef42cc80a30b0609041138ead08ae1114291805f008e209a756c46d07ae3b5272ac1091d5a118c72a4d359a6a058c7234ead97e63f740848d5d0b6a113c30a85f90bfa12e43228f07077a166481e90f107da0d64909904d1d5a52dc15e886d1f8f233417f88de9d5b0ef430a85b50b32160c113822b07da40f4778824d1d5a01347e38c1725093ab6826861f0a4a011c6168c17040e2bee57d933920b614c419d8eaca12341ec12a47b78f6e1eca7eec4e7021137669638dd89cab0ef49ec4d7984b6097c6bc4d5d89ce17e493985b5096e190c86a93a302ee033c77c8423268643846ae41098bf243c40844de39bc6058472a4b358f9a2cd41898eb3861a2332327cea5066a3aca291c0a101464df211fc68f006d042608484b70c2a148c7ee823f21aa033c3274fdd9dd6193a502c5fd0bf23b52327c24d20fa41ea291c109096e18545f98509047e4354067856d1de1142691184391dd6016c2cc824d0ada094c1f681a324260d640e8829513e90d1630a8cd128c908fe2fc85fd02123b520f4ce9b1dc616e47684109897212dc2fc82330c2a49cc94f81e9068a0424123820f20f64f4411f852319fa13f49638fdd0ce5042693981e9068a12e428480d1049230ac97386330c6e17f432785db25560ad4084464f8c2a43ec07480851e0e45045024509868a118c25b90a4868b07a431984b7253e12e430a8bf30a12083ca5b93d118560f9c909834524120f0460b45098c664a7c30a909d17e6034485141e9a4e612e425b85f90466142422c84630c9e4a7c30a820f20f64f4467e81e909f60dfc339464fa6a2424494f92730bfa17e485280d1048209247fb85231f6a193c2ed8579056a4b549be464fa5ce18d42fe85f90c2a43ec1ab80e9010a160c9cc829302ba2fe4305864f05fa1e942158794a14f15a42bd8254a14b4a7c1f35091a4e6537a284d27309722fcc8488635096e191430a850901a20914851c241049202147fb8583079e20ac23681ad088a017c8044509896e2fcc94f8615209a42740d7820f296e0f041f383bf06a2484c9048c170f6214243d5509da8363bc2848d27329be2fcc25c8f068213042494a801f016e5192845d41d06fe00a40f35089848209242c14ed59dc63b5479c507d8ad215ec129507b828603a49038356a0e7020c073815c8adb15b48af506d80220a040ae506b8ace526282dc7cd076941366e481651a69410e19881968a47447429150338c2a51827dac3a307093d5690983e69e1b04f47834f0b828643ea645c1f51f320112339c0011916303c6368c6b0ce62fba77bc083010d148e30a941d0a4a3c342914ef18b320faa76ac5b91d353b2e9ab81969d8f3e6492e49e984e227ec17f89e89c4b09cc1388964979310ac5324af395e610ac57148479792211c70e4bc9a37638942159478908f46ec8eb467f8cfe211c8dd8bc90856389617c8b108cff51a413b85b9085a19fa70eca6d085629d26edc2f923760c244d2424b84964de26decde3262238926bfc9eb085627ca6aec56d286d29e616783231e45211e77882a11e4919fe33f8ddb14f238721c8c07500c2211c0bb932e826300ac222834e815b515c2df4045808a170c76a8d5d1d4a3b1c6bf8dd704023a2401781310722145c056486d90da36f41508dc09bdb04f49ab4dd79da635fc1fe8ec69b0f361c15182a11bad023e5458ac51562023c5524b35876a2cac588808f1669361e77b82a71bd901160228043007e361a68cc02f006600b468c4e81a6ce48248214db3846e33ea69cc0451a71347668e8db3025a3702716d29b1c3d345e91193f287070e0c5a54cd583f63b2a11bcfb5018a0304698410399aa08dc2dc81031d490a960178031005a345a11bce811d5a3a7c6e682a5046d38ae65795490f9133567f385c31d2e33546954e1f9c3e3d5471682c31e1d387e7858e2b057e387a785c2c1058a3c2a327cebd1afe384c7528e431daa39ec7638e8900fe038c15085010682193a815c4e725cd3e767ce83809fe715bca804bf781ee2fda7cec4fb2165386670685b91c313e6674d85b91dc5)) (q (ReplayFast.packedGroup 6 0x12e42278615046e074c22a845f1a3248ec321935703063a3c2ef81f1053a0a4c02241f18c2a0d142ef41d384fa1e649ac90f10972113c30a904d03ea074c9ab83cf057a07c47f18db288db00dc06683e3021217f432285f9097237b413e846d08aa117c2ce9223185a410a2cec6152476190c174931b0bbd11b68ab904d0fa2115e457830911bd0f8e0b693a3108a190a0f5c45f21ed03360669221006e17f40f583e18d0a3c320f5c10924424cd40c840cd8bf243c42fe844f0212033415e82b703d63f8c1e7941d00da07c47e192231f6a43541238db2819b04242fc8645019a0e0c08484a121aa01b4121884716690e0e1238b2683a70e0c1f340cd806e0cc4047d1050c8500de2fc86450bfa12dc08486150c6e18cc047816f006e4dfc775808300da016c06681d308be0f8c0ae80251fca211c32741d39dee2fcc23683e1206503360419283088a0334614923905da177a066cbf31eda03d40984037821217e42fe86450c6e18cc047816f21e200dc15b83cf2446193c2fc810921e217f432286370c66023c01b82bd1fc6507415b83cf1f8605bc8ab89d7130d00de0b78037019a12dc01b816f0c2a115c0e9925d07b24bdc81941d382de41346ed8fc6810f074c8228021010d115e0b7928308ae2fcc7b680f50c9e524c02d815b02632fe42ce813088af115422b91b705dd115e2ed82ed0c9e0f64a36403784fa00da152c5db19a100de214816f030243c42278615054a0e0c1f38455208a00da1c1c45f209a2c9a152c16f030243c4227928303a60e0c01bc1a9054a10a411b8cb7073600dc2e143838852113c22f904d020507d65f98f5483d70adc14a8d06819b345c327408f83d6115404786150bfa18dc0fa84b90c9e524c066946523c63bd42ef41eb97e6023c2fe81f5097218dc30a864f29260334923946481fb4a0c64f8cda811f07d430a81090bf217f4322863721e212dc22784a121aa03249d1927302ea01b402d80cf01fa115422f8c010cfe0f3c8228d87011e497c7168e251bc636f2047d41d011d03f630a90f109422fcc1f38e3b1eda115c90982f30a4a0f3c82281eb1b0e023e70f80fd011d07d62fe810903ea0e0c99a946509721a1478343838c6e07d43688429021217e42fe864521e2091c5ae845508be19fc4c38383056e3f0c1e743838c6e10a4368867f048e185481389c90705261e2fc90f10bfa12dc0848b27057a0adc7f185db130e50741c2467f8cfe0bc25aec1f50c2a042431b8247085212dc5f983e71c763db490982f304fa261a4e4c2bd1bb5261e2fc842921e212e42fe844f021208dc59382bd079e3c1c7f181f119f50e0e5b288d683eb10a430a81090bf217f431b90f121aa03240ba806d00b6033c0fa845508be30041e7867f07062c9a33fcbff16ba0bca0fad0d5019e01b40ba92730852185408485f90bfa191431b90f1096e113c5f983e71c763db490982f30a4a07ac0fa83cf22460e0c33f8fc6879f261c15e4383975e0bf470e437f84c23c0a084cb730212028c30a85fd21aa0dfc8da8be70bb60ad412292f686ff2dcc08480a321aa30bc4da86450bfa17e430a837f0b6a0ef44e4863726a612ec09e8383079e0a0c98143cf877a166440343838b6a18541de91e701422bdc1e7838295ef176c2ec8bf6879f0f6c1eb83bd079d0e0e2da8615077a479c5a59291070527263228fd0879f092c57b437f96e6042405189b50c8a17f42fc9493079e348431a8d5d201230bc4da85990142185498180f519160af490c824f1fb60dfc11385df139200aa645c5990496322c89d8bf89abb348431a8b73079e028c86a85fd0bf218546db93d104821a146ae4db796e60424051949321aa19142fe85f91e7213247cc4d2196e6042432285fd0bf226d480480a3292643546904d5da472503457bcdc915ee34e60b08e469a4313247634cd5982e0ada645c1d1241200a401291d2879f2dcc08480a3292643544da85fd0bf2185494b919d07be0f3c88f824523ce18cc11f92e7191532f617f8a6e996f49747418e9e98870a9c1518eec985f018402e84ba97e30adc15e85db04952dce08489b51f760a0c0848b73075a36bc5f84c2b8586000a5f8c6450bfa132474d833b1d512dce2cc81091f7626d432284c91c760a0c1294af7857a21b435188d894bb050c8fd4a21808234e24f4c6350b6a51ea3a3c29305710dfe1bf83838992148a1bfc3a9068e47d2121d11d2116149211fc1a117e107eea4983e8835333540fd8eed03fe3c92084c10908c206a41ed844f096e17f425c823f0486020c2cc83d1014643543a384fb09f215c4000838315ee0dfc8368d1d009e07c46ae47478c2a201c31a85b526ae51ea121c1090bfa11840d480a321aa1a1408481a90c2a17e432280a321aa0f442cc85fd08c20f6c3a3863524723f6c1218241057a170c4368fc713d2058471f4747835208fc05190d5265e4b9c0ca423f897217f425b85f90352042422f8461089e185431b86330e8e06040b780831a3a16641e880a3100e176c00092c725de2dcc96b804f229a057400881f11066415c65e8c2f196e08fc62148079fb651823a3c5fd021211840d480a321aa1a140d480a321aa40ac2fe85f90c2a51949228d068d0b176c77a453b9b8a0594698424794ba34846db41a9821211541238fcd0bf250740d48fef048e17e4a0e90e10499) (ReplayFast.packedGroup 6 0x26d480483e08ecf0ea4041863d0ae215dc30a90f10972484c07a86030f6e4d1c0ae934f1fda01b416e4763808a00dc0c3863d21ee48ec1d4845f097605243014701806e3b940b780448d4b3abc70d82c31d210d16a0b889d06222422022c037008a3eec1a2866f920a524a31cc1a703cd0d1601b8045136a3eec14183450bfe329c1f0c4c907c10d1602289b51f760a0c4128ca7006e13241a243e38e023a821a2cfa31e990ab66218ddf05423742121c5991de2117c1f441f5a81218f20f8cdbb02ca34920e9c59904a505463b1887e812b1664113825080cb159ca624045806e12e425b84e7217a1854022843900ca118c2308459068a3fcc1f385df20f63c2c81587b723723f147c6815080cb01144238037097212dc27390bd00ca18e41988095013a17fc25b8439097200dc0f881d3057a084c03b954b0f7219ba0e9c03703a507c625c84b719d217fc01b90bd03e23eac15e920104260fba0f8c4b70bfe10e479c87cd1c3a0c2c57d40958872180c91881f480cb00dc368863d2346019403b80950bfe084c15e93a70211025621c81f4808b12e430a80452a6a491c0228847006e211405c805b00da12e4273844f031e18e4198809517da034413e823303e2118c23083e683e3091c7d64095806e02542308ee482a3505c1f1807c812b17fc0368037217a02540518151226e07c40844151813e028c02d80371f6a54947d481d3056e07140a841d3a17a042659380db8f9a02be5d7830f12f502562ff80b900da00dc22784a1048e036c2148087226e02bc0f882331f460252057cb270b32094c12681a32509021e85e9525166a3eac04382b6808b12e401b861503a6185401b8603008a211c422805b00da12e4273818f0c72090c8ad90d11f6a02bc5f680d104fa04247c693d702a30a5409840458972118c230876d068a034c02240af80da00dc0c782431f6a4344198860300b612e40a88fc9015e48dc0988f8d013e091c352415180da00dc86882430c0643c402d8615055a0544051809f01a6073c57b81a324720f820a8c18f0662016c25b80370c2a128412380db180210a42ec84550a12054417d88ff0ece23e20e9c18b03a618f2422c06d097230b40c680c7108a18f2423c0370f4e43540f5c5750ace035c06781ea90570b0c1628f2283d707ac8ae47b781a2402402f80648f673e8c750477ba25209f23b6d0fb055e0d5a352c71f02a114966a38d630b72356a204cde91c1616e470043e19f1e3d342dc8f96872309c49c8437f8426448a008c0770022153400d829b015108de3db87b306fe3cc2118cdfd1aae057c73441f59f9e3a820e9c571248d04260fa845508be3a3c2ef4103a7323c2a066c3bd205100de01b8143019a47ec0814037819a191426480cd006e0e4408184e70b6a042430a823703a6060c198904d046226d42fe861f001251842928b2683a7518c01b40cd820600dc27385b5021218541f08409075a074c231846101ce17e43218281019a060c0ae876d09f241ec13e8ee31d3639f444441d38c8a074c20480370b6a139c08186151fa2060c19883d90c3e0024a30446d9a5605946df41d38c8a00dc5f98409075a16d4273810307c2042411b86151fa217e42fe8183066203d4826815d0eda507487081d28813040c01b83bd09ce16d421181830c850f860b686428207040c01b8109046f139c99a82372746034c2364237a66a48aa081c03709ce16d40818237028612ec1de935287ab14c445542378206191426481030c8a1dec01b84e7021208c41d68c2f136a17e42fe8fd109760cc409e8191048e02d459381f1056e45dc1ad8c1684631dec084827d1409081e1de859507d5040e01b877b09ce16d408486150bfa0a04081820708aa11841de83d907c2064402380b515ee177c9d28582840f040c25c877b006e139c30a820718c611649a88191008e102420180b5069e01141ab8c1721f5081e0818109006e139c2da82810bfa12e43bd8615048e2fcc7838191016a081c41582b7164d081e023835924260f5460b82312661040e084827d0bfa12e42fc844f0ef608dc081845f08c2091c7478f070d49040e0818c6307cd040e084803709ce09f43bd85fd097212dc2fc844f048e2fcc7838191008e02cc03b8847283a081c0814847806e139c2da94ef07cd0e462738daf1f760e423bdc147006e139c2da888d033511b69bf80a5003e11b20f4c12d185500de01b8645099207a233fc56f0ef507a608480370bf220947dd89b5050a524c0f4459d816e0642292c59103e11446014844c81230f04048446d9dfa06421f2c2fd07c70c4c18789a4879f543c0ae8192819b118c27b907b0a2100de0848615096e12e401b846308c20334775933524420d141ab8f0b01d23c1c1e78291266a552c04f815d28c90f3e036937f28c90d162b4857907c9033601b846108c617e48788645021218541f38d17036a488c02283571e160a4412189d7010f505c03e40458ad215e41f640378212033402291f901064e0499a85fd006e1854043815d25ee03d2043cded2085011608485fd0bf243c40229223010e07c61e782b6810f04242fc85fd097243c401b80cd07c611b40229223185a0d1422f845504fa18540438ded1c5607c21a2c61517e6413407a815d0042073c0e9c2bd164d01160848037019a11b413e85f90f324d6429283e30bfa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195c3944af7864a1572516c327063e242a4e4cc1f0b6d0fae4e483ea944f0ddc0154a23877a090a502c3c1016d275e26489cd8c8e3b924e4c3bf284526f630d8a24930f36a412d825f1b152226346875283fb37847918eef1dfe388c16181fd111125ee6fd8d5502be399a28cc5191bd125b67308d4d02be37ca2b5c56b0afa0fa245ac4e52269222606f86cc8e13133c384488382be2d62003c753000e1a3a43fc3bd1695211e0bb8c22824f456c09343e182b20f82412c58918a11fe62c394da8787376438f41538786054a2a5c3bf22a503be2a580ee8fd30f0c44147e58b46507a031c3ad00c51efe271951e8b4f169c3df47df8c2e30523eec41f0ebe108c0268c188f6f065c9fa80ed0055086e2728646834f184c5f341a3834e068c10d42318c8a0cca007c23107f2003a3bcc0d708711db62f888ca891b063c24681948ddf3cd471482c11e4d148629086ee8ebf107c85b871f8af215c421141a9a07606a2337c4e3083d186e30d84d709a2288a30dca47099e28b2284d46912ee13447d944e189c2142448e84d11221142626784d7128d13864a8891309ba24f20abc07f02ad12ee12e8d3e88b322ec3a788b487c73e443f28f5087ab3e0c7b483391ea10f1e7c08f6706723d320f5c1eb11190e0e66589bd13a90a6e19d8eaa847f2e748e78bbf179508e680c901f15a107ee27d84f90af215c45a341f59dce3a742dc8ed2818b3a740628ed2839309c4139896c835706ac4a88cf1127506ae4e68cf119d5054669c8dc8822b0af408a82b6824f43840f78293056903c69a5829b0356093a077c1c92339021e92885be806f0f543e4400f9ad2344c0af8d76800700dc0019005000600dc0078087276a050c3db827d0c7615c42bb85670c2a4242043c00f006e000c31d85710c2a1fa4007803700064a2c31f8331010e4b9c91090730321021e04380371dc9021e00180370c76003c83585710ace44d430a808717ce118c22c85df104a549486a4087800600dc31d800f0ae2050c30a876d0cdd003e01b8003001e18ec2b88f0c80cb26d414140118ef21f7c30d400f806e0044001800f200a4b9c0c8863b0ae218fc19886150106459a022c0bf018a365a008d221001f00440a48003006e18ec007900526c6021a008c03700064014007863b00220af430191350762084c2a6850b010d004601b8003200a0044007863b010e0ea4270401181de000c01b863b002215dc2b38253200a003c022863f03060e0a008c0ef000600dc31d800f200a021c02280650c7615c430a81910f32501c668801081df000c01b8c5c810f15d42b3808707d102463fc8d8e810f3eeca4940658c2a04f4093802701e203bc0fa40458aea159c7dd8cd703f5004607a80a927de459a007c003006e18ec2b885750aee159c89a90051f6a18fc30a84a1097212dc85e80450bba01940088295052202440ae800f02da054422f83e924f210a4129808726921c7c23681e128d1021e1488603010e3e8c2364151806e000c802863b226a3ed425c8615008a0044048863f052205b403285dd217a12dc2b885750aee159c1f690f702a241341b083c7047e142438f409180ca17742ba85770ace08e422f83e9069e524c6168090847315d42bb856707da21fc3ee83590123016c0488c16802300dc00190050c76019425c82dd006e000c25c86150c7601142ee8c5d200a019425b85750aee159c89a860302a2153422f8fa90022448c93c825280cb01b403241518aea159c1f6823910fd01969118150808b15c490983e2800700dc022800302864d3403291fb240a12dc3af9409108d01960228003269a050c0328c6309760eb41f34065806e0114001934d08c60194423c1870c7921163e4853113bd20962a585130562448a3b3cdf10b0507d60549406800700dc00183ad03ea1d7e4828eea8cdf00dc30141f5806e000c0fa8fbb0cdd08e61b0952483eb08e42ff852f03ea000c1d68429008a132c01b86150942139c0c3816f08724a84911906f0c7a325485e805b2a6a1014513857506c203d403284550bbe454c1f0808708da295ca34858718ad08e600180370c0607d44f284b9008a0eb421484cb0c2a139c0c3816f0872488c837863d217a43c402d84050ae203d43b39237268e04c40ad871f08da295ca3482390ebe1f2238fc71f113a0bfc45747678ae239b41f1c5df08aa019204ec0d9013907d601b804500060eb40fa423f8c064d2486841f589ce061c94f906b0c79000e1f181f50bfe011401b861509ce061c837863d1f6a15c407a8003185e26d47dd9009192a4dfc2ba8083274e142c0e1802b069e17748a6815c800700dc02281870c7a15c430a823f008a07d41f184e7030e00dc83780030c2a18f42b880f51f6a15d404185dd0ece117c052815d069e016c1f047678c7a15d483790292a4a4dfa11fd2130bbe1154a044003897200dc022818703ea17fc0c0816f1a3a06141f183b10f6e080431e93a7042608fc0014269885610b41344763932a25d40ed89de8e03030c06280bf1a1d0f8e0fa8045006e061c31e816f0bfe1c0491d845f136a3eec14183e280073a846c286a51c36000c74843e182b60a5c01541f5808a061c3b18083006e07d47dd83e1225202920fac0830c7a15c42bb8615218e43c425c876701ea180c3db81f502ba11549cc85df05ba4d1c036934e87c3) (ReplayFast.packedGroup 6 0x46d408580eb237120661858a9e900b0c2c55447d98b3e466a0e8c1d10fb11c2e0a5949e83a30f5452e89b51f76019404a81d117aa0bf45a0870b13aa4dfc142827308d91c2e61582f786162af20e8c06507aa26d47dd8187012a074417b82851d6e1c2c74d42f7a42e27320e8c06509d20f5452e89b51f7630bc0c3809509920bdc0ac8c29050607449bf846d19761c2ea348c9c83a32974894903d0bfa17e40e8906a85ef0bdc367c2fd0a230c3c4ce42f78992165430989b51f76026c14180f505ed12de18789c6840f131c10343d5a292019455d89d318565232196cc590d9e0cb2032c065000625345d38d631496191456c863f226a2dbc1988bcd15e216bc59e4065812a0f540328931035624f425b84a112a217bc135894d0b3e42e43b987711ffa1bf482a81130326064418d80a711824e442b19112896f1f64032c4b71f7601941ea44b78a2212dc1ea921704f9144626384b7812a2044189909887c71d0c0c843d5812a0f540d58ee9012a17f414d43d5896e0f5486e8095275d0f5604a85fd25ee191c30985f90bfa0f5425b89b5012a2f9c2888647048e0f7c1f185dd056e0a6c1858cbe87c70a6c885861307c635c48dc82fd1065144674d83e31dc10f560a583d512a21c2c49843d5900a0f5425b80951f7626d4774861314ba17f42fc81fb26fe026c90b80f503a10f5640284b7012a0f5475083e387c6345a1eacd1714ba26d47dd85fd0bf220644cf83bd0b2a184c97b80f503a211b440383d483a3184c041937f07be0574885903122ae07442888e80935351f4489481987c63a6a402c0951022345c32383e31d411f664a8893102961c2e4a6859f293e24f225bcbdd012a12dc77483d51d4112de5ee912913a62f7404a870b1dca08a425b84b9102216644cf93d504a61ecc1ed80a304220b745b983e48e1702544088c1510650f8e13889c485ef05749d0808320d5082ea25824683f7333469b41eb9d96065204acd69012a17fc2fe9273274607ec18d817b03d6267c1f18ba717aa2dbc5dc85ef0fb107ae0fd90d502f607ac7dd41fba1aa3eec02d806d244249cc9d180950bfe17f40fd816f09d20bdc10584098bba355a17bca231aea188c894846108123342105c20b0bb62062105d39921a107ee86a8fbb00da01bc93993a3012a17fc2fe814703f6185c17b814b03d6267c1f18ba717aa2dbc5dc8a4b0bde11041db870b2a2107ee04a85ff0bfa49cc9d18d7707c635d204ac1fb21aa3eec0bd81eb03f605dc0bd927316920cc49d19221133e05cc4028f511c7a36c47b4860303d23c847e9820b21c2004404a8efb135120160fd8b49066220125a4cb49000635d6441894c96930ccc0fd488385fa2cf20fdd3a303f5162e6d38f5b1e6638cc78a81e9817a07a21eacd17138a09bc1c1425f84be098478242f7969215ec30b8b490bb60bda0fdd0d5019201bc2c5888303f61afc77c41fb8b16435444181fb00da01bc93981471aea361c6c5816907aa345c4e282710dde3cd41938af49b17185c5a44d879aea162c9398d7707a9360672c8d4502be379a6bbc8331a2e2714138951a9aeb43544418fbb22923f426b8ccbf1d020ab25a4d24719e5220e6b488050b1649cc4cf83d4900b43545ee8fba8afb15cc2be84228b174e8c44185f902de162c00184e720de468c5d38b6f167a2bc452585af1799162e86a88830bf23eec910927302de05e42748a230c463efc310912908c215bc40282f30b1633445a48ad72821288e51189d29107220c6b4c0030c9635964a68d6386262f4a441c4e90c06220c7e84b49977e51a45254883a1aa45247dd4525a1922d244a844098812220c2924d5d979a17cc1b3847e9ab71764aa180009ab300041a88e8e9aaf304417b4d55a0fa36ac1264cab8bb617646554d3980e64eaa4f2d3f313ca085c3034d2ba82a3a6a692cbeb1dbd348631286469a330f6c1a9923897d73ba42758ed682af055c93391ca85830b045f5467180f619c268bcb9f17a927164e28a4e9a27253c4a88931127a520c4914b49929e24c448088ed129a24f44a484410bde0a2c5a484f30bc24432687c12f1a1d34160698d049a1f04d47074ce999d23a646c08ea71c2a07a47454d0da1124cd2682d13d07b9201e83588068ac31584682432d865a401a67dc0f10bbd33c62f785f111d133ae2c38589115d2ba6574862895372a6c2518aa699d33a6405e8d8099c304b470a4cdb8b060214a814ae78bde17c45734cd78612235a668d45b1201332e1878382996f11040024c95a7a62342454c8a9030e4e32645d25513992d1e2cf949e87cb0b6c5a3434587ca0d12641ced91dc213ac768429b85363a7262bc227005531466288337066a3a4a628cea306763a52621c1c12a1130ee83391028cef01fc8e580e30ced30ae72b81872281308e3888728982b0bfc17e894e906715845a046d380021b4c4198c82980339946fc815f1aa515ae2b5923b28c12fde6fb8e6302be35425f9cd591bfe057c7354bbf977e12ee25d825b04be343225dc4bb1a212efe5ce815f175f2ebc12d825f1ae12ebe6ba825d1ca12e766b28ddd04ba359a424c8491d510e5e2c893ea86bb134421f835c871700041cb838b19c12dce023804d083d2d96198947496bb17c461d4b599f5e53d25a5c60d0bda443482f4b4785b201da3abcf9f0ead2cd62688afb89de)) (q (ReplayFast.packedGroup 6 0x70e11381c322f9200e010801f09b6043a3f2c26d13851f664b7830913e11e8e19394811ff642aa3d0d1cb04c50d2e22690e1069614aa27ac4f516951d666af81651c0d15168338c1286eb16cc1ba85448e170f94303439184460c7c1c8466787ca1812320c5b30fc917a619388288b5f41c439a41d18a86074489243f386421c947fe822304e2514ca6183f3272114960e590968903178c2f08b1a862f0c5c1838a6c85ef0c5c1838a7280cb0bdc075806509ce16d42408281120112062738ad918290196075893105ee019424089130a4a16bc320894a8b5f0cc42f4448181d6244c49882f700ca16bc4a584810c831914300893d0a5e170e2e186648b5f03ac489894d0b422404308893105ee23b446085f70516088c2d78641127a11041db90bd1246402c4a484f30b0a199a320c64505ed120607584808b5f0bfc4a741a7976e2bac8308a3e81d70bdc2d780eb066219148ac40eb8b5e0bdc8d4870b0c8216bc17b8065034e0bf41da8b0901d61d620d3c1a7165d1d661db84410c8a180425e852f27891d2e3a094588c831904385c2fd1649190617b85af2352190237cc21d0fc9190617b85af00ca191489a86010996150c320860f08820bf459e8a1516122ce41db84f30b0a12f43878ff922522672320c2fd165d17a6322906e8b87427c9ed44db8b22136a2d7d48d05ee14961988abb2282274a07bc10501ed12de2cc824b07d103ae0758b24869f0eec1dc800c85ef12dc17b8951126217bc4a6859f069e23040d5893d0c5211042928773114e3ff439288250a5e0c9c3ac81d711da50c44a5934313510d3e17b834f129a25442cf893111ae06ac49e85ef0c521dbc220860d11da0a242f48949271e131c3678922896f0bdc480893112a2253419081ab127a11042f790190ede40d43b987251ffa1d2c9ed84bd0ac61544460827128a651649c8839b0de90d3e25b834f05ee2544498894d0b3e24f44e985258e16395a25bc2f709033054480434f85ee253c46b85e505ee2544292893085ef120425b82f70b5e395c1a745af896e120417b85af22922f545d591c7171e052c0ac815b29520d3c0d78a4f177a06cc4408f7d0382071c5e58e730056079c57a85850bce4bc45e885b3133e4e6425f834b0e1e14ac393864085ef12dc17b45af896e0c4c5eb44db86c24faa25bc4810b5e136c25b8ba7173e17bc3ec86290ede40d45dc9149171a461c0a58e57061e274225bc48109b61f6437c948f096e0c3c4df44b7852217bc2e182f505e2087418d90190ee61dbc7fe8725206a12dca4f911327b6154411c85bf07361bd49c8830f12e11bd605f86f52395170e0a5830f0b851be624085af09b61f6430b809b0452165c8a08f7d1cae0c6c0a5815902b62b9c80c87730ede1c9c81a9149295206bc0e090e10df2527c8d88a3717462d6c3ea8fd917491be643b8a3f176a2e0401585850faa32d45db852f0a560d2c9cc46cf8ee21dbc8ba8be889b7206426d8b9f0b5e17bc55c8bb908821834578828922922e342f5835f19d9136ea33859f0bde16bc24086170452165c367880509b6110485c949f22261dcc0a58563076e3ff48d9923505ea0c6c1438299290a1be42f5880314ca27cc543827104ca30340ed8ab68df30c2c54946cfa29216ba320c52f196916be2d789d28b87527c4e345af89022aec8a08e570636052c2d78313175116be1898a4d161a2eea240c2fd1682120458c8b25087a17bc41d883d167a167c4198b2f0c521dcc3b8877722263ff439286fd0db2158c2a883b7142a2b5c138945328b209949c8833d073607e405f90770df1169e1b385a689034524a464301aa4a15345fa83af083d074688f92968353139c7e8864081d72cbc26c8b08812b392c0b08dcc80cb128403284cb012a000c27380eb0c8a25345d38b6f1772220c198906f1ab9069e5758a3f176e16bc5b340eb812a000c6b24095835224c43678923087a26d47dd89510bde074403284cb012a12844a6859f0c521dc437e8481034e229c142945d120203ac4a6827312a2167c49885ef099618a43b987250b1216fc214855f0a5e1dbc81a87a30f4224f48c391131182038c1dc83bb0b861d64006830903b246ba0d3c065099612840d489310d9e248c21e89510bde25342cf83010c521dc437e8481136a3eec04a81a71152240461588d711da17ac676893c9153254419089310bde132c4a6859f0c521dcc3928ffd0f461e84274893d07e2444c46082830ac6154413894592006514c9c888c3073607e405f86f88d9f06a41808065098e1b3c4538cd11152335a367c30107ab131c90b43018352344c0d4830107a914967d2893c87ab229c188894e860306a4032894f060230aca3743018996253c480830111ae3eac292434f861e2752081c617020506a61ea834f03a2025403289d7136a3eec27486cf050a523c74d8ea1012a01940e889d71f7626d427486cf0b2a0a14075861707e217f42fc8247246a455c1ed83df266a44f40e68201035227341798c45082a062c5108d1d291e3ce479b86f88d9f03ac61591290136485c2fc8247246a40f41ef936705064e9a1a7c9c5012a07441ea8065069e1b3a4e6c3db014a0f0c042434f834e05440d3861309d20ef461790dd048e17f41ef80a1061651c415b8bf119aa177420a834e834f026c0d349c587aa02544eb40eb8286) (ReplayFast.packedGroup 6 0x19fc1ad833313d915d64f393070ef21ffc8a4861d0c26088404c8237010a35642ba93070ef227bc090c30b0dd5021698392a50ffe033c99990810242048c3038499093a436ca8284490a3e021491c8c5726c927be3ff8221046e35644f78575a46a302c6718feb0532181c5ff857507d2311c94849ef8442271411b89ef17e60c2c17e8a7f09ae29b24f7c2370616230c17e8a6c93db06640928f890055279e11b864693af440c61f8fc485ef056417b49c3951a10ac56548c3938610ac46149d581d233ea1cbcb7508562f6a19bc161173907f668a8dd3054237aa0d2c42b1331061666c81a5072d026611b864703fa02648a492de813307f40c08185044205bc0c384e3066e34e491183db19760b74187833501310cde11b82210c8e45240fe818102de061c0a5830b09c611c419b83df1312193c2fe89819b8a384c75e87531d9e2604345498993862624461842b151a2a14540832519590cde0c0818502de061c65d830f066e0cd42368c3b013107f60fe817b031a0c6c1858221046e191c30984e3099645243ef824707b611a4424902305c2270c4ea898993122af24eac8c3085635fc5468a85150209c465689d182c236fa461cacb15122abc4618a969387297c5e48a66937f2af45328989950e2a4c554843f16b92606340923e8dd70bf453a41fd846e191c30981fd22921f7a0fec30b046e0884323861d09c6132c0fe824707be212417991b3045e09f43758c5083fb0c3c11b822109c6132c67192a502ea212494182f32366079c9138df112e225e44c6832503f9230e2f88af890930bf4a388a7f14da29ec3ab8a728f7b17ec885934685c348d413e8fef201209041708f8d042e0bd42db82990f791f7e9618111236a4afca1647bd983e14aa375c5fb187614343d080a5229a4d1c9ea466d813625fa2f4c3210bd114ce3cc838107423fd42b585331ab119a61138c048aeb147c2db44699c8605846e243178962110c21282f782b61f7a11bc645118608da168c4cf0dd508de322822109ca0c2c33689bf046e0cc455d8ee105ee133c18b4237937e19b42348981044213944e2830b2786190c4c48125024605f44e1815b046e27144e185750aee2124112904d05de193c068937d0bba1f7c1688abb062610ac54542d18cd21ef454442379876456c16e823724460b444f94279810609e24e6d29525461262255c39909552716088810f236a04824e1c15d010641324dfc469099126a61d28f9c931313940cb92e7209926062648981252a05424c0c22109ca06449738d3488d319b411084e50886114c258929508d2203c98e93c302fe0f7c123466d8c8a19b24b8ce25286919b633688c386164984461496fa5061f8a18bc31715150bde17b8ab090270e8421c466d8c8a19b419887f78616230a336c6450cd902be17e80ae8cdb088427293c312de4b84671830b244e19b40b488130fed19b611084e50c864f0c336922120d60c4c849496f88a64a54407d31d1fea1f1a3fbc4c917ee4ff419c8de48cdb127486d83a50c0d088607589710fee0c2c110866d03c225bc774466d8442139c4b8866d0fee0c2c894880f130209f48cc498193f227bc4f8891713d525c6336864b044119b63fb830b04420c4c4b8830b00ca0884273866c92e3317446147f7844219144b883130fee03ac185822111862a945588331099a29a482889fa92e30884952864512e125fe114859720d615b42c1497186261fdc075830b0442230c552833125062ac435f8a6903ce27ec2669047158925be55784cd1545204e06792e7033604e40cc480f931226044be891713051fde11084e701d60c2c32283130cdb2a945588ac9122e2a2a170c0d105c248e2334ca67064627e21e6c469079a11aa04cce0f1d4634b46e08d7d013219b4334868d211e1fdc98947a180da32823b3d525254e066a38ac139248d019e2cc80668b4b459410985910ecd0b462fe8ce319050886168822106160c4c566422184420c2c16883131549088618985ef05a201941858cbf1186185c409880f15621104898871709de13c4253871515160c3c4c5859904523f6456489fb0f4216945748ac5168e29a488987731cde076c29c814d07723ff411048c385fa0c4c53e483b894e13ba414caf315f90b4616880ea900305bc0bd91b28fff016c62a47a1864e0c944f342d185a20c2c3d0830f13191e86168830b159620ec5598aa7122e2a344fe82710b46165465f8613045245245358fd915360c8c56384ef03b61c6c38c8ffd206a09942b1874485a320ec309830b197e20a440087ff15462a742cf8757150627bc19382710e521a5c856830f0cae1dcc3bb842d085e26042778ffd0db2165c114833d1fb2452453182d1026a2a84547864d03b632b484787a090530c2c65f85ef10522abc22091310e2e13bc2519149152d20a61858cbf1076433c3ba8657105213bc251859f2226158c48b87731ffa184c2ca88c3064a0c3c8a48a8112fe27b4114827104ca3f640ed8a9491874524530482993e20c9c8a48828915309cc2c480ac907720ec18582fd14e11d5e21584f10e321c5c81a875690770c2c41d82fd14fd20ee65f91491075220e8a48b20815b02b4278483da01a15447ba483b8bde0bf45398a6f0882128c419d13120c520a68a88a90904b10ac6c448198a5e1fe2066d0f1205e0332402c0b51f19))) (q (q (ReplayFast.packedGroup 6 0x5040878dad19ee185c06d4317a12e3fd20fac1f512e205bc1e38fd500ce1cea17bc159062e4c720fac067225225c41e3822103ea1fda100c44324d907d63d0822902b2020c0c081871faa138c94181f513ae01740a490d324da0bdc2648d39040125c61e38ce300ce44a411083c700ce230c4b2d3af217e110c258926c91874b0c0a092ad1b590f1e1e3884980ce4372402d4b51c990f1e1e392271009201e93782ee810b0fe40424431886205b40ad928304f110c624e804d08610f1e4028221078e0f440338ec1099218149108758878f019c1108ec1099220140bd83c6900b019c1108ec1275d1fa61ed873a8fb317c459d47b782c2393239dcd3b02ca373a375c36108d51b2e70381611ce115d62ba8f448d0b101c2db467d9c5e368c7ab8f1103d23cba30dc9871e6a3c241308d96892337ac2488de08aeb3cfc6cb8f3b0cfa396a291cc0128222efc25545099a2234fc68f81e91a9112466da8d6703d237721ccc4911351043e85e810e846f011c24e849921b617542ec823683e30e644e6411183e205840b18d1a821f0444087806b26dd12ae4de861b23e510c624c85dd18150f4694a845313890e6622189c487273f6c199432f88a613220c2c1850a750b9e0158c0524a50b865b98a27083d0ab627584aa84f312740268c08846f02d420882271585080e6f781611cbd08061f38bf90a4507ee7988da51eb238c40f48f1283eb1774225827880cf019c11b86470b2a34820e6c4eb1d3106f64e88e3e8133026476783951d7902661cc83931d7d01be7fa809907d201bc87141ad83de07b4010806d016d04a68bc80b6813351ac50283e8810b0e64218907f0d95019e11b80670296088404c84710c8e184c8a489c5010a0fc40e6808307b60f7c5b991790fd207ec15680f502ba00ac1f09283045a177c18d817f030648e421d841f0ebe166c1b982e10146070c0d693d121c206f41008bcf00ee153409481f506160b9c4c08ec509d63b7474c8ebf040616e48de42e795722af44f98ab50faa2ada0fac30b03ea18bc3b79035097e2abc55589f10faa2ab20fac1f515950b8613e937f0f420a6c18582e0855b15c404d888d26fd07ee041816d244225bc56141cd8132088411b8647229227140e681fb010a187403382e7055a026c1de91490c2605640ad897f045249ec107828300b610dc9ee927906ee4a440e1802a85cf09f4236948f12ee142426887d904da272a156c333197617a433a832f05f2287a0e6c23700ce088404c86470c3a02143ff816d02d207341de8613244e02bc55f8806839b0ef40ac815b2506301c15683d3060906160fd84eb1a6605946e340858442026411b86470c2618740c2808507a20f7c033808325ce0734173809b0146406c2db857505d2177c34285f9090e14ac025873b09651a1611b86470c260b9c04d82210132019c0c280830c3a021497381cd07be0f4480d85b70aea05fc1ed9149138a052c238830b13122602259c4b5096601da0d6c229206206b4330d3b520ce3fda2bac15927ea4a0c3db8c05183e3132173c23700ce02640c280830442191c309861d010a4b9c0e6815907be0f6c8a489c5029609f49bf806d0f42513417382eb247216dc17681d510da262479c42ed8a861432173c1590106513402d92e707be4a0c60387b7180a0bb462689c9247107363cc87e306661eda042d2210109061611b80990442191c8a489c500ce184c30e81cd03f6052c0c2809b05ce25fc112853b06162622173c0f50fc65184669815d066615dc2db950f23be124c89241cd8ffe4c1c0b681690ef2356407a82ad260e1de46ac9461254a489c83581cc855b056c9418c0517f2127c17b83e8839b35643cc87e328c215ac0e685b714b20d8a0c2c27d08da523c4bb850909ae13445b44067813208dc1108067077a279c309861d229227140c283df07b62dcc8bc82e70aea48d46058299060a028413e830b12e20c3c1568e9c8aeb0f6c110917916e60f7c3f483330cc206540928123016602d499a802b044e070c4eb830b066631449da882705fa025453d83b50a6229da197c5e90cea27f2173d2a5260e488467193330c0e048c86692a90a9a126428985dd1c6e302c2088333033106161238221244e061418589711b020b8618782ad931a26142688982830b1ffc402825320d6089c44690d51585048619285f1212a1bea033c221013208dc4f3861322922714033824707be0b9c2fe8685065e048491a92e703220b840248125091247fc6058c4d00560284a47818505590cbe11080992292271412383db08d20f7c11b832f246a4b9c0c88049024a12248ff8c4d0aea00aa197c6eb04410b9e110809900ce279c8a489c5048e184c11b832f109248d49738191032a01240928c0b0bb63fac17392390b6e307c0509466909308844f380670dd702648a489c5048e08dc97394b8865f088404c9149138a091c1ed8469046e4b94197923525ce06440ca8049024a302c7f582e71a3216dc60f857581420c2c18788c312f90cbe185884913860bf42688a7280cf02644f3861d0aea49cc86a92210bf2032403342ad855a26fa033d3070ef2356495287ff044245244e28613046e019c91a8c0b12fe07342ee8bff20220fa4948849f02e60c2c187897112f225944c6832f2821019e9838779254a1ffc11b8221015e094c033856d044e) (ReplayFast.packedGroup 6 0x15a401980090af613dc27e9221254a094c0e78134807b015401e860680ab230c019404f806600242bd85db108e0bbc0c0403d806613dc27c87668067002400080330bb613dc27e8055020a06cc63c85f902860184024803d0096013402d805d009e0cbc102838b03ba0ad48df952f0466086ca498fa707e201645fe421b820a06cc2ed81dd056a54bc11984f709fa46fc02a8c790bf2050c025804d008e19ca0eec009020a06cc02a8c790bf2050c0258205009a0e2c0008033007a0124027832f0cba1a040ee805d04f50776026804b0092176c27b84f90d520ae461387fd1012202c205888b197231fc61a414398e201540ee81b302860412102c21b040a07e4646421b997207dc64b41438286176c27b84fd25460ad48df820f17da35620eec00106a204140d986a9184e176c15c805518f217e400484f7195e23620d9c0550bfa34042bd85db00aa06cc9a682f525d615a42fe86210bfe0024000835109ee2f640ee41b3820a13dc27e85db03660aec8df84f9251a15a402a85fd042a17fc0a4800900020d442bc927907d2018c32c84f914a21eb20d9c10500aa0524881413580020d4427b8bd912a5041602a8c790bfa4bda04dc57b0ad2093c000835109ee32a467f8c852a5a08d2033c9b5050901560d9860700aa019c0828aff013504162ed81348137019c02a800900020d442bc856904360fa2033c1b30c0e176c15b92cf001208ea02acc710366181c2bd85db0ad20bd402a84ad07b6094c0d985db0c0e2bfc10982b500122c9a02acd590366181c04d869b074a01542ed85d309ee13f48df82b50fbe4a54227804f25ae323c637806718d630e423d8104813706cc97b405583664bdc0d9860713c206cc30385db056e4b3c613857b05ea356c04d8055197a2a6211dc5db0572356c02a90b48367174c0d9814106da0f1c0d9838125d60f6c11d438183660db49758009043608ee63c85fb0475086e955821b25ca1e9211dd0a7000213dc11d436d83664bac004800106a215ec2ed84f718f217ec65782f512060bfc17d895501361f220eec95505fe240a0d9cc71036617ec63b8c6f184a002443041b38ad2188436e41818af6176c2b482bb049e2c9a08ed1d523b1019e62f81f318c1015600083511731004e19288e68013002402a93a300aa00242ed84f709fa004c2fe9273015e0ad4033907d07c5004e02a800924e60154004857109f213f427d80af002617fc9468c37260e43543d380c913ba0f0c1c08a50802700242ed84f709f2004c30140db932e180a033c0552442002202ac00900020d442bc856900ce015461e934d07d9019e033843313fd019e00083510af215a41f48055815e002463c85fd0bb613dc27e81dc80270ad410995268013002403381b500020d44747800925f6019a004c0670bb6015406d811d0012181c1b68012826b01c40c04105800200cc1ca81350e09004e2ec92e50e3e541424b80ea8013019c06d811d00aa15c427c84fd25d645c42278c6f251a4ba400986d3215e0024024817f1852190c08281b2801300041ca85d90932013c424800917c51b4e00984f900ce036c7ea82d909ee1fea009c0670002004c97590a700aa13dc97286d30477317c5f7823b18ed1b4e2b485fb0c42274a06dcc3d0027015403380db0c0e10cc2ec92e501d6125c24c9505002602d438f40db98e20f6c06d806725d6015400083510bb213dc97280eb0932004c040871f18da32bc6078c7307f22db206dcc710bb2015427b84f909f617ec1ed92e501d6125c1d28ccf0701015603385db01b6086c02a86071ab20db657f92a90303084c15a8fd680ab019c06d821b023a000427c84fd02824bac8b88fd5089e0b6494692e90f6e42bc6378965072a0604027836d109200240758055094e1b4a4b2c06701b6086c6ac4849800200cc42487048f6f15ec2ed85fb1ab254d484688071381086e96e93df185641ca0eec2b5237e4bda06dcc71187a31e42bd85db01b6191417a81b3204604162f48c6681b7019c63c80db099204140ee87b704364a2a3dbd4650c8d019e033800106a215e42ed85690f6e181c0578c9315fe0fa23dbc7b7118700041a885790ad2457484040678f6e176ca458605056e019a228c4d509ae214a080c45102011ede63887b707b627fa3dbcd5b0bb613dc27e87b70992026c6ac937f00da01aca9a81cf1f92181a36ecd5b099104d609a8c6480171a8436e800a909304bc61c47b79896313a3a3c24b19b510d621b8435138118e600c805d02150f8e95281ce878f32ac8fd432f98ca04b461c4237a1c21d1c0f3422188ba4872100c5d701e64e820fac7b71b9d075610686388253343c6708ea6821f37c480981d4815f0f1c67180ae81fb03f40ad802a815f019c86e80671dca088483c806721ba019c11083c7015e048c9568dad275d02be11080af07a2036c197904c81b7043c1e3822100ce036c77287a1025208042644129a2524dfa087c0af078e019c0949335021d04a61e38221015e019c0fa8ee50b3202045f087a107b604a4300823702464ab20fac3c7015e019c087c3e30432180206dc3c700ce230c11040af83ea02bc0b783c71faa019c39d87a126fd02be06d822100ce0f1c0578617021e338c85f410fa586050467b8dac815f07d405740db878e522c424822101b6019c4b240db83ea08841e380672586)) (q (ReplayFast.packedGroup 6 0x365c02b8f4507f201140b68f35005a3d240a380e51c520e2409580df0f523cfc02683a30cb24dc46a3935b0cf21a0c346811b058211c47938fbb0f42113c9ba405782da3cd40b58d97005a3d240a380e51c520e2406b83ad00833d0c03b8f0904c2198a016c0e51c5211dc0f98e5b02d605b46cb802d027e05146f48753103a1a2c7a2866b00821fbc6a340419bd23cd4714838900f602ec0d88f09046e025a016d3070ffe07cc72d80e51c5211dc0978041071203fc02b819b26664f340da80b91a8e113c7a2802d055907ce0728e2908ee07cc7a2810181ca38a407180690d161a040a584a1036a04046f4920b1e9a0f4ca7441f388ee13ac3ed405780ae05b40728e2908ee04bc07f81f30dde047c3498707036a3ec425741f381fe4f3426580e50e463bcc0ff81f31ea63c2402587d31e8a13ac229806481ff05b479a816b1b2e039471484770942132c1c48de901be20747a280d701fe01dc7a1871b1e1209843f5447581ca38a409682c102363cd423e817b1ea10e5679f878b07ea05e47a84389a54a3a821b4cf4507ae3cea080c7ef0a3103fe6f48389075a0e9c1d08f491e7653a479f813306820ff423a83690dca1a0407f8101053a02ba072c1711b2e04e40cd80e502d205d47a880cf01ae351c28c935d1e8903960b48e5b01ca3d34921921b08ca3d240ba8f3b02e23d441ca8d97036a3d141fc84eb0de92306985911f1b2e01141f891ca917b03d4a1247ef87b63d321fbc7ef1b3a3d841fb8f5e8fdf1fbc6cc83f51b351fbe1fc8d268b971fbc6b744c19ec60a8c70142e58176360a0a7c14f139e1ca42e585cf0e2213042b1855905c922e65d68c0b116f0c6c45b44878be245fa242c487090a43d208cc0e3058a04620d8c2c503624d0228dc5a903b6146a161ce391ec20b0c78e486781d2339a38dc04921bd184619880af175a03aa2b2c86727922c640328923015e159418789b28acb395c0ad86b32951131621d857a87e72c6421f8b2e834f138c45c84cb034e0fcc171c2e305fa2532171c2fd12920c8417e943d0ede40d460a861905c6171c2f3871b09790b8e2c284f3294a23044898321287a1dcc30883b70aca0c84a1e876f206a248c21f84c5117a0b8a460c6190b0a13cc190943d0ee6113c38d94c308b10fce45c8bb90642132ca1e877309c6069c5da84f316ce16141f98a3e834f23045dc8321287a1dcc0d380af1279069e397893d0606271c292916f0a5e069a460d47305fa23044a68913064250f43b79035118a521c49148c5898e4e3a460c94d129e244c1888587163a229c7d58922917f0be446b48bd8be223b245cc4e505fa254238dc3b716aa45245b844ed89da1c6c38c8725206a3104a2948b7829632b244bc16d1cad20ce26888328e13192c7508f1704f91ace0e0880a8d2b22fc22cc8b70b4e2324460869508b222dc17f88c7098e485c17d88968b4f23143598971120a22e4460842b117e22f42d390bd1176128c38446b392e2139435988c092e322dc32282ff118d1d6e2c3875a90c30a4c4304237846e02ba4b2c2af12a7116c1e3488b8bba116c15b41e99116254c6a08d1f1a2207a469f495382c60cec729488b9a92058c72e46758cea222a39bc5a10e6d222e2f4888a91e308ac62b40159af20052461c38b12160c7447b403d86ce00f2445ca0b063a287a434c2ff061a29fa430c1c1056921262fd8c86908f09f474e480b980a15ea404cfb328651ff61388e768b4f231c17f88b6840317cc2d3400180020802087c001021d08860008220872700041c945a5800216923fdc00113a91c5600087148fc3000492441038002040a25bc001096d1eee0008daa8f6f000462147a7800234122b5c0010ad51e8e0008d0c8e8f00043a34767800235aa3b0c001248d092e000824a8e3f0004a304705800240ca37bc0011e151b760008e728da700049d046a98002329234dc00118f90436000810c8ce700043f0467180023f2a2efc0010f750d5e00083568bb700045f345d9800254222e9c00120791176000845c8b070004434457b80024e622bcc001266115c600090fa81eb000407a4411800210422b4c0012691155e000921c89fb000494744fb80024a4a27cc00124c513de00091aa89b300047f043dd80020f72074c00101d112b6000876088ff000480d443380023fa2205c0011fb50f8e0008582878f00042ef43c391620c54470438f87be00d21c5c327249d0e061958b6a86df1714a56436da2de072c2fd82bc86bf1994520432f85fa2b7a07ed28301f907c60f890d885af00040a091150bbd0ae66b693d684f740649388f4084d34d0c49a423b90d62e5211ac0010ded086e00093be840b405c82085f111e107762cf85ab123106cea6988fa830316b43d14143864645b209ac0bb0ce100ce09680328013168c0044105885e09a206dc60f1ce901c6038948481374a0c5b040718aae0d7a02cc12f18d1015631989e8809f0e3c1b7403d89b211fa019c1f705ad002618f9002800300043ff8032800300cc00493a30001002600480010c0e2bfc0389085006500260199087000300f40199273007a013c01980090bf200041a8857b0ad213f491092a504a64ee404d4009807a002406d8032809f00f40199273007a00cc004857b0bb613dc2b484fd24424a9412981cf056a4a8c02740098066420c2ff85fd186e) (ReplayFast.packedGroup 6 0x1dc21b93dc871b462c1d8903f041a16cca1c838d00ee10dc242438d891243321c4c27d12ee001a1bac26d11590b8e3f28a3884c709c434a411da352007e00f811d24c2463c5a6411d85fe498400f8313120d007e00f82ff003e16d408e800304c606a418d82e30b46088c13882fd06ea0a2c1bc895b1272500c7ff85f703ae0b34362437984e207cca058c9886eb007c17e88f485c7007c17e869484c7139c2da832d003e498430a82fd118e23d44aa822305f221047e3895b06ea0bec45783bd111a16640d183e51fb24cb4131411d85c6139c2da801f0c2a0cb41de888d03ca04741bb83790b32095c1f1822b06d20be44fd8ac514d2078c560437989ce16d444681e505c64d7c18d801f05f625d44ef8995108a07ca1b4cc17078d068e2cc822707c5047627385b50c7622340f283bd065a4d7c00f92610c2a547443f861f0312127424f85f90bfa12cc602825704fa295c0d183e307b20da408e41e5a92240fc1be837503ca3d0c09190cc86d3049c17d87631e050b8e27382e3065b011c026861e85c718542da84e705c60b061de888d058216ea171d417003d0b06077822b044e12cc56142ad86fa449212bc59907c608ac33441539092462a00fc1a9063649842da8615003e02bc12b83b528420dd4156827106260b0436b833d068a0b340a98c87207e14b41bc82630b321362131c22b04c623c2160c2710d72269480783bd0b322d141f185850df10ab693082ac84af007c05781a90636498412b82ad8626287212bc31315ba078c5a281f30a5e45bc1a241f38bea09c4830851b201a154c3a5401fa4c2007c48441e3a68a1b9c4354153a316000c303401fa4c23acc30a81e3003e01f427c401f83c6161c0d4831b24c21a5400f88fb24961d943b487250db2095a00fc4e7200a18542fc85fd0c1607cc0a98027003e098e0748cd483e7178c240916f0622266a0a9c4e7200a17e48c583b50c1617f413885a30b0e0c6c2da8615295a40843b285311ffa1c94a29842902a61f740538189016a098c1738c1712e6071415a41e383c6161c273900503520c6c93085b50c2a000c0f988fb24961d943b487250db21a5412bc271253a14bc11bc60703ff0b3419e41f38d2a1e4c03e88fd04e20f1c47f84cd03e6116c44681ff0bf60ada0ffc7931f7a181c878828307ca240c7a78375298d07ce7a593b520ce3fc4641854501b21c2a0f1d26112020c4c9308b3e83631334599415781ce1b4a097c7cd025e1fdc484412f8fee0c34095c2ff1199046e43482f916a104667da922d0c01040621585a1115103fe14585f1065903961d08eea81bf1c94a2986948117022c33940b184da001a03fc0b100fe44a466840b180fe44a4453865b04da025e13e800680ff19144a880650d2a45242b2894d064e01fc26584e3287a244c887893c80ff45244a680650aca19144a886950c2624f421f859500fe0f1c2258449012e2404058894b11da1e945ae8cd1122623c47ec40b1864e41043b98ffd2576002204bc32704e201943d28c0311da2d744898fd9077a252c1f181db0ca501fe49e80650d2a254414385dd00fe02c406f80968163177414380650d2a254404b89010a8602c48b788be80ff177449e894d00ca1a544a889490faa252c06f890100fe138417140df80ca0a5c476949116ba244a058c5dd114e3344184857b11ad025e4a5851d11d901fe3df903f23160a4c88c407b8962000a034c645000d015e28582b10f7611741d5404394ae001a020c283000d00b602190fe800f3a840728e29005a3d440b7817902f6396c6cb8f3501c601047848261058a001c33c868d0d5a0b0498988871e4e37a477982b3008b02bc34a400781ca38a40168f5102f205bc72d817b1e6a001c0208f0900ae3d246cb826100fe4c1405880b9008a0fc4a498f4480af0b146cb826108e204bc23d81191e7e1a4434786b10cf64c14028804503c63d1428a840480830e240f3802d1ea205bc0bd93c7005a3d440bd8f35071207b48378674800f00b47a8816f1cb605e46cb807f01ca38a4071817b1e6a001c7a480690d1e19ec0208f45008a095c9a080ab1e7e3c241f88521005a3d440b78e5b01ca38a407180071e9201a4347867b02f2365c0208f45008a05ec79a807f26823c247a991a521c23bca020c02d1ea205bc72d800702023d22003c0e51c5200b47a8816f02f63cd40bc8d970712051c07f800701ae0102003c02d1ea205bc0bc80ff028e396c0bd80e51c520e247a28007009a196424593711f76103c02b82430cfe42f4179834480af122c4608c630cf222246f44007805a3d440bc8f45008a0394714816f1cb6038c0bd8f351b2e32c479f8575072a0e3403d80070d1e37a416087cb1e4d00b60728e29071232c40168f49028e015c6cb8047019230b432c80771e8a3cfc1d4847d1e764d5437486930ea6037c7a6405780ae396c0168f49028e03947148389012e11c423e8f3f009a0e8c32c93711b5e02e403284cd09a63d340ab84610a31025e0538057005a3d2404b80ff875a0ea41d18574812f039471480571cb600b47a48147071232c404b8077274602e47a283f9239619e47a6868d0ea6037e6f480e92485025e02b80e51c52396c071804d00b63cfc1fe807b0d1e11d48408f2680f719ec36d935b04ae10741b48d4680af00b47a480571bd24d347a6405782d6)))) (q (q (q (ReplayFast.packedGroup 6 0x185427c84c8802f006432280af002e0cc48a0827d015e0cc48a0801f053a00740188313145500c600f832306262b8a00ec969062628ac5718b7703c6076c0f98eff0a7214dc0d690e103de456c0f68d8d1dde00840ce8f2300da00fc01881b905a602943508d410176197200dc31f063a280200cc6bf0662005e322801f06260bf458840159d3a073474b4011802e00443228011002e011c0268235002a107c0d4801918ba44a441883030f85006614281a901d60044142801b09a60064001801c80370044a108017050a08d402d804b00be21c4215912904fe1fac1ec87c504de3c02008c2850022011c0268235002a107c43a8451050a011c0268235002a107c42987ff0fd90046023804d046a005420f801110ca011c0268235002a107c00d828508a20104142805c8083011c0268235002a107c02585f90a561ffc41c885a8037005c023804d046a005420f828508a2117485e8c2e8023005411a804d008e0044024889103520a14075804100350126812876f206a01249ed88788093137c00dc015050a08d40d4804d00960124075842b003a3e142fe85f906ce0b0c2958820802f06a414280eb002e006c023804d046a005420f828500c2214c21587ff1bad0186023804d046a005420f8061099a134c42a4061850a000c02ec047009a08d400a841f0ffe11f200ec015046a01340238049085607fc2e5401b835202bc0208047009a08d400a841f003a006c40b4041808e013411a8015083e0a14228887509a6219200ec017008e013411a8015083e0a140d4801b10a6219443185f716be178418c830710b21f0c7be88308037005411a804d008e191c0084017808e013411a8015083e0a14438885f0022005c26986470033011c0268235002a107c142804b284208e444288231e32076c3f94017850a019200ac7ff00ba139c0308015046a006400b801b003a1014020885c80bb018402e833280c3109c02ec1a9015e30ac02f805b04fe005420e8006802b06a4057805d052200541428235009a011c27488070aee1604210405d802a017402d805f00c21ffc19983ac802b017402d819b0c6e06a4057805d00b6012c023804900be0184a3289c1228209fc20e8e95002a3a143318e0c850b06a43ff87f50c720b7405782850e3612042fe90dd275d0a160d480af1856107402d805f050a06a400b80a508d90b7622687f50ffe08d40d4804d0032005c02380490cde05740c781910636132c19682dd10fa224443c814f10950cb60d4885710ca20c40a7885485bb0c6c00c80170352057431c8235065a0b74234432d865a159444087d9103d0cb600c80170352057431c8235065911363ff8019002e011c024815d09ca0642196c42b08d108d602e805b033608d402d80610872138c19693f4846b0cb402e805b046a066c213c05d00b6011c024805f00c227040c7423583520cb421380af0c26006400e938d098e113411a44278352109c23b884b060e223a23bc05b00c210e4213801f08ee22542cf884f065a121493a814b0b8112160d484e310e6276c43d4477835202bc02d80610872109c00f8429009a012423b860b10a220fc9d988371b121af418c88350bc21f047d5884288ef0c1c0d4442780b6018421c926100b60cb4025804700be191c21380af0351109e8a0827f000e261c3dc87f2865b06a402e805b00be018423b8485087202bc0c3832d1382109c32393af09123b9422d857a89131fa4772442780b6017c0308439077a013423b818700ba06a44e08283008e109c66480af0032006c310862522920f6c1e9863913ee41ac8ab85fb277112160b684778ffe06a424483db08ee016c0308439090a2012244c47700b6018421c8ee5090b013402386470c6e187a23bc5950c4a06a41ed84c708ed08e6438823910bd0d5e1ab82b689031fd489086390bba0ada23ec04d00923b2470b8edb0fda426a228c1a908a203aa23bc639048d021e2cf808688eb388478d847b1e3d117602680491f261b1c7c5441d8f721f3c13687f2881f17bc8a5404189ce0102202c047009a00440bd8ecc808301043f343d990361fac0ed886e85bb21dc215887884730d9c44241ff8fe23e120d4c1a90f6207fc89487af03fe1e3420281a90f62017402d804d00be018432287b527ce1dc436182390f0a0b7469e91250f5a2e6c3c042dd80b6017c1998283206108e611c81a90f62017400c81152292042a11cc1ff0f1a06a43d8805d009a012c02f82dd1e2e44a43da85fb0f5e45bc29587ab0f5a14c4737878083ff1e341ec87b50be21df4202831b0f5e4f9c139858906121ddc11c87890db214bc17d807d03fe06a43d8805d0032006c02f8115056a042c0e7938f0b1e119428643d983521ec432283d90f5d101602e805b0336016c026805f00c24fd4368814b0f3e103c3da942109ca139c3d687af08720a0c3d2879d0f2a098c202440f8996103c3ca85ab23621c443ba86290be21e32207c4e30d2a52843ce41a983521ebc30c86950c8e01020d4c7af0c321a5413881a905fe1e4a0d4c05b00be0a0c198805d00b6066c3d294210f5a0134023804900c206a482184e50f2a10e43ce840588560d9c79e43d98f02010602d805f04e201021d6c9c10da10eae2d094cc8753133c80e43958c8a192c3bd87b2871b1914300420d8b6650e48c583b1207e08341c694bd027a) (ReplayFast.packedGroup 6 0x50c17d83b50c2e0c2446d829109f2249c4a082f186220bc41d6807e82870c2c18387730b3e3ff415584e302862392185c3070ee6167c7fe830b0287050c34a430b860e1dcc392838b0b3e40542148ffd055609cc4728695043e099c053914f060e1dcc35a82370a620aac297858904e623bc1f2850e860f1a542cf82370a5e0aac19393e7040a462c47242f19236462c4ad42ab8d2a0aac11980970c4e01fc32342ab8b1209cc26b83ab203e462213dc07f129d08de2c4827315a209ec39e8f9f0d2a0c9ca44876b03ae1adc2cf821f04ce462430685c927ca0fec9f38237040909ee39e8f9f0d2a52242f78116846f40fc47240db81b6255a004c009046e23f2004c009127619141b48936801324dc47e800911fa0be446942658b6a174a07ecc9f01f907661d581d90e7908ee11d9141063609943b9827a84cb1c9411d8f7d1266161472b91410c4e1a54a2c87d502da05640ad852f126a15ec132803103823edc22d8c8a84cb15ec1a589f6847723f4004c009046f0bfc49c400991fa24c408d88e91ffa1a5417d80091146076c90b8935098e149448f892f19ba24ca0ffc8d311d20c3449c83812292247c2ae892e82371dcc08bd3e711d103ee1ac832c81b7251c0ff93ff01b6191c08d822909924614703830d01f5036e9ff81ff022e036c30982370b0a02bc485865b12a223dc114827103c6257440a847d123908de185896083ff02bc47041d98c1e0edc39b4117815e0be447040db815e24b2026c3b907761922009d149001b0034009804d1cae26e41878928809b0034026801314620c9c202814b01b62c345be40db925252a40ad8307061e26e2026c00d194e2e5a009c00d152e0c2c494400d83fe3c5c02681ff0452165c20282df0aca189406d80af125a2344492879b0f2e239c2cf801322fa1bec1678289035e1dc409086c3216208dc48f840f2226045c1dc83bb001a076422c42378d2a11c42cf88e70df61dc436186c105120b3c0908b9b124e339415690370555036e30980af125a2344473859f09a2036c37d843b08821dc448f86c30eae0f1c48682972922249c5cd8458809b07fc114840528be450472b8f7d0aca0c6c0a594a9009a08dc11d8b7f02b60c1a11dc613122e4b2c5ab870f102a1c9411d8a32846f1314002404d809a2e420ffc445015302a40578c948153101411b841d0aca0a440ff814b1406184c002843b015107fe14881ff05e20bd410e85770ffa09945a389af061e247a132c4d1063650f43b98ffd0b3e120c4b5826503ae263ca0181db136d120e268943d0ee61c947fe87290dfe195c2cf85890abe405418783ab085e22ec282891f272209942f981430a2e110441d9373090508de11b87c9061e2492026c56505222d1c5bd857b009a10ec18d8004846f08dc222c645088908de11b841d93760c3c4964237880a159427f841d09be1ddc36c87750cae08da282c7250ffa0eac34a88a1124e243410f8640846f14bc26884ef09e212842dc8a03046d137e2688613287a0c6c00980af05221aa44c985d8883b13442c284df0e821cf43708f9f0e7250f42e28505035e107428cc6130522176226fc59f0ffa16f2257ce0902ca35820d8c1b116510b0650d8a1309be28542578a1f09a2146428d82c119bd146628c8a11142a12bc50f84d10eae2834271867506660e3e2638f7e858314645088a15095e287c268859f008a1a543ab8a0d09c6184c14e8a0f077a146c8568729085210b42178657227213bc1da84a90bda147450b830f12ce485c0e59155071e0b0228ec7250e5e1c9c2c285e7249a14c48168ba10a09146e25785e9143d14662578a1f142a286c86787750cae12cc50e84d509de128c8a48a0e812f09cc04b450da25e007a257c4af0c8a137e50e84b386261a52257c4af120a2832257ca151426133c2578a0f289e414c38b8b43143512be50d842b0b42284c26783b7095e13943e394f306ca28741ff82d10dda171c93444af9436284448b8a12891723fc47c8fa111f501b6050806c8117022c7c64485827202ea240ce4102c2370a02fc481065a017a240c5b326590f1611583c507c511f6a278477a5ea0eaa1a7c34f097900e610c803888bb3a742758e9688a33a9c75284eb1d5511365cf8bc5099a2eca222c7fd012d109e45082fb11f510760578012881302bc0d54405880a2c5c17e8920880b2484202830f1361101620291a11e2e2e22202cae5124210141858a90880b2e2c5178f7d170608a430b85f10aca1014a4487730e4a2e1c2c287d504e22e141d5881516a510168d08b88841b0df410640c19d3a030469b43e5a3d6526a1f0c271000d0f662218ec105ae20321b4c69504e21c22008c01106d10b0600882c084af004412b43ad802222e21a6c0110c210cb600888f086330044405430780221aca07ec01101f90c0e008866685cf004425942dd80220b9a169c01108110b0e00883e4850b00449f8426f8022335211cc01107c104c60088130846b004436e41ff802230820f7c01117d906e6008937080c7004403141ad802230720d4c011183106760088c1681770044999407780222eb2036c01113e901860088c1080bf0044606405d80222b0a02dc011181501360088c068097004460240498022300a023c011069901060088bfa807f00445fc403180221112015c0110055007600880768033)) (q (ReplayFast.packedGroup 6 0x75446985ef088244c438b80cd21e62342066c6950256238446a807f09a207544698441019a17bc898875d0b5a42e43b9872f098e237c8a188d9226e43c446d852f20c2232a0eac4e303a9027e89b809e83ab075410688db0256238446a807f09a2417c3b9872f0eea195c27784a127660d943a8852f0eee1b643038695059a237419389aa83ab033414088db207e462c1a681d508860d7426442818256238446a807f09a2417c3b886c3119617c4089828105160cac16581db0d290a0609588e111aa01fc268905f0ede40d43b886c31196044c3c187870be2134434a838103b60b2c2e7828f051a0d3c002420d86fa08349d9411791ba04ac08b88e0819b237409588e1019a237c08bc087242e2262066c12b11c2235446e807f09a2167c2c381170e4a0a042f185e111a2033446c428191aa04ac47084d10eda2d7a095c8d50502191446f812b0b6a0bfc46685d30fa104ae140864511be01fc46e839511a204ac46988cf0eb64f6c2f0870f11b21c9440c90f0872b0a0403f812b11a6191446e88df0d0e007c467428185022414467428180fe232c34a812b11a6134c46e842b0b420e5446d8281076e23521cac69511ba41bc19888cd04e20bfc00388df18760e52140c3670e5a1952095c07f0256237427281e0825701fc28688cf11aa133c46e84e50c8a237c095858707a216c458e880f11a104ae272828102550dfe75a8e1108f63ac2021c27d00850dd629693950a4d0b8e13e80070d2a098c1ba425d9e2a3ccc12e8da68117166404541c983920b8a0f9c32303e501be29a806e84af175412b414f89a2053a1b7c6170cd9040e2ef810286d30604032435d8c2620521a6c20d228d031e25a80730246436a007c0c7001d01be973806e869710fc3674301a54e0c0219cc60f06b90c56219875e860b0104182430b873e1d9a183c6170ec10bc634d87a685674c04760928a85631344a7e415f833a004427c87b70095031e0af9335056246cc15980c705e2185433a8cc4818f057c15992e7266a0ac48d980c70b6a19d4731816125fa37da178d2e7077a4cd405780c70336420409f8bf08577420415b42b38576057c99a82b123663adc0a882b303250aee0af9335056246cc0bc8eb7205619d2159d28b25ce4d7c33a42b182be4cd404080c7015e05dc0c681891cae0ccc08e859c82bf057c69a813f091d09ee221855682bf1abc064815f02ee37dc0cd908127fa0ce48338de482bf0ac40af86af019205dc0cd908120ce09ea158cdb902ca348a13dcd431aa20ce46a5423d8f4e09041ee4237a1ba13220efc1b723de077a087d3350b320904084c57925cd041e01f944481a70acc88b409fa1e2041c1b0809f0baa11ac1d885d70ae6164493e83bd0bfe4c7425c8237003a51ac063842126d20adca13409f820e034c04f807300d6042416184b911161baa084c09f020e034c263859106c249f48788fa9077a136c11e810f0b364c7425c86eb015e10ec204827b029648d4084409f820e034c263859106c249f48788fa9046e51ac99a809f1c6e509c98e9369083e3ea4878837f100e042213dc27b15d21dbc81a84bf128a229418a88d484f70f0c4b1409f86c21644878927d013e08de1d784370039027e878854906c21644a358fa9038a034c263927d003a027c018857b0689041e06984c70b220d8493e90f1046e0ebc21b801d020e09ec30b810884f73ea487883af0b220d8493e8437003a041c1bf895284d31024774423d877a18542da85a4846f034c22d859106c249f47d4946b046e3124158867106c2034c7d4859124fa51ac11b8c4921e2131c11e80d1019e191c15987b2847b1524aa5423780d6041c40180a481a716441b0927d21e20ef41f6905901a602941d7954b004212e49f5810708dd084e109850b2736483a102c1631a5d060603f818102aa0d341604181830201fc17e834d1679060603f80af02aa0604189864500fe02bc59f945f13a507e613e8f30830309c445a8b6528ea001c1da8ad5063609f40f981e30a5e45bc59c415585fa01fe03f890105fe09ea08dd4590d2901fe03f89d304f6046c13d946f02aa25444a6859f11da17c418d90170ede194413d8f7d28fd0556198827b02374504a3741178eca1dcc1b78738820b021c4504097a7ce167c08288e3064218bc17f88f500fe134404b41058d2a4f9c043889b0b3e0c9c102810511ca16cc2e94105a3124f9c26e88ea8153138c8bc4097a7ce23aa043c3110286021c04b873d1f3e045a04bc14300ca050c04382370a5e1624139811b07561a5467888e91ffa243c19381810d76075c1344087847a025c04382fb1211021e17d878f028601942c482730bde135404390cf0ede11043ba8657206a1dc437e842f046e0e6c1199149084e412c3a284bf1076038c1dd81550d2a1a640168180812f08f40a18065219e1dd432b876f206a1dc437e87731ffa1ad42c482730bde135404382370466167c3138695012e0c9c0c08c33287e191c0fc914901522f043a2883b0a2e0ee4082423d8286019486787731ffa1ad42c482730bde1354043869502860194215858904e608cc2cf8627064e087c832809723d60bec323823d061206bc30988d500fa0ad415d914904350aae14883ac82870aac11b852f02860c1c8c582fb11f2185c18488cf052213e448682f112210c1e11b852f0556) (ReplayFast.packedGroup 6 0x1b94353836b03761454150928d1d55018e0278e8d003e018c6c180bd1d3a0824a734063a66a007a027c0c1013a007c0278d83017a3a749e88e7f033e3b9c05c80c31d72098403183a1074e4edc7648ec30466077a061cc75003e013c6c180bd1d3a030c12082491dd20f6c1ee86351a41030e0278d83017a211a060c04f1b0602f474e827d009e360c05e8e9d003e03041308eb918ea02749e88e7f017248c475582a1046609044498515241a3ba41ee86350d0903060278d83017a3a7400f80b92782013c6c180bd1d3a007c04e8ee7017239fc44386ab0d4203047618501036e4c7c119829d04fe39e424a90ca81830f5c00f4063857e04ec75582150039013e027809d0a7e4832027c04f00c60a6a027c04f00c7007c63a810e809f007c04081d7013a3a740318eb925ce197c0c183f103123b247248e1701c6013c76d8149185a084473f827703c9018e74e825b00c6007c04081d7013a197c294827714a5018e00f8c750ace15dc084401f9a6e030c76980c1013a08c4031801f0449018e3228ad9071a34e403142319a6e0b940618ed3046203044088597044a100c206840b0cea0e4c75c426b81721982118c27d018104ee16282bf1c2e04ec755409d8462027406083db1dc1027604e82319da6030c69b80c5042e40220f2c26b018203140f283d71d85079674680bd1b0609ac06081e504664cd20f2cee70a02014c0288541036d07160e28ed3018634da0e2c0c5042a40220dfced3017e360a0c2c0190991039e05785771a4a19140c280e705223fb40c182f4830b349432280af190606fc980845b0af606140bf8675059506fe0578c830c26065c0c881a108a206fc148803b056a43840e3808520120cec22e8ce8837f065c1188d2483430abc4a9917081cf0614073818302fa0f3a0c2c12922924c0462d412988d20e540b08e4509d63922048d149260102160bb81970322320c01d836f20ce02bc1488613030a254c8fd403b82fe052c198831b007620244bb948f195a0f0c229800c80770fac057827d030605fc0ad829102ee184c1f680eb08e2114c18c94a91d3a07140df81a106ae1274948803b22ae04a430391fb00d64a9c9bf81e5012233a44098f39010a35ea01dc5fb01a611b49fc8f371c1a3a6401d8dbe87db0fac19880af04fa05fc0ad829102ee184c1f694a91d3a332c18c81bf06ae07341fa80d308da3f049bf43f5893a3a740e680af2952056c18c81c522ae181c8fd806b254e07944098e9686af17f41ab43ed88a6332c74e43eb82fe052c198831b2252188c11b827d08a603ac00383c3901225dc65b81c882ef0f0c057816d1cae0a4417a822f26ca0aec2c081770aee108c009923506620c6c18c827d01d6267c1f58809039225dc2518afa87d739640b18d44878702bc7f68291057645048b585810aee327c2c1928301fa0f0c03083e58c260f1a1e1d3e106b6041a01bc0371141000630982bd056e1d1c0008246840b081472043bb848e0f6c23443b98bee174496543b1975e393c1308d72875b4124732439f9ca6058c6a0439b975e058c25d43959b9613ac6e3438b889e004a15dc0d7036a0aea08bd1d1022d0e0610a863086cb0b0c15b4363864222721a8c69507160c8c47b434f8522012440342d788b60b5a1a6c4cf16850cae05780cc864f0fe41fa8d9e85df45241b142798b320faa132cbaf1ca5093e177922104be05cc1328e57015e0cc411482f505de185c2568431049e485c8188013019a1a5413c81ab254a01fc260920909460f7c94b8543126e23a449a852f03e5093e114825f02e610c41328e57015e0cc417a82ef0c2e12b42cc80cd049e09e40d585dd24da13241684279828a30fa132c16d04bf0bbc8d9816b019e08a49a791410106453414c80af0d2a4a0c015823521c205a412f82650b6217749109307254a09e41c2854b2411097e0679221210209e4204858b04be365419d8d9c85df08a40e942d19c0a0a8c7b242cb9d6a1cc475c428f92c624243aa88f485030bfc5bc4117948e133451e4037915a0a044588117051e01fc193889f06561f241778351006e0b2c45740378f92178428182d10a5e53fc01b42ef913e01fc08b801905de22bc2f089a10eb6128488d88a286570c9c44f807f051e045c00c836121e214bc8a488af19d61fe42aa873f094240d488d93db11450c9e140811d11610bbe14088b10597191485e428f850222c408b807f099e047444f4281822e0a04268807e850322b408b9149115e33ac140809f2072227a140c7c9229222bc2f088ad1a122d7a106c7a707d9045e08b88a48257250c04388a4822f0c448a489448033131c00c82811289006608b812b00320c444584117841a045c16f807d0af6018419882ee841b1f4400cc019098e115a00cc4c7115e04ac4b1811705be01fc03e801912be24e41398ceb24c2246c23b93da82570a3c106807f02560c9c195889f013e163416587c88657496c4564327862204aa165c5e10702121a147c12b05030c44452420d9136021c479412b898e22bc043895e822f131c1a240cd841a237c06684c7022d033606688cf11aa04ac47088d1290e23743888775012d083609588e111aa033410688ce83ab235406688cf025623840ea88df041b496c46e41d58256238419380cd119e2354827876f206a521c00940cd91aa04ac470807f09a2))) (q (q (ReplayFast.packedGroup 6 0x138406d81dd0c5e1dbc0a2d03505f2122a09ec00107a2131c40640fd8002138c1e88f17016a0cac057804b0bba03f4099c497093e0494894934b11860ccc2fe81fc81fb000478b84e3016a012c1b980fd238612d430982a50666316c9528cf281fb0dcc1bb84e31e2e02d402580010b2e184c092812326960cb415283330822065495292270176094205acf1701fa02d2081c0a11f1a0954129820f25d903f60259217052e0a641148001015e165c26584e10082102c07e82f3020610642038f8d05c1040e2ee849f0312107c7c683d3060903f614b829902b608e416e830506ee05f41e9841e816b012c8948297053200041958133016a200407e8103172617f42fc886d21c208d429585b681fb012c11485dd0b2e04f417980fd084a0d241bd85b7081504f6025829705321774174818b031a126c11a8f8d139102d60259129000202d41954133809644a4000832b09c602d61e880b5024f489c12740b59b960a9c1518e7f1d5617f410887432385028e17c88fe81030eec0a8404b9e2e184c27c8001015e02044a18001015e0cac30983c70876251c306809711d61dc419282cf0be20a2436182f912b20b1c47f893f03ae01d4648804a8103000419580af0c26020406d83c705f2242c03a938f0386012e0ad804a8103000419580af00fe020446181b300fe157417c88e28103453400688b700eb08a417a405d85f2241a028c07f128600144b040018c260134016800107820efc0af402d9cae056c18c4001a2521914000802d02aa2d0456a8b2f16122d748a483f2809b00a4010815e805b000403f91290c8a2b5c199802d02a6049a016c4e32252485c2cb8613005a45bc263804d0c0e176c15e81c705ce028c21b93e927b9013690b86132252131c9eb85fd04360174050804d244e32ea016d3d7207e138c2fc8050800344a490b85970c260004271802d0bf617e4643903f27ae014602e80b5078a08ac9e5830100ea0522016d1290c8a000419986750c26462c09393d7005a181c25885db022a014424088bd197500b6894864500020ccc33a85fd05b20b6c02e80b5005a10d47c6402da25217f4271861305960284841804c8003452489480010bf617f490b8613005a0f6c0a280a3058500b689480010c26086c09e85fb05b60b642fe802d009a44a432282330cea0ccc0f38225276a489c67e8d4d1be63de47b98f0f1fbe14ec6948133073a48ba026d06b049a095c2b44001a42e165c309804d1a72488c1ed84c70aae0454040860703de4e8c0004081a42e131c3098d390aae04541ed92230b2e4a840408001a0d60002026d1290c8a0ccc01691290c8a485c30984c70cea013408a8df302ca05846a688bd1cc1052682e854d038e4e9a0a2c3df01420ecc1b8815e827b0a4c3db40c78ef23bac65d404d8c2613dc2ab821b1a72193a016d1290c8a485c263804d0996030c215842f085a00b409e9217098e44a430994b106da419c2ab402da42e131c4168b03160e2c4c567843f0b3e0c942f893e715f61ca465691310ee612a4388873d1ffa12f42b18551058209c4133840128b2472c01686788187485c8948645098e030c5a780c7161d030e90b91290c8a131c17e8943028a2582026c04d2252191490b84c7018613844a18961120e051648c89290642308c7d040c3a252485c263864501860bf45a780c7963e2ccc57c85f115b5030e17e8b0e809b44a432292170c2610ac217842d028a2c1c58988f9018620bc41684c7018e2c0c5678b0b087e0c942f885e70b0a00143948afb226201c40a6871109521c84143828d097a176402681af0c9a14f465a4145885644a432292170c26131c063813d85fa244448e890d11ca337448a40c78a4a0db4063855680cf3eec033413b827e4c049e68cf2818324dc060893a821f04f43b0410985f2242a00dc01b05820c8c56741079eee0c9c6d083fd1ed5041614581db0b52156a062c3b104c9030e1588b088183021c45140bd861e0c2406640b98256251a05bc105125102ce0a28604815309f41f0403d8be600f201ad181006902761998675197502061d780d70039014e0b88c1b02ea15f4008871480a34a9498384e3009e0d4c02881710021014695284e3260e013c05481ed06a6114c27b805121aa488493980b3062a0a4433a833300a602040b28490810314246a04053a44217f411b875880a3138c1a9845309ee01448e180b306c9013e60d93a323860aea008c66f06ee138c249812309fa05a400880bb0352013a028c66f06fa0ddc27192a5260e02bc1a980512456014c0bb914909ee0ccc33a80630102181c15b82bd0a9a17741498295241e126408381230175020684080cf02ca354c6a684eb1a9d018e6fa8df309d637e2029c4c90c8e114c2218ec1199e13ec375405189c6453c98380af06a60474690860506060f6410d80cf0eb1013e211857721ad007ea098d8c8017002c0df801f018a013c1229334809f007c00581bf0102031404e8053017231d473f933504660924120804f1d560a8419582b5052606747f7833f1d1a470405b869f07e210443718ec9241a0daa027c1c50017007c005856718ea15dc0848d83017a3a74027826b1d19002e0318233009e3a3400f809d1dce014c02880b918ea08f474e80bd1b06020432f80b707ae0f2c0d18ec907e23b0c17883411cfe0d5400585010dbe) (ReplayFast.packedGroup 6 0x8a42cb9141229a075414380f30bd60174586882509ea244404d894080bb00140008f172252007403f8041009645240068695228207542f5914d050e002c0a5843d0946251c47b860f059e0ee465985fd1981012e00e8f1706a1010649d8937047607fa00ec00100ca02bc00280b50522012c9da90670702010400e8437253d012e00580052252184c14883570452201c0138edb242e165c1b7913b0536020c07a83c7034200ac01883471b961ccc006404180160014894861305220d5c11488072282060c1c0900902fe0212013c005045244a40058f170002165c30984cb081206ac4cf806522820a447be8177089a045c0c18357047e09c42d18585004e16fc21481cd083e0e04185900928d5009e0008f1700ca045c894844d04e206ac00284090c260a441ab91410636132c0bb800b02b2267c114814b0b2e1cfc3a4869d0db20cf4166915724b203e40e381c102ce010404983e304a6039c06c8282800b44a478b800100ca001426581ab05fa012a002cf170cea000400580650296009c00282fd165a2c8c656914916290016002805d2292101202ec005004e3c5c33a800100ca0bf48a88b36800b002c0a5800100ca11040138f170cea0014197800b029611040008065000a4b2c013805d05fa0b0202ed0530e2e1c4c8348001001601940a58f170e6a43cc44140278002002c032814b1e2e002434a8a2d004e01742208005259616bc47b405d928e03fc475402792162c3447f400b801601740579129254a4c1c2cb8613244e44ec01382db0bf6420405d916f019215b41268f890ad200c4644915c804f002c02e80af0b2e489c89d8071254a3c5c00086130cea0ccc0f38715004e435491080c903d1009e005805d015e009c15b82951e2e01c4199867522520db42cb92272276000403292a5260e184c303854d00be13a44cf80c700c605847324027801601740579227242e4c1c2cb92fb036a094c12681cb098e19fc90d802705dd01d601883c680bb0004038800b00ba0cac90b84c70b2e489c89d9129254a4c1c78b86130666079c03a811505b617ec84087e10176035c0648cf303a641ac2b684e90cfe149c62940758c2613da02ec05d00e3002c400812680bb000478b80650d2a28b4051810905f2238c14e855d229206ca005cf1700ba0ccc06180ef00fe01c478b8001053a102400584e90d2a46243b886c3045201d4009835d050e33c42f5833912822e6c47540719e2e000400584e900ba03bc061829d0b2e184c312808b098e0ef406d83330726070c03a8299082a17742a5802a8017030c14e800b00023c5c134400b80ba0c6c077807f1e2e0004061829d081202040058075050e01c43068cf10c5a004c3b7834b125e23ac251843d19ea2862038c00b00ea0a6491a9217045203f4077807f1e2e0004061829d081202042cb893b0716004c06d8103094645f401584c106b61ef2005c00101de002402e831b01fa01fc78b80c3053a10240408e491db6372c07084a3094e129400586d51f3e0be48ca890a8017002c17c8791120e4c3413a82d50679017607e80ef018602048d9805d032a01fc78b807111860b2a038c00100123c5c14e84090a7e043c7bd8df91ede11e423982f905520a7c47f80711215043e78b88c280bb46cc07780c300ba044c34a800100123c5c14e8409145a04242f7862d05f21dc436182c911c5042678b810880bb3c5c00084e9236603bc061829d0812165c309818f014e19cc34a821d145a017413893911ffa1dcc17c9189121503f62cb862501860a7430984c70fbd030e06180ef815e03bc72b80811e2e00042cb861301fa13a4087818f0836105c20986730cea089c2408205242e184c3d184c72962086c303855724fe4a9a087cf170002395c9458675090103f690b80810002064c945824700ca0f6c09440c3819a030c077ce571e2e0cca061c3d5018604549808081031e31449da9067104e181a061c0011cae00240408f170c26230c3f080c309d20ccc0c7841706fd030e78b8c5a8103020489485fd01de030c066921708c20452078cf170bde364a061cf17010203c489485fd0bf203bc2cb862508be1a5451692970c2611541e3829d0dee030c09e820f2411030e78b91290bfa030c078c38b01df00047dd89b50506020489485fd0c26176c08a80cd0b2e189414e8001136a44a42fc85fd01de0dbc91a903107be4d9a077cf1701870ccc628409586663aea040d1291e2e000430985fd0bf202bc90b83571cae131c2ee82950526176c01f810f0102091c10582bd012a092c05083df037a01940ce85b9089a3134061841518b502d60578c2b02ed012e2b081b1002e134c2678b22800303f40778f1702462e4c05a8001015e230c025832b0bba165c309813301e2181c1cc8fff0a8e48240fe87fb20ce15c2078c133009603c405a800119de184c15280fd19c61e847c341339e2e02d4199412381e23c5c05a8001015e012c07e84e10656177424d84b1094201fc27781450e3103c678b80b5000202bc46180ef0656012c2cb812502464a540c5934b01e2440c0fe40ef9e2e02d4000832b015e012c2ee83d101de04ca09ec33303f903be09e84530096470c25a83a301fa3c5c05a8001065602bc30982a5029a03bc1998cf2827b00040578f1701fa02d4195804b0b2e04949a5813d029a0c5c289414d9186)) (q (ReplayFast.packedGroup 6 0xd5c2ca86250002073c00f8005014a0f7c03593b90aae17ec8ab4005800209f400a801122920034005800528023a1c0e484a3291d007e0008011003a09f4117801921ba184c00580f505d606b42fd8c50803b00640088291000a00047f682f5100e00ea00ac01900220a4402d8077000a00041a7803a80170064008800b0009004600a864b0666004432580148023010400e8011004611c40138015254a000459893070c26114c09d802f02d64e043f1879901ea00ac03c86751e5a007c7118d8d1bc21c0461880aa805f005495293070082008c00884530276006467982db096a00ba020c00505fa012c00e8005002a4a940008b3100460124271802700823cb418781a48093008c0028001034e144200ec0230002007402481a7167a09cc4ce404980920074011800509ca138c265800112ee20240a7872905821c4402783e50876407458782731331013e00c8015003a05e40b792a50526079c00292a500022cc4062839b25f60cda024c01d0083008c2728674803b0044011801500320074064819b2102435409f802fa3860ada00ec01d002a0004325805f291d00760028015002206643f192a500022cc43258675291e25dc40481e704ba053c1604011802a4a94011812500320074008802f07ca11240f380211ad900be0088015254a320400c4011803a00543258005254a4c1c09c80bb0046009c3098171003200440b4817500022cc433a8522803b008c00a864b000a4a9498381390176009c3098171003200440b4817500022cc400e813b00a21f1c14982af0c0e4db433a83ad073e0e6c2554023805e0124011402f802a192c1994023804600543258005254a0004983802f133e01040278df900a64e040b28d5280a706642428c00809f00549529307071e04ea020c00500024cd4064816b25fa3002017c023002a192c0028065254a000459893070032014c0208f330786052c0cc8cf3266a04fc6004023802a192c013930709d2008c6d79221040d008e01180150c2613dc00a92a5260e04fc05d864b09d2009c1034023802a05d40bd864b02f205bc01392a500022cc49838613009e4d94067913d0b2a008c010908109b2079c33a867d005e016426381fa80b3001403280010392128c02e82fd163d00be7298e231bc23bfc6c68f2b1e5a3c8c01781f7105602fc02c405d80021ff425181c8809f005432584e9000a05ec0b78027254a00045988019009225b45fb941112f618748a4946b009616e408885fb04260af2024c0150c9619d2013c015254a4c1c3bc8019004e138c0274027802a4c1c3bc811d0852019402080270092017427886570cea1ca202ec00113220bec5694049804e00549838779023a0104032842916b213c2013c01500024c1c3bc811d008201942148027169e269c5968b3704e6162422080ad09e21564503404180ca00042b082fb0705005665380410c2622f403180410092165400a40498092159c3124049a2920ccc020806723f600047cd805d0092052c33a83c31d29019e0208613117a018e04e800480bf25dc26888088093001402087e30002184c07588bd00be012402e827d08d9017626380410032184c2ca871f117a03d43cc91e1034247ec980860700e601742b582ef241e3ffc15a85dd2386109427185328093165430980f500020a1402489e51d35017e000948e80bb34e49cf93b28093001400e904c8083010402440518c2609ec1f24049809200140009401266a06f4028809125b10146024806880970014000919e8093009c0248001134609c41604049861e0012013c2fd0009007630984b10bb500660578004802b184c0ab400b82ee05bc0bd916a800b002c00a80050002228c00a8001114a01fc00a8001006e006400a8001003a0d8c34b889d0e521c44a27889f0ee21b0c3b98ffd113617c43a785e70f920ab445581050d29007600a800111362bdc15580cc8033005400088b0802b452400a8001001a109a00ac015004e19140028001018200740a182fb120d00560258005004e000432280c1003201fc2ca8613017a0a443128077069e0aac4bb827d0092016c4b0817f02da162424e801508fa0f2448e840707c5012e0138613089e014200cc00101710016013864506a20012009c6f307fd00160138645000a00040099149016d004e8a8807e800b009c00284710002258445882730026452400c8f9b1fe23ad4000806680333cbc2fe8fbb21aa3142009c00111622584139807f000a128c496801903f1001692a801300fe001422085ef106601fc2518001003202da009c005000204aa002c07f000a251c009864503c2250a009c005128e004c020c00104f9004e31b8001114a02c434a4005800a002c199847100fe133400088b10d2a09b4020827d12c2110416f8013089e128c276842f0856012c0c5818d00ba364433b8e2680bb184c028c5fd0bb6045405e404b9e8e17f47dd90d5053501060008388804f000417140058002001400588b1003b0bec485400b800219141714005802601fc26684a320ea01fa000c0011e2e002c0a58005004e007403f86950082012c8a4800d094610f402880f100ba061c0c18063128e4b2c276870d085210ac37e805f1239018e58690cf1b1220943b8842912221bf402fcfb9083d017678b804b000a002c0a5801d000201fc0209149001a10f40288695004e) (q (ReplayFast.packedGroup 6 0x3340458093099e0b4201ad2e7006900f6321857726be006c0c0805b190608940e9803d01ca125a02dc6150d7e006c9af86430116010e229844309f21f1c258880f01da3fd423381f11e521f5c68383a5029100f62ee844b229a509200dc03d003651542b3811d032a1afc03787c6807b064c980803c806b00d4065906a807b04740ca92e7011e02b200dc11d032a064c04792e7251602b2003c01b28ea18f42da906f0086001c9da827d044a0e1402d923301aa00f406882331a76361476680bd026a0bfc0828b0480b7006ca3a800300b5010e00d94750c7a16d4283801b28ea010c02dc00100b5010e00d947504e202fc51b8587146a029c079403d819648ca00dc0c120de51d431e85b51f6a000c2508043003603f408183671ee200f4576410395c20c8c8b040fda946456c3014043a0de51d406080030002010a060c0c10c0a006ca3a863d0aee159c83786150e9a1f8408480f9000e096c23a40f98c02181410c93b5201209f461d905d03960952060c01b28ea18f42da906f26460e1c1c2922d0052182494693b50c35006ea3a863d0b6a41bc07c800300362924512912d0cca1cac81a93db147d006e00d947501f2000c31f84cb20de180429780fd0206030207ec42b040220f4332401b81fa51d407c80030c7a16d483786150232181400d87e1021338d47b840fd81f218f42da857701fa10ac084805e81fb51d407c80030c7a16d42bb863f099641bc07e810302130c347f689ea820744b42c387f90e821cfc80680a706bd03f6060805f01860edc896820081f318f42da906f14a628a4521803d231a170a079c7190699037e12f816f236503766fb81611cc5034e19681d2815b091c004407d82121b2a031c00100c5013610880d2809716240ec403781f22c3a000c0ad061a0c4418980cd0d2a000419880df1efa00dc02588eb127e548c3154037815a0c3418980cd01be00b47be831100020cc417f807d006e0bd40a5804d1276255c03f92cb2002450a026c0ad061a0c4c06680df005a0c4400082ff00fa00dc17a814b063633c406e402d809a00b206fc313015a0c34066831100020cc417f807d006e0bd40a5831b0d2a185c4528011116217c4a4094a10ede228c26184f9114100de18980ad06220c340668001066208a4116822f114a22c418c88a3290600da000c6951fda4a0c8b591410aee08bc0a588a500220c6419188a3161a22c4321816f000209f469540dd8e3a01fa056c3130011029e81a865129ee0ea2051c57b00c2022a036c5870b0a007200ac599227601b401540098012031c03f80a3002a02c434a8091023a024c055842b076e0bec17c80a7015a033400e916f0a4a14bc0f9809a813f43c42a1852f013d029e27985850b25002603f80a3002a029c048800d03c2037427280090006181430080ab059a0b64145831d0bee139c04986950b321684111827106f21b14003809b03ae4ed491985b10a4a22cc1ba83ef068649e206ec0f30029029e00a80f3014602ac051807f010a0054190828b014e17bc26a862d0ee21b0c3b98725001a024406e842b0126037c29780fd0136149400e8585023503f60f9869481bf180c8b782cd003a27640eb934301361f5434a40dd8bde1354190862d0ee61c9406e86010a5e098c2a740dd89424e0a053c0a30156028c04280150012024404b87731ffa03743028695066609c407e8391000e052c0539227091903760518085002a0c8414580090122167c14e82cd02421c0c1998cc71bf60abc27c821a81470bfc00a409f8402026a00ac07f002a027c08e890a802b23e405189070b0e10ac00a88fb262e037c3b24015813e242c48380a311f223fc00a85e50bc203344818fab0019005600a85a6813f028c4838587013e23e481c88fe813f044405188ff120e0374481859106c20bb404f83b522aa17b406685e50205037605184d10bc203745af4111814623ec06e8328821f0a54149819d068604c201ac03520d504269c08758820b0cc48a080ae809b185c026410389a22d7a07bc29501ed035606a92328097012c4a340ff912e4502025c3130095035e07f846125fa033c06b846307cd03fe7dd92fc816b49b4045402586260bf405a40218042009415c4087810e02b2000c001030903f6000828e81f3000414040f380021f32078c001025d03be000839681d7000441440e780023f42070c0011ba9036e000950c81b30004a6b40c78002191a062c00115dd030e0008a448183000452a40bf800228ea05ec00116c502e60008a8a816f00045e940b580022caa058c001128902b600088ae8157000447a40a5800224e2051c00112110276000892a813700044ad40938002246a048c00112bd022e00084c8810b00044b140818002282203cc00115c501ce0008b0080e3000459f406980022dc2033c0011499018e0008b7680bf0004515405d8002296a02dc001176101660008afc80a700045bc405180022f92027c0011699012e0008bc6809300045e1404380022f7a020c00114d100ee0008ab0805f00044c54027800225d2011c0011359007e00089e2803b00044aa401980022d1200ad4ad0eca1c943788587099e10ac93282590b9a2132008c001132a0c4c44d400d80020d12005c0011cae061418980058002191c0214001802200741168011003a08bc00c91490a32184c14886a921ba) (ReplayFast.packedGroup 6 0x2400f800b000e000c00086170022322c16b821a8003000c00380f1055e0504026800b001a001406385fb0c2a45bc10d822112ca0bf400086a300310016001800701e20abc0058c7b078e038477240038016000c06380051d5e0cd404a4005800e000c06382b3001602bc002925921c20a740638e1b1d5e1a94748812d03ee00cc36686c901c61a2408f8001066a0314586807280070044078800700260054303829d0c2a002c08e836900064a8410b801b003a005c0068c832012419c643842b0466003c685855708b611943dd80211c863a2404c8e7b1d9e05fc6878ba08043058c698401d8036004400380130016139401586332516063c38285990019006e00380150c0e000c10b92ec800700440038013002a181c005800300360074006811d25ce00440788615006a3554321888b030634d200ec18d18a1006e08e8615002203a4085930100d634e402a80f10c2a4b9c006824d0ada015c25b40158c2a01ec2ed40138c2a181401185da8007000c00983690c2a00440058017085600540138190802b001c00580130006047430a801101e203a49459301026e341c02187c71aaa0e947758f38801f065c00d928a8007002c27280030c0a00ac628400b800e04fc7f89307254a02bc0cd80bb0192003c00586150022155c00a800d0c2a04fc0cd80c9260e4a9405d8ff110c241ac6aa80310c8605bc01d401582da004c430803b00623552005c00b001f001c09f9307254a02ec7f8804d049a004a005c007027e031c30280d70962155c0458d02800f001c00781510116091c1ef931d015e002c0068021005a01140fa400b8022002a007c007015e003c0088291018e3b94244808b05ee01942bd806108aa201c692400f801a001c661801d117a0054014808b00f6047407a815d01121e641968599001e1c7c2d880f920ce203c31a81ea802b031c39d400f801a001c6618026800f001c007816d02de4c1c01280c701ce18540088014804b001c007816d015e01f43ac9141019e020c3cc908104dd00563218779117a43da003c00f02da25bc0b4816b02de02bc045845300ca4a9400a9141004a001c0638615244e009a003d2a5260e001c02780db017613542574015801a004400280c71996079c017400f802602bc00792a5260e008400a82b705b6420484180bb0192074c01d857f00e9005601092a5260e0a5401f801503724e8c1214015852a1dfc08783591f1a4bb400a400f815e022c00780cf006e004c8408021056e0af40e381cb0bae033c840817302f6004c98392210c0a470c30380c70c6a153408e803d17e100de00780cf01ba420419a8202801f02bc007916b001a4c1c365836d01ce1de413c400f82f61b2c9838cf9018e005c08e8779001d00a600880f10042022c03d8599005200b412380370e0900b604580b5014200c2014c599011601ec00880f10c2a4c1c0b7817b02f205d408e8779000e3e340248633006200fc05a8040804f03d43cc88bd01a500860148020803b054445e904c8013007c000802d0012004401382e304521a5430b8085012e09c43b987250b32007404d8fd903a2024c03683ab00fd00760048011010a025c3b886c30156009c17186950faa2e6c00e8f7d019900b6000802d001202c4042807f09a2009c04380970ede40d401c809d0116513c7ca84e3012500e630b844307b23b046d684b10af6219c1e68be10f424ab401c86eb08fe434c28f9106804f009c00440458006031a020c3e901f60f8a01dc56d1f1100be7908f8304c236c2016c011001100ae31b80c6804f0044063402380f61812009c0130046031c01380a90009009e05482c080470b7c006401380220032002c4b30026008c00280268047450402240058966004411980048027000402280130636007c04092710ede40d40118e570296030c0168065259602fa011c0110009004e008800100b9004619880112506185c2bd8fed22d6450407a80470ade15dc046802b068e028c1068ff2802302bc34a801104fa004c19891b28027004413e82290026201c00980510c66004413e8159052e08d2009c011023a0cc4913906704fa537c00d83068023007c138800106620474028801f06d2004c2fe800300ee314406f801f002210ac01140118022008e01183090171004600f802f0f422f8421c8f2d19460c8c062804b002100be01d802f00820c24008402f8646326c79182cf005e012e10f804a8077031453c803a80270da4198811d003e168c30b805306463cbc02c8093016210ac26783b71e5a3ccc69c84e5014a128c04e809f0ec201b4711945308f6004a02cc0af0af63a5498387791e5a13ac7998f3102de0b4c0454053823a01e405580c5020a133c080801080a30cc4003404f828e02ca024c44701ed010e2ea827a807b00fc92f88b2803f000400f4037830e18cc003401f816e00f40248091003e014406382fd009e02bc02c94f5064a1dd459a865709e2001421480ff18562faa00fc01f006d00f6024803d00a6133c05b403d823a0364028401f81220414187801e806f013c17e8090803718fc01e935f0c8600d485085f90bfa006c35f800118a2089432780eb008645048b7805b01de019c01b806303c6017a033c107066a0fda02dc06900ce01c418f8106808718fc30a85fd0d7e4d7c3218043021a02bc0c080010162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31536 : (runProg 6 (evenMask 217) (s31536,get4 s31536 0) p31536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h79 h87 h91 h96 h102 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31536 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4279,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),(R (R Z5211 u87 87) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2001,Z6010,Z2001,Z2001⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7162 u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4672 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5363,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2212,Z6370,Z2212,Z2212⟩,⟨Z3413,(R Z7409 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z464,(R (R Z4819 u78 78) u112 112),Z464,Z464⟩,⟨(R u30 Z1507 30),(R Z5508 u91 91),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2576,(R (R Z6698 u46 46) u64 64),Z2576,Z2576⟩,⟨Z3725,Z7572,Z3725,Z3725⟩⟩,⟨⟨(R u79 Z744 79),Z5079,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R (R Z5761 u109 109) u112 112),Z1814,Z1814⟩,⟨(R u117 Z2751 117),(R Z6941 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R (R Z3984 u78 78) u87 87),(R (R Z7793 u46 46) u64 64),(R (R Z3984 u78 78) u87 87),(R (R Z3984 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4352 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1036 53),(R Z5259 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2026,Z6094,Z2026,Z2026⟩,⟨(R (R Z3206 u94 94) u122 122),(R Z7226 u64 64),(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4758 u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨(R u30 Z1299 30),Z5385,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2242,Z6466,Z2242,Z2242⟩,⟨Z3489,(R (R Z7433 u16 16) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z523,(R (R Z4860 u78 78) u109 109),Z523,Z523⟩,⟨(R u32 Z1557 32),Z5550,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2649,(R Z6764 u16 16),Z2649,Z2649⟩,⟨Z3775,(R Z7631 u64 64),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z840 65),Z5110,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),(R Z5795 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),Z7003,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4398,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R (R Z5287 u87 87) u109 109),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z6202,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3261,(R Z7298 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4777 u78 78) u87 87) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1347,Z5406,Z1347,Z1347⟩,⟨(R Z2319 u46 46),Z6581,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3566,(R (R Z7464 u16 16) u46 46),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4878 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),(R Z5571 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2692 u60 60),Z6820,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3828,Z7673,Z3828,Z3828⟩⟩,⟨⟨Z895,Z5159,Z895,Z895⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5828 u109 109) u120 120),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R Z2884 u64 64),(R Z7071 u16 16),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z4136⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4546,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R Z5317 u91 91),Z1146,Z1146⟩,⟨Z2175,(R Z6298 u16 16),Z2175,Z2175⟩,⟨Z3353,Z7364,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R Z4798 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1450 30),(R (R Z5460 u91 91) u120 120),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2444,Z6646,Z2444,Z2444⟩,⟨Z3641,(R (R Z7483 u16 16) u46 46),Z3641,Z3641⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4900 u78 78) u120 120),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u102 Z1755 102),(R Z5721 u120 120),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u53 Z2734 53),(R Z6882 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3875,Z7720,Z3875,Z3875⟩⟩,⟨⟨Z941,Z5186,Z941,Z941⟩,⟨(R u102 Z1969 102),(R Z5865 u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2951 57),Z7109,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4209 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5220 u87 87) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2010,Z6030,Z2010,Z2010⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7171 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u65 Z212 65),Z4706,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1239 57),(R Z5369 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,Z6394,Z2219,Z2219⟩,⟨Z3422,(R Z7417 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R Z487 u78 78),(R Z4824 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5535 u112 112),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2585,(R Z6710 u64 64),Z2585,Z2585⟩,⟨Z3733,(R Z7577 u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z748 79),(R Z5084 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1818,(R Z5766 u109 109),Z1818,Z1818⟩,⟨(R u53 Z2757 53),(R Z6967 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R Z3988 u78 78),Z7824,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4366 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z5264 u87 87) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R Z3232 u64 64),(R Z7237 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4762 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u30 Z1307 30),(R (R Z5390 u109 109) u112 112),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2255,(R Z6478 u46 46),Z2255,Z2255⟩,⟨Z3498,(R (R Z7440 u16 16) u46 46),Z3498,Z3498⟩⟩,⟨⟨Z546,(R (R Z4864 u78 78) u120 120),Z546,Z546⟩,⟨Z1564,(R Z5555 u120 120),Z1564,Z1564⟩,⟨Z2662,(R Z6780 u16 16),Z2662,Z2662⟩,⟨Z3784,Z7652,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z851 65),(R Z5141 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z5800 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z7008 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4406 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R (R Z5293 u87 87) u112 112),Z1118,Z1118⟩,⟨(R u121 Z2123 121),(R Z6218 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z7304 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4783 u78 78) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1364,(R Z5413 u120 120),Z1364,Z1364⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6602,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3581,(R Z7471 u16 16),Z3581,Z3581⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4883 u78 78) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),Z5579,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2706 124),Z6830,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3832,(R Z7681 u64 64),Z3832,Z3832⟩⟩,⟨⟨Z903,(R Z5166 u109 109),Z903,Z903⟩,⟨(R u102 Z1952 102),(R Z5841 u112 112),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u57 Z2920 57),(R (R Z7078 u16 16) u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4168⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4566,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1154,(R Z5325 u91 91),Z1154,Z1154⟩,⟨(R Z2185 u122 122),(R Z6318 u16 16),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3372,(R Z7384 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4804 u78 78) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,(R Z5476 u91 91),Z1485,Z1485⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6658 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3651,(R (R Z7487 u16 16) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z732 79),(R Z5062 u87 87),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1787,(R (R Z5728 u109 109) u120 120),Z1787,Z1787⟩,⟨(R u117 Z2738 117),(R Z6897 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3879,(R Z7731 u64 64),Z3879,Z3879⟩⟩,⟨⟨(R Z966 u87 87),(R Z5194 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u102 Z1973 102),Z5958,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u57 Z2955 57),(R Z7117 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4218 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z5226 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2016,Z6050,Z2016,Z2016⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7193 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z225,(R Z4720 u120 120),Z225,Z225⟩,⟨(R u121 Z1268 121),(R Z5374 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z6418,Z2226,Z2226⟩,⟨Z3428,(R (R Z7422 u16 16) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4851 u78 78) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5540,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2610 u122 122),Z6722,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3739,Z7600,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5094 u91 91) u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1828 4),Z5778,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6977,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,⟨(R Z3995 u78 78),(R Z7841 u64 64),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4380,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1070 u87 87),(R (R Z5273 u87 87) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2052 u38 38),(R Z6154 u46 46),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3237,(R Z7261 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R Z307 u15 15),(R Z4767 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1322,(R Z5395 u109 109),Z1322,Z1322⟩,⟨(R u124 Z2271 124),(R Z6492 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3505,(R Z7454 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4869 u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u79 Z1595 79),(R Z5561 u109 109),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2667,(R Z6787 u16 16),Z2667,Z2667⟩,⟨Z3792,(R Z7656 u46 46),Z3792,Z3792⟩⟩,⟨⟨Z877,(R Z5149 u109 109),Z877,Z877⟩,⟨(R u68 Z1864 68),(R Z5812 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z7035 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4420,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1125,(R Z5302 u87 87),Z1125,Z1125⟩,⟨Z2151,Z6246,Z2151,Z2151⟩,⟨Z3331,Z7323,Z3331,Z3331⟩⟩,⟨⟨(R u68 Z372 68),(R Z4789 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1399 32),(R Z5422 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2404,Z6618,Z2404,Z2404⟩,⟨Z3596,(R (R Z7475 u16 16) u46 46),Z3596,Z3596⟩⟩,⟨⟨Z618,(R (R Z4888 u78 78) u112 112),Z618,Z618⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R Z6852 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3839,(R Z7686 u64 64),Z3839,Z3839⟩⟩,⟨⟨Z914,(R (R Z5174 u112 112) u120 120),Z914,Z914⟩,⟨(R u102 Z1959 102),(R Z5846 u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u57 Z2929 57),Z7083,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4608 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1191 32),Z5331,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2189,(R (R Z6334 u16 16) u46 46),Z2189,Z2189⟩,⟨Z3378,(R (R Z7394 u46 46) u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4808 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6672 u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3684,Z7510,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z5066 u87 87) u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1793,(R Z5736 u112 112),Z1793,Z1793⟩,⟨(R u117 Z2742 117),Z6919,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3883,(R Z7781 u64 64),Z3883,Z3883⟩⟩,⟨⟨Z970,(R (R Z5200 u87 87) u109 109),Z970,Z970⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,⟨(R u57 Z3012 57),Z7126,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4238 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4334 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z5230 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2022,Z6070,Z2022,Z2022⟩,⟨Z3158,(R Z7200 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z251 u38 38),(R Z4752 u78 78),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u123 123),(R Z6446 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3445,(R Z7429 u16 16),Z3445,Z3445⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4855 u78 78) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u30 Z1520 30),(R Z5544 u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2634,Z6740,Z2634,Z2634⟩,⟨Z3759,Z7615,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z757 79),Z5104,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1836 4),Z5788,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6985,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩,⟨(R Z4010 u78 78),(R Z7852 u64 64),(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4392 u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u30 Z1090 30),(R (R Z5281 u87 87) u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z6174 u16 16),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3257,Z7280,Z3257,Z3257⟩⟩,⟨⟨Z334,(R (R Z4773 u78 78) u87 87),Z334,Z334⟩,⟨(R Z1338 u122 122),(R (R Z5399 u112 112) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2284 124),Z6526,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3539,(R Z7458 u16 16),Z3539,Z3539⟩⟩,⟨⟨(R u68 Z577 68),(R Z4874 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1611 32),(R Z5566 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2673,(R Z6791 u16 16),Z2673,Z2673⟩,⟨Z3806,Z7665,Z3806,Z3806⟩⟩,⟨⟨Z888,(R Z5153 u120 120),Z888,Z888⟩,⟨(R u53 Z1888 53),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2878,(R Z7064 u46 46),Z2878,Z2878⟩,(R Z4124 u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4532,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1132,(R (R Z5309 u87 87) u120 120),Z1132,Z1132⟩,⟨Z2166,Z6274,Z2166,Z2166⟩,⟨Z3339,Z7340,Z3339,Z3339⟩⟩,⟨⟨(R u68 Z379 68),(R Z4793 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1435 124),(R Z5426 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2412,Z6630,Z2412,Z2412⟩,⟨Z3619,(R (R Z7479 u16 16) u46 46),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4894 u78 78) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u102 Z1743 102),(R Z5717 u109 109),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u53 Z2728 53),Z6871,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3866,(R Z7701 u46 46),Z3866,Z3866⟩⟩,⟨⟨Z928,Z5181,Z928,Z928⟩,⟨(R u102 Z1964 102),Z5856,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u121 Z2942 121),(R Z7091 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4194 u87 87) u91 91)⟩⟩,⟨⟨⟨Z175,(R (R Z4636 u109 109) u120 120),Z175,Z175⟩,⟨Z1205,Z5335,Z1205,Z1205⟩,⟨Z2197,(R (R Z6346 u16 16) u64 64),Z2197,Z2197⟩,⟨Z3385,(R Z7402 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z4815 u78 78),Z440,Z440⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5499 u91 91) u120 120),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6682,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3696,Z7520,Z3696,Z3696⟩⟩,⟨⟨(R u79 Z740 79),(R Z5073 u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1803,(R Z5748 u120 120),Z1803,Z1803⟩,⟨(R u117 Z2747 117),(R Z6933 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨(R Z3977 u78 78),Z7785,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5204 u87 87) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1986,Z5994,Z1986,Z1986⟩,⟨(R u124 Z3095 124),Z7142,(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R Z4250 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4288 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R (R Z5212 u87 87) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,(R Z6014 u46 46),Z2007,Z2007⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7164,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z206 65),Z4686,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5364,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2215,Z6374,Z2215,Z2215⟩,⟨Z3415,(R (R Z7410 u16 16) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z466,(R Z4820 u78 78),Z466,Z466⟩,⟨(R u30 Z1508 30),Z5532,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2581,(R (R Z6700 u46 46) u64 64),Z2581,Z2581⟩,⟨Z3727,(R Z7574 u46 46),Z3727,Z3727⟩⟩,⟨⟨(R u79 Z745 79),(R Z5080 u109 109),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,(R Z5762 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2752 117),(R Z6943 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3985 u78 78),(R Z7795 u64 64),(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4356 u91 91) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R (R Z5260 u87 87) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2027,(R Z6098 u64 64),Z2027,Z2027⟩,⟨(R (R Z3207 u94 94) u122 122),Z7229,(R (R Z3207 u94 94) u122 122),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4759 u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨(R u30 Z1300 30),(R Z5386 u120 120),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2243,Z6469,Z2243,Z2243⟩,⟨Z3491,(R Z7435 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4861 u78 78) u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1558 32),(R Z5551 u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2658,(R Z6775 u46 46),Z2658,Z2658⟩,⟨Z3776,Z7634,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z843 65),(R Z5111 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),(R Z5796 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2810 53),Z7004,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4400,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6206,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3263 u123 123),(R Z7301 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4778 u78 78) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1349,(R Z5408 u120 120),Z1349,Z1349⟩,⟨(R Z2320 u46 46),(R Z6586 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3575,(R Z7465 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z5572,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2694 124),(R Z6825 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3829,Z7676,Z3829,Z3829⟩⟩,⟨⟨Z897,(R Z5161 u120 120),Z897,Z897⟩,⟨(R u117 Z1909 117),(R (R Z5833 u109 109) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2885 u64 64),(R Z7073 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4148⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4548,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1150,(R Z5318 u91 91),Z1150,Z1150⟩,⟨Z2177,(R Z6302 u16 16),Z2177,Z2177⟩,⟨Z3355,(R Z7366 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4799 u78 78) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R Z5462 u91 91),Z1464,Z1464⟩,⟨(R u79 Z2445 79),(R Z6650 u64 64),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3642,(R (R Z7484 u16 16) u46 46),Z3642,Z3642⟩⟩,⟨⟨(R u30 Z660 30),(R Z4903 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1762,Z5723,Z1762,Z1762⟩,⟨(R u53 Z2735 53),(R Z6883 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3876,Z7724,Z3876,Z3876⟩⟩,⟨⟨Z942,(R Z5188 u120 120),Z942,Z942⟩,⟨(R u102 Z1970 102),Z5868,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u57 Z2952 57),Z7112,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4210 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4296,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R (R Z5221 u87 87) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2012,Z6034,Z2012,Z2012⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4708,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),Z5371,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2220,(R Z6398 u64 64),Z2220,Z2220⟩,⟨Z3424,(R Z7418 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R Z488 u78 78),(R Z4825 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5536,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2602,(R Z6716 u16 16),Z2602,Z2602⟩,⟨Z3735,Z7582,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z750 79),Z5086,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1822 4),(R Z5767 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),(R Z6970 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R (R Z3990 u78 78) u91 91),(R Z7831 u64 64),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4368 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R Z5266 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2038,Z6126,Z2038,Z2038⟩,⟨(R Z3233 u64 64),Z7242,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4763 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1312,(R Z5391 u109 109),Z1312,Z1312⟩,⟨Z2264,Z6482,Z2264,Z2264⟩,⟨Z3500,(R Z7441 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u4 Z548 4),(R Z4866 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1566,Z5557,Z1566,Z1566⟩,⟨(R Z2663 u123 123),(R Z6781 u16 16),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3786,Z7653,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z854 65),Z5142,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z5801 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7021 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4408 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1121,Z1121⟩,⟨(R u121 Z2125 121),Z6222,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z7305 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4784 u78 78) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1367,(R Z5414 u120 120),Z1367,Z1367⟩,⟨Z2401,Z6606,Z2401,Z2401⟩,⟨Z3585,(R Z7472 u16 16),Z3585,Z3585⟩⟩,⟨⟨Z599,(R (R Z4884 u78 78) u112 112),Z599,Z599⟩,⟨(R u65 Z1700 65),Z5580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u124 Z2707 124),(R Z6835 u46 46),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3833,(R Z7682 u46 46),Z3833,Z3833⟩⟩,⟨⟨Z908,(R (R Z5168 u109 109) u120 120),Z908,Z908⟩,⟨(R u102 Z1954 102),(R Z5842 u112 112),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2921 57),(R Z7079 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4582,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z5326 u91 91),Z1182,Z1182⟩,⟨(R Z2186 u122 122),(R Z6322 u16 16),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3373,Z7385,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1487,Z1487⟩,⟨Z2459,Z6662,Z2459,Z2459⟩,⟨Z3680,(R (R Z7488 u16 16) u64 64),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z733 79),(R Z5063 u87 87),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1788,(R Z5731 u109 109),Z1788,Z1788⟩,⟨(R u117 Z2739 117),Z6904,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3880,Z7776,Z3880,Z3880⟩⟩,⟨⟨(R Z967 u91 91),(R Z5197 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u102 Z1974 102),Z5962,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u57 Z2956 57),Z7119,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4220 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4307,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R Z5227 u87 87) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2018,Z6054,Z2018,Z2018⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7196 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z228,Z4730,Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z5375 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨Z3430,(R Z7423 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z493,(R (R Z4852 u78 78) u112 112),Z493,Z493⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5541,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R Z2611 u122 122),(R Z6727 u46 46),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3741,(R Z7601 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u79 Z754 79),(R Z5096 u91 91),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1831 4),(R Z5779 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),(R Z6978 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R Z3996 u78 78),(R Z7847 u64 64),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4382,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R Z5276 u87 87),Z1076,Z1076⟩,⟨(R Z2053 u38 38),Z6158,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3245,Z7262,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4768 u78 78) u87 87),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1328,(R Z5396 u109 109),Z1328,Z1328⟩,⟨(R u124 Z2276 124),Z6497,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3528,(R Z7455 u16 16),Z3528,Z3528⟩⟩,⟨⟨(R u4 Z561 4),(R Z4870 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z5562 u109 109) u120 120),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2669,(R Z6788 u16 16),Z2669,Z2669⟩,⟨Z3794,Z7657,Z3794,Z3794⟩⟩,⟨⟨Z882,(R Z5150 u112 112),Z882,Z882⟩,⟨Z1865,(R Z5813 u120 120),Z1865,Z1865⟩,⟨(R u117 Z2844 117),(R Z7038 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4046 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4520,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1126 u94 94),(R (R Z5303 u87 87) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u46 46),Z6262,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3333,Z7334,Z3333,Z3333⟩⟩,⟨⟨(R u68 Z373 68),(R Z4790 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1400 32),(R (R Z5423 u91 91) u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,⟨Z3613,(R Z7476 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z619,(R (R Z4890 u78 78) u120 120),Z619,Z619⟩,⟨(R Z1734 u38 38),(R Z5709 u109 109),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u53 Z2725 53),Z6853,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3840,(R Z7687 u64 64),Z3840,Z3840⟩⟩,⟨⟨Z915,(R Z5176 u112 112),Z915,Z915⟩,⟨(R u102 Z1961 102),(R (R Z5848 u112 112) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2939 121),Z7086,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4616,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1197 32),(R Z5332 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2191,(R Z6338 u16 16),Z2191,Z2191⟩,⟨Z3380,(R Z7396 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u94 94),(R (R Z5492 u91 91) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6674 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3686,(R Z7511 u64 64),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z737 79),(R Z5067 u87 87),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1796,(R Z5737 u112 112),Z1796,Z1796⟩,⟨(R u117 Z2743 117),Z6920,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3884,Z7782,Z3884,Z3884⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5201 u87 87) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1981,Z5978,Z1981,Z1981⟩,⟨(R u57 Z3013 57),Z7139,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R Z4240 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4336 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z5231 u87 87) u120 120),Z1018,Z1018⟩,⟨Z2023,Z6074,Z2023,Z2023⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7201 u16 16) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z253 u38 38),(R (R Z4753 u78 78) u91 91),(R Z253 u38 38),(R Z253 u38 38)⟩,⟨(R Z1282 u91 91),Z5381,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2239 u123 123),Z6457,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3446,(R (R Z7430 u16 16) u46 46),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u15 15),(R Z4857 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨Z2635,Z6746,Z2635,Z2635⟩,⟨Z3761,(R Z7617 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5105,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u4 Z1837 4),(R (R Z5789 u109 109) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z6986,Z2806,Z2806⟩,(R Z4011 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4393 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u30 Z1093 30),(R Z5283 u87 87),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2083,Z6178,Z2083,Z2083⟩,⟨(R Z3258 u123 123),(R Z7282 u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4774 u78 78) u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5401 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2290 u112 112),Z6570,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3540,(R (R Z7460 u16 16) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z580 68),(R Z4875 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5567 u112 112),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2678,(R (R Z6792 u16 16) u64 64),Z2678,Z2678⟩,⟨Z3823,(R Z7666 u64 64),Z3823,Z3823⟩⟩,⟨⟨Z890,Z5156,Z890,Z890⟩,⟨(R u53 Z1891 53),(R (R Z5821 u109 109) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2880 u64 64),Z7066,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4536,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1134,(R Z5312 u87 87),Z1134,Z1134⟩,⟨Z2169,Z6282,Z2169,Z2169⟩,⟨Z3341,(R Z7342 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z384,(R Z4794 u78 78),Z384,Z384⟩,⟨(R u124 Z1436 124),(R (R Z5427 u91 91) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2413,Z6634,Z2413,Z2413⟩,⟨Z3620,(R Z7480 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z639 79),(R Z4896 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u102 Z1744 102),(R Z5718 u112 112),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u53 Z2729 53),(R Z6873 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3868,Z7702,Z3868,Z3868⟩⟩,⟨⟨Z935,Z5182,Z935,Z935⟩,⟨(R u102 Z1965 102),(R Z5858 u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2943 121),Z7093,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4644 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5336 u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2198,(R (R Z6348 u16 16) u64 64),Z2198,Z2198⟩,⟨Z3386,(R Z7405 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z4816 u78 78),Z459,Z459⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5502 u91 91),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6688 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3710,(R Z7565 u64 64),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z741 79),Z5074,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1805,Z5755,Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R Z6934 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z3978 u78 78),Z7788,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩,⟨⟨(R u4 Z982 4),(R Z5206 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1992,Z5998,Z1992,Z1992⟩,⟨(R u124 Z3096 124),(R Z7144 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4252 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4290,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z5216 u87 87) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2008,Z6018,Z2008,Z2008⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7167 u46 46),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4696 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5365 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2216,(R Z6386 u46 46),Z2216,Z2216⟩,⟨Z3417,(R Z7411 u16 16),Z3417,Z3417⟩⟩,⟨⟨Z476,(R Z4821 u78 78),Z476,Z476⟩,⟨(R u30 Z1509 30),Z5533,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2582,Z6702,Z2582,Z2582⟩,⟨Z3729,Z7575,Z3729,Z3729⟩⟩,⟨⟨(R u79 Z746 79),(R Z5081 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1816,(R Z5763 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2754 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R Z3986 u78 78),Z7820,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4362 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1039 53),(R (R Z5261 u87 87) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2028,(R Z6110 u16 16),Z2028,Z2028⟩,⟨(R (R Z3209 u94 94) u122 122),Z7232,(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4760 u78 78) u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1302,Z5388,Z1302,Z1302⟩,⟨Z2247,Z6470,Z2247,Z2247⟩,⟨Z3493,(R Z7438 u16 16),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z532 79),(R Z4862 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1560 32),(R Z5552 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2660 u123 123),Z6777,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3778,Z7641,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z845 65),Z5113,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),(R Z5797 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z7005 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4402,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1114,(R (R Z5290 u87 87) u109 109),Z1114,Z1114⟩,⟨(R u121 Z2117 121),Z6210,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 Z3291 124),(R Z7302 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4780 u78 78) u87 87) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1358,Z5410,Z1358,Z1358⟩,⟨Z2321,(R Z6588 u46 46),Z2321,Z2321⟩,⟨Z3577,(R Z7466 u16 16),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4881 u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),Z5575,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2700 124),Z6826,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3830,(R Z7677 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z899,Z5164,Z899,Z899⟩,⟨(R u117 Z1913 117),(R (R Z5834 u109 109) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),(R Z7076 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4156⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4552,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1151,(R (R Z5320 u91 91) u112 112),Z1151,Z1151⟩,⟨Z2180,(R Z6306 u16 16),Z2180,Z2180⟩,⟨Z3357,Z7367,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4802 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1473,(R (R Z5465 u91 91) u109 109),Z1473,Z1473⟩,⟨(R u79 Z2446 79),(R Z6652 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3644,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u30 Z669 30),(R Z5057 u87 87),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1765,Z5724,Z1765,Z1765⟩,⟨(R u53 Z2736 53),Z6888,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3877,(R Z7727 u46 46),Z3877,Z3877⟩⟩,⟨⟨Z947,(R Z5189 u120 120),Z947,Z947⟩,⟨(R u102 Z1971 102),(R Z5871 u120 120),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u57 Z2953 57),(R Z7114 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4211 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4298 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z5224 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2013,Z6038,Z2013,Z2013⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7190 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4714 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1250 57),Z5372,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2222,Z6406,Z2222,Z2222⟩,⟨Z3425,(R Z7420 u16 16),Z3425,Z3425⟩⟩,⟨⟨Z490,(R Z4849 u78 78),Z490,Z490⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5537,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2607 u122 122),Z6718,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3737,Z7586,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z751 79),Z5087,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1825 4),(R (R Z5770 u112 112) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),Z6973,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨(R (R Z3992 u78 78) u91 91),Z7834,(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4377,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5267 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,Z6138,Z2047,Z2047⟩,⟨(R Z3234 u64 64),Z7259,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4764 u78 78) u120 120),Z304,Z304⟩,⟨Z1316,(R Z5392 u109 109),Z1316,Z1316⟩,⟨(R Z2266 u60 60),Z6486,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3501,(R Z7442 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u4 Z554 4),(R Z4867 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1568,Z5558,Z1568,Z1568⟩,⟨(R Z2665 u123 123),(R Z6782 u16 16),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3787,Z7654,Z3787,Z3787⟩⟩,⟨⟨Z859,Z5146,Z859,Z859⟩,⟨(R u68 Z1862 68),Z5802,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2821 53),(R Z7026 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4414,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1123 u94 94),(R (R Z5296 u87 87) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2131 u109 109),Z6226,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3323,(R (R Z7306 u16 16) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z367 68),(R Z4785 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1394,Z5417,Z1394,Z1394⟩,⟨Z2402,Z6610,Z2402,Z2402⟩,⟨Z3586,(R (R Z7473 u16 16) u64 64),Z3586,Z3586⟩⟩,⟨⟨Z606,(R (R (R Z4885 u78 78) u112 112) u120 120),Z606,Z606⟩,⟨(R u65 Z1703 65),(R Z5582 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2715 u120 120),Z6850,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3835,(R (R Z7684 u46 46) u64 64),Z3835,Z3835⟩⟩,⟨⟨Z911,(R Z5171 u109 109),Z911,Z911⟩,⟨(R u102 Z1955 102),(R (R Z5843 u112 112) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u57 Z2926 57),(R Z7080 u16 16),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4602,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),Z5329,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2187 u122 122),(R Z6326 u16 16),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3375,(R Z7387 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1490,Z1490⟩,⟨(R (R Z2475 u46 46) u64 64),Z6666,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3682,Z7501,Z3682,Z3682⟩⟩,⟨⟨(R u79 Z734 79),(R Z5064 u87 87),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1789,(R Z5732 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2740 117),Z6910,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3881,(R Z7778 u46 46),Z3881,Z3881⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5198 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u102 Z1975 102),Z5966,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u57 Z3010 57),Z7122,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4222 u87 87) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4314 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z5228 u87 87) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2020,Z6058,Z2020,Z2020⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7197 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z249,Z4732,Z249,Z249⟩,⟨(R u121 Z1271 121),Z5377,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z6426,Z2233,Z2233⟩,⟨Z3441,(R Z7425 u16 16),Z3441,Z3441⟩⟩,⟨⟨Z503,(R Z4853 u78 78),Z503,Z503⟩,⟨(R u30 Z1518 30),Z5542,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2613,(R Z6733 u16 16),Z2613,Z2613⟩,⟨Z3756,Z7602,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z755 79),(R Z5100 u91 91),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1833 4),Z5782,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6979,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,⟨(R Z4008 u78 78),(R (R Z7850 u46 46) u64 64),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4384,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u30 Z1087 30),(R (R Z5277 u87 87) u109 109),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u102 Z2057 102),Z6162,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3246,(R Z7264 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u79 Z322 79),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5397 u112 112),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u124 Z2278 124),Z6502,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3531,(R Z7456 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R u4 Z566 4),(R Z4871 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5564 u109 109),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2670,(R (R Z6789 u16 16) u46 46),Z2670,Z2670⟩,⟨Z3799,(R Z7659 u64 64),Z3799,Z3799⟩⟩,⟨⟨Z885,Z5151,Z885,Z885⟩,⟨Z1871,(R (R Z5817 u109 109) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2846 117),Z7044,(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4524 u109 109),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1127 u94 94),(R Z5305 u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2163,Z6266,Z2163,Z2163⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4791 u78 78) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1405 32),(R (R Z5424 u91 91) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2407,(R Z6626 u64 64),Z2407,Z2407⟩,⟨Z3614,(R Z7477 u16 16),Z3614,Z3614⟩⟩,⟨⟨(R Z620 u15 15),(R Z4892 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1735 u38 38),(R Z5710 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u53 Z2726 53),(R Z6855 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3854,Z7699,Z3854,Z3854⟩⟩,⟨⟨Z916,(R Z5177 u112 112),Z916,Z916⟩,⟨(R u102 Z1962 102),(R (R Z5849 u112 112) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2940 121),Z7087,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4620,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1200 32),(R Z5333 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2194,(R Z6340 u16 16),Z2194,Z2194⟩,⟨Z3382,(R Z7397 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4811 u78 78) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u94 94),(R (R Z5493 u91 91) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6677,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3689,Z7513,Z3689,Z3689⟩⟩,⟨⟨(R u79 Z738 79),(R Z5071 u87 87),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨(R u117 Z2744 117),Z6923,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3885,(R Z7783 u46 46),Z3885,Z3885⟩⟩,⟨⟨(R u4 Z976 4),(R Z5202 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1982,Z5982,Z1982,Z1982⟩,⟨(R u57 Z3014 57),Z7140,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4246 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4342 u91 91) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5233 u87 87),Z1023,Z1023⟩,⟨Z2024,Z6078,Z2024,Z2024⟩,⟨Z3198,Z7213,Z3198,Z3198⟩⟩,⟨⟨(R Z254 u38 38),(R Z4754 u78 78),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1288,(R Z5382 u109 109),Z1288,Z1288⟩,⟨(R Z2240 u123 123),Z6458,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3452,(R Z7431 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z517,(R Z4858 u78 78),Z517,Z517⟩,⟨(R u32 Z1554 32),Z5546,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2639,(R Z6749 u16 16),Z2639,Z2639⟩,⟨Z3762,Z7620,Z3762,Z3762⟩⟩,⟨⟨Z811,(R Z5108 u112 112),Z811,Z811⟩,⟨(R u4 Z1838 4),(R Z5790 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z6989,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4395 u112 112),Z88,Z88⟩,⟨Z1099,(R Z5284 u87 87),Z1099,Z1099⟩,⟨(R u57 Z2086 57),Z6182,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3259 u123 123),(R Z7291 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4775 u78 78) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5402 u112 112),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2316 u46 46),Z6574,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3543,(R Z7462 u16 16),Z3543,Z3543⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5568 u112 112) u120 120),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2679,(R Z6805 u64 64),Z2679,Z2679⟩,⟨Z3826,Z7667,Z3826,Z3826⟩⟩,⟨⟨Z891,(R Z5157 u109 109),Z891,Z891⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z5822 u109 109) u112 112),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R Z2881 u64 64),(R Z7068 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4538 u120 120),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,(R Z5313 u91 91),Z1135,Z1135⟩,⟨Z2171,Z6286,Z2171,Z2171⟩,⟨Z3351,Z7344,Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R Z4795 u78 78) u120 120),Z387,Z387⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5429 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2415,(R Z6638 u46 46),Z2415,Z2415⟩,⟨Z3633,(R Z7481 u16 16),Z3633,Z3633⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4897 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1746,Z5719,Z1746,Z1746⟩,⟨(R u53 Z2731 53),(R Z6878 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3873,Z7712,Z3873,Z3873⟩⟩,⟨⟨Z938,(R Z5183 u120 120),Z938,Z938⟩,⟨(R u102 Z1966 102),(R Z5859 u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2944 121),Z7098,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4660 u112 112) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5338,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨Z3390,(R (R Z7407 u16 16) u46 46),Z3390,Z3390⟩⟩,⟨⟨Z461,(R Z4817 u78 78),Z461,Z461⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R Z5504 u91 91) u120 120),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6690 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3719,Z7567,Z3719,Z3719⟩⟩,⟨⟨(R u79 Z742 79),Z5077,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R Z5757 u120 120),Z1808,Z1808⟩,⟨(R u117 Z2749 117),(R Z6935 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨(R Z3980 u78 78),(R Z7790 u64 64),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩,⟨⟨(R u4 Z984 4),(R Z5207 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1995,Z6002,Z1995,Z1995⟩,⟨(R u124 Z3097 124),(R Z7159 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2009,Z6022,Z2009,Z2009⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7169 u46 46) u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u65 Z208 65),Z4702,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1235,(R Z5366 u112 112),Z1235,Z1235⟩,⟨Z2217,Z6390,Z2217,Z2217⟩,⟨Z3418,(R Z7412 u16 16),Z3418,Z3418⟩⟩,⟨⟨Z482,(R (R Z4822 u78 78) u120 120),Z482,Z482⟩,⟨(R u30 Z1510 30),(R Z5534 u109 109),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2583,(R Z6708 u64 64),Z2583,Z2583⟩,⟨Z3732,Z7576,Z3732,Z3732⟩⟩,⟨⟨(R u79 Z747 79),Z5082,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,(R (R Z5764 u109 109) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2755 53),Z6964,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨(R Z3987 u78 78),(R Z7822 u64 64),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4364 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z5263 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2029,Z6114,Z2029,Z2029⟩,⟨Z3211,Z7233,Z3211,Z3211⟩⟩,⟨⟨Z281,(R (R Z4761 u78 78) u112 112),Z281,Z281⟩,⟨(R u30 Z1305 30),Z5389,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2249,Z6474,Z2249,Z2249⟩,⟨Z3495,(R Z7439 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R Z543 u91 91),(R Z4863 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1562 32),Z5554,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2661 u123 123),(R Z6779 u16 16),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3780,(R Z7642 u64 64),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z849 65),Z5114,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),(R (R Z5798 u112 112) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),Z7006,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4404,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1115,(R (R Z5291 u87 87) u109 109),Z1115,Z1115⟩,⟨(R u121 Z2119 121),Z6214,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7303 u16 16) u46 46),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4782 u78 78) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,Z5411,Z1363,Z1363⟩,⟨(R u102 Z2391 102),(R Z6600 u64 64),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3579,(R Z7468 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4882 u78 78) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),(R Z5577 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2701 124),(R Z6828 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3831,Z7679,Z3831,Z3831⟩⟩,⟨⟨Z901,(R (R Z5165 u109 109) u112 112),Z901,Z901⟩,⟨(R u102 Z1951 102),(R Z5837 u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2917 57),(R Z7077 u16 16),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4166⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4564 u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1153,(R (R Z5323 u91 91) u120 120),Z1153,Z1153⟩,⟨(R Z2183 u122 122),(R Z6314 u16 16),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3359,(R Z7369 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4803 u78 78) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,(R (R Z5474 u91 91) u112 112),Z1484,Z1484⟩,⟨(R u79 Z2447 79),Z6654,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3647,(R Z7486 u16 16),Z3647,Z3647⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5059 u87 87),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1782,(R (R Z5725 u109 109) u112 112),Z1782,Z1782⟩,⟨(R u117 Z2737 117),Z6892,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3878,(R (R Z7729 u46 46) u64 64),Z3878,Z3878⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5193 u87 87) u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u102 Z1972 102),Z5954,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u57 Z2954 57),Z7115,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4212 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4305,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z5225 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2014,(R Z6042 u16 16),Z2014,Z2014⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7191 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4716 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1251 57),Z5373,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨Z3427,(R Z7421 u16 16),Z3427,Z3427⟩⟩,⟨⟨(R Z491 u78 78),(R Z4850 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5538 u120 120),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R Z2608 u122 122),Z6719,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3738,Z7599,Z3738,Z3738⟩⟩,⟨⟨(R u79 Z752 79),(R Z5092 u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1827 4),(R Z5773 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z6976,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z3993 u78 78),(R (R Z7839 u46 46) u64 64),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4379,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5269 u87 87) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2050,Z6142,Z2050,Z2050⟩,⟨(R Z3235 u64 64),Z7260,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4766 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1317,(R (R Z5393 u109 109) u120 120),Z1317,Z1317⟩,⟨(R Z2267 u60 60),(R Z6490 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3503,(R (R Z7443 u16 16) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4868 u78 78) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,(R (R Z5559 u109 109) u112 112),Z1571,Z1571⟩,⟨Z2666,(R Z6784 u16 16),Z2666,Z2666⟩,⟨Z3789,Z7655,Z3789,Z3789⟩⟩,⟨⟨Z864,Z5148,Z864,Z864⟩,⟨(R u68 Z1863 68),Z5806,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2822 53),Z7028,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4416,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1124 u94 94),(R (R Z5297 u87 87) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,(R Z6234 u16 16),Z2136,Z2136⟩,⟨Z3325,Z7320,Z3325,Z3325⟩⟩,⟨⟨(R u68 Z371 68),(R Z4788 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1395 32),(R Z5420 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2403,(R Z6614 u46 46),Z2403,Z2403⟩,⟨Z3591,(R Z7474 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z609,(R (R Z4887 u78 78) u112 112),Z609,Z609⟩,⟨Z1706,(R Z5583 u120 120),Z1706,Z1706⟩,⟨(R u53 Z2721 53),Z6851,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3837,Z7685,Z3837,Z3837⟩⟩,⟨⟨Z913,(R Z5172 u112 112),Z913,Z913⟩,⟨(R u102 Z1957 102),(R Z5845 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2928 57),(R (R Z7081 u16 16) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4604,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,Z5330,Z1186,Z1186⟩,⟨(R Z2188 u122 122),(R Z6330 u16 16),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3376,(R Z7392 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4807 u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u94 94),(R (R Z5486 u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6670 u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3683,Z7503,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z5065 u87 87) u109 109),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1790,(R (R Z5734 u112 112) u120 120),Z1790,Z1790⟩,⟨(R u117 Z2741 117),Z6914,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3882,Z7779,Z3882,Z3882⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5199 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u102 Z1976 102),(R Z5970 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u57 Z3011 57),(R Z7124 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4226 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4328 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z5229 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,Z6066,Z2021,Z2021⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7199 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z250 u38 38),(R (R Z4751 u78 78) u87 87),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R u121 Z1279 121),(R Z5378 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u123 123),Z6442,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3443,(R Z7428 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z509,(R Z4854 u78 78),Z509,Z509⟩,⟨(R u30 Z1519 30),(R Z5543 u109 109),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2623,Z6734,Z2623,Z2623⟩,⟨Z3758,(R Z7604 u64 64),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z756 79),(R Z5101 u91 91),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1834 4),(R Z5785 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),(R Z6981 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z4009 u78 78),(R (R Z7851 u46 46) u64 64),(R Z4009 u78 78),(R Z4009 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4388,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R (R Z5278 u87 87) u112 112),Z1088,Z1088⟩,⟨(R u102 Z2060 102),Z6170,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3247,Z7275,Z3247,Z3247⟩⟩,⟨⟨(R Z330 u87 87),(R (R Z4770 u78 78) u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5398 u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u124 Z2282 124),Z6506,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3536,(R (R Z7457 u16 16) u46 46),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4872 u78 78) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5565 u109 109),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2672,(R Z6790 u16 16),Z2672,Z2672⟩,⟨Z3801,Z7661,Z3801,Z3801⟩⟩,⟨⟨Z887,Z5152,Z887,Z887⟩,⟨(R u53 Z1885 53),(R (R Z5818 u109 109) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7053 u16 16),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4528 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1128 u94 94),(R (R Z5308 u87 87) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2164,Z6270,Z2164,Z2164⟩,⟨Z3337,(R Z7339 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4792 u78 78) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1418 u60 60),(R Z5425 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2409,(R Z6628 u64 64),Z2409,Z2409⟩,⟨Z3617,(R (R Z7478 u16 16) u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z621 u15 15),(R Z4893 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1738 u38 38),Z5716,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u53 Z2727 53),(R Z6870 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3861,Z7700,Z3861,Z3861⟩⟩,⟨⟨Z917,(R Z5179 u120 120),Z917,Z917⟩,⟨(R u102 Z1963 102),(R Z5852 u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2941 121),Z7089,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4192 u87 87)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4624 u109 109) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1202 32),Z5334,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2196,(R Z6342 u16 16),Z2196,Z2196⟩,⟨Z3384,(R Z7400 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z436,(R (R Z4812 u78 78) u91 91),Z436,Z436⟩,⟨Z1499,(R Z5498 u91 91),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6678,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3691,Z7516,Z3691,Z3691⟩⟩,⟨⟨(R u79 Z739 79),(R Z5072 u87 87),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1802,Z5745,Z1802,Z1802⟩,⟨(R u117 Z2745 117),(R Z6928 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3886,Z7784,Z3886,Z3886⟩⟩,⟨⟨(R u4 Z978 4),(R Z5203 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1984,Z5986,Z1984,Z1984⟩,⟨(R u57 Z3015 57),(R Z7141 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4248 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4344 u91 91) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R Z5234 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2025,Z6090,Z2025,Z2025⟩,⟨(R Z3205 u122 122),Z7221,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u102 Z258 102),(R Z4757 u78 78),(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u30 Z1294 30),(R Z5383 u112 112),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2241 u123 123),Z6462,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3488,(R Z7432 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R Z518 u15 15),(R Z4859 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1555 32),(R Z5547 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2645,Z6755,Z2645,Z2645⟩,⟨Z3763,(R Z7626 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),Z5109,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R (R Z5792 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),Z7002,(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4396 u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1103,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6186,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3260 u123 123),(R Z7295 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1346,(R Z5404 u120 120),Z1346,Z1346⟩,⟨(R Z2318 u46 46),Z6578,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3550,(R Z7463 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4877 u78 78) u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1659,(R Z5570 u112 112),Z1659,Z1659⟩,⟨(R Z2691 u60 60),Z6809,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3827,(R Z7672 u64 64),Z3827,Z3827⟩⟩,⟨⟨Z892,(R Z5158 u112 112),Z892,Z892⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5827 u109 109),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R Z2883 u64 64),(R Z7070 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4540 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,(R Z5316 u91 91),Z1137,Z1137⟩,⟨Z2173,(R Z6294 u16 16),Z2173,Z2173⟩,⟨Z3352,(R Z7349 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R Z4797 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,(R Z5430 u91 91),Z1447,Z1447⟩,⟨Z2418,Z6642,Z2418,Z2418⟩,⟨Z3639,(R (R Z7482 u16 16) u64 64),Z3639,Z3639⟩⟩,⟨⟨Z657,(R (R Z4899 u78 78) u120 120),Z657,Z657⟩,⟨(R u102 Z1749 102),Z5720,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u53 Z2732 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3874,Z7715,Z3874,Z3874⟩⟩,⟨⟨Z940,Z5185,Z940,Z940⟩,⟨(R u102 Z1968 102),(R Z5864 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7107,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4666 u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5339,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,⟨Z3412,(R Z7408 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z462,(R (R Z4818 u78 78) u109 109),Z462,Z462⟩,⟨(R u32 (R u30 Z1504 30) 32),(R (R Z5505 u91 91) u120 120),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2560,(R Z6694 u46 46),Z2560,Z2560⟩,⟨Z3722,Z7569,Z3722,Z3722⟩⟩,⟨⟨(R u79 Z743 79),Z5078,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,Z5760,Z1813,Z1813⟩,⟨(R u117 Z2750 117),(R Z6940 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨(R (R Z3982 u78 78) u87 87),(R Z7791 u46 46),(R (R Z3982 u78 78) u87 87),(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5208 u87 87) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1998,Z6006,Z1998,Z1998⟩,⟨(R u124 Z3098 124),Z7160,(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4277⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31536 ok31536)
