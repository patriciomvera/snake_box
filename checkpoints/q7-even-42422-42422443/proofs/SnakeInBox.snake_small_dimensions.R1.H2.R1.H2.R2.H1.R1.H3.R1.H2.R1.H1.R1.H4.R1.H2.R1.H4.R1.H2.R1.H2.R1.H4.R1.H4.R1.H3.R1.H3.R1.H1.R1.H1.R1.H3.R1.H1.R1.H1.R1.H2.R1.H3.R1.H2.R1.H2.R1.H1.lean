import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s24267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16912728188) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 1144052852273938544) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 7674566191972782178324) (lf 62127843418185) (lf 62127843418185)) (lf 17249067261)) (node (node (lf 1646761) (lf 917594) (lf 1646761) (lf 1646761)) (node (lf 29140480991253) (lf 1044959918186889238) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248788697) (lf 855785095008075808) (lf 17248788697) (lf 17248788697)) (lf 3359031)) (node (node (lf 5570256915) (lf 837765195048108078) (lf 5570256915) (lf 5570256915)) (node (lf 8523341883) (lf 103366441852988) (lf 8523341883) (lf 8523341883)) (node (lf 909355) (lf 882808893406216252) (lf 909355) (lf 909355)) (lf 3424615)) (node (node (lf 87421577519247) (lf 1026922976467779642) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047094345) (lf 127558583386206) (lf 7047094345) (lf 7047094345)) (node (lf 2056403) (lf 1044956073788506192) (lf 2056403) (lf 2056403)) (lf 1106032))) (node (node (node (lf 1204363) (lf 113261777895476) (lf 1204363) (lf 1204363)) (node (lf 15906349197) (lf 1022431474018287628) (lf 15906349197) (lf 15906349197)) (node (lf 14430134467) (lf 990906277163565076) (lf 14430134467) (lf 14430134467)) (lf 3326217)) (node (node (lf 1155085) (lf 95668115505198) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 1022408385615937568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 811075) (lf 140752253616160) (lf 811075) (lf 811075)) (lf 3547567)) (node (node (lf 99516071190675) (lf 1026916379398012974) (lf 99516071190675) (lf 99516071190675)) (node (lf 175926021685280) (lf 855787289937690684) (lf 175926021685280) (lf 175926021685280)) (node (lf 9224444023323630321834) (lf 120959568117830) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539315)) (node (node (lf 12013838499) (lf 9372081008709192351820) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 7674638245168773726220) (lf 13893214411) (lf 13893214411)) (lf 7852433461) (lf 95666438012974))) (node (node (node (lf 122887) (lf 12483166266) (lf 122887) (lf 122887)) (node (lf 105015240155303) (lf 1022435872199081998) (lf 105015240155303) (lf 105015240155303)) (node (lf 12617996333166656897094) (lf 936849887629803542) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3162391)) (node (node (lf 113811198828687) (lf 963882481047224396) (lf 113811198828687) (lf 113811198828687)) (node (lf 33539064422427) (lf 846766896543399972) (lf 33539064422427) (lf 33539064422427)) (node (lf 9003074083391570215076) (lf 1044936279760633894) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178833)) (node (node (lf 2214797335) (lf 8412634130898297126964) (lf 2214797335) (lf 2214797335)) (node (lf 97926681115941660810297348) (lf 140750105829436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523751535) (lf 1153030368875036732) (lf 8523751535) (lf 8523751535)) (lf 3359103)) (node (node (lf 783718705347707014) (lf 1135024762163740756) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 7674566188674247294990) (lf 114912724033677) (lf 114912724033677)) (lf 2072701) (lf 1135019265209892940))) (node (node (node (lf 598041) (lf 138552290541646) (lf 598041) (lf 598041)) (node (lf 11216124826914795094032) (lf 124804502634516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691760790363645214744) (lf 140749837647898) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195173)) (node (node (lf 5436219409) (lf 125354929602660) (lf 5436219409) (lf 5436219409)) (node (lf 8389107771) (lf 1022431475763118118) (lf 8389107771) (lf 8389107771)) (node (lf 7584161833) (lf 7305793455477668479024) (lf 7584161833) (lf 7584161833)) (lf 3359067)) (node (node (lf 50031738707979) (lf 9372080995515052818484) (lf 50031738707979) (lf 50031738707979)) (node (lf 98531217821735768159698950) (lf 124809335324742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577312605488510992432) (lf 8560226106682844512324) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 13690830855)) (node (node (lf 12416524453) (lf 1135024762163953750) (lf 12416524453) (lf 12416524453)) (node (lf 52232104501263) (lf 7305793436785970806798) (lf 52232104501263) (lf 52232104501263)) (lf 9445872513900345131196) (lf 8926396518)))) (node (node (node (node (lf 155659) (lf 112161863598126) (lf 155659) (lf 155659)) (node (lf 11879669901) (lf 1022399588180606988) (lf 11879669901) (lf 11879669901)) (node (lf 12396716465226405969936) (lf 7231916391796985692180) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3260675)) (node (node (lf 1812045835) (lf 15301738596) (lf 1812045835) (lf 1812045835)) (node (lf 101716973740181) (lf 1022408385213284378) (lf 101716973740181) (lf 101716973740181)) (node (lf 17248788641) (lf 1044936279357980704) (lf 17248788641) (lf 17248788641)) (lf 3359035)) (node (node (lf 14161191059) (lf 927837187595681838) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866543) (lf 124807858815046) (lf 140200551866543) (lf 140200551866543)) (node (lf 614443) (lf 1044938479991849020) (lf 614443) (lf 614443)) (lf 3457387)) (node (node (lf 720663361889681550) (lf 1135009369001082938) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564270279) (lf 5903597691702104670220) (lf 14564270279) (lf 14564270279)) (node (lf 1728691) (lf 140751984640088) (lf 1728691) (lf 1728691)) (lf 102265185673274))) (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (node (lf 1062952877965000844) (lf 1044959917515800588) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 48933972369429) (lf 140752253517844) (lf 48933972369429) (lf 48933972369429)) (lf 3260685)) (node (node (lf 13758472331) (lf 95668115652654) (lf 13758472331) (lf 13758472331)) (node (lf 170428463464486) (lf 846764697520144416) (lf 170428463464486) (lf 170428463464486)) (node (lf 1859747) (lf 846777896021753892) (lf 1859747) (lf 1859747)) (lf 3260741)) (node (node (lf 98966248267908) (lf 95665028644910) (lf 98966248267908) (lf 98966248267908)) (node (lf 1597507) (lf 1022425979681292348) (lf 1597507) (lf 1597507)) (node (lf 7584194637) (lf 114361558089808) (lf 7584194637) (lf 7584194637)) (lf 3424633)) (node (node (lf 10773348921001831055364) (lf 8412679181188222074958) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197963) (lf 1044936278015803404) (lf 13893197963) (lf 13893197963)) (lf 138554908639412) (lf 98964972896308))) (node (node (node (lf 1171591) (lf 117661435084876) (lf 1171591) (lf 1171591)) (node (lf 105015105872015) (lf 1022399588717477908) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 1044936278686892054) (lf 118211661586583) (lf 118211661586583)) (lf 3293463)) (node (node (lf 7600842271574581174406) (lf 1135020366399242318) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 94905178124558541550665754) (lf 1022425978070679588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13208364209366475784230) (lf 855785096081817648) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3342673)) (node (node (lf 5972959257) (lf 1026919677798547508) (lf 5972959257) (lf 5972959257)) (node (lf 8412634141899923931268) (lf 124809335259198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927759) (lf 1044956072446328892) (lf 7449927759) (lf 7449927759)) (lf 3473791)) (node (node (lf 1384489) (lf 125351842578516) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 7231916388498450808846) (lf 130305886822541) (lf 130305886822541)) (lf 1711436586065690684) (lf 113258624057422))) (node (node (node (lf 1253511) (lf 15301640276) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 1022405086409916438) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 1153035864151556122) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162407)) (node (node (lf 14026940559) (lf 10604118118) (lf 14026940559) (lf 14026940559)) (node (lf 139100906021045) (lf 1044959919260631078) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108407095464) (lf 8560172052492199690288) (lf 128108407095464) (lf 128108407095464)) (lf 3490139)) (node (node (lf 102815008776331) (lf 8412643141396086767674) (lf 102815008776331) (lf 102815008776331)) (node (lf 963880284776317062) (lf 1022435876628267088) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 958515) (lf 990906280519008326) (lf 958515) (lf 958515)) (lf 1089620)) (node (node (lf 15637881001) (lf 7517028442) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 990900779202691086) (lf 131405666967751) (lf 131405666967751)) (lf 1720444884832075870) (lf 138546787516423)))) (node (node (node (node (lf 548899) (lf 11677679662) (lf 548899) (lf 548899)) (node (lf 12685025445) (lf 1022408384273760268) (lf 12685025445) (lf 12685025445)) (node (lf 14027432137) (lf 855785094202769428) (lf 14027432137) (lf 14027432137)) (lf 3514795)) (node (node (lf 11476770955) (lf 16912449638) (lf 11476770955) (lf 11476770955)) (node (lf 134702859493557) (lf 1022421579353014298) (lf 134702859493557) (lf 134702859493557)) (node (lf 17248690337) (lf 7674728328156437577760) (lf 17248690337) (lf 17248690337)) (lf 3506491)) (node (node (lf 12013756563) (lf 963865983809404974) (lf 12013756563) (lf 12013756563)) (node (lf 139650796044462) (lf 124809066774616) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941707) (lf 120959031246910) (lf 1941707) (lf 1941707)) (lf 3441009)) (node (node (lf 855771350710796430) (lf 963882477289128012) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638012101) (lf 7969660049559096819724) (lf 15638012101) (lf 15638012101)) (node (lf 958565) (lf 140753059414120) (lf 958565) (lf 958565)) (lf 10604118023))) (node (node (node (lf 106501) (lf 139650057355316) (lf 106501) (lf 106501)) (node (lf 34637904994343) (lf 1022401787338113038) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623812) (lf 828750302432985110) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260687)) (node (node (lf 43433863553039) (lf 98966650617908) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716906541208) (lf 1022431475360464928) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 140749837729828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591)) (node (node (lf 118208171532435) (lf 7527109350565335220276) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 1022435875286089788) (lf 13624729795) (lf 13624729795)) (node (lf 16980484325) (lf 140751985377368) (lf 16980484325) (lf 16980484325)) (lf 3187075)) (node (node (lf 15369281699) (lf 1026933972255146062) (lf 15369281699) (lf 15369281699)) (node (lf 12249124497688531386436) (lf 8560172032700990390284) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 25233883224) (lf 102263507550266))) (node (node (node (lf 139271) (lf 138552156323916) (lf 139271) (lf 139271)) (node (lf 8781505959783715651726) (lf 1022413882368851988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270019068054) (lf 1153040261929697302) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3244315)) (node (node (lf 2214731791) (lf 10604118100) (lf 2214731791) (lf 2214731791)) (node (lf 105015911276699) (lf 1044959919126413348) (lf 105015911276699) (lf 105015911276699)) (node (lf 7584161895) (lf 120958628528176) (lf 7584161895) (lf 7584161895)) (lf 3473749)) (node (node (lf 14563877015) (lf 963869282344288308) (lf 14563877015) (lf 14563877015)) (node (lf 1630279) (lf 1022431477776384068) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 990906279982137406) (lf 7449731119) (lf 7449731119)) (lf 1294471)) (node (node (lf 3288670245) (lf 138546787516500) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 891813890819145742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141304224719037) (lf 138547391594580))) (node (node (node (lf 1253509) (lf 17046683732) (lf 1253509) (lf 1253509)) (node (lf 417811) (lf 846759199962005526) (lf 417811) (lf 417811)) (node (lf 16980353229) (lf 828753601639006240) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 11879587985) (lf 1144052854421438588) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 1022424879364341808) (lf 1564735) (lf 1564735)) (node (lf 909421) (lf 8560226095687728234544) (lf 909421) (lf 909421)) (lf 3514795)) (node (node (lf 102265185853578) (lf 102260621869114) (lf 102265185853578) (lf 102265185853578)) (node (lf 4899528773) (lf 140752723771472) (lf 4899528773) (lf 4899528773)) (node (lf 2023669) (lf 120959567380550) (lf 2023669) (lf 2023669)) (lf 14362402902)) (node (node (lf 3154468875) (lf 1144052852273938522) (lf 3154468875) (lf 3154468875)) (node (lf 936862535504150670) (lf 972855591146553358) (lf 936862535504150670) (lf 936862535504150670)) (lf 141304358953199) (lf 13691502668)))) (node (node (node (node (lf 1335429) (lf 138550143057966) (lf 1335429) (lf 1335429)) (node (lf 15906250893) (lf 1022420478901846028) (lf 15906250893) (lf 15906250893)) (node (lf 5839167571) (lf 140749837598740) (lf 5839167571) (lf 5839167571)) (lf 3211529)) (node (node (lf 13624270987) (lf 139654889193596) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759972) (lf 1022435873004388378) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140752254009504) (lf 990906277968871456) (lf 140752254009504) (lf 140752254009504)) (lf 3408193)) (node (node (lf 46732801155093) (lf 95664357457966) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228358177) (lf 14765457531) (lf 4228358177) (lf 4228358177)) (node (lf 1958059) (lf 120959433900100) (lf 1958059) (lf 1958059)) (lf 3391859)) (node (node (lf 10805829777) (lf 9298185946023162839116) (lf 10805829777) (lf 10805829777)) (node (lf 1663051) (lf 7674566187574735667212) (lf 1663051) (lf 1663051)) (lf 8389566549) (lf 918829990421299246))) (node (node (node (lf 1155205) (lf 117660227125306) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122169894) (lf 124806918946830) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775721031) (lf 828759098526138390) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 113811198713999) (lf 102265185321018) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716906541208) (lf 1044959918857977888) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074085041039229124) (lf 8560081975002093977638) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3342663)) (node (node (lf 963857191877664902) (lf 837768494254080052) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 55531042054213) (lf 1044938474623098940) (lf 55531042054213) (lf 55531042054213)) (node (lf 2072813) (lf 17181376606) (lf 2072813) (lf 2072813)) (lf 3416479)) (node (node (lf 1368103) (lf 9372081009808703979598) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 666610816484802574) (lf 121509793849541) (lf 121509793849541)) (lf 1007675) (lf 1144016568860000314))) (node (node (node (lf 204817) (lf 13825163342) (lf 204817) (lf 204817)) (node (lf 3288719401) (lf 1022425976996937748) (lf 3288719401) (lf 3288719401)) (node (lf 1777753) (lf 990888685379911706) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 3288473613) (lf 117658348290134) (lf 3288473613) (lf 3288473613)) (node (lf 9224218816401005428890) (lf 846767996055027750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7584161893) (lf 1153024870511509552) (lf 7584161893) (lf 7584161893)) (lf 3211609)) (node (node (lf 12416458905) (lf 1144013269855060020) (lf 12416458905) (lf 12416458905)) (node (lf 98530627489893313900199942) (lf 1044959921273897028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856913489) (lf 891820484667686980) (lf 62129856913489) (lf 62129856913489)) (lf 12080701492)) (node (node (lf 11879653543) (lf 1026938370301657174) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1044936278150021134) (lf 1695823) (lf 1695823)) (lf 139104664527069) (lf 125353251881060))) (node (node (node (lf 1384593) (lf 14362214486) (lf 1384593) (lf 1384593)) (node (lf 12550824099) (lf 1022431474689376278) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451407) (lf 990888685782564896) (lf 69825364451407) (lf 69825364451407)) (lf 3391797)) (node (node (lf 1543675923) (lf 837765193840148526) (lf 1543675923) (lf 1543675923)) (node (lf 516143) (lf 1044959919931719728) (lf 516143) (lf 516143)) (node (lf 892971) (lf 140752253747248) (lf 892971) (lf 892971)) (lf 3457381)) (node (node (lf 105014166282395) (lf 963872582355566650) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416069) (lf 140752723837016) (lf 5436416069) (lf 5436416069)) (node (lf 2023651) (lf 990910679236673616) (lf 2023651) (lf 2023651)) (lf 15301927012)) (node (node (lf 1400995) (lf 1144039658134306916) (lf 1400995) (lf 1400995)) (node (lf 1071970524325265550) (lf 828744804740546580) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9445881521099734106302) (lf 1294426))))) (node (node (node (node (node (lf 286725) (lf 17046945918) (lf 286725) (lf 286725)) (node (lf 12550758563) (lf 138001326563388) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 8560009907512451268628) (lf 62127843418129) (lf 62127843418129)) (lf 17249059068)) (node (node (lf 7379454317793767374980) (lf 16912449626) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538661720085) (lf 140752723296278) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832836769) (lf 936849888300892192) (lf 14832836769) (lf 14832836769)) (lf 3408183)) (node (node (lf 10134659219) (lf 837765195719196718) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705583) (lf 124807187726396) (lf 69823216705583) (lf 69823216705583)) (node (lf 811083) (lf 936852088934760508) (lf 811083) (lf 811083)) (lf 3457383)) (node (node (lf 105014032031895) (lf 1026922977138868282) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047159881) (lf 17181728862) (lf 7047159881) (lf 7047159881)) (node (lf 2056371) (lf 140752254009424) (lf 2056371) (lf 2056371)) (lf 16912523388))) (node (node (node (lf 1335435) (lf 12080283700) (lf 1335435) (lf 1335435)) (node (lf 846773498378748044) (lf 1022435872064864268) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14430134419) (lf 936830092662407188) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 1206973497100812292) (lf 963865988372807726) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 4228276263) (lf 1022413883174158368) (lf 4228276263) (lf 4228276263)) (node (lf 811043) (lf 1153049058693939232) (lf 811043) (lf 811043)) (lf 3178821)) (node (node (lf 83572884127876) (lf 1026916380069101614) (lf 83572884127876) (lf 83572884127876)) (node (lf 1441185969645944864) (lf 882808887701962812) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1941613) (lf 108863999950918) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 1351717) (lf 963883575726997582) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 990888684440387596) (lf 13758980291) (lf 13758980291)) (lf 16980549861) (lf 1135002772535476270))) (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (node (lf 97318524477583) (lf 124809334865934) (lf 97318524477583) (lf 97318524477583)) (node (lf 119311441748119) (lf 972878684648833046) (lf 119311441748119) (lf 119311441748119)) (lf 3211543)) (node (node (lf 6420178585566483398790) (lf 963883580558852174) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638576050203) (lf 1022420480512458788) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731273252903) (lf 140749837746214) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 5972893719) (lf 9298086853637220974644) (lf 5972893719) (lf 5972893719)) (node (lf 125907840311491) (lf 140754334220348) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211023) (lf 7969930291925018607676) (lf 7584211023) (lf 7584211023)) (lf 3383707)) (node (node (lf 92370185240710) (lf 138546787336276) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960662733) (lf 7305658328797149446158) (lf 130306960662733) (lf 130306960662733)) (lf 1711436586065756268) (lf 113258623828046))) (node (node (node (lf 598057) (lf 139651802185806) (lf 598057) (lf 598057)) (node (lf 11879702697) (lf 1044959918052671508) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 1153024869035114522) (lf 14564384969) (lf 14564384969)) (lf 3227941)) (node (node (lf 9731956877) (lf 125354929684580) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 1022435873809694758) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807456308923179341512744) (lf 7674728336952530599984) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391835)) (node (node (lf 1270046982567772170) (lf 8412634134196832010298) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 118211393151171) (lf 124807858077766) (lf 118211393151171) (lf 118211393151171)) (node (lf 13577312605488510795824) (lf 1044956072983199812) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 13691314252)) (node (node (lf 15637749925) (lf 125351171489882) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465414) (lf 7674728318260832927758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445872513899808129212) (lf 138547391594598)))) (node (node (node (node (lf 286731) (lf 113261375242286) (lf 286731) (lf 286731)) (node (lf 12684976293) (lf 1022401787203895308) (lf 12684976293) (lf 12684976293)) (node (lf 14027448525) (lf 990888684977258516) (lf 14027448525) (lf 14027448525)) (lf 3293443)) (node (node (lf 1812062219) (lf 138553766936676) (lf 1812062219) (lf 1812062219)) (node (lf 103915996995749) (lf 1022413882771505178) (lf 103915996995749) (lf 103915996995749)) (node (lf 17248755921) (lf 140749837697056) (lf 17248755921) (lf 17248755921)) (lf 3391803)) (node (node (lf 10403111059) (lf 9298086850338686091310) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866527) (lf 114361558130768) (lf 140200551866527) (lf 140200551866527)) (node (lf 109412288176133264657432618) (lf 140750106329148) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391)) (node (node (lf 855771900802187414) (lf 1135009369001164858) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15638012103) (lf 6493893502061884063756) (lf 15638012103) (lf 15638012103)) (node (lf 9224480056518695862450) (lf 1153049062452035672) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 10604290132))) (node (node (node (lf 1597603) (lf 12080431156) (lf 1597603) (lf 1597603)) (node (lf 1062952877562298508) (lf 140752723214348) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 46734814781461) (lf 140747421237268) (lf 46734814781461) (lf 46734814781461)) (lf 3162383)) (node (node (lf 13758505101) (lf 95668115734574) (lf 13758505101) (lf 13758505101)) (node (lf 170428463464470) (lf 1022421579755667488) (lf 170428463464470) (lf 170428463464470)) (node (lf 1876069) (lf 855785095276511268) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 1237015) (lf 1135002771931316270) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 936852083230507068) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 140751448506448) (lf 8389501029) (lf 8389501029)) (lf 3449251)) (node (node (lf 88255274414891845003001860) (lf 963883576800755790) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 927853687049044106) (lf 140749837533196) (lf 927853687049044106) (lf 927853687049044106)) (lf 17114783959) (lf 98963563118599))) (node (node (node (lf 1237127) (lf 13690945612) (lf 1237127) (lf 1237127)) (node (lf 7010555477762724118670) (lf 1022405086275698708) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 140749837615126) (lf 135804116066455) (lf 135804116066455)) (lf 3326231)) (node (node (lf 7600842271574514024582) (lf 117658348077140) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124557991190806554) (lf 1022431475628900388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1908841) (lf 882806693846089776) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 10268893333) (lf 98963563380788) (lf 10268893333) (lf 10268893333)) (node (lf 1026930679425286276) (lf 1044959920871243838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927727) (lf 140752253845564) (lf 7449927727) (lf 7449927727)) (lf 3506559)) (node (node (lf 2751782949) (lf 1135032458745249876) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 7674638246268285353998) (lf 130306960629901) (lf 130306960629901)) (lf 14020088513050675347516) (lf 125353251864660))) (node (node (node (lf 1384583) (lf 835668) (lf 1384583) (lf 1384583)) (node (lf 434227) (lf 1022407285433204758) (lf 434227) (lf 434227)) (node (lf 12765696389844702937114) (lf 140752253567002) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211559)) (node (node (lf 10805715085) (lf 138549069316198) (lf 10805715085) (lf 10805715085)) (node (lf 16980091067) (lf 140752723427366) (lf 16980091067) (lf 16980091067)) (node (lf 128108407095464) (lf 1153029268558086192) (lf 128108407095464) (lf 128108407095464)) (lf 3539291)) (node (node (lf 837756402512576650) (lf 927843785336537146) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 963883583378350214) (lf 124809335406672) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 811059) (lf 8560226107782356140102) (lf 811059) (lf 811059)) (lf 688135)) (node (node (lf 1400875) (lf 138546787434586) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 1153030365788028942) (lf 114912858267791) (lf 114912858267791)) (lf 1720444884832075838) (lf 11678236718)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125356003328046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620749) (lf 1022413881831981068) (lf 11879620749) (lf 11879620749)) (node (lf 14027432081) (lf 882806691967041556) (lf 14027432081) (lf 14027432081)) (lf 3547567)) (node (node (lf 13624254603) (lf 17046683750) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1022424877887946778) (lf 101716973625493) (lf 101716973625493)) (node (lf 140752254075088) (lf 8560172043696106668064) (lf 140752254075088) (lf 140752254075088)) (lf 3522875)) (node (node (lf 14161240211) (lf 963865985285799982) (lf 14161240211) (lf 14161240211)) (node (lf 139650796044446) (lf 118759604838488) (lf 139650796044446) (lf 139650796044446)) (node (lf 1941675) (lf 104465953439806) (lf 1941675) (lf 1941675)) (lf 3457393)) (node (node (lf 1318945) (lf 1144026463994593356) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 990873291277369356) (lf 14564335817) (lf 14564335817)) (lf 958549) (lf 138549069389948))) (node (node (node (lf 172037) (lf 112162668904506) (lf 172037) (lf 172037)) (node (lf 26941189316623) (lf 1022405085873045518) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308434414017740820) (lf 7674566193072293806102) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3326223)) (node (node (lf 9961448974183116652550) (lf 927843788423544890) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416614568) (lf 1022435873407041568) (lf 12416614568) (lf 12416614568)) (node (lf 107598678076771388835266596) (lf 8560136017098110894116) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975)) (node (node (lf 711652314142883974) (lf 837768492375031860) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161600707) (lf 120958896332860) (lf 14161600707) (lf 14161600707)) (node (lf 15906676941) (lf 14765457502) (lf 15906676941) (lf 15906676941)) (lf 3219847)) (node (node (lf 12148088997) (lf 9298185947122674466894) (lf 12148088997) (lf 12148088997)) (node (lf 12249124497688531386380) (lf 1153035863212032012) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1024123) (lf 1026922978548154426))) (node (node (node (lf 204807) (lf 139651667968076) (lf 204807) (lf 204807)) (node (lf 8781505959783715618958) (lf 124806918995988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076770979996205891734) (lf 140752253534230) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083)) (node (node (lf 3288473615) (lf 138549069316180) (lf 3288473615) (lf 3288473615)) (node (lf 9224227824150620029098) (lf 140752723410980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454243913) (lf 101166881685552) (lf 62129454243913) (lf 62129454243913)) (lf 3490133)) (node (node (lf 10805780629) (lf 98962892341300) (lf 10805780629) (lf 10805780629)) (node (lf 56630151028807) (lf 1022435875822960708) (lf 56630151028807) (lf 56630151028807)) (node (lf 17114718415) (lf 1153040264614051902) (lf 17114718415) (lf 17114718415)) (lf 11678031918)) (node (node (lf 7046766629) (lf 117655261102166) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 936849887092932622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141304224653533) (lf 139646903238740))) (node (node (node (lf 1384581) (lf 14362034262) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 1022420479572934678) (lf 12550840499) (lf 12550840499)) (node (lf 16913244364) (lf 828759099197227040) (lf 16913244364) (lf 16913244364)) (lf 3457327)) (node (node (lf 14027071633) (lf 810743596478529582) (lf 14027071633) (lf 14027071633)) (node (lf 516155) (lf 1022425978875985968) (lf 516155) (lf 516155)) (node (lf 893027) (lf 1153035865627951152) (lf 893027) (lf 893027)) (lf 3375461)) (node (node (lf 102264984453258) (lf 102262098264122) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416071) (lf 124809335472216) (lf 5436416071) (lf 5436416071)) (node (lf 2007267) (lf 140752253927494) (lf 2007267) (lf 2007267)) (lf 1089626)) (node (node (lf 3959775267) (lf 1135032458745266276) (lf 3959775267) (lf 3959775267)) (node (lf 8781587041621250719886) (lf 120955809284110) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141304358953151) (lf 13825720398)))) (node (node (node (node (lf 1138823) (lf 139649654702126) (lf 1138823) (lf 1138823)) (node (lf 12684927117) (lf 1022421578413490188) (lf 12684927117) (lf 12684927117)) (node (lf 6107603027) (lf 1153024868632461332) (lf 6107603027) (lf 6107603027)) (lf 3227913)) (node (node (lf 11476885643) (lf 810743601041932334) (lf 11476885643) (lf 11476885643)) (node (lf 9002857885867424759956) (lf 124804905287706) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140751985574048) (lf 8560226086891635212320) (lf 140751985574048) (lf 140751985574048)) (lf 3440961)) (node (node (lf 10182836929063844724740) (lf 95665028546606) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4228259873) (lf 127558584041576) (lf 4228259873) (lf 4228259873)) (node (lf 1859787) (lf 140750643200068) (lf 1859787) (lf 1859787)) (lf 3424627)) (node (node (lf 88521290481808) (lf 9371972922318135263308) (lf 88521290481808) (lf 88521290481808)) (node (lf 5302231115) (lf 990882087370522636) (lf 5302231115) (lf 5302231115)) (lf 8389566517) (lf 927837189676056622))) (node (node (node (lf 1220741) (lf 12482986042) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169870) (lf 846754801915494414) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232775720983) (lf 7231916392896497319958) (lf 52232775720983) (lf 52232775720983)) (lf 3277077)) (node (node (lf 96217938911371) (lf 1026922980225876026) (lf 96217938911371) (lf 96217938911371)) (node (lf 1531963) (lf 140752723378208) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229092) (lf 1153018272770555942) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357)) (node (node (lf 963857191810515078) (lf 9297996781644673400884) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042086981) (lf 1044959920737026108) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941709) (lf 140753059119208) (lf 1941709) (lf 1941709)) (lf 3441021)) (node (node (lf 3154452519) (lf 1026938369496236116) (lf 3154452519) (lf 3154452519)) (node (lf 112713566560397) (lf 7305586271203111387150) (lf 112713566560397) (lf 112713566560397)) (lf 2072827) (lf 112159112200268))) (node (node (node (lf 335889) (lf 125358150811726) (lf 335889) (lf 335889)) (node (lf 3288719377) (lf 1022431474555158548) (lf 3288719377) (lf 3288719377)) (node (lf 5973401685) (lf 1153018271965249562) (lf 5973401685) (lf 5973401685)) (lf 3277089)) (node (node (lf 5435957261) (lf 1135024764445753430) (lf 5435957261) (lf 5435957261)) (node (lf 9224227823600260169882) (lf 1022420480646676518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454227529) (lf 990896383437815856) (lf 62129454227529) (lf 62129454227529)) (lf 3227993)) (node (node (lf 14563942553) (lf 9371972909123995729972) (lf 14563942553) (lf 14563942553)) (node (lf 98531217785703672605851654) (lf 140752723673156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 8560181070686570725444) (lf 62129856716849) (lf 62129856716849)) (lf 12483338298)) (node (node (lf 12416524455) (lf 9298185951520720978006) (lf 12416524455) (lf 12416524455)) (node (lf 52232238784583) (lf 140749837549582) (lf 52232238784583) (lf 52232238784583)) (lf 139104664395965) (lf 125353251962980))) (node (node (node (lf 1646737) (lf 139652339056726) (lf 1646737) (lf 1646737)) (node (lf 12550824083) (lf 1022435872735952918) (lf 12550824083) (lf 12550824083)) (node (lf 69825364418639) (lf 792721501656055840) (lf 69825364418639) (lf 69825364418639)) (lf 3424565)) (node (node (lf 1812111379) (lf 7896044228741662457902) (lf 1812111379) (lf 1812111379)) (node (lf 1040447) (lf 140749300326448) (lf 1040447) (lf 1040447)) (node (lf 909411) (lf 140749300285488) (lf 909411) (lf 909411)) (lf 3506533)) (node (node (lf 88521357582479) (lf 9298122885732774887482) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973286981) (lf 15235514462) (lf 5973286981) (lf 5973286981)) (node (lf 2023635) (lf 972891875030270032) (lf 2023635) (lf 2023635)) (lf 835589)) (node (node (lf 1532075) (lf 9372081021903331885156) (lf 1532075) (lf 1532075)) (node (lf 1712209) (lf 1153003977911222292) (lf 1712209) (lf 1712209)) (lf 1153061709118619838) (lf 15302115428))))) (node (node (node (node (node (lf 90119) (lf 98967723868206) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 1022395190134030348) (lf 12550758539) (lf 12550758539)) (node (lf 12396576851988690042896) (lf 7231862348601457147924) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162371)) (node (node (lf 1138699) (lf 17046683738) (lf 1138699) (lf 1138699)) (node (lf 11363716799950764785700) (lf 1022405086678351898) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 17248788689) (lf 972878685319921696) (lf 17248788689) (lf 17248788689)) (lf 3424567)) (node (node (lf 10403094675) (lf 9297996778346138517550) (lf 10403094675) (lf 10403094675)) (node (lf 8523341871) (lf 104465953480766) (lf 8523341871) (lf 8523341871)) (node (lf 811051) (lf 972880885953790012) (lf 811051) (lf 811051)) (lf 3309929)) (node (node (lf 105014032031887) (lf 9298185936127558189114) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512069) (lf 140753058463843) (lf 13490512069) (lf 13490512069)) (node (lf 1859795) (lf 140751447769168) (lf 1859795) (lf 1859795)) (lf 16912539772))) (node (node (node (lf 1597579) (lf 117659824472116) (lf 1597579) (lf 1597579)) (node (lf 1062952877965000868) (lf 124809334849548) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 117661905731730) (lf 1153035863748902932) (lf 117661905731730) (lf 117661905731730)) (lf 3195149)) (node (node (lf 9887797105876965343236) (lf 95668115554350) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3422871575) (lf 101165807984672) (lf 3422871575) (lf 3422871575)) (node (lf 1876195) (lf 828759099465662500) (lf 1876195) (lf 1876195)) (lf 3195205)) (node (node (lf 810731505810817156) (lf 9298185929530488422446) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926021586976) (lf 1022424880169648188) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584194661) (lf 140750777417798) (lf 7584194661) (lf 7584194661)) (lf 3375481)) (node (node (lf 55528894308389) (lf 113257214541902) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980235) (lf 1153018271025725452) (lf 13758980235) (lf 13758980235)) (lf 16980549813) (lf 1026919680013271092))) (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (node (lf 105015240155279) (lf 124804099981326) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 120958628315158) (lf 119311441649815) (lf 119311441649815)) (lf 3227927)) (node (node (lf 7600770206283894702214) (lf 113260301697102) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 32439015923739) (lf 1022421580024102948) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208364209916567371846) (lf 1153025969352065062) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3244369)) (node (node (lf 2214797333) (lf 963869282075836468) (lf 2214797333) (lf 2214797333)) (node (lf 125907840344261) (lf 1022424880303865918) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584210991) (lf 1153035866433257532) (lf 7584210991) (lf 7584210991)) (lf 3408255)) (node (node (lf 95668787273862) (lf 139646433181780) (lf 95668787273862) (lf 95668787273862)) (node (lf 121510062301325) (lf 1153012773601722382) (lf 121510062301325) (lf 121510062301325)) (lf 14020088513050675347516) (lf 963883575726948357))) (node (node (node (lf 79791760605869320014184452) (lf 14362001492) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879702673) (lf 140752723279892) (lf 11879702673) (lf 11879702673)) (node (lf 14564384921) (lf 7674728324857902694426) (lf 14564384921) (lf 14564384921)) (lf 3260709)) (node (node (lf 10805715087) (lf 1135032461027147876) (lf 10805715087) (lf 10805715087)) (node (lf 8389107765) (lf 124809335062566) (lf 8389107765) (lf 8389107765)) (node (lf 15638233288) (lf 990899681972748336) (lf 15638233288) (lf 15638233288)) (lf 3440987)) (node (node (lf 1270064574753816586) (lf 9298077849736501100602) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7896134315035445444742) (lf 1044959921408114758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 958563) (lf 140750642462788) (lf 958563) (lf 958563)) (lf 13825531982)) (node (node (lf 12416589993) (lf 125351842578522) (lf 12416589993) (lf 12416589993)) (node (lf 114912858300615) (lf 882783598598979598) (lf 114912858300615) (lf 114912858300615)) (lf 9335178535360133824700) (lf 138546787516421)))) (node (node (node (node (lf 548875) (lf 11677630510) (lf 548875) (lf 548875)) (node (lf 11476967565) (lf 1022405085738827788) (lf 11476967565) (lf 11476967565)) (node (lf 14027448521) (lf 1153018271562596372) (lf 14027448521) (lf 14027448521)) (lf 3326211)) (node (node (lf 9597722763) (lf 139653278580836) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 124806919045146) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564335777) (lf 1153024869437767712) (lf 14564335777) (lf 14564335777)) (lf 3440955)) (node (node (lf 12013723795) (lf 95665028497454) (lf 12013723795) (lf 12013723795)) (node (lf 140200551768223) (lf 124808529903696) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958125) (lf 936853188446388286) (lf 1958125) (lf 1958125)) (lf 3375473)) (node (node (lf 855771900802187406) (lf 9372080998813587701818) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14027399365) (lf 7674485122781442850828) (lf 14027399365) (lf 14027399365)) (node (lf 2007157) (lf 127558113624158) (lf 2007157) (lf 2007157)) (lf 10604118021))) (node (node (node (lf 7158066364012550996100) (lf 12080513076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877964951692) (lf 1022398488803180558) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 48933972254741) (lf 1153049057888632852) (lf 48933972254741) (lf 48933972254741)) (lf 3211535)) (node (node (lf 918813498284261508) (lf 1135002774213197870) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 170428463366166) (lf 1022424878290599968) (lf 170428463366166) (lf 170428463366166)) (node (lf 57731139018789) (lf 120958628429860) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 10256777027746147745798) (lf 1135002771931398190) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 1022431477239513148) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 120960776077400) (lf 7315693645) (lf 7315693645)) (lf 3473785)) (node (node (lf 10773348927598900822020) (lf 1135020364117262414) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 1153024868095590412) (lf 1679437) (lf 1679437)) (lf 206715971502168) (lf 1135006070465789957))) (node (node (node (lf 1368199) (lf 125358016593996) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715651750) (lf 1022407285298987028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068102) (lf 1153024868766679062) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162395)) (node (node (lf 1187857) (lf 10603937876) (lf 1187857) (lf 1187857)) (node (lf 105016045559963) (lf 124809335046180) (lf 105016045559963) (lf 105016045559963)) (node (lf 62129454243941) (lf 936849889374634032) (lf 62129454243941) (lf 62129454243941)) (lf 3391829)) (node (node (lf 10805780631) (lf 1135006070466052148) (lf 10805780631) (lf 10805780631)) (node (lf 1026932878448541828) (lf 140752723623998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523735119) (lf 140750105591868) (lf 8523735119) (lf 8523735119)) (lf 3539327)) (node (node (lf 3288670247) (lf 7517028436) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1153018271159943182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141304224719085) (lf 7516880901))) (node (node (node (lf 1646727) (lf 917588) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 1022408384944848918) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 1153049058291286042) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227943)) (node (node (lf 11879456909) (lf 138549069316208) (lf 11879456909) (lf 11879456909)) (node (lf 16980091061) (lf 124806919225392) (lf 16980091061) (lf 16980091061)) (node (lf 15638003880) (lf 1153030368069730352) (lf 15638003880) (lf 15638003880)) (lf 3318163)) (node (node (lf 86871821664394) (lf 9298086856935755857978) (lf 86871821664394) (lf 86871821664394)) (node (lf 963883583311200390) (lf 124808529166416) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 679987) (lf 1153035867104346182) (lf 679987) (lf 679987)) (lf 1106004)) (node (node (lf 3154468899) (lf 138546787516506) (lf 3154468899) (lf 3154468899)) (node (lf 131405666967695) (lf 990906276760911886) (lf 131405666967695) (lf 131405666967695)) (lf 1720444884831944766) (lf 12080889908)))) (node (node (node (node (lf 1138821) (lf 11677777966) (lf 1138821) (lf 1138821)) (node (lf 12685025421) (lf 124806918930444) (lf 12685025421) (lf 12685025421)) (node (lf 941365585509941392) (lf 120958628298772) (lf 941365585509941392) (lf 941365585509941392)) (lf 3383707)) (node (node (lf 10403045515) (lf 16912449648) (lf 10403045515) (lf 10403045515)) (node (lf 134702591025301) (lf 1022425977399590938) (lf 134702591025301) (lf 134702591025301)) (node (lf 120960776274080) (lf 7674737335355692335136) (lf 120960776274080) (lf 120960776274080)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 9298122879135705120814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650795946142) (lf 14765457507) (lf 139650795946142) (lf 139650795946142)) (node (lf 1958115) (lf 1044939579503476798) (lf 1958115) (lf 1958115)) (lf 3482023)) (node (node (lf 158331889188880) (lf 1026932872072429644) (lf 158331889188880) (lf 158331889188880)) (node (lf 15638077641) (lf 1153002877862707212) (lf 15638077641) (lf 15638077641)) (lf 958517) (lf 810743599364210734))) (node (node (node (lf 303109) (lf 113262180548666) (lf 303109) (lf 303109)) (node (lf 34637904994319) (lf 1022408384407977998) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 8560009908611962896406) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 9961593089371192508422) (lf 102265185271866) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416614552) (lf 124809335013408) (lf 12416614552) (lf 12416614552)) (node (lf 128108474179749) (lf 1153024869706203172) (lf 128108474179749) (lf 128108474179749)) (lf 3260743)) (node (node (lf 7895918115861830975622) (lf 7896044232040197341236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161633475) (lf 103360737558588) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 127558114279528) (lf 1941733) (lf 1941733)) (lf 3375485)) (node (node (lf 15369412773) (lf 113257214689358) (lf 15369412773) (lf 15369412773)) (node (lf 12249124496039062568972) (lf 1044956069225103372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1040507) (lf 102263507779642))) (node (node (node (lf 139269) (lf 13825114190) (lf 139269) (lf 139269)) (node (lf 8781505959233624260750) (lf 846758100450377748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270018969750) (lf 1153049058022850582) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178785)) (node (node (lf 5435957263) (lf 117658348109910) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150620029082) (lf 1022413883576811558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 62129454243881) (lf 1044936280431722544) (lf 62129454243881) (lf 62129454243881)) (lf 3424599)) (node (node (lf 12416393365) (lf 98963563429940) (lf 12416393365) (lf 12416393365)) (node (lf 56630151012419) (lf 124809335308356) (lf 56630151012419) (lf 56630151012419)) (node (lf 17114718383) (lf 1044956072580546622) (lf 17114718383) (lf 17114718383)) (lf 11678048302)) (node (node (lf 7046832169) (lf 1135024762163773526) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 120958628249614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141304224653501) (lf 1026938371845161046))) (node (node (node (lf 1646725) (lf 125358687682646) (lf 1646725) (lf 1646725)) (node (lf 12148170915) (lf 1022424877619511318) (lf 12148170915) (lf 12148170915)) (node (lf 52232909938767) (lf 7305703374689027883040) (lf 52232909938767) (lf 52232909938767)) (lf 3309873)) (node (node (lf 14027202705) (lf 810743597954924590) (lf 14027202705) (lf 14027202705)) (node (lf 4228341807) (lf 1022431476434206768) (lf 4228341807) (lf 4228341807)) (node (lf 1007725) (lf 1153040263674527792) (lf 1007725) (lf 1007725)) (lf 3391845)) (node (node (lf 88521357615255) (lf 1135009369000935482) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286983) (lf 124809066037336) (lf 5973286983) (lf 5973286983)) (node (lf 2007251) (lf 140750776680518) (lf 2007251) (lf 2007251)) (lf 1106010)) (node (node (lf 3959775243) (lf 1144039658134224996) (lf 3959775243) (lf 3959775243)) (node (lf 1071971074416656526) (lf 140752253468686) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 141304358887615) (lf 1294420)))) (node (node (node (node (lf 1204359) (lf 102266661453876) (lf 1204359) (lf 1204359)) (node (lf 15906349221) (lf 1022424876948422668) (lf 15906349221) (lf 15906349221)) (node (lf 6107619411) (lf 990899680093700116) (lf 6107619411) (lf 6107619411)) (lf 3260681)) (node (node (lf 13624369291) (lf 918829992099020846) (lf 13624369291) (lf 13624369291)) (node (lf 9002839869819446395028) (lf 1044959918455324698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 827491) (lf 1153035864554209312) (lf 827491) (lf 827491)) (lf 3473729)) (node (node (lf 10182981044251920580612) (lf 1135002771931217966) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094042145) (lf 17181376611) (lf 4094042145) (lf 4094042145)) (node (lf 1859755) (lf 936857586492899398) (lf 1859755) (lf 1859755)) (lf 3473779)) (node (node (lf 2617548835) (lf 112157703061580) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 828759097855049740) (lf 6107537483) (lf 6107537483)) (lf 7852564565) (lf 95666437783598))) (node (node (node (lf 1351813) (lf 125356808634426) (lf 1351813) (lf 1351813)) (node (lf 105015240155307) (lf 1022424877082640398) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 1153018271696814102) (lf 48934106488855) (lf 48934106488855)) (lf 3293461)) (node (node (lf 113810124955787) (lf 102265185501242) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638710399003) (lf 1022408385884373028) (lf 34638710399003) (lf 34638710399003)) (node (lf 8707908163813707907236) (lf 855785095410728998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490125)) (node (node (lf 1253401) (lf 9371783757939645825076) (lf 1253401) (lf 1253401)) (node (lf 97926090784102505085681668) (lf 140750105632828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 1153025970828460092) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 6912598055) (lf 117654589980756) (lf 6912598055) (lf 6912598055)) (node (lf 121509793849485) (lf 1153003977508569102) (lf 121509793849485) (lf 121509793849485)) (lf 2089211) (lf 1026932874152804428))) (node (node (node (lf 598033) (lf 13825261646) (lf 598033) (lf 598033)) (node (lf 7583703087) (lf 1022435872601735188) (lf 7583703087) (lf 7583703087)) (node (lf 5973385289) (lf 855785094605422618) (lf 5973385289) (lf 5973385289)) (lf 3326241)) (node (node (lf 3288604689) (lf 125354929586266) (lf 3288604689) (lf 3288604689)) (node (lf 1548349) (lf 1022424878693253158) (lf 1548349) (lf 1548349)) (node (lf 7047258185) (lf 855780692532379696) (lf 7047258185) (lf 7047258185)) (lf 3277145)) (node (node (lf 14564139161) (lf 1135006070466199604) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 1022431477910601798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454063665) (lf 1153030369411907652) (lf 62129454063665) (lf 62129454063665)) (lf 12483354682)) (node (node (lf 15637749927) (lf 117655261200470) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 1153024868229808142) (lf 44535523106831) (lf 44535523106831)) (lf 139104127525053) (lf 1135032458745249797))) (node (node (node (lf 1384601) (lf 15301640282) (lf 1384601) (lf 1384601)) (node (lf 1482805) (lf 124809334931478) (lf 1482805) (lf 1482805)) (node (lf 1576329145188270158) (lf 8560081971703559094304) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3473717)) (node (node (lf 1812127763) (lf 837765194242801710) (lf 1812127763) (lf 1812127763)) (node (lf 8523341871) (lf 140752723509296) (lf 8523341871) (lf 8523341871)) (node (lf 1007727) (lf 1153049059767681072) (lf 1007727) (lf 1007727)) (lf 3359079)) (node (node (lf 105014166282391) (lf 102262098313274) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047028805) (lf 127558584336488) (lf 7047028805) (lf 7047028805)) (node (lf 2023603) (lf 1153040265822011472) (lf 2023603) (lf 2023603)) (lf 1106022)) (node (node (lf 11745452195) (lf 138546787516518) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434573) (lf 6493974571253223391252) (lf 62127843434573) (lf 62127843434573)) (lf 1153061709118554302) (lf 1294438))))) (node (node (node (node (node (lf 548871) (lf 102266258800686) (lf 548871) (lf 548871)) (node (lf 12685025451) (lf 1022398488668962828) (lf 12685025451) (lf 12685025451)) (node (lf 12396716465226540187664) (lf 828759098391920660) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195139)) (node (node (lf 1006739467) (lf 15301656676) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950764785684) (lf 1022407285701640218) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14832771233) (lf 120958628397088) (lf 14832771233) (lf 14832771233)) (lf 3473719)) (node (node (lf 12013707411) (lf 9371783754641110941742) (lf 12013707411) (lf 12013707411)) (node (lf 105015911243935) (lf 124807724597316) (lf 105015911243935) (lf 105015911243935)) (node (lf 1007659) (lf 120958897029180) (lf 1007659) (lf 1007659)) (lf 3391851)) (node (node (lf 105014031999119) (lf 9371972912422530613306) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399367) (lf 140753059471464) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 1153049061915164752) (lf 1859763) (lf 1859763)) (lf 17046757502))) (node (node (node (lf 1335443) (lf 12080332852) (lf 1335443) (lf 1335443)) (node (lf 1062946280492531852) (lf 124803965763596) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 48933972369477) (lf 1044956069761974292) (lf 48933972369477) (lf 48933972369477)) (lf 3244301)) (node (node (lf 1207006482650996740) (lf 1026916383156109358) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 4228177943) (lf 124806919094304) (lf 4228177943) (lf 4228177943)) (node (lf 1859779) (lf 1153018272636338212) (lf 1859779) (lf 1859779)) (lf 3227973)) (node (node (lf 98966046916740) (lf 9371972905825460846638) (lf 98966046916740) (lf 98966046916740)) (node (lf 175925887369248) (lf 891816086956720188) (lf 175925887369248) (lf 175925887369248)) (node (lf 8389533805) (lf 120960239206480) (lf 8389533805) (lf 8389533805)) (lf 3408249)) (node (node (lf 10773132748219717271556) (lf 1135020364117213262) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893198019) (lf 120958628233228) (lf 13893198019) (lf 13893198019)) (lf 16443547829) (lf 98963563118597))) (node (node (node (lf 581639) (lf 13690896460) (lf 581639) (lf 581639)) (node (lf 131403519221903) (lf 1044959917650018318) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415255) (lf 101165136855062) (lf 135804250415255) (lf 135804250415255)) (lf 3277079)) (node (node (lf 7600842263877932630150) (lf 113260301779022) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665770) (lf 1022424878559035428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13208364209916567371814) (lf 8560181054193896308774) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3260753)) (node (node (lf 5972893717) (lf 98962086985780) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 1022431477373730878) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523735143) (lf 1153040264479834172) (lf 8523735143) (lf 8523735143)) (lf 3441023)) (node (node (lf 95668720124038) (lf 125351171489876) (lf 95668720124038) (lf 95668720124038)) (node (lf 121509793800333) (lf 828759097989267470) (lf 121509793800333) (lf 121509793800333)) (lf 1711436586065756220) (lf 963883579015348302))) (node (node (node (lf 1187975) (lf 737364) (lf 1187975) (lf 1187975)) (node (lf 97318457376912) (lf 1022401787874983958) (lf 97318457376912) (lf 97318457376912)) (node (lf 119311374549144) (lf 8560172040397571784730) (lf 119311374549144) (lf 119311374549144)) (lf 3309861)) (node (node (lf 11879456911) (lf 1144039660281905252) (lf 11879456911) (lf 11879456911)) (node (lf 12685107381) (lf 124805710594086) (lf 12685107381) (lf 12685107381)) (node (lf 15638233256) (lf 882802290296651824) (lf 15638233256) (lf 15638233256)) (lf 3473755)) (node (node (lf 102815008776339) (lf 927843783457488954) (lf 102815008776339) (lf 102815008776339)) (node (lf 927851487757353094) (lf 140752723689542) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 958547) (lf 1153049061109858372) (lf 958547) (lf 958547)) (lf 688133)) (node (node (lf 15637815465) (lf 1144039658134208602) (lf 15637815465) (lf 15637815465)) (node (lf 114912858300559) (lf 7969885230639977381902) (lf 114912858300559) (lf 114912858300559)) (lf 2089087) (lf 138547391594608)))) (node (node (node (node (lf 286739) (lf 117659421818926) (lf 286739) (lf 286739)) (node (lf 12684976269) (lf 1022407284762116108) (lf 12684976269) (lf 12684976269)) (node (lf 14027448465) (lf 846777894948012052) (lf 14027448465) (lf 14027448465)) (lf 3416479)) (node (node (lf 10403029131) (lf 917606) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447573) (lf 846761398985261082) (lf 103916265447573) (lf 103916265447573)) (node (lf 17248755873) (lf 8560145022098342395936) (lf 17248755873) (lf 17248755873)) (lf 3473723)) (node (node (lf 14161207443) (lf 1135002771931168814) (lf 14161207443) (lf 14161207443)) (node (lf 105015844126878) (lf 118759604641880) (lf 105015844126878) (lf 105015844126878)) (node (lf 1941731) (lf 972881985465417790) (lf 1941731) (lf 1941731)) (lf 3408241)) (node (node (lf 855771900802154638) (lf 1135019264605585484) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14564270277) (lf 7674512144379207122956) (lf 14564270277) (lf 14564270277)) (node (lf 1024117) (lf 17181671518) (lf 1024117) (lf 1024117)) (lf 10604290160))) (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 1022399588314824718) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 6493974572352735019030) (lf 64327403610133) (lf 64327403610133)) (lf 3244303)) (node (node (lf 1171471) (lf 98966650535988) (lf 1171471) (lf 1171471)) (node (lf 1396149972701069334) (lf 1022425977802244128) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 107598678076773038304280644) (lf 1044936279626416164) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 118207768879251) (lf 9372080992216517935150) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 972880880249536572) (lf 13624713411) (lf 13624713411)) (node (lf 8389501005) (lf 118759604600920) (lf 8389501005) (lf 8389501005)) (lf 3539321)) (node (node (lf 12148056227) (lf 1026933971584057422) (lf 12148056227) (lf 12148056227)) (node (lf 44535388872717) (lf 7674728317161321299980) (lf 44535388872717) (lf 44535388872717)) (lf 25233883240) (lf 1135006071070359604))) (node (node (node (lf 1630343) (lf 13691125836) (lf 1630343) (lf 1630343)) (node (lf 8781442908838841073806) (lf 1022408384810631188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 972895731106496662) (lf 8560181045397803286550) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195163)) (node (node (lf 1140973581) (lf 10604036180) (lf 1140973581) (lf 1140973581)) (node (lf 103916399648923) (lf 124805576376356) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274597) (lf 972878686393663536) (lf 7047274597) (lf 7047274597)) (lf 3424597)) (node (node (lf 12416393367) (lf 1144013269855010868) (lf 12416393367) (lf 12416393367)) (node (lf 1026932878649892996) (lf 1022425980218163268) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8523735087) (lf 1153049060572987452) (lf 8523735087) (lf 8523735087)) (lf 102263507337223)) (node (node (lf 7046766631) (lf 138546787434580) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 855785093800116238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141304224719069) (lf 8926396500))) (node (node (node (lf 1187973) (lf 16912449620) (lf 1187973) (lf 1187973)) (node (lf 483379) (lf 124806919012374) (lf 483379) (lf 483379)) (node (lf 104576584825607806998102042) (lf 6494001599448057430048) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3309863)) (node (node (lf 14026940557) (lf 139648580960368) (lf 14026940557) (lf 14026940557)) (node (lf 138551150198964) (lf 846773493613166640) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108407095464) (lf 990906279042613296) (lf 128108407095464) (lf 128108407095464)) (lf 3342687)) (node (node (lf 102265185853586) (lf 963872580610719802) (lf 102265185853586) (lf 102265185853586)) (node (lf 1646665) (lf 1044959922079203408) (lf 1646665) (lf 1646665)) (node (lf 13651140117477859147826) (lf 972886377472131142) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 14362001415)) (node (node (lf 3959808043) (lf 139646433362010) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074416656582) (lf 1153035863346249742) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 14093884496544365527102) (lf 12483543098)))) (node (node (node (node (lf 1204357) (lf 11677859886) (lf 1204357) (lf 1204357)) (node (lf 15906349233) (lf 846753702403866636) (lf 15906349233) (lf 15906349233)) (node (lf 1728595) (lf 1044936278552674324) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 11476787339) (lf 17046683760) (lf 11476787339) (lf 11476787339)) (node (lf 6936804533563976614036) (lf 1022431474957811738) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 140752254075040) (lf 8560181050895361425440) (lf 140752254075040) (lf 140752254075040)) (lf 3375425)) (node (node (lf 1220629) (lf 1026916379263713326) (lf 1220629) (lf 1220629)) (node (lf 4228358193) (lf 15235514552) (lf 4228358193) (lf 4228358193)) (node (lf 1958091) (lf 140750240546878) (lf 1958091) (lf 1958091)) (lf 3359091)) (node (node (lf 10805829785) (lf 1026932872743518284) (lf 10805829785) (lf 10805829785)) (node (lf 15638143177) (lf 6493974566855176880140) (lf 15638143177) (lf 15638143177)) (lf 8389566565) (lf 837765197128482862))) (node (node (node (lf 565253) (lf 12482936890) (lf 565253) (lf 565253)) (node (lf 34637770711055) (lf 1022413881966198798) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106587159) (lf 7305658333195195957270) (lf 48934106587159) (lf 48934106587159)) (lf 3195157)) (node (node (lf 9961593105863934074886) (lf 963872585442574394) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416516248) (lf 124805307940896) (lf 12416516248) (lf 12416516248)) (node (lf 134705543946405) (lf 828759099599880230) (lf 134705543946405) (lf 134705543946405)) (lf 3293511)) (node (node (lf 963853893275631750) (lf 837768492777685044) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1613893) (lf 124807186989116) (lf 1613893) (lf 1613893)) (node (lf 16980484301) (lf 17181671608) (lf 16980484301) (lf 16980484301)) (lf 3391869)) (node (node (lf 8412526037914533249156) (lf 1135020364117360718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 1153049057351761932) (lf 114912724082829) (lf 114912724082829)) (lf 1007707) (lf 1135009369605242938))) (node (node (node (lf 204805) (lf 117661569302606) (lf 204805) (lf 204805)) (node (lf 1450033) (lf 1022424877485293588) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 828759098794573850) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211553)) (node (node (lf 2214731789) (lf 1026938373388664918) (lf 2214731789) (lf 2214731789)) (node (lf 9224227824150619963546) (lf 124806919143462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274537) (lf 140749837828144) (lf 7047274537) (lf 7047274537)) (lf 3178841)) (node (node (lf 14563877013) (lf 1135006070466101300) (lf 14563877013) (lf 14563877013)) (node (lf 56630687948871) (lf 124807723860036) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040714415) (lf 7674737355146901635140) (lf 16040714415) (lf 16040714415)) (lf 12080685108)) (node (node (lf 11342766245) (lf 1026938369630568534) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 101164599984142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141304224522429) (lf 117656804704342))) (node (node (node (lf 1253521) (lf 14362132566) (lf 1253521) (lf 1253521)) (node (lf 12148170899) (lf 1022425977131155478) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451415) (lf 7674638256163890004000) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 1204243) (lf 9297969756748374245422) (lf 1204243) (lf 1204243)) (node (lf 8523341883) (lf 124809335144496) (lf 8523341883) (lf 8523341883)) (node (lf 893003) (lf 1044956071641022512) (lf 893003) (lf 893003)) (lf 3424613)) (node (node (lf 88521357615247) (lf 8412679170193105797178) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028807) (lf 1044959922616074328) (lf 7047028807) (lf 7047028807)) (node (lf 2007219) (lf 1153049061244076102) (lf 2007219) (lf 2007219)) (lf 15301910628)) (node (node (lf 1433771) (lf 1135032458745348196) (lf 1433771) (lf 1433771)) (node (lf 1071971074416623758) (lf 140747018584078) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1153061709118619886) (lf 14362591318)))) (node (node (node (node (lf 1597575) (lf 112162266251316) (lf 1597575) (lf 1597575)) (node (lf 15906152589) (lf 1022425976460066828) (lf 15906152589) (lf 15906152589)) (node (lf 6107586579) (lf 891794096388620308) (lf 6107586579) (lf 6107586579)) (lf 3293449)) (node (node (lf 7453250302387237781643) (lf 927837191353778222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 1022407286104293408) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 843875) (lf 1044956070567280672) (lf 843875) (lf 843875)) (lf 3522881)) (node (node (lf 83418980840614172431630340) (lf 1144009971320176686) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926021685296) (lf 17181728952) (lf 175926021685296) (lf 175926021685296)) (node (lf 1663147) (lf 972886383511928902) (lf 1663147) (lf 1663147)) (lf 3506547)) (node (node (lf 11208532131) (lf 1135019264605732940) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 7231916387398939181068) (lf 6107553867) (lf 6107553867)) (lf 7852564533) (lf 95666437931054))) (node (node (node (lf 1613957) (lf 12483084346) (lf 1613957) (lf 1613957)) (node (lf 97318524510351) (lf 1022431474152505358) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641372183) (lf 891813891356016662) (lf 52232641372183) (lf 52232641372183)) (lf 3326229)) (node (node (lf 113811198697611) (lf 1135009371282964538) (lf 113811198697611) (lf 113811198697611)) (node (lf 33539064487963) (lf 124806919127076) (lf 33539064487963) (lf 33539064487963)) (node (lf 9003056068993060733092) (lf 120958628446246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440975)) (node (node (lf 1677910037) (lf 7600977391653600460852) (lf 1677910037) (lf 1677910037)) (node (lf 97926681079912863791333380) (lf 140752723607612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211047) (lf 1153029269363392572) (lf 7584211047) (lf 7584211047)) (lf 3539325)) (node (node (lf 88859811084653856798556166) (lf 117655261069396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 6493974567954688507918) (lf 121510062301381) (lf 121510062301381)) (lf 2056379) (lf 112159112429644))) (node (node (node (lf 335897) (lf 13825343566) (lf 335897) (lf 335897)) (node (lf 7583703057) (lf 124809334915092) (lf 7583703057) (lf 7583703057)) (node (lf 5973385241) (lf 120958628347930) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 5436088337) (lf 10604118106) (lf 5436088337) (lf 5436088337)) (node (lf 4094124085) (lf 1022425978204897318) (lf 4094124085) (lf 4094124085)) (node (lf 7584161865) (lf 1153025970023153712) (lf 7584161865) (lf 7584161865)) (lf 3293529)) (node (node (lf 1269787) (lf 1135006070466281524) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 1022435875957178438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13577312605488510992464) (lf 936856480941473860) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 13690830853)) (node (node (lf 11879653541) (lf 1135024762163871830) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 1153025967741452302) (lf 52232238784527) (lf 52232238784527)) (lf 9445872513900345131228) (lf 1135032459349426276))) (node (node (node (lf 1646745) (lf 835674) (lf 1646745) (lf 1646745)) (node (lf 33538661834773) (lf 124804636852246) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832836817) (lf 1153018272367902752) (lf 14832836817) (lf 14832836817)) (lf 3522869)) (node (node (lf 3422740499) (lf 8412553062806469427246) (lf 3422740499) (lf 3422740499)) (node (lf 4228341807) (lf 140754334122032) (lf 4228341807) (lf 4228341807)) (node (lf 909387) (lf 855787295641944124) (lf 909387) (lf 909387)) (lf 3408231)) (node (node (lf 105014166282383) (lf 1135009369000984634) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973352521) (lf 17181728988) (lf 5973352521) (lf 5973352521)) (node (lf 2056419) (lf 120960238469200) (lf 2056419) (lf 2056419)) (lf 1089648)) (node (node (lf 12550791339) (lf 139646433362022) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434569) (lf 828750302298767380) (lf 62127843434569) (lf 62127843434569)) (lf 1148555360443678910) (lf 1294448))))))
set_option maxRecDepth 524288 in
private def p24267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c3124e3f809238fa716c5551c591cde2de87369c2b129470a4ddd809e3772705c1fb1c1537c62ab8df08277012c09d4e038b76380a6ecc5bf1bb1070602681c0838701340e141c7809a071a1b4c04f06d10db6027836c86cf013c1b34365809e0d921b5c04f06d50cc602783308bf716f42fd45f98b7a17e22fec5bd0bf917de2de85f68bff16f42ff41c5809a071216dc5bf05b502b601c80ac824f00ec09341238076048a063c049018d032e02480ca9b6700ec6d94135809604d209bc04b026d04e602581388193012406440c38092030a062c0490189049601d81248267012c0994129807604a225dc4a5097512fe25284be836f00f40db4349807e0d221a3c03f068d0d3601f834c869700fc1a5434f807e0d3a169c5bf05a50b562df82d485af16fc16b42d98b7e0b6225ec4a50979130625284c08bcb16ec2f245e38b76178a2f0c5bb0bc1177e2dd85de8dd3013437446058c0a004a750c0c3012f025c04c852086670da425383330b153a7e21084230059027e28e851b013e38121d5c335075600842124e9d8a8e131a737c09901893316027844e9847127424f89f297bf2f7c1198cc4983f00941d48e6e9773308c5dc83dd183d3a6e27386f29d33127c2a581bd098d3a5e2cb852b0b8b16cc2e24e95873e3652749c1ef1c85171e2d985c69b4307bc6d04e9188ee17a2747c73f0c260c7a746c26d05093a2e0bb8dc89d1339347424e878cee0a12742c26b05513a0e339868e9b6b36d42b74e8183962ba273fc23f048a0b6a739c0651ce6029a37ccdaf0d2d18ae38a86f8816b0104398862b016939f602080b49cf7151c262461b8e46186c032465d8d92065434a865c9cb7019472d81a68def1bdc395873a848309040e04e798dae190639886408e331ce438c856e9cef0654733ce670c8939d636c86378e6618da739ce650c3139c607c812c8c4b0544099410982121892737c36907f139b615587470d0b1cac342471b8e561c6c2b746798e7219e236dc7230db539ae32a8e698e6218aa733c7230cb11b0e3618e658e661892731c0f30105398631287330c85397e23b84791351397603281a91cb7198430c461d80ca187436e4e598db61c8c3624e5784fa0ac2331c7230cc5395607480829b27364c18f417182ba020a0b7c171004205ba729cd950b3213dc2e14e5183a2069a70bc5bd0aaa385a2f6c5b9060217b2727c1f3034d1b5639586d48d271a843494e4d8d0e1c0e38a87029bcf16e41808de69c970bec6fb4e499b5e1cd2723c1b91c8b158412b824c9c8716e41798de69c8316fc2f0857705a537ae24f8dea9c7f039c0624e3d86ae131271dc4cd0ac138e60f282b89c6f0e841e64e358722020a326c7310c9938ce32d8e318c3a0192717c1e309d938b62df83090bf91c262a085e88a171c2428547378b5617da307c60f0e6d38ae1fe85629c5316fc2f2857703f60b62713c1ff0a4138962df81ff061215542ff857d05b5388e06083f49c4316fc0ff83090aaa0b4c2be85fe8dc31d0c37045ef8b6a17ba09dc10b027511562df830b0bfd113e22a857b089d17ae2a785b5060a17aa70fc3a9074e00b270ec5b50b86377c70dc5b50a8e17aa264c49f099138661d08df89c2f0c242fc4e1583ba075c25d46e989520702308c6110dd11d06297861588f216d470985c30e6a18543a0869e9c2711e41cf854d0b6a159c2f48dad08d11b8e39c86e29c230e941d1802c9c1f17a46d6cdad0dc53836014816c9c170bac29c82249c1313342634e078e021d1a702c4a7095200b235dc7150d75380e23885370bc538061fd83f49bff15846fec7370e721c3a6fdc4e70e1937e629d8dcc9bef15046fac5b50bd537ce2da82fb0bd537c606081ff060e09426f7c1ff04a137b625285351b99377e6ef87408e031cac38042b5856a142a6f5c357099137a607682669bcf09bc1634de583de09bc16545e98b6a17a26f1c3fb0abd37863708ddf8e861cd2339c7150ce51876385861c9bbb0cb41b342a1807a075c0cf81b6852f0a5c2bb82a09bb718dc084c7330cad041e08481070b15376613982d29baf0e1c1f484149bab15f42c4844c9ba731cc0ea8c889ba300ec0aa80829b9f01340fb81f90381324e0ec81d7044932466488c9306f2326a648c38106fa32426e6c5bf03f614826e5c04d1b950c4e18785550625372e0e1802b06d137260ac819a9b8f013c1c58082993b328c2ae8c9c9b8b02b429d82249b8703ac0cd4dc1856e01fc27646618e6619826dfc1d71b7d00060058001034d36fe026819f038536f602681db038600640414dbb809a07640e24005801a0014000806506b2185c357c7310d5d36e60fd822b044a0b6404780ed01591a262dd85310b4617822e5cdb70b961cd430a86890e2e0b1c282856e9b6f13cc27c856f058e36d638d872b0d1936ce08181269b63155c1fc4daf8e861a226d6c60f0e890d8e1b1802c9b5716fc17585390bc136a6139829e8973129425c4da78c8a1c8c317469f8b6a15342f446138c261a7a6d2c5b50bd9368e3a2868b8e721a2a6d0c26d058d367e1c884ec9b3b16d437086e30c2a183c39a87450b8613c42f44d9b8c561cc436047078b7e07ec16942b58e721c1a159c2b500fa0aca6ccc58f0a5e17126cbc5950b6136562db841b08d1364e34b84e78e861d02198c33106d91396272808109cd) (q (ReplayFast.packedGroup 6 0x99c0ef822a9f6b042c3124fb38206048a6ffc5271bfd3ec61bb861a9f5f02041334fad8a4e166c17285c49f57144428f82249f5314e42d285e4859f044404782cf02e53e9e38186209f4b04442c54fa381f204720d0c1a1036d075e0eb81c0896b12d42774fa187d60daa7cfc11b0012028a7cec445026d3e6e08281229f3303ec08e4f97811e02b27cac0871cfa02947c9ce650c593e4629a8521041a12ea7c7c0fd02ca04b432286509f1b023407180c49ecb15ac6d1cdf51b460b1a74fc09101de02b21b1ce9f1eca113409883629f17077c0db4dff9bfe170a7c4c26b05093e1e0a08f7701fa18bc322812c9c6b00fc71a4f858dde16ba6cec4771b393e0e212858a9f03107420c89c29eff13c46fa4db59b6a1c727bec61f0e491ce613787389ef7034c0688c769ef3055414782b89eef022c73e4f7581be03545df4f73885a208a602c033006e00d46024f7186fe2dba7b7c155053d3db653c843b16d93dae03f8081056d3d8603c8f609ed301e403b82b8938b107420c89c49ecf053c15b494f8b2616544a74f659d3e1142703ce1b1c0e1c4a7b1c57d0b1211427b0c077056d3d7e0f7823a9ebb01fc15b4dc1870a37027adc6ef0e8d3d660ce81a69eaf298c1418ad0868b12e41a28dc09ea307ec7a88daa9eab055c0944f5383f60b5a7a8c57705b13d3e172882c9e9b053409c4f4b81ca03227a4c6370c853d1e2d282e904e6178428982d89e8b074c7184f438b1e171a7a0c07704cd3cfe0ff82da9e7b042c09a4f3b8a320b6a79cc5390bc13cde0d184b09e6b0e5c2774f3384d61c6a284c50905953cc62cc85c69e5f16942f04f2d89f21712795c1f704513ca60fb82509e4f07dc2904f258aaa0c242ff4f23867612ca790c1b5053d3afe2d38ebe9e3f170c6ef8da49e0b17ec2fe857d1e0911a628184689e3b02340164f1b836a0a5a78cc14b02653c5e0da84ba9e2b06f474c8e4d9c9a0aa2789c49f0e35081610282d69e23166c2e34f0f8dde16c2786c58f1d4d3c2e28f8228859309bc1644f0982a204e2783c67f0add3c1628c82d29e07056415b4f0184e60a6a77fc2cd02dd087610e85209dfb05340994efb836a3be629a84c09def13dc2e1474b8c221d2c6d24ef58e8a183c2e14ef38a56165c2e14ef183f637620d7c1af04491cae20d872a9b3b163c6ce846909ee13fc2e18ddf0bd13bbe2d0871a8e5716643958d9d08d21d1477746a18d421b12777c4ff0bd13bb631584ae9dd711642d64ee99bbe1712773c32d06c93b962e28e4905911b4635d86d09d6b11c475a4ee38e361b942344c2b885a30aa770c6e308d13b7e29885a30bbd3b7671e8edb8b5a3b663638724868b14cc1a284b89daf07fc12a4ed58c221c5a75bc5311d6d3b4e04a80c29da3183c3934ecf829e04ca766ce5300520d9a274c1e909d13b2e14682b29d93164426785ae9d8f1bbc37246d584a2094c0fe81c28883107422d8d9508821b543724ec582aa0492065c09501953b0e2678e518a5a3942760c40b08e2126275fc1b505313af63a286e31b411cae371860f0e553aee303862c9d7319043064eb78b4612e275ac5370bbd3ace04a80c49d63102c1d083ee9d5f07741264ead8aaa1cda755c5550bf93aa625784310da61bea753c52f0b853a962c78e7f8a5e39fc750cde10b853a762a987369cff107473dc39d08d139ce1cf84689ce3042c0994e53889e113421181329ca30cec2574e4f83ce13b26f2c5530bed1afe35f86d50881371607380c887e3145c1f84dc1865a0da26dcc6050c1936de22d85ac9b430e746ca4c1f806239ca3a1c5bf1b711ce62d985ca8e67012475047318036307a395c5b31ca51ca601c8dc489eb13d46db472383ca370234fc4790d3d1c8624f8e9c8e3f16fc73f471d8b72368238ac0431ce11c4e24f8e7a84830134120470b806a393a37ec0351ca11bd60a782b085ff0bfc6f244af893a12ba08dc0330235131624f84c4835b00d40d641a9806a06a20d5c0350355069e01a81a6867f00dc19f433d806e0cf21a0c0370681028e01880a2814b00c405240a78062029a096c0430259047e019811e8167010405940b7808202da0dfc045037d0476019811c86b7011c1ad435d808e0d721acc04706b10d86023836086bf011c1af44c7893e131a366c7390d991bc639c86f48c3f1d0c30f46c78e861bf2340c7430d01182638586088d531c2c35446658e161992314c70b0c5118c638586308d6b1c2c36346b38e161ad2353c7230d4d19b6391866c8c8b1c8c32246398e4618e2350c7230d6519fe350867e8da71bc436946bd8de21af2285c7150a151c1638a87128ddf1cac394467b8e5619ea367c72b0d9d1a5634a86ee8d5b1a5435646c98d2a1b2235cc6950d711bb637687048ceb1bb433a466f8dda19ba333c6ed0ccd181e39986068d4b1ccc352464f8e66193a302c7310c0919a639886688adf1c842b747178e3e15ba310c71d0add187e38b856e80cb188403246198c3e019230bc61900c9183630b80648027183400946098c12004a305c60b0025181e30380129d470cec296859d076a028411581a30965382629f849f1c110b1e2dc82c6859716e416542c98b720b222e1c5b30b8517262d985c89b3316cc6cc446b8b6e11aa237c5b708dd11a62db846888db16dc23644b1893a12c2259c49d096539be0248e6e8c4b) (ReplayFast.packedGroup 6 0x2b5457c81cd15d12b560ea81cf15a9414e57c831d167541468138b6ea09f145428d83f501c6023423880aca09b191c0964a5194c6296c5288a4f0aba29644dac3db098626d2825d027170d41268138b76a08f01fc82349dd894a275c26c89dc9fbb14947ee5027894a409a823c081057141161ed84391345410e24884870bbd41060a6903f82fa066a81ec153025139e60968e7908c11a8621c86a0a04f409c81dc4d109b2221a81cc105024d40de06b8089014604260848194a06b0dcc30b500d894a12a4806502985da0acc81450339b5e19da818c021015940be0a0812ca05b011c0218a76937712944de84cf137540ae2bc858508a140a658b85d7163d409e2529025911e133c44450238952070a810c4a509c9407e0f182269d5314b419d8ea8a03b2d6c2168b78a0372ab42168ab29d131294253834a8eb30be474c81bd1d111d5e3ab875901051d563a98755010540661df838d0691402e01d900aa02f2d5456684ad16f940560aa8128a0271294416901190561334414500f82ba020c0f281e1044d40360f081b696eb2d8c5ba843d14fd402e082808f1c093fee2d185e49e2f169c78b4bbd80863fec5de461d8c3a1182350c37f07b60d64350840485430a84804c53509713e760a88f9ca00f00a409b500582a211142255003865a0d2a800c6a90db9112e1c4846688931124225858a9ff701145e28ffb1ece2f6a7fdc1db17b53fe632b863702353f960ed81c29fbf040c0a581369e1f09e410182d29c7b13040f184b89bc314ec1154d958b223f923f5c0e51da50646025804903211af617d8da51e1e1d1a2c4cfdf0e49105e20b88168af70ba47974441893e38f220bc8110af611042c484170d7a206c7f585190aa6202c1cf87eb061612c416d881902be149c2e18de108d9203e2a984548af711042bd86bd1ff2206a220c441102920163078fac88833fec402880f10221af440d90011b2a11d41ab84411019400635e881b09a212c440c852720020c2c3f550018afa3fac2d781fb0e4e0b4c30782dd0b893fee40886bd10360e641ce839f1012202c2a98ffb0af237e27ffc5c31ffb3b442d64ffb8d7a206c408839f1b2b202c2a98ff8900b2054268853f0d7a206c2d588111fd620142ff855310160e7c2d7872d0e4e1c0c38286e3098a12c440c8d950a4e0f6c2af4d959b2a2032402c81509a214fc35e881b0b563fac178830b0b5e1cb439287030d0213141a8844d08ae07ec0958625055609ec085826b05b20b9c4024ff988aa1faa269c1d309a53b762a1849f09a23b727fac14f0271362636387349acb1cf4382855e8e4314d411446bd901a12c440c85270a823fac2e1873d0e761cd438184e71bea204420d86bd102a16d47f5849f0e420a8c38d4c2b89b216b2409cd65185636223a1c6930e9a37d233ec31505a519e625888188bb316b476c84c48b9b154c1f744b19fd619f42d18813101a19e42ec86010b9e173440d88170a82136429285af0e5a18ac38284af096215842af83370676068c12b83fb10123eac1e645d98cf2178c7fa88070cfa168c409880d0cf2380c404833b0a5a12742d288050aee3fac2ec88110b6e106c3a184b31fda1bca3a1c75303461d0a2f1c5390bc53fd633e85a5100a09b42dc85a31026203433c8e0310120cec296849d1fd6204420d861f0de612bc26c88168cf319f416e85a310261694402880d0cf20bac40346799fd619e440b4ff39bea1404163467984da16e424e84d90a4a16bc39687270c5619e438c84af08560a1a5c2c67b0dde1c6c14384290b612bee2d786fb8dde1c4233ec8170cfa1af626888148cfb19f4300881b102e15047f582fb1ff10b1628282c50e3119f640b8eb510123fac294867d0d121784409850d0a22136440688110676106c1ce84af0de61bec36386bd0da60ec421883fb07fa116c405880f07de3a741a8881b0e26205233ec5391d6a202440688110b6e106c1ce8ff5170a136440984b909760cdc0d182dd0a523fac1768dab04222014403826d050a19f433b86bb0c3e0ec42ae8afa970b3fd4408880d083616dc7f58b851fe5188628586209feb2044406841b0b6e3fd440a4ff98b5e3fde7ad8df49feb132c24f8feb1fe70bb46d58805100e09b47f8c7190e4e16ba783cf8904d63c1a7f7c62b0dcd3fb6135861e8df31be418f4feb8b2620327f0c14f03d20ada7eec54109b23f746fa4e37881638da6d4cfe10e911c3e1398da90532055409146f18de21c3a7f4cf850e8d3f9e26c84b11fc616ba7f2c4d9095d3f8e37887269ddb3bb43964f378c563cda7f0c7050ac13f7e27385e89e2f14d478b4fdd9bf6157a087c10f021a162a7edc08d01c602b47c680c31fb30e842ab8fbc9faf0d647eac6b90c653f4e21680f9023d0f5e286851707a10f3e1eb8511079d197606f865d08093f4613c820305b13f3e0a981229f9b130c0df4fcb8a6a12ea7e4c659032919c626181bf06be1ae43384fc78062036c3064fc58a26147c1e9467582b2039471a464b8b4e130230cc6b90c95136e216832b06790fde03b80ac87e30fc41fb42618c3219d413044d3808a00d40ce84d3037e19a432f860d09b606a27e1cfc111a93d0603e8f409f83155418685fc9f7f143428b83d29f7b14ec7934fbb8d5a18fa72ec6970641134e01a84d3099a39727dcc15d056d02d604580b49f6f))) (q (ReplayFast.packedGroup 6 0x419a7cac0cf1f2919d60f4867489b70dd426d4fd382863f4a7e6c1cf1f99428617490e8896b052c85041e383c612d288dc1dd038542461c79090a23316ac7924f5983963d626cac5251b2911062a484409ea30bac7a84f7b81aa3dea7bac0e11ee91c5609f87148483076412042ff8b720bfa403c417100d445e0a98f9a977b01045de5003870a400a824c0e3209144561c78e889df7169c77d4ee7870a3b9a6eec3851bb9379e2ab80c104a91d0e18087431bcd443e16f825d221d444e172825d1d1e3eb277acef51be93ba67748df49d1b165474651119f7a0eec1134e75828e39d2887c2f50df21c72886c6930e7e171a797c2ed1e5d13e627884f91b4505c60f28170a2171c6434182a8a213055409482952129438e1a390e30695441e1c98466a20b14dc2f2500185be4002881c0430286186a880c1cf095a06740d450ff87be02da87ec1e51e820ada87dc3df0809366e067808707be422c6cd8404a1f3146428f83f8a1ef03bc1e28f96a1eb143428c8224813b03a4063409b813a026c29050719c2a070a0ebc0f50829067e0cf81d6a0670cb4838500184da1c7481982869cc705347314e1fa0020cf213ac27504ee387a879cdfd0ac543c612e8560a1df0e1c1b350ed8b7a15542fb85790a41094e0a9819a8497094c28c824a8477151411d50eb8aa615544844ffb8a623fea874cdd90b4a144c2f250e78a760f326bdc0e51d6535be22d8edc97e32fc46bd83dd1add3e961bc832b07b6428a7d1c13f1f45087e1a390b9065e0fba106c21f041919c606280c307b208bc338411382263e92872c087019e0292871c5330975004600881a8a1c30cac85a50df87b642d286ec07d00f2066a86dc03706f238c286cc3890105421e0459086a1af00c406f81410086435630b8e6520a93f267d88fc88213042405250d3a192046a868ce31219f196c0ca4f5781de3d5a116c6550329088e1118513045908361068520a19b195c0ca50cb8c320d72864c27d0565431e0bb8fdaa00340042304ff99ff20652862c3910695430e1c58368a18303ac85fc3c7015942f60ae839708cd42ee07580aca1730cb41c28346a0ff036c83f50b78112029285ac37306b139de0a08e77025942ce0f48082a163033c1d783df1f293cf60ba8f3ca15f033c73e50ad821604da855c2b71a15429e04690a6a1530de41d7884b0cba11d442450a781c602b2852c18120f9428e21f8358a143040c0c38134a13f101436286c10d4e39a419e800d1cf9369e6d38f76a13b154c2fe509b86f2101283ac10520e93ec60238fb0a133005c00e8082a12f005400d8082a12b041c091509386e60f6c20246299cca18a2848c3c7068d423e0928289052a162a762c28f1d8942360a28f98812302440498520a1170f7c73e5089846e02ca843c3dd1cf9418e0199062a10b05ec7ed42e3907a20a4171888aa1070cac261835a9da706147695081810e41fe1d780a4a0fb054479e43ed87ce0fb42904fa98aa617fa38ec2df05ea1c726c9c2fb1b2637d2123c2ed1f5108fe11f82470a4141ee21e812c896b0e4425a507980f601e41a59077805606da7a2c0350286010c1c18f449ceb047473a8460a0eb055c0915073839606740d54ed580ee01ec23340ff81fa03fc76a846c9bb706546ed811ca0e30e341df8346a0df022c059506d8b4a168c0db506b844a08ac07680ac8deb079437a4f87812a3812581c0d11f0d294e55f8b030506294a834c0d1147d3a0652581471565271e26889c6814f0ebc06d80a68dcf1c143734b3196622d641bc8b6e96972d2c7408ad0a0cf0a0c7ac50658292051452e50639c6218ec08e506181c60234061505f807a00e41154fb38a3a161c25284a90ae608a4112900b1f6502fe81080bf204e2c6a82ac0d720a70224051505196060c745764f8b894a12a47c5502981c2034c51f4fb3853606da7cfc4a5094e29227b9c14b1f653dbe18685fe817f02fc7aec4a503d23d7427546a186561a827abc3c50159396e1598f6f056d2d2e0e981cf15792cc61c0837d16a129ce0ce8e5a949b3d6c70d40bf8a7215cc81485e10bca122405f49b581ae037c51046298c6e3e7a05fc5390ae640a42f2851d017e18a4112822b03ca26d40aa82b694930f1c1a649b58b0e12942538573053e411c15c815d029e26d41e38348936b15e42c28453094a26d452c8a631492295c52e8a4d087a12b44ee84d113b126d62c285730af2114c2c3829f136a2cec5948a73164a2cc421e89bb885a26ea4dad02716b22ddc7ab8f728c5314e42b990290bc21794242900d052609f40f09029136a084c82a905101be409c5318b3b1452051418c8b4b1ece2a0407c811b0c7618a40518087148e039c55bc24504cd26d60f080bf205212a40e189b5204e414a4dac5150a360fbc55c8ab1155e2a8455b8aa30aba26d2528c5150a360fbc5288a60a08b15e42c2844d0a2a146c1f78a4b15622abc559901b208a2ada82ec22520b70a4c80640bf8a7240a42b985e50bc2121405f505982aa415e0f282b6a09f40c40914a35808a010451a5049811a031a05fc4a7017e3dac1b34c939926070a05fc5390ae640a42f085e50a2a146c28e8587209e0794238848107ea039c13380bf048a030405682d302de412482ad027157141268248149204e28a481b8a9ca09f14e42b990290bca1474827822895ab) (q (ReplayFast.packedGroup 6 0xa8c0888601199e344c184830b1fcd344e6698fb70c02344a7f3c8ed04ba22b27dbc601199e3cfe44a825d10313bc62398d10999f1804667830919a6344e1598e211c2a13946894ea382aa3e6a667cccf061638aa733c1fb04e60b9c16c4e2b8c0220023acc4d10eb1344e6898d14999f334c3008ccf056636ec65e8e09903206f44484d13912a343e268889099a70b9c7784ccf85663322640c5431c55315e0de9148979f13442b04b0f88160fd24e2c0791ecd266e2be85fe929f27dc26789fc87930eec1e485208dcf0c2479f4111854604443014681893e06f4885467d8b3a0cec7f7816d883605b2088c111112d0d8e31586bb1d45044629c82eb03f6044413985a505b244140af8ba7034606d42c9899b062b14947f3416d873a11b2088c11102da0c5424084710b9e200c17582b30a7207ec183816905a6343c704845b10f60e2c6ea431585d60acc7fd888d09b20c5219cc6ef22510c561758ffb09ca34d20b6c2eb03f60b5c1838802822307ec175853905760ce424084710b9e1224242831502be2e9c088825703be099c03d816d004638340db83470972132c442880710a6106c2a28529073a1b9c2b0416d85d614e419c848108e2173c2448485062a04440fd8ba703be099c0338c571e8238e40af894f20be05b4169818310622214429826b138a21ec58782d18716113a0b6c16902ce15f41688279031e2f3c6898d0d026e0f7c1b18862822307ec114808f1f2e03347b4868102da044433e4681a0720aec340818322a2333c6038c731872117c22d8bc7832a399c38a468199fe332418e8c80862b253c0fd82bb05b20b5c134827b05660c545e38f4118ae062409581371baa42e4669888d09b21a02699cf7d2251334e25c84cb0d0316bc15586810e49315e85380e71f6d2f1e11490a722a2315c6678ccd19a631cc5e3808b08be3dd468cc1951cd6422a19cd14505d607ec29c85e50aee0b4c19c8314974f41ac047822a86730bac7fd8f411c7207ec29c85e50aee0b6444682d302d2061419c84d9174e08ac0768d3503ce099a5d3c1df0426099c83c80f5079d0ce683581df0426099c83c80f517aa34646998ba71a4e0cec19c8d9aa28b0aec8a2915184ba201a8a7c61f0de53fbe7f784b2a29b0e84711432f865e14828a5c50d0a2e0f324cdc9e713362c3e2c9841b073a11b437286ef161e16ba257c59d0a4a136420d833b073a452c257472fa2520c7c309872ea2973fbc23651478a8a15828a2c2b319a138360128e0ca2830cbc1a34e47860e4502682c0650d921012642c07b11df01fc0cd44f788b616c225dc4cb034612ea151c2f109ee341447786011de2388415148ef9a0a13dc1788ef11c8e23bc1598c849c8f0bc40fd82d705a63bc40b488991c1315dc29c910520d6068403c81df015a08a2642c4e5161e452c2448d34961f13644fa49c5938a116c58785b109023212697c1db038134b604084669a0b13dc1758d0505ce07ec17882a30aaa225461185931116149426c85af0e5a1c9c38187051a5a14fc7238e089a5b27ac4ae826b1d8d1b9e373846c8547308c8a282a3228d347e6b789da9a0b0bac301470d8d8e1c32078c0f1033532163928b1996322c5430f4c439a5e310c21f8d1e93eb13444fa4b139a5a30542168d18961f271422d85b116262c3c7be44f785e213dc2d185310c020bac7fd9105090212240fd8ef105a60acc1c58dd5190a116c43d4c859a0a0c64642514b9a120c646444957883611b2212c04b0092063a1c5d0b909720e2c4ab4335866a109271ec27900460b6a4abce3d09da12e227bc2f112ae452c0fd8ef105a60b5c2be815f0c06203c710914509ee451a8a5c6031c420be445651498a7e13442638ed90b5d255e173860305e238548a29147093e0a8e29f859309a216bc39687270e06131c4ab82a31d8d255e4ab875912393b1e2db841b0e3113de29f8ec709ed38560fd85350aaa3c942b88943049a36fc6cfce150976367c26049438a6a084425d84c112170e4472744f7928626b448585a10836097426885af0e5a1c9c38286e30ac213dc2364ec785f2247420d839f0b2613442368ec70b5d451e17c892ca28b0be44955143856e0a726b7c5931add388e2ab8e229dc307fc18382da9d233a4420e84771dc21d12882c47122093cde26c85910a4a36a46fb82570e923cdc112468783de09bc0de8239855208e43398686835f07e40d7514183fe376289fc25d1b5144f60818134a277165c89c86fb225144e626c90f0a26f139c6d78df50a02390a89ac58f0d321a5c30784e71efe1712878c54521e144ce01e8073007601c415b82969fa3008c7e8513189b2448a6d4c5410a4a37dc26c8da8a25f0b840f78e971c933924721512d899e3a62895c2e10b8a1cd46d782f71c8614047744e3b84ba38ea2cfc59f225313642d740238046009c0b6512795f61582720c53903f63902892c305224716bc890cf5b1bed271e2668e98883f13644e340ff883e03fa88fc5271de9387e1bd8e1e9bb705146ed508f82aa423a7d9c50f1f653e462528f908667013c199511d80ee3e6a87dc37f21f543c629390f09cef03f473b4f1982820652283c1031e310b1628382c4868b14cc1a24f6589f63d92731c04b1cc5421e06a9086a1d30364052508b81aa422a841c37d210541ee0a1907aa103035484050678396) (ReplayFast.packedGroup 6 0x44448587ab19a616642d98f4f0b8e1cec39f89310c260c7c79282f911e91eae496825719a616642d982b3120215547a785c70e761bbc2d785b103aa117422f87ab11eb23d4494849f12311eae17c825b160a34442428d0d08121b1448c87ab0f4e186a480c9010e7617fc498c6ef0de216ac43c492d99a616642e083ad0a5e170c39d86ef08e616bc1598ef10b62075417c831b08b2117422f8c87092240f46938b13182a038485c80331a42011c130490b8402242a48cc26b1709242e18587fe920307ec2cc85c31de6171c29182dd05ca089441681b511111b0e361840491e7057c73344c78a7e134426342018402044441d859911e60bc417c893b12621cec37791291232278c70a8e2091e7166449689310e761cfc33d86850dde184c37891290b5e16c4265845f12020c7c12f890b11e6388479282e70b562542498c527126124ee29382d70e4e183c498c9010b9124b662b887e922f14d425e490b84d63a14142490185ba388420b48f391e63c5c48b48f79cd60652084c08901ae042244dc533097111b607d81451ff110ce019803708650b5e26885ae8403080408885990a4e170c39d86ef083644a42d785b109be134422f846d05ae1664373c5270b86167639d86ef0ab316bc281c4d1107d0b5e2cc815f1cce149c2e181fb05ae057c712880685af057c39f861304ba0be418f911305ba0b5c18587ec88db0eb429385c30e7e184c39a86e10e7a1c14236839909fe0e7c2ac90eb0b7a140c4808fbd094a2602281d0eb0a0637e42bc8f248ab3149c12e82f90ac619741924503a1d637b4490420182221704239841b0b32140c10085270b861cfc30987350e7616cc1598b1516323ccc134881d02be07ec37382db05b20bc418582dd063e097444d420182be166429385c30e761bbc1008e67225216bc2658f170ab223fa281c5990a4e170c39a86e10e76106c2d9816d08da0e64281839f11ee1674799893091ef166429385c30e6a1b840b6873b0dde44a42d784cb09a23c5c4ca459d8dde44a47998941127e154c6f645598aaa44a437889770b5617fc18688ba8403057c73385990a4e170c39e8705227243c426584d11e2e26020fec20103fa00b208cc33b0b3a12741ce85290c561aec2858e510ab20ec2088c1190222225a449c471048d1f9617982c88da710c436987168e5f164c6db46f18b2613da160c59305811b9622f8db88d37150c162467f867636522adc2df1d190c560bc819a86230cdc08b843285ff044c0b942c587fa157a126c54309b2149419d83fd1b2a1bc42af423985921b94346846d0a061c6a088c24d023208e408882dd106219fc3468e43058a106c44241118472093415981190c06044417f81f7062211c424282f304de16e42c98831110a214c16f869b08360e742948b011a060c7c162855b0c410c4629c85931ff60c440d1822504ae0bcc418888d05be1cba188c593062a256c16f8d0685ff0bcc159831119fe0b7c418424d8232180c17685a5220a14e417f84b103ee093438ec1b51a26009483542ff8b26315c449424d90a63edc446423982320444422411982221804715823905fe1f944af82df04da164c2dc82b305e61a6c18f8257023224b42aa81f7061a09342ff8b05037216ac885841913c1046616f869b05e60c8418f80dd04da164c38e90010d1a046433d86850dde065474682ab0b5e16c47a2865a8fcb04443008e2b04720bfc13787e50aaa07dc18685ff0b5623dc4ae89df05be19fc20c868d058a390a47bc593093e13448a485af03721c9c6f38ec71a3d1f9630081111c5608e417f87e511ee0b7c33f868d1c860b1420d891c8fcb443c41742ff931624ec17f85930aaa07dc18685ff131216ac8a4897b037235bc6f3896c85ff262c4828759131108e658785b90c0216f42c982390aaa07dc18685ff0b561f9461182ff13ee27f44f084cf04de1fa620c8ff08fcb3bec78b890b1fdd0bfe2c982ff13e626cc8a481b91bcd0bfe2c98d3305fe10644ef42ff8a7e13642928ec922921cb40dc87051c8908e630082ff04720bcc2c9826f1c121fa43f2892d03de0b1c3468daf0d0a1bbc34b82a9055616c418f8321039a03f40a0845b08ba096c75c902e9c1309bc17988190df307bc12e86f9058d0b0624f8ec68473180444a86011032180417982ff057e0b0412e85451c1208e217fc2f305fd1a1e2658f1685ff1804343892d05fe09bc78346878c023cfc2c988190a8a0bfc343868d0dde16bc89484cb1e2e27ca783c68d0d0a0aa40de89fc961f180442146eb8aa62c3a33fc2f305be1a6c18f825f221e09b42c99110858b0bcc16f869b063e097c8a2910f04da16e42c98505058a15bc78386830e4e19fc3755145a21e0b7c136859305e61a6c164831f0d1a097c888c67b0d0a1bbc74686eb850e046474246e58b721b94375871b0d261414165469b85be09b42dc869b0d322e1434585051c852e162c98b849d0b16bc2698e84a1170e3c1a34d1f935a27546b789ea936727cc68f89b2a0f3106c1cf846c8457144428f822a961f0e845874fef83ee0cbc29d81f7094a3bec0da9110865f129429a8efb065e344a7f1c03d0072088a7dbc593067644a47f18d949a6712742dc826f1a653c861fa83990a151046208834a9a273bec78b8391068d266629485251331333e20583a107a50a8e2d38f208223)))) (q (q (ReplayFast.packedGroup 6 0x222474e86d308b621e207fc41b00060444179859304de178c16e8d790d321c9c19085b103262552001c2c909f2164c08085bb0602000c6fa84fb09fe13c42f58e1b0bda37dc13785b90e3a106c76384770c3e33fc88586830e4e1bcc22e845f055616bc07f81cf025a192437684b309c63c8c4ce8929017e3f6238ec301000637dc44044f98602000c88842c98602000c10fce1b1bee2732080c4f90602000c70d8df713f9000e75e80030a7204042c685910b2616542f285e11046441424288691df63c5c38e83910a32219c10f8e1310a904063a386ef060209bc08085af09960b2478b87470dde1d143d3849d22523b1c44047a790fa392444342c984de0c043a38685055604ac08086ef0b6211642d784cb0de23a1475e853900060b24180826f1d0a1e9a164c5a30972441485c844f104904063a386ef0b5e132c0808f1710d244a443641018e8e1bbc2d885af070609bc180868505561d14345911f059215bc08084370a11447e16f88229e7f0b7c1424f2985be209a75ecebd09f30b8427c4ebd8e8e1bbc75e888b0b223ca275ecebd0e8e1bbc78b84cb0b5e164c4374f29a252225275ec0030bce0acc73c86031a1539e616f882e88df1a2c371846e9ce715042af4c2b8e4e1c9430784e71e7d14260a18e78855f011402182ae88df1424237495588b2125a4a9c5950b5d167e2cf88688fbb164461547ad8dde39423d3c82d0c5620a23a1cebd0bdd15362a684791ce51c4e1d483f48dbf14e479742878aae0a1a348c5571e5112ce0ce84b28a0b0d4438941f38d261d343488611083a11dc2f784ff08dd000e00181f305ba21bc27cc58f1d71000e17680030b2a07cc41142878182093a001c28705da0c0413782dd226e1a5c18f832101ba394434282a90dde16c415581430ade10dc02185af039e0e0c6d181f308c2187436f80030f4e19bc16b81be896719bc33381bf1d9206a2143c2dd060209bc2b78e510dde1a1433d81f30b5e0a1c2d882ab01f204fc1c184371cf107ce16e830104de164c4a991370ade394428286f30d2e1c943428321063e16c42d782ab0282037422e8427099609bc1808e510d0a0aac02182a9039a13e46d18eb90966183413086690a820b5c3a181f3037d12ce01a87ad09663c5c3ee49538b260b74180826f226e15bc282872508360bb44aa82d712a544466fb888110be15362a684790bdd3ae613783011d7143ae0fb824ea0d73e9c0ae84969f4f125c88384989d33127c7d38e988da7127419d86d2868714cc708834300591c860fd87209fe73dcc228434386860f3215fc60f1d2a0afc2e34f6f8b2612747f94ef5883613ca6efcddf1de513ce7b784f309f63bd2800c5270b851c3e139829f020a1c3a218c419093e116c2c984309ff30b0439382d69fe7453c33f4505860209bc2dc85048c5718ac6fb468d837a1a3434282a89fe313447c24fbd8d16183c79682c69f5f13443f44f8f829e04da7bfc541223d144e1748dd90a2615ea761c5931d853df60ee81c49edf16cc38c871b0e8a1cec79f45e989a2131204dc09b02e511a62db85e90e8e11a43a247e98b261fa27b2c4e5170d1b2e04790ba8863187c36587250861368e181854f03de368a485c4d90b263fa2315c4d9093a16d42c987490e8e18ac377890b0e3524b61cf892c9e9f03040c74f458a3208a279fcf7f0b853bde824818c9d43139c6d78ff29d2b1b8c3078ef712ad162e7508e9485170a2c2c54f33829644f2707ce0f1b413c9e29a8310855b09bc17985931af21a0c34c872705593c1e0f28f029b5b36b478344c9837a1322783c4791d2911a638d86e308d115be2da856e9d7313e48954e33883238ca6a1c5931a8538ce7198d798b721a2c6bc4e8d88ee1caa739cdad1ce53a1617b85b504da0b7c282c505170a39463468e508adf14142b7871b0d2639463a38ff29c93386c16087448a0b14147b24e45831e062c04a80c68b03351c69f842d18351086228844f08420d9a211d049031107f6228844f0b0216142118421009e07f2713c5bd0aaa389a719c7270de138ae2688e1584ba37fa704c07b1f5d37e62168d1a9bdb0c2c2fd4db7856634da6cac1fb05b524c60f789309af315ac38c4d438836172a0fec1fd0a410ab619082ad063d34ce76885b09a430c347d442398b720bcc137823885ff026c17f4d1f85d63fea689c2eb0e0d341e2d88fed0e4933fe2dc826f1efa16c2643c539017e3c9a5e7c25d228d2c666a185d71af12c561c7834e961f16ac3974b0584ba15142b1495d807e00f4260472f8aaa3dba325c49f0a920e7c28544318e5e25742184311836a192c18882a293ef0b9441849b388ba117c86842ad81ba1bc42d785b11cee0e0c0ea845f055a06540228e3288230f4c20883d48b970b842d982f304de172a4c4cdaf0ad714142b582c692ef0be4403495f895a0cfa4aec4cb066e12e24a8c381080924fe205914c8e7309cc770420182be41e2088c1110b82180c088820105e61ce249dc4751d291ce639c82e10b321eae2e382e10b321eaa498ce490b8d1ce62cc82e108361ce2496c5510a1524661ed84c4921716b42138d949203147c11347e58a7e2f3a12fc26f05e61f943788321063e0aac12f8e768f571cd46d7873b0dde1a1413787e51c861bc42d882ab03ea117c7c7420184021eac42048f592321cec2e347ab8402) (q (ReplayFast.packedGroup 6 0x1d1c22686ef1dd5233646684771195153e17d8003057e1c24295858d0a9e387441f454f8a9e1694723830710270a4477847098b4a0afc2c689da8a9f0a5415f85a50a9e270c23c89a711a624fc4d6890e8a9f153c17d89cb0a8223422a7c58d057e14ac38488130a9e272c17882fd19a623e24e5c2bf134b377c6fa481385c20bdc2a78ee88e13000c49f82950e120c1c4b8847912cd1c2649f82fb057e163489889a5052a11e43844295852a0afc295858d13951c26669883a852b163438486bd08b2179c2d385a50aea15c44f0844d2006180c69c82951025278615f858d05f61c2435e845b226216944f047098b4e16942c689e90e1227424f5ce9b1d85276e17d913113a1272e17d8f1e8a9f15042a7890c935b1b444e8498785c220da4c2c2fb1b4925a60b78f9703f608a2128c25704a1249e0f7892c924b2464779492385f63dfa48cc73509ce392a47fc5410bdd239e0888de491cb04442fb48a7935a3a9a443c9190abd0afe15f85a710d117e622c85b0857f17e447285a70b1a229c2f58745110e21f415f8e9511e620f2453c5a7114e223215fc3031dea386c15f8744917714642ff48a78bce04442b885f90b4e163445388bb18ae238a45dc5f90ae2169c47288a70a9616346f68e2b1249229e47080551bda20fa2fcc5a7117617e449381110b4e15c402a88ff1bda229a2fcc8e71176169c2fc8cd3130d17e645d85710aaa04442fc48e78b4e22ec4738987061a169c4c248e786120c1c47348bb91760bc42d3858d110e386c3a386ef05ae222245dc92305f6169c43e80550b4e25a466988ba92d3239439584790b4e16342bb89cb1c3638743a2852f1d2a057c7708963127e25a24e5ccd3107d261602a88ba924723942d3892105f6163470e85271245260e29384d11ffd249602a898291cb169c2d289cb13d6169c2d288e5130a24941838cd2930b169c2d2898513f617ac3a386ef139616344f784f713b527be2d385a5130a27ec2f587470dde23942c685750ae216c422c845119a6060c73349858b4a169c4e585710bce04444f789851bda23924f7c5a50b4e01544e549eb80aa2612384cfe90e11261e02a89869393272426789cc93d3274426c89ca93cf1cf438290f093cb179c08849df80aa20ea4eac38906d1274e12e82ac935b37f45824999872a42ca4c9c4751cfd25860608e231b6210341b4495f8c1e3bca4aec41d1b391c6613585a10e310c8e12e832292b7180475a4959839629ca4aac087016524f61d690b892530e3c01f804901ce05c248eccf5181a10b467548f59d92133c77644bb8b2a19ec3778f890976254a38bc31b1a2d184638b861112220bac422471790622214308811105ba0acc44c85b70b262c7447a46118c2204441598d0b0e2e0b9444c47178c2227dc4b046119222184449e891d03f614e41d681110d123d444ad815f174e14b40d1867d12b1184648e826b1222044444286890b262114446849d083616dc38b8611123f05b40af8f50923b214c0888e029223015400188708fd303e4831468b85c21a2a3d5c43705551e9e2c785b10e4e1a2e345860f1e5a390a38ec2e122523b4474b46f9894a3d92376c37d12bd1b4e1018e3c8da30bf489f46cd81aa43ea346c0d521fd19d62d585fa8ce3166475345ed8b76321a2f1c5271331171e1758e4089f3012433a44f1839e19c2271c4cf13f1117e137868d1d2511761c78466886316ac189c5f7062617ea164c07f05910ed636883b4862314c44ae42c980ee1052160c5271dc9097e7798d89225908e619b84cb1d6d03fe0f782c680ab0b0402a82f30006044412f823901fe164c3d5831113d90b0617080030222097c11c80ff04de0b0418882c911210c464d6859313d6315c6b7891d1d5a2752164c5931ff10b06170823911290ab62948c8084bf08e41798593000609bc15689f113de0b842e38fbd0e6a1a0c34c87271b5e097a156c2390006350c44c423984de0bcc11c800302220ab4160843101fe164c1888ead05921a2c16381ef09610b2634186990e4e0aac19085b10256064c22c82c909350c46179826f13a61be422e42c98b56113c1c3842085831b7c79442ad8006221411cc593000609bc088805505ba0b7c34482390e4e0b0476342398a723cbc41691291051015620d82f30b2609bc02a410185c2226207fc10101fe0bcc2c9823905c21eaa11cc0030222164c4f88e9d13aa27ac7c0845b093e33fa080c2f30b2609bc20d82390836350c001811101fe164c13781011d3a3794156857d0e4e1b347638c23163a14d418882b2855b164c37885af13c213444ef41019a86000c44c80ff81fe000c08882f304de16e416482ad05ba17742ed81010df210c44428e9d08b910c62c98e32820327bc0808e9d13a610c44f442ad859211c407f8003022209bc2dc868902020ab46f285711e710ab615689e6859303fc001811105e6164c13785b91dbe178c16e81010df20b2474e8e3308bb3f0c48842c98b76279c48f80bf1fb20ab67db8992820327bc4f28e9d093a274c4f484cf0fd103fe001811105e6164c137841b01fe11c4080868904730b7402acd7904721a0c34c8727055a0aac19086f100aa39da080c41b000604442c9826f0b7204041648e9d08ba1bc422d872719fe0b06160849d110d11764248f6f10e90b264468f6f10a504062c98897109e) (ReplayFast.packedGroup 6 0x271667f8b45138a033406c80dd01a628745568a3d011a05f406149c595ba07344e28cff168a2b740228033094a35fc274c61706de27bc2748b589aff053c0a2903f15592cc62748b3099ff0bc467f4d7b894a15746bcc4e516b135d60a790569ae310d4253843b087e2d4c4ea8b4e94e701140e7861693df0dbc539837713de2d3a6a1c5870ae6084414d8f8a9a67416c8068a5704fa34860a2811a99ff15e428a85ff05f6138a643c0d101ba28da271c0bf0c06138a2b0c5611bfa09e2271c4a509ca138a640c4a903b2070a611c03b0952129c04a810500592fde16682ee8673061c08a409f8b0e15cc19c82990536084c04f4bf394da2a042618a76959b244442249ff959a2aba4edc3d91bb9138e5c389db094a138c4ff4bcf979e0e0c1c08b68979f3dc45bb4b67894a129c80c4acd9542130c55c4a0194022e1a539c37d07062d4a532c4a91fc929365a784ad1591280657584c316cd27f680d8a4a93f70a3c80a49a183d226824fcc1e70e5927de80e8a6493eb08cc55049f187820d224f7c4a7088a0da24f6cabd095a2b724f5c14d033527a605e83f493c314fc2cb8dfe93b7136425289f49397157457e409f8206027a4e1d051154d26e656684ad16a926de5568a1d1526035c0a290d4935b042c7c349a5888a0fba4d0c3950e59267e1c98e54931b149c30a498b8a5e163c2688d651d4d26266d6869e930735fc5f983dd1ae125c65f783e11ad925962c7898292bf36146ba83dd17ed25662a983a107f11bde1c4839307dd0c5e2c785270a821bdc4ac8317224d25662c791228def149c2c786f70b910d961c48f9d088a00a41b249578096013c22b492f9d7639f2495c53b1c6d0f961c38dd7082a0f942904927809e43622d3c26f05e606f472685a6922b14e42f2491383063ed22f7c26b0b42442a280c2b31a2d11be1758e02859714e41758e2883e711dc20e81f308de0b2c3a285010bdd239e33d8e50915b0e1c1b4481388363bba3a5c5b90b8a1cf439a8989124d1cb625284ea84f3149c2e2420384f2080c16d470984020a7c14d81e11e05169e2a48dea8b4b0be488942a385ce399c13982a31d463afa27bc08f005911ae3a5846a820304044224339840200f401d829c857f0804039803d007601c48a1429180aa22da12fc2010532442414f42018b1a0afc12f833908b608046998ef284030afc2d385a5040213644a742018672097c22d84f704020a4415f85a50b1a15c42d6872d0e0a04444768525179e22b470b8055117d13de15f833904be1c242c6881309ed1c262b885a50522080419c88e704be0afc2c681111bda015422d883f052a25b212fc70906720afc48a891300aa097c41f491592260afc779873d0e0a08043848339052215c408891391bda097c47449138e120afc2d385a50b1a244c4fe894f0b5e3b6489649138e120afc2c688f18a4a13644784709922a1c2419c82010ae224ac4898e1700aa25e2495c201067215c47568055120637b4455491586720a4408848f980aa262a384c7090672080414885a50ae2044447c8ead00aa22b46f6890491f3245470b805512f523ae02289588e3b0b843d3433991d61c7419c89708e3b24ac15f852b11d6163449782e10b921cec377912904021c742b8872f11a11c7638e892b057e23ac2c6895711f215444b984d91c29255e24e85b30a560b842e4873d124e203238ec92b11d6080415f8571067222d44b38d2111f244ec4b943399256080415f858d0ae20ce4397871d11a10ce6295912f121a0b8419c85c8925f23344b9492b8b4a24ac48782bf0b4e16344e889e90a4a23c2495c5a50ae2080439788d2852b0d5c2a4829486730ce439d48eb91d60804468891b8616334a475c2bf0b1a149426c88eb11e32bec5e748eb8e1208042d285711e4a243a384c2bf09b2270a100c201052221c2162c5430589080610082910b4a1c2447847dd8a1a0fba384c709057d080615f82010e131f744e142018522169438482bf0b4a0a4450085250fba23ac3888bcf125e08047db89a091d71f7448d42018b4a0a443ee858d0aee27c42d787270dc624fc77082011371204e4af87268fbb0afc26c8291099e27fa384c05513191bce0bb8d7a8d8f27ac70d454f9bc6388a148c291057e16942c686c711d6133c2a746c785f60afc2c6852b1c3a44c414888e88bb30b8417b8ee88a0b44843ee429180060a4214ac4cf0bb10a4614a82910a09153e17d8a4d0b5d14162d282bf0b1a0bec89889ec852b0a4438485a50a9e1414495829508f216944cf893f136d14161d6854f0e120a4428285a51256391c18388128a9f0afc2a382fb1bea3d6c76445058a9e0a5423b847908360afc2d2858d0aea15c4482896d12f624fc4b2883f099e3b0c75486f308b21b1c282844c85230a444d682bf0a9e3bcc39a86e105f6269427f88f312ad270e779873b12371bbc48d49ad857e3bcc39d86ef1236269e267883e923716342d74291852220ea467c73509ce0bec70d883e8523163415f8291119b136477986f79f0a1cea33fc67f0dee19c2409c2fb10250a4638482911c8e246a148c91b0522169418385e705f6180c68b4709857e233415f858d0da217ac3a386ef0b5e169c2d2894e858b1364162454f857e1c242a7880d119b377c2f5454f8a9e0bec14a82bf0b1a15d42b888cd119e133c7038e1b06a2))) (q (q (ReplayFast.packedGroup 6 0x2e42448a42819703f428440b9801e0fcc51984a7094a43140d38ab901962a7c0e9803509522ac41c080b9222a2acc2758aa3154e038451e8663220629a47f28aa109ee3d6251ec4e9150a189c55a84a5094e29241a68a0d075a0224874492985ee20fa275c0b920b22a9a05ccab915620e0452584eb141a036c05c8a3d028e2a9c4948ab2947b032c54f81171542011455c81d3006a00fc25284a70c2e399451e8a85143a42da51ec1171542039c02489ad14d20a9c4db8aaa817313ac06580b8943b0eb41a64a019556045c55082a714d113ae27590a68197032c55349f1808e307a065cab9034e2ac40f0900d20b609f41468a4b222a2acc0a38ab501960f1c85340cb80660e0428e850f141a08a406d862914e6032c55049ef8952129c024808d005a16142c3817b02ee04524f4d02120950fce00784a5094e0fcc1ec8ddd1d1243141c6902713972dbc1ee8b649353000c3ae49a18602138a360ca010fad0fce36083f28f8b145428d83f489d70f1c55a43f3801e1f14057800f0a2a146c4d0851b0a2a02bc1f984a5001e26a41c884eb015e145428e81e703ba2bcc56f824f0466202a4d4c0af0a2a146c4d483f316ca12944e546c1815e003c28a851b094a0d4436090210f8a0fcc5b789cb90ba133c42d47c5894a129c1c68349075a3e543e247e9827e1fa23e2c7c516ce2892360c351015e145428d83fb07e61b0400784a5094e431442e84a510b6133c55c46c18a360d4428a80af07f60fcc00786c1222a2dec1a885790b0a2dcc226843910ad1b062bc85150b0a445405f8861091211342fb885910ae2574271425381d6094a05ac405016a1b024d5cb8713962dc24d4c5150a3626824d2c07f1d1126861fa8ddc8f8b1294253838d13e11b765bd8b61087e29f2363c30309c504d609a8b6d07ba2d8a121cb75048610e421d8a7684872d7c21f8a7a83b3053479e41bb8096042c09941a796ce2ad209ac3df07c22d72007c00f16a902ce7c980a2801f04d40078a57094a2684549907516a602cc1c18d78816702cc4d28b508167003c52b89a1152641d41218b5b03b2003c52b84e9147a2d5c1ef851507f6146c1fa8b53020a069c06881930af21614252812b08a2230c3e289a90f8e26ac0c780b320160bc42308a1d02221b1c6cd40b3808212a436b86dd1cd21904718812d039200240e180b303762b724d0c00f14ae3dcc4d049a5890a2d6a4d0cb5714ea35c45ad848516a2037c73b4243801e090c52b44538af21614025804f08a522b60248f1c8dfb040c70244f784fa36ca274c04918450ce625388ac848705040eccf7314e9069e5ab800f14ae00ec28a851b094e10d46b8843914ea2d3c0258f3306da27a4702400f801e2c1a09ac9ef155904ce25484a7007213da08bc1d90197090c37440b98a3a143c113400f8172032c57884e9155a051419c86610c6e0c6c18e8b45164a0b3408b821b017e2b1c177827d0dfa003c08d411781962bc42748aad01ba02e431b8e650a3a143c50e80a3001234cc11340cb867202e431b81170b0e15cc0658a1d0072023c1098215158e2c9414f8283134a2ab40a2811b01ee03e4702804b14e9032e05c8e65019604cc51e8087014504ce0d38339017218dc0248095026a2ab40a2811b01ee03e47028a7500e20604099413582b205dc07840cb834e032c07a8339017218dc2bc858500b2035c067811b155a28f407b80f902b205dc04a8a75018a04d424683eb0899069e06580f50672069c06b80cf155a3a2c51e41a784fa403456380cb13422d640e980b91cca028c00481a71c7126de1228ed2834f069c05c8637006604f40ae8159023a2d4c4d98aac934b056471c433989d20ce20d3c045034d13a6065848716a90ce654980fb017218dc556814521a5069e5328adc819702e43308117006616142c384a9094e299456e8045134a069c57881cd19fe2ab40a2831b168a34841178233147a012406584e90072038c046802d0672030a274c0cb19fe299456e81a715e2073402284e9006626da065c1a715e2299456e8033008a02e433089a5039a33fc556814516a213a418d8b451a4208cc51e822f1af6186c362818501960f642034d2196a235ec274826099ff2d544f7c48916b50c560ac8314834f069c51e89ef143a021c05c866114ca2b744d28e65014527be10a8213158e299456e80b90cc2419c59249c581f634820d3c0b90cc2299456e89a50c6e01244e28ac7034e2ab40a289ef0072023470280f7042a2c94598c283023527be28d850f07a202fc2398b54938b012405c8e65007a4034109827d143a18a4829813f152626b453a41a7817219845328add158e072c0ce815903ca395c0d349a596a2038406d8af1143a08541098b2520ce2b1a274c36f09d102e653280b914ea190c38a8d7116ad13a62528b30817302e46ba8af0817333fc5a2814f15ba011401985150a3a129c12b81cd138a093c0c38139026600844f784e900f602e407280e906ce2ab45a88b4f028a40d2274c14f19fe2d1428e851504ae27141278187027204cc01089ef15ba07340228033094a2694556814509d126960a78cff168a147428a8257138a093c0c381330042031409c89ef15ba073402280330af226945a98e53028e0fac30b837f16a1269628a851b091a26924f7c579019a038406e80c516a22ab41f5848d1ca5) (ReplayFast.packedGroup 6 0x45c57080490072023470280f7042a2cb402c812f168e0584332863b054e29e437e8b3114b505860ce805b035104be0aa812f03ca037c1098001159613ac08b8ae1033a012401c808d1c0a03dc02c805b019a16142c38245134a3b4c0d38a79022a37440d48b6d0712197c5b48641087604b2097c00101be2c32000c0d10002055451c81e50426161c2b982151cb50006000800b87d60c0a000c155000243dc02481bb0072023470280f70dba002c2698a7c801715e42c281bb08ae0554024815f007202347028117019a38fc06381670e5e138c0058ae516fa130c5b0400b82aa084c0028337107e405c25289d713c60c0413781f28003012401c808d1c0a055408b86dd0426014406685790b0e18a40008e3f018e08bc122871f025e0c0c0b0800b0e5e2af45648ac511ba138a0b0c0f7000a299c5358a6d14ee2fcc0ce832b1f9a20fc0b0866a8607129c877400b800a04bc256808d019a000406381551c7e012401c8e05022e15e425286fd02621cbc19c84e300162984527830314b1002e0468e3f0af20334063872f09c6001425680490072381407b8117094a002c1418215166e2b6c59483039cbe130c4f1400b80b2016c252811b0c6a18ec326866520e606ac5448ae70016397c0b2412f82aa023431480490072381407b81170dba084c02c8a8115d22b4437e8a630606046c31d86651eb1000631480490072023470280f702aa045c36e821300a2016402d8005006e0fac0978b6515022ba4568832b0dfa06745318303023618d431d86050cca0002181ca6304262b441418215167504be0aa8213011a18a41ec83eb019a04bc08b80050af2145428e858715122a1c5338a95210606744d284c30d6e17fc16d8a91107e19bc27183031f9904be0aa82130dba023402480391c0a03dc31483d907d61cb42c38579022e033400283370a2a14744c089a50bfe0b6c47b84e3018604bc4f684ad149a2b1446ec4c3125104be1f580490072023470285790b0a129446e847711ae11340978263133d26960c38245018526067ab8a7c91ef055410986dd011a012401c8e0501ee18a41ec83eb0e5a161c2bc81170326016428a851d0bfe062c16d84e30dfa23dc52c8adf15922604332863b02360a0c10a8b289303440400248f7809200e40468e0501ee055408b821300a2016402e8005065623dc5278aeb130218d435783590872122c5714981822e084c55e80490072023470280f702360a0c10a8ada91ef001419584c3210620fc358816106022b120b0c005006e12940ce84ad0c0e05844f1472d8b0e055408b8051000a00dc28e84a515ce2b3c54d8a7f16c62e040ce832b095a130c84188e113c61ac40c3860705b605844c046dd872a27e2314c08d009200e470280f71eae055408b80cd15ca134c0638245054e2d22269c12b00b2017400283d907d61b745b0812d0656191c359835882ab037406f8c8713ba2bd40468f5715ed003e07d8dda80130dcc7184005801e44540078005072227e40078a3d000a0e4425284a706920f1c28e850f203e1cb2002c00511ee134c00440b995aa084c5a54009800a00240e7815511ee02e43148a6511ed18a602f805b149e28445a5900d04fa18a2004c155000a017c02d88f70172298c004900d04fa269451486298c52433250ac0e7136d269647b800509a700241098a6515a9055600288f720b600265328b4a800b23dc0078a3d16ce2f3c05c84a5094e00145b48009149205545118f9b1532435c7b98a7a8013001453a8b5f11ee269405c800f147a2d9c5b480df16ee2f3c25284a720ca29740198fb10c2e189c31b834d075a0f1c0048a22800b003c25284a7143a003c51e8b6701722aac51e800f16ce2f3c47b8a1514ea00144d280b902922ab45638a571442185c0328e650d9242dc2698a591d462a52269cb6715ba416c0aa8e8915263e6c03d808108120f745438a310aba2a2c08b8267151208bc2694add94b60f6c5304a21934a02e40a48a5700ca1b245104ac79f3e003a556ca3d001e2d9c5e788f714ea269405c8149094a129c019861700ca399431b86c900122924510c00f16ce288450f9093144d002647b800f014a002408d827d208e3a22002c9a5017205240078b67007e12942538e89069a01b41e389b514ae185c0328e650d9210145ae8a21216e2a5c05290e5000a28fc21e89ad14f1295e01980350062295c50349a594ca2692555c0cd09d626d404690be94eb29d40074a15801e129480180b9001e28f45b38b6f01be05245e78b65008e2854514803121a128560078f9f147927c607d906291ef003c51e89f111ee1294253834d078e28524f8c51d0a1e12a458d81d503a6073c5768abf15ae084464948f7817223dc0078a3d16ce2f3c55580b901ae003c25284a7069a400c1d689f116c92aae00780b901ae00c447b8a751f922c22549ca5b1f362a5a53ac4a5200529ce0f48e3494af283c82d8a14947b28f48138b7c8dfb012c37e4a4b86fe101472c8460947b003c1c8872d03d22c5a509c06b0e59277606e80d7142527660a4814114f52696023804515bd23d62c888f491ef052458846e983921ba45a5466391ee41ba275c0df20d1069e28a851b07de412205cc00f13d202e40d389a501ca15e428a819b02fe17fc27544f7800620e2275c0bf0c050fce4ee84d1099e27620d3c3f313d2)) (q (ReplayFast.packedGroup 6 0x149c259905f05ba0bec77444b382aa163c29d8535119a07f400a81550f7a10ae48c867083fb055400a803d007e1f3c18b84cb09b2245c3e5415583fa0554215875a88af0bb489941fd802a00e40fb81fd0f8214ec01e82270fce150412b8de105ba364a215c003002907f63c1842b08ae05540fe4457885601547db81550f6910ae0b080150f96164417d91310f9d0c460e1824a860700e401f8bb71ace0ebc6c342bd84e60afa0e5c2fb063d06a629385c8833b0b8473c4015835200540ce4017818243e46f340158352072c00b801502e5072e0d481cb057a3f043c542bd9f8201543c441cb835204440e541fd80aa07ce3d981610f6d072e0e5830d0f15072e3d8822f00e200ec01e807304de0bcc15b8cab182231740f987d105c21e9c2c7868b028e1a0c3938f99055218f40e584b283e701cc03a81610f9e1f2c27784d91a2906a63b4816506120444755415585d605520d3c7250856187a0b2c7d302ca18420cec7d300aa1ee2059c087019e02cc4aa4165857e244413987b882c3168c188415583ee14e482f4011895a0044376412f82ce09ec770412181aa436a05ecf5504024252058c201103a048442182e5106e3cc439d86ef01620484421812f107a20dc100881d05ca0bbc05e88390b6a16342ba85710b6211642288db3107e127c1598c0f085a3cc4680873b096e2e141408ca8825f249442041218162080440e858d0b4620dc41e8121134e16ba090c49d10761c9c2da841b0e3102f605885b5040220742c680bd1086168c41b883d0832116c24e8d06817b02c410085c105de207417285e70c060acc68540b1840220742c68841016220f42d188430b3a3eb2058c841106e08042558845022216a42c685710bee155447884b080a301446af83dd1ab101461f083df1aad004e04380b3215d002e000801314d2002c00283370a36143c0b28a7901aa28bc85383cd09122a0a009c013025e004c00580cd00a2048405e8159016200e44f78dc88163415c0584121800a0cdc28d850f079a429c5b580d5148502f605e8117817e11ca05ec0510026002c00283370af214542c285870ae602f4109829d08e2120c24484510bee138c10a8a5313ee251c4a2895d129902f60288013001600e406680b1011a27bc7c680c30af2145428d850f094e120c0fe83ef11de0da2028c00b0026014405e80cd0042143c28d8005066e02b41e68489163d02f60a985870ae602ec09280b10426085414c4051802601447e740b1a05228dc06a8af480a3004c066800b0042147482d89fb1e0e1ca2009c00b000216142c38121017a00040908a8501fa045c0008a85001600e406680bb1466034c0458aa304261b7454f8c810026013c19c8387205605c45534013800a0004557832b1572014402d8037154227fc0ce80130c0e1ae43359083016206fa090c001001605540908ab082ab000406680d501c228cc55189b71401048687b8ab4822f000400580211eae2ad205ecab101aa03845198aa30176084c10a8115017a161c2b982990242415a05ed015154d02ee01c84a9094e22b2005c0bb0002002c05e848d08fe2ad205ec0db00022ac42478b70801715e42c284510176000405e800b02aa058408b8a6902cb121c53e41619566121c5b94155800a0cdc28d850f07aa121c2428aba822f0364067800100b2017400284a5025e28cc5518aaf0dba045c195843d13fe0d744c889d70d5e0cec36b8460825f12442438b7e801702f405d80d9019e036c0008005066e145428d850f07a22ac453c8a3f15ea2da408b812f16da0fbc005412f95c205fc097400b80ba03340058eb3152d02f605d80d9019e036c02e8005066e15e428d85870afe143c25385730672430c1b6833307a229e451f8af516d22dbc5b6843b017a002c54b84e91376296a05ec51b094e258470440bb8002283451584891449002e21d8005094a03f428488d706762302000c05d000a035c0688155000226d450286dd022e28a4508800b143e0cac26180bb141202f450580fd02c20d7430c902e82c3002c50f843f144d02f6002800b143e0cac2748a07144e10fc86587148177035c0008155136a1b7451480d1140a045c508800b143e130c05e8049135a02ea05ec005094a00f40b087d88177000406b815501a2281408b8a11136a1b74514800b143e130c02480050af2161428e8587094a282c05e803b029602ec50c82d9107e0af450d8187096a11344cf81df11c205862568a0e817702f401d86fd0002035c0aa80d1140a045c50889b50dba28a40058a1f098600142528211141e12b405d818711c102ee2bc85150a3a161c2528a1b05b620fc47080bb0bfe1b1c49040bd81ae0004505815501a2281408b8a11136a1b74514800b143e130c06685790a2a14742c380bd042205844d28a1b05b620fc2ff89a082c3000406b815501a2281408b8a11141e067400289b50dba28a450380fb0016287c261832b00a2017401b80850026182435c865321060d740b28475144d02f6505811714221b74514851d0b0e15cc50c82d902c2008405e8a1b030e3b3c6a1829914a61fb205ec2bd107e1fbc26180bd0606287a0b0c11714221b745148049134a286c15e875b107e1fbc70284c302620ce450f412f854e2d1a000c0df000200140aa8213159604bc2568b6f0e462c32097c0df02aa084c0008acb09d6) (ReplayFast.packedGroup 6 0x129429a852085170804145460980921822359c373214519f61ee90871faa0d6a037c0d7021201bc03086c28ccb208442e880b0b4219922efc50f0bbd19be42e842b101519ae073808288d309ac234466584d63a62207c5450a8614fc484440d881e1034041466388ee11e442b465f98b631a42ae8c6c8a97425c84c817284bf3b4416b41e184be080403e81e1212a0a6a13dc27b02ce0b52264c54b0991088e0f281e1044518f61e0834689ff37ec16244fb89fe13ec771463586163c12314c2f505c21d2a30fc2f505c2149c12e8e8f0b910f8e1fe84e2876b00c401b839d0a520ed41f1454d85f61532219c1970332020a1f1c41b08650e7e1ab854908ea0e7c20e86bf07c5005600a86fc8c1300544cf45a9802a27ba2cec015124d0d0e00a83428b2f00547314275802a09d20b8c01502e1162e00a900e8aaf00547084533802a3812297c0151b8d00b600a802c8107005404144f1974633bc1d78ce489d7254c15e872489d341b42f044e38a5e229a004c0470011134e2db88128023074c0084035806a23aa162c52505890a562c88294899b16642c543278a4a0c9a090c0410241130e2cc8e94853b14b433e4155827e0a72074c0e902a912fe1008f008533080414c429f84020a7a14dc201053512d610085a8896705dc3f5445f828a42a222bc5951a0d10de1bb84f086b3166477a43278a7e38ea181c26d1e7d0c06100870e857f16dc49642bd8b2a3fb208cc5b702310ae62c8913085531644894429d81f2046a004c0df001109de1d7806e801b04fc07c843f001a4132115c2e91ff507f6100829c83e7023485d41c1802a26620b2c43f1ced02f60ab80bc82c30344331400d8c621acc73e800d06b105561f580c4816f0eb4194834680f702b410c809080eb01ec03c84ec80e703042ab83071dad01c623d88d480df035c85b403f86f20e046ad403d804a00a40b9403b8e2e322a01cc20104ee0a7a017c1430259006606a83dd016d005600a875305f200f401d803f00723bec3d9801922660b7474b873f0c261cec37786850e6a165c24e874f0b6600bc15f826905560aa42d785b10c3e0c7c0a181cd070610dc0aa825b0c3900f600c803905c20bd42c782bf04d2443407f403b857a00e200cc03902c200fc77d87e702c200543d1825d02c21f7c00a806f00e601d4277826702c201cc00a801903821e8c3f184cd037a32e201cc03b099600e40b281f3007a00fc0fe80710f7a12fc25e87bb0ae214344724071807207f43df84d9007700e401d81fd0f7d00ee01d803908be058403887c103fb0054037807304ce058425a845680e3279c7d6403b802a00e401d845f02c21e8c3d0879b0f32166c2a184b505de08aa01cc039007601c40f981110f8500e600a806f007200fc03982b90602099c0fe4301807601c43e482b900de01d41d6841500e615742768302857300ec03887c9002a1e6c12e806f002a01cc133803b00de01d41d6841519e501c600a80710f420ff42a1879f02c200544c587a280e31dfc037807500760eb420a83fd002a01bc039807104ce0974666407180e201cc15c403b807605960f981648077117c2ca83010076058400a825d0f463eb439d86ef064d0c063c7807300e20ae426184b306160c043da44b380e6005400c81c10f4212cc65e44c3802a0be43d0403b88be058400a807100de01cc133803b0f461f9c26182b105f23324185910f0f6d130e0b0879300770054037807304ce01c400c82b900761e840e08cb7096706f43f0403b88be166c00a8fad0e761bbc01d832785ae1e7a01dc45f1f5a1cfc309873d0e0a149c039807105720b9400a806f04ce0f6401d8039007e43c45828381180e332c5ce8327075e051432e445f82c2005401e803f0f5e1e543d485270a8a09742c7913b224e1e94265891688af0bbc7f1442b85e6117a182c5390bbd0c0602a87ce850334241418c1680a301445f18be507b62f820b0c1610eee0054038806f00e601d43aa801500de01cc133828104ba1dfa140c28102c20c14238842b00e601d427783010f9e0cec3df442b850200fc675430585020584039807509de0c0467b84cf0fc10c0626c8cfc850307cc30081110fa507ce3bf801500de01cc133830506020a0401e86d10856382c0f9442b86021b441828161221e115c3d2430585021f9c180825d05021f9c180842b0fbe0c146d4442b85021f9c180803d007e14d426084bd0b1a132c892442784da368a180c01500e201bc03980750ea908ae29d8527007200f401f82230456095c1e883fb21e64002140c4c30856109c140801509661e5c1808f7e884f16342cc8597084e1f2a261c42b096b00540378039007a01cc29d81fb04ce089a215c42b09670bf42c78f7f050110ae14080150f3210ac3ce42818f9e0a043b982fb0b3201c4037807300ea3bd4135875685030a0415e875a850316641404427807a00fc29984c085030b8475c41fd99d60ebc5d241a780861fa20aac071007600fc0398429084e0adc609401583fa00540aa85c10bce01c401f80730c0612cc0d3853b0a6a1efc3ed833b056e346a0d3c4b3002a179c0aa85c10c0607dc0fe858f0b6a00e401e822720be095c16e81a70fb63a5c39f86130395069e038803b007a00fc03984bd1df6132c15c87a9183216bc58e8d1b19620a040d344b383ee00540aa858f0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x16f422c80a704163f2c17181571ee6119c0c586f70529029e2be85bd0a3e0b6c177832f207634d2007c48f091612042de80bd014e14ec7df83d3199e0f3c2ff83a3071e1c8c1a5846700fa01dc04b8e6f0f1613b4300848f091612042f38f1712860bbc79287c30222003c45040a78902123c24580a70a1a14642aa85f50b92089c3db8ecb0f79029e2ff84550e46029c08cc39708ce01f427640a78c020bbc2ff82f10b7a02f4247848b09020b7478b8b150756029c145878f0fce1f0c37b846702ba0462145c2c70b91029e13e821104160a34145878f0f86100419a819501ee195c73286370236307461080a717250eae30082ef0b7a02f416e85e70756178c39781110fe9178e2ff848f091612042e4878f0f863c5c1788601091e120408c81f582ba34b47dc411984fa10040fe87a3032a09a413986570232399433081f50e16028c5cd43ab8b7a082c30082ef07560a2a22ac5ff05e2180415d82e71e4a115446a88068b9338247a08466813716f404d85fe858f09141d341198bc60b1c34786930e7e172444188511116046443742a1854232940e98cd4801f097400748e58aaa17d42a990ad1c8923864e58a4685ff373417f48dd85ca210a335cc07063a303a0f3c1e70cd50ac615887bc91af235420b47138e2602b246ac80122261fb2466cdd9036d1f660ce87d905ca20723c1c78319050b8e0fe82e29183157445642e39b2a0bba04dc113059a026a140c82905c60a02456cd09063a3352453c4d10ff909d613a8c82852b1ff43fd87f7052a1fca44ec5111e151f262868f44831f0c2c0c7471789b213444ca44018e2e10021b5cc8f0f9230d210ec38906d5082e105821c8e47054439140978bea16f40c4830d012e031a1b4c36909ca3352409c36919a9202e66883690aba0c6c68643d38a760f4a3f5d0ad031d1f463e78c9e8f7b1f443f587bd19051fae18d8cd08fd3155412747e78a2224023f0c7e119051f8e1be83771aad1f8668683191a051f7e0a890ac8eff1dfc6034281850232ca2cdc5271aca166a3edc4d109b227ca2cdc59b04f11f6641f897b12da0e7c4bf47d3808e01140208bc28f871ef464c47b7872e38ba3c7c78f0fa51e6e26f803f0f3335ac1b88d608e3f011c38f44018f362ffa1b4c31b1a29039e0e481c503990266073866b04c6030c064802501320da42e643ff8fb21f0a037c79906f20ffc20087af00de1eda3ecc1411872157462447af8f5e2e7a3c7c0dd0f1d1f4e3c780e101b22e621d3c3f107120e9a3e8ccdb1aaa15746a847cf89b21344470403f86e600fa3e5c2a7197d1f261538c708f87050462047c1822a14ca3dfc0df0086050486d90ce8e1f038c046870f1f191ef663c855d193d1eee071808d1f1a031c3c4872e8f73097444f83fd1139069e0d387a88f071e0c68147b798ce15746324783863a33320d3cc911ba61e0c0d343a78aa60fd41f883a706d1002606f81950cb2196c30d8009007d1e9602187a48f6b0f8468e47b381ba037c678475b81ba1d6a36ac5550da91ea63d48c008f3b18ec3a5c74b0eb518ee31d879c8eff0c6c6084717828a1dfa007cc0b001e316231dc63b192a30cc6008717193518ee2ae863a8e9703843a542a183aa07441508cae8f5f2ec42ae8bae8f331ebc3cc47b1808e010c627463b8c760dcc64b42a1854207323d7c379070233a23d4cbfd0aba300a3c1c3fb0c7615743c147a798e6157464441a79922069c61947a5808e011461b47a3995a074c69a47a187f632441c083731b82325a3cfc1ff061209523cecbfd18de31f40e787828ed3037c3b4479b828a04fc618466b809219aa13bcc5b174a09dc675479999e20df467147978f2e361c1bb8d6c8f2f0e041b98d768f2b077c0f282968f272f348438cec8f1f1e3c06b80df17411e3e5cb80db18ed1d4e3a98bbf019e2e5a3c5c78b0f1e036c06a8b888f1f2e640678bc08f17035c06f80d117191e2630185f303151e0e63b8c7d185e0e040d3477f82822fe23bbc30d031d1dce02480e301051da60688bee8eb73dec7ba8bca8eab077c0f281fc8ea7035c0688b8a8ac3149c2c785608e9f342c18e8c8a8e97034c5e0472d809e0e1404147238b7a04dc2f9810e8e3f01045dd471981a603645c4471786ee069a387c72f018d1bf6651831d1a9d1aa65ca8b8f09162e4231dcc03034e30d219ec145211a27c431d80070d520cf2376c7151e923e8a30cc50f0a360f420e6c61903aa07346604619996e073c66a435f82a21672102c43d20f618641af402d840a00b236bc2ab028616c2363c4d109d51b0e2c782e51ffa1722006c3e100191ae60bf8f4a8b070dcc1ed800c8ab3257c1ef83db17d51546001889686b3015442a4275863a340a139c27304ea210c1ac88450763180436f435984e6210435c8df70e8e1bbc41b85930ab109d61398275108a1ae4134883706b220ea13ac2730eba0ec441a82750aa621042a888070a8a1b0a2a8c58f0b0e160c7ec81f710661adc753883d0e760aa637782a887630ec413988410a861b0c403830d0fdd0ec6139857d0762201c7d4883510821544361c52704ba163c89d91270d0e20f21d8c57d0e5e0ec235cc2f312ee09cc17986b90afa0bec39788448d7f0cb46ea46b985e60ec613987ee847314a438286bb076208e42af41c1901e154c2bc8e1882b3056407981c08d6f) (q (ReplayFast.packedGroup 6 0x14fc2a1885c807f200438e87ee805b1fcc1fe87f08057143c28d83cc80473c3c13d802c801f179c22c8023013612042478601001e055c7cd8f551ee6119c733838f12561eec0c4820a801f120404d800f0aa63ac46e0892a801f04640fa800f0046026c03e8097005617d40c585f30c020da401f84b50225062e6f48e21061a05ba089c53b0b7a3ecc08981a11f560bfa01fc09b012e00ac2fa80230b7a129401f821304120f2448b403f813616f40118097005617d403e8369001e3ecc2f9870f09161f7c300848f0a76179c22c821d007e1adc6e68dcf039a04443c18f75051622b431d403f8be61c3c2f383bb1f5606c40e181110f0600fc0d3402b8136008c03e8369001e07d430085bd0bce116401582131bd20a5c2aa8e210bfe15c4106828d04e900ae247848b090216f42f38fb3005615c42f8820d051a078a015c0a90b7a17fc28c851721ea439c01584b70362044c1a1409783ea0464300807d0046003c2f384590502025c6f48e21061a082a04bc023050217cc300848f0916120404d80ab0a7611640fc84b50316439c88a8723012d062e04d853b0046147c28d818a83f30a042fa848b09020da4011809b015216f410685750aee0a8435b90e703f20e3c1a1846702a20452150c5bd0046026c14085f5041a15dc78b85f30e1e01f400785e70a3e3eac16c81b103861fa408880b11046443c40642818c02123c24580230136003c2f384591ea60a042f8870f031a082a140cf530c0216f42f385ff0ae215f414d820d051a078c109827585020444292827510dd083680483bb1f2106be2c385850f81068629d820d034206bc2ab402ba1ce0e3c1a5802b119a00f20d0c1b7034200ac0138f828517134441f871d139d026e011848b05423b5404d42758d861c7449941e38fc2204c3d341a78fa607343c18f7508021e7486880330cd5026e85385530e25008e2f3845909021804011853b199e0444432886f10d621542c78edc8047003c30085e70046055c7cd815708ce0e5c2408f551e2e399c14681111a92261c4374023801e3b5403e80230c02123c24584810bce1164158811110de211c17181e30516026c3c790b90b3a0d7c278815d04ea23040d341e38b1e21940f1885485c717fc2be87070e3a20da158c07d08b2132c85e8f35022221bc29386c31e36208a150c6010bce044442a886510de211c2c781e39326219a04dc3f10b9a2adc44e40238aaa099c3e4400f8bce003c252811909020a345be400f8c02003c83a80230442026c3ef811903c5026e2fa85f317ee080404d41e383ea003c76a907500463e5c1d6821500fa123c24584810b7a078c7ed86eb0daa08740e2880b0f4a073420087a919061d2c01987a10c360dac362855d080a31ec1ed8c7483c7123c00790751daa008c7cb820f0436085424584810b7a179c19a83c9122e0a3440987c280470464240848b091e3b54007836900460f3c1c78fc50a76162c0f1821107a60e8c1a58fbf0c023c5c1508fca83c70f3c1e983a3069614ec7e285bd044e078c25b81b10aae044c2f987bc80470464011420b8222234c38e88b4840f010c38f40a780121f8c8684023891612042de80230422085c10385c90aaa148404884bd0416179c053420b891e12042f3828d193d02461c79140804701f4007848f09161204197802300fe05bc166816f05ce0ac2011c00f065e0244247848b0902179c233802302de1f0c0fd82270a6a029e14680a680470574011848f091612042de820b0bea1ef2011c00f065e024403e86010fce0b8c011816f05ce06da197c00f1daa123c1d588e50902122c247800f01220cbc2de836e87571204245848f001e02441978ed50b7a054419a836f84161f0c1b780a681230e3c048815108cd01f6040807c86df179c1b7853505190dbe2f384bd05190da6036806908cd0cd62aa85f50aa63912197c6010bce1f0c053828d05c7145c2888f1709720a865fb85710bfd029e5da8d811b1a358c22f8c268123123c245800f1daa0e3c58a90b9068e450470685cd1e2e14d43008bf7007a389c722400f8232003c10a8601091e12042de85e701220cbc05380bd1ee627ec2f98789051a0da43e840a78c02003c048832f0442083c10d80a7031615f40fa81fc8317180425a8ed5091e12042de8459031617d439183c91256025e04b82948317123c22c8fa90e1e063414a40a78c02003c048832f0436085417780a70afa17cc6ca40a7891e11640538151031617d41858e190529062e7d4818b0529029e0fa8601096a123c24584810bce119c1c782a1051a029c39182e2865f0884107821b0b7a3c5c7e584bd05de15dc1e485f51b29024600782210436085404840a7980a119c225808106de029c09b802703861f0c3d9832f21a205143bf432f808e011466340a7980a029a171cc05091e122c240846708960dbc823828d0542029e20087c30f66065432c87b10c35024676a848f091612042de85e7214e029c05684bd012215542fa8553031a0a3467b87b91b01029e1c7834708ce00941fb400f8c02003c10085770ae2029a163c1cd0f4a186a0dac03700621eba053c2ef1b2a3c9418582f111ad003e300848b0902003c2be85f30232029c7e283d3079e0b6c1d1838f21c60d2c0da82ee80fb01f423340a7801e07d424085f30be2180424780a6851b044420f40a78afa) (ReplayFast.packedGroup 6 0x3c10e802502ae1164883803900123e6c0188fa708e23dcc01e8f8d007d00f67e0842280733b540128157209e0022016d0311f9d0026012815708ce0e3c883800f023201f410e81b500621e3c08981a71f8207147ef87a5056e0ffc0e68008804f0d7c6b44025801e00b401c8025213a3c240c383ba804b003c016806f0b9204640078025005a00f4049803908fe01bc82482970136197c10581a7004e43242364027801e00b40378025209208740a8803d026e009c0e387d3007211fc14b80292122082c0d381cd00660514004403d890600e6007802d00de054401e80390aa6112c758406f9f823c2201cc02500de003c0168091012608540a881370136084c01c810d04120b6401e8e0308b243f424c83fb00f5024e7558f090fbe3bda048c06f005a009404880ed02a240fa048c00f091a00b401e81510bfa11748a5407b8fb2342a01ec02500de03b401e802c80df00b40a89107001e04640f1403d82a240c409b402d804a003c016803d00de0f2c1de80c70b9101be012802d001e03b405682190412024c87685c8807b0244007803d00de009401680ed0b7a003c01e8de50af2154c03d403d804a00b4048803d001e1164062811909320f041458294818f3aac11e90ec818b003c0168091018a1262037c40b093100b601e8025001e16f4037802d1bca15e47ed83ba805b0094037847f007a3e34007821d08b200b4238803f807e117a016c06f08fe00f40078119114e00b46c3406f81220094007806f01920e4c063821d07d20fac39886eb0159031e0078025012201bc01e85bd01920e4c0638de50aa615e47ed89590e6202b2063c0c90726003c012809100de00f47c684150232031a064c091001e1262048c02501d6056c01e819a807f15644b8895e807b003c7e081f50b92003c1e6827b004a024406482cf001e0f3401f81191f82058401e89d508e23b0424c9049018f0f04063416185de086c0fe403f9f820c2c01f818e81930f34048800f1f8200942de81890092412404681af0aa60e8410740c7985236446508cf917ea314c6c78d7306d6037400640a78362130204cc0d501c22f32048c025214e0f3401282c7031101be0778498807f42748244025804a3c240128151001e00fc08c8fc10fbe01f476a910708ce0e3c1e783d7090617f40c382670f16069c10681a104150096012800f007e046422c806f014e172423f8e2d1d5608f404c853b062643b42b883b911360a52037c091004a003c01f8119014e01f423f81a7041a044c6f2855307423ac42b886f713aa372c6e083451f7238340e6903b1a56197c62a806f21ad029e007803f004a024424c840b02250246012815b01e200c600783c8804b003c7e085c9006202440078fc1007e0464012847f0f1e069c106807d06de06547dc81c50cae196473280a6804b3f0424c840b0826031c7228025074a0c2c835827b019214dc76f841081930bbc29d8f17082100c6048800f1f8200fc08c86eb043a00c423f807d1f720a82018c091001e12641fd803f02321bac10e820705fe3f0422c807d1f4e41ac0e2813d039a322c01890d109be34ea018c03300621aa2048c48d001e3f0401f811909063efc7e285f70bfa15c42be830b12b606640f182670eaa077c1778de0807f003c1e9809103f2427404c8de508fe15c422c85c91c5a0c1401f4099874e09147048f41013103161c981d681870a047558dc48123024423f83d3001e07e406283e708b2154c84e80c3061e17b401f40c39c5a030a062c09108fe07e400783f707a63e9c835813d213a09ec77f81611941030e20b825d19f102461e98f090232003c1e983f708aa031403e8ed5012227540128029018638b40d3820b028a08340b590370cbd02467dc81a70416051410680311bca15e42a9909d0f1e16f41f7851101221ccc124879b0315031608c800f043a0f4c1fb84550f1e069c106820b0062051403e8ed5018a03240128eab0492422c7dc81cd0695117e4648965118911561d381f987a611640fc40d981b2036c67943f789060fda1d1c3a30bf50fde246815b07a6003c0cd80f100ea078a1e9c00f00fa3ee41e9847f1a6d0f4e0078fc100fa071408c85c91f7207341e68ed5041a082c3c781a7006205140d087df07a642740c283a687a7087472287a50616002401e908a834305140ca86571cca0f4a053c00f034e082c0a2803107ee1f7c053821d13aa427401481a087ef069c1e9d0550cbd0f360078fc10b920f2608c848d0906078a1ddc47f074d0eae246817f074d0ea61858ded074717f42be8f3a873f0f6c35942ff85fe1d4a150c1c505410dbe0a2814117f50dae1be83771ab90da60a28c1886bf0f845f6434b8f4a00221a1ce831ebd0b1e76a8f968543069c10681cd00620a82053c797058d002600490d1014e1e62150c2070f2e0a843b490d0866b1fd402a87ee841f14ec1078520865f27d451942ff81ba1c62171c0491fb602340d742b18a7608a2150c14118950a5e3ad874a851b0a9c68b428b8426245a140c2451b8909ee3a78cd684eb1f3c6c8420d974a2edc2ae8bb28417082c606416197ea33e4635825d02c1082e616855d184907e63f9802d0ff21fdc1cf87fc83c7360c67c855d1b21069e64e8c7e8343154c0c2830b07ea0ea40b9418b8f4a073486841138ffa1fdc3fa8d6f0fe5026e0c1907c812f))) (q (ReplayFast.packedGroup 6 0x1ee28a85790bee0f32038c51d0a1e417458f4015800e122400a848907d1005610a807a801716142bc845107a600142c384a7022a02ec3e2836d0486002c09a8a41145e28b407c842d1ce9002e002833713ee268a003c1f9000e01c4805800b002a052c6d9808d0172415c049400b80e2001c1e98005006e15e42c2851d0b0e15fc252850f095215cc00583c908a20324272821320b20a6464983bd039e18343208129024e01fc07b833304862a9c8178a6e8193001c03880b98a3a143c1e58224811f200417087ee80e3001c28e8587094a01c40dd82d908e60eb404784e504260a7c37a8a53105220740ce83e6811f270c12781bb07a600145328fe10172409c5bb8ab914c60cf454e407b800a1294272902713562ddc531842d10d901c6003858700e2095c109829f00f6294c1eb407b8b0e084c14f82b280e3001c4e1800705c601ec06483cf011e01c428a81330af2180c2ff8473075a02ac0738ed3030a38840b740e784fa16142bc845101ee002c1e98005006e12a425387c506da40b41d38fe50172294430b83450c6e047a038c51d201a01c2064cf5d138501ee03d8b1f03ca161c10985731cb501ee0028337094a13944d5807b13ee020625289c880f7129427286fd15f101c67b48728800f07e424d8007201608547b9821b13f6045c2bc807100f61c3c301407b875a16142bc84510792074412783d3000a00dc28a85870afe15cc1ec8eb10666020481183bd0c1a34145468641156229e45b48f6d019101c62c2857908a2129c0384007842a126c003807b0b0e06ec0b0851d0b0e0b6c2bc84a509521394301830b1e4a071c83080e7146a08da03dc00709360b8c2bc85150b0e01ec2ff860285c70fac24d40078936086c0038579037612a410d8515094a139430185ff1dfe06143bb8d2f0dd20ef411b400788e60eb41f58a65049e0f3c1e980050af2145425284e50c062d2c2ff8f6701020acc13e83670e1e061c1ec82e3086a0fd4022800715c60d2c52743f5800a00dc30b8d050c6e2ac452d89c5152d0d9e25284e514ca093c1e783d3000a00dc19b85790b0a129c3e28a3506ce185c226904514a218dc7c789c501ee047c54c43eb8b0e16142bc84a7022a114405d807183121f141b68243119601c4088429783ca3de2147c28f052d07e60fc847287d327ec58f43e7800a2b0c2568b3a839f2c6c0e78ad687af1294414882b105e404c4f0882c879b00e45c1433d885a0cf218ecafd15760c7459f42978a3a143c8068226849f000455880e1154500d6569803515d508de28a851d049e0a5c1e783d3000a00dc11b90d1079a20320e8caed03a22afa1e4c9d907910f4e002837906f62da21e7d0651d0108de0028037052e08dc51a906521a10f36002833713f90f2e82d89c285c715fc7fa82e2823f10b408f4071894e1f141b688c3026a01c452243c99566050c53443bd808a010c53643a7800a29e45ae8b69074e296a1ddc01d00d2048a1dccf61097d0eae0368a12874f3f4c7dd84da874b3fdc2d8432f9ea236ac2e3818306bd0a36661828d189508de1978aa280eb01d420a41198232337c65d823717990e86322802e86df1f2c622436b85f60be4488890685ab36cc81c818880470b5435f802286bf15c42ba8450869f03541a6c3df1eed009e01383db07be2fa21a5c42d1c3d0d161a2804700822f9a1a2c61b1a0a1b145f8909307be2f9a150c2fb05410bfe05f82fe8627243c02a8904861f23e44e842ff83f614e43e4889d0a410b5e2b88dec859f09b417b8ea11cb90b1e58c8d7c856f3b6c22040ef9f2e03bc76a849a854339b46fa429582f60fd2148c4d1043b0be410e428b8a86134444342818b1e40020c5c6010aa620fc2fe82f11f821b7c0c588fb126a1d644bc418b8566127c14085b7083a0a2c4b98903031624e2145c0090516116c698428b893e1b1c499428192fa23f43ac8936836b11dc0da427b8e8e1b3c79342799db20b5a13ac7db129d06e62c785ac802f14fc26884c7098a06e41a8801684c716e413685a11b69092634780fe848b163c373423d8b1e1a2c38e85cb04de0bcc34187aa843b3c542b48c568433097418f40b581aa02d2107c919035108366a38c4d08763532105c4d10ac1081e13582f90d0107f61758914831b1fac0c641f9800a0cdc30c411b828e046a0face6b1eed029e29a80a683c70d3c1a6808120ed075e47a883e81df03bc7cb41cd8522232a0d3c1a7108506f62c485ae836b150470741b18b3209e20d7c5511081069e001889883430bdc13687ad1b2d062e0de85ee82d70c2c33a40ff85ea03fa08ccbdf046208d45e2411386e619f2062c08b018903b6195837106b9032607e902e818f163c6ff40c581be3462061c5b70c9501c623c8070805b03ac016409f871a18f204dc0d10329024e025809e812314fc4c5407d8ae6177a03dc2cd02c101be5fa8d8f07be360a01dc03b19ad009601287e70fb900fe4d48786807b20cc887881e807300e4331885908f621ca01cc87b110a11d443140258fce089c28c83ee801f099413180828013003c01281570072002401e802502ae154c2258eb108e500f60078009004a055c233838f023237942b885530dee144425c909d1f4e0eac13a40319f5a3b446cb4009801e00940ab9107001200c4061821d08b200fc01cc6df025100c67e085c88013) (q (ReplayFast.packedGroup 6 0x74c65a40958a92188203ec23d137d002e03e814f0016052c300847110ce126c04a89de8297002c442888110ce164c17d82272245002e0a7807d001611c4300849b012a18047e084b101de015409ac841052220fa077c86d052221aa04acfc1061605ac1d4909d02ce02541648137031d002e00580ef035e03d448882fb0b26140c89140ef959a002e0a7807d08e203bc2e785d3090a175c01a825f0016213c423881f0a82106c2d0826b05f611a415082b908ee04ac42682d11091002e12f82b3001604d40a5882d04d60bec724888e8297106c0fd839d0a8209d41b1814b0b260ed42a0826b05f6392c1509123074a1d1c02184e109a62c2c0ef8aa4829705b4414838b045104d6436882305f6165489184d110d5002e09a82790016164c0fd839d0a8206d41da82750ede0d8c17d8e4b10ea448c1d2823909c2100c4d9814a84f320b40da8824826b21b417d886508ee04d2114c44f1baa0fc40c082d883bf100c4d9400b90f211dc005416d8a9a2082005c5a105f609ac20d800b0e8503be0a7807d08e205b40778853109e211c40f841b0b4215042348477065e2122077c16d073a094c29c832f0b8e07ec7a882eb01de0bc4183849b174e08a40af846b1e82077c206866284eb1d246f9416d85d215ec2898f470d12391c29182f102be0c04258849b03460fec0b68853109e3f74426416d84ea17ac3a487450e0a1b8c582816d10d909d6438829d1119097e17685bb1cce391c0b782ff1f2e44741dc416f9e8243f40b7414f829e0cd20c6c0551065053e03e814f08e21804098414f866a01f4238814f090a00d42eb87f10ffe1fd43fc81b51312164c3fb87f3031a0d4406487fc826b0e742a088ff1d221d143718da10269094e3088870831b07ec2dd83f11baa045c68982d9142a0bfa0b7cf9b097d04c61758130829f01f4175847102633f4429c81fb1ea22e9c27480c780f2077c4b4407d822a05bc129814f090a3f04098818d0e6e14f408f809d00fa031c42082e10855063608f809d031a103c063807c831b21e4447885f0b4e2102098cfc107f6102c74e811f013a163c09884e302d321e411e8840813b22441488894812b025404e414f890a3f04185816b075242740b4809d031e06340a78f410075094e08a83fb10021ff43ff853f0a4e13446b28280818f097426880c6849f0d6441a411f9032205c08f88148487219402a8838848322fc02a88d282df05bc120888280eb0e5403a424182de04541fd8881110a149c140873d0e0a39cc113c4d110fd0786151887c82df05bc44c811508e6102c437898910c105be08a83fb08e6102c1e183c502de089c395847903c1089e436898d10a905be438889710c6200c2cc85270a8605bc39e873b0e6a1c1433d86e10ac62c1483c82571036057c0fb8f2b044e0b740d18f8910621ce456641e190aa217c2cc82810e763fc442e40018002078211fc001218d02f600080bc846f00041f2421b8002389a102c0011fb107e600083ec83cb000411f41d1800242120e7c0012129071e000908e83770004224410f8002043a08bc0011fb5041e0008106822b04542f381170176126a0d0c7030e0a0a2a047c08f1e61045e08a85e7093604442c7886d022e21aa0b7d001112d052e3a686130e8e1bbc2d7855d064901f603e888e826304c4427413585f60e744c2846b0e8e1d1434286ef0dc639ec2b3856d0d7a16bc1558383019501c66cc8070824f04d4401407f824e04a4014807f068d04d63fb84770ff104ce15580cb0b6104c6419861f101101f603e883e819309e4064411f8b1e045e12f9000822b180c24d40f5800620da073c11113a1032629f85e8817f044445a40bb822221ba05cc70513a502a63f682e51001024e088898e810337f434d407d8c3e205203dc2f70fdd01c60d4884e806b0444438402b85be0b3a009c0cf0025005616f81a0801713f427d400586ea0812000c001001601f4002848b0af2161401a8014800b002c0008005066e00ac252857309ca143c2f28b6b16f62df403883af144a429c52187c507be01ec10d89b880f712944d784d1136101c62528717132e133c4ce4035806a3fcc19c403580022dec25284e516fa2dcc2bc8585089a2d8421c83f2801727a400084a509ca2df400589e50c05005625284e5000200145b98b7d14be10b40054001802a120c00a80010912114c1d5804f009a012c01a401580020eac027804d009615e42c28957002a11fc242803584861b0200ac5150002012428d804f07f216142bc89570756012c25280150902090c3ea87d70f8e133c4704015800216142bc895700d201b4233849a800f03d41c981708003001c03d86dd090a11fc03884870102143c2b985e1000a12942548abb16f22cfc5c3800106f6052458f801504ea416c12082e500690206038800700f6121414b8b1e80f7001c0388485090e0c74243848500f60a3c58f407b863a3d5c0108ec5163d01c6003847f090a01c2003c007090227a2038c005066e27dc00586f8802b0c645a6400b894a107c0404007817e07e40058007091211cc28d814d0a2a02a42998dc3052a04c403d400b802a001c07584890af2161428e858708a2002c805807105a605bc2d487c500f501c618a8b1e8017001c2c2857908a2005428a84890a36161c2bf84a70ae6002c038825300f625841f78e090665) (ReplayFast.packedGroup 6 0x6c43c381df05fa013c024806b0f02099c12e8cdf19ba124423c8168836303143c282750efa077c1488780826710943a8411f8a82019c036806900d603143c290a10eae16540de84d91a3e1de2062c751023e1e042e0813303be180c062416987e21d92099c1330eba1dd43c08527023e1e1c02680730c2a1d92099c781023e1e1c72587450c1e06c43b6411f8f021df408f829103bd047e3be853f009a01242aa81f721d6095412b830904160b843ae40ff809a01242aa879f01fe1d42062c06700d608bc12e80c481ff01a40338049009601ac036854b0311009e013898281270be40ef4071823e024c2a98737161e005c03885e7022203fc4b9411f80e2005c18740ff85c22734215890c8127005c0388169061d005e0e080170bce024c7e08111015f0bcc05740938aa6070400b81df04ba024a057c26f05c2149c2c7823d0d163b9434187270b5e137c099409385c2149c2dc854503de0bd404985c50aca15a413c80ff015e1a3c382850b160a0e64700409383de15142dc873d0e6a19cc3828daf04762c142b580af07f63c8200bc09d002e3f0408f4017813a07042dc80710aa6179c0888313061a24fc04989cf0a52005a0e8c9c70e1a0c9a0e0c0710382149c2d98553107e0744186801683a301c40e3c13503bd07060388842802f005c3808711018207043f281eb04a1070624f853f09a2005c37f8701056a1c441cc854e80e30704038830b213a06662f380ba80e301c40ef830b213a05762f3813880e3246c185909d101e15c42f38e211be20b744a180710e761bbc08888230b3e21b209cc11101dd043e29489530df61a6a084c3c70059036608784471e11004e0818013026d0316133800c816f3f5c7bb409982063f3a009c4470886071a008c0d103ea026a006ccf90132004467a848318fe003461e8f73181a051423f8cf301be33ec0ca86550cb61abc35a801308c6111467683db21c2437c84980b719d5004e04c80130fed02660088cf5001a30f40a884350272004e0088cf5090611fc679800d187a3dcc6068013179a31fc06f8145032a196c35a8cfb018a0234071809907b200e47e09048818b003461e801119ea120c23f8cf31ee630340098bcd214a31fc06f8c5b028a065432b8e6502a22e9413b8109071e0eb480383468133429c85f83ad213633aa009cc7f19f6003461e8151002642b462d4013828a0312008c00d187a012c22c800b090e33ec0088435087233b47ef800d187a076462d8cf306fe33ec0a6845915fe3034019814701f6004c5d280eb03a22ef45e6809907be3ddc31786390c360724396891d0239004e019800d187a076462d8cfb19e6053406c8013033205ec5de8bcd07be3ddc858862f19d6186c0e4872c802700347a68c3c8023003461e804b08b2002c0a6801102ea39c2008c00d187a012c22c800b090e00445d28cf319f6003461e814d00262f34072817b0335004e1ef80128023316c0068c3d00961164005848719e60dfc67d8aff03a22ef45e6809907be022c05a8e7d0c5e18cc36d86c90d2a101c23e85290a8200446068033028e186c230859309c2449a052c10b02ea3bf2008c00d1ee630f2006c00d19f20044679847f19ea33ec21d800b05161dc2008c0a50022003467c83bb001502960528bcd0022003463f907502ae33ec62d83df160610d421f844b19d90296008800d18fe037c67c8049014a429c071800b078e41d40ab8ceb19f6316c3df81650392167467640a5974a0124008800d18fe037c1fd8141032a195c732815d20fe029467583ad217233b467d849b02ca41d462d415d801a33e40448c5b20ea002a008cc0d002233d467d829d086a10fc6768cd702ba112a14ec00d18fe037c0a08bc6802300341fd84590935003614f8cf3001a316c07e8cf9090633ec67a843b06fe142401786430c8e39943188011123a0a745d290c1078e023485c8792853b0364829401199f2120c67a8cfb0876003462d80fd005e191c318829f19e6054c1dd8011174a036414e80e5069a2f3214ec37f0286010c21d802f0c823f1c0e486470d6a0a741d78ceb0e5a38d46768cfd07b6135c002429d8392424c2048ced09c214bc67e401199f2120c67a800d18b603f467d843b02a604a47e78021005e190c35286490cce42ec86083ad19d63bec2728cfd19ae00441498ca6801b33e488b8c0d053a33ac14f8cf3090633ec67a843b06fe0afc5e68099001a1c54676864721721ad41d686cc857f03940bb8dc919ad0a7619b9117053a24742418cf8853b445c606813f053e33cc15f8aff05920b3c11f8ba501b233e42418cfb053a33d2167c29f19e60b2415f8379179a026484f42c987b21bcc5e683df19f50afe1d683af0d962e92150c201039d0a7e2438cf8853b10ec52541e983d214ba14cc29917ae34a41ee8d2285330a645e883db17a50a661ef87b4831f063c621405180a22ee42168bf0852f180433a410f821e189214ac00b092d0a3e23781308517012c662427985ea0d0c07f424985c207bc31485650ad20afc12441b185c206c213ac6011f81097e005849484530154435422789a2166a0efc8110cf2205c293880704de3fac403867905c2171439d880d0836201c2dc8feb1e2620520dac2fb074906be7fd9002831f10f421d8d2282db163c7ff416b912e21e44368e8d1101059e1798844829f)))) (q (q (ReplayFast.packedGroup 6 0x176426c882703c220ea048c899110614a42a1869f0e921c14687855e80eb02b40b88074810314a4040867080eb02b40b480970172164c03a867101221cd443f86e1127627941f188771d5a077a03ac0ad075a05a40cc88911b06134403a8d90817321bc048886a815b025c05680a10c021a2406788692076164c2948afb0d350286056809702d20644050804f00d63614344819b08f2093443e40a183223fec05c80a11c9613fc0b940a18b760e6c29480b11c961d2435d870507660ab4050825705fd02e67fd8915040202e20c8c0350d120642056c0ad0bb617441008169075a34dc6c18f61208e10520c8c88d049a21c208ac2eb016102e617b8fdd10d23a1441440ad83221774056847f2086002a056c1910bae025c0b481a3017221ac0158837015a09d403440b98bae0b7408a8ead034a077c05c869c822b0024163845b048604540d8ce2d03bd06962eb82dd052e3ab4178821903bd068e04b81691b0a066c0d18dab1599068e126839b0a86392c4c48749047221f20cdc86708f221c20c8c1910006066a067c0cf0589064604b8191033700d4182419185ba392c3a487470e0a0b140b9853100e607f425d881c82e707f441e404f88fe013a04bc191012e2184431807302e620820c8c09710c2093c0c8830903be0a4442e41918bce00d42e34097812e06440b4858f0a522bec2af419189a221720b8c3ad08e505a61fe817102d217041d683fb0322066c0888854833711cc249419187fa05a422c896510b905c648c8f0d02d30ff44308169104205c40b9ce4b0e8e19ec37789530996136442d85a31f96068c2ad88351b5601ac0fe417187fa00d44318159049d05a61fe807310c100d63008034822b21e408a887b0c021b7c412910f107205666d582d7051d045643c811500d6097417e86d11bee21d43a68ffb0c260b740e5411590ca21e4117825d001a3d0408a88250bd638e41358747163a134c439411589ee0a8c43a8cd305e20ae2087ce4b100a1d12027c487009d031e7aa903d022900ae43682eb018e00ac3008688805721a403980c7093a219c2db882309b200ac08784eb10aa10743008e9d10c9031e0b480c700d6171c0b8828e818f05a4255815900e614e41758915059615dc68980c702e30c1c0ef86d110e1031e0fd8ba71fa2031c0db416985d605a40358ffb10d105a6175868910d105661d6802a8297164c2ca8591129104c67aa903d0015047e08f86010bce04444ba824512e5047e7e0811f026604c421a883f093e052c7a68483117a22e445a85b70b26116c8a48c51054a3eba0a5c00b001222f2099c6df1b6d047e08f8fc11171047e7e088bf0262047c7e08ea508ea22ca08fc071117e01c408f41319d5a3f0445b411f848a22f207fc17b003503d64b18e85128101ee16f8262805700ac42380f510e2208c300895b1c0615c41758837221e077c397807a81eb224c42340cf85521c42015c847005603d2054c2b910d100ae015853703f60bac43482fb1e6d00ae2388d1e802b164417b82df04da00ac00a84271d4202a40a486970e4a069418f895301ba137413040c999a61402062c58f06ae0322054c26d05ee0b7c47383028107225c33f888c80db01b44388459010620dc43580ad1d5a180405440ad90da077c12e910f104602b41d8886e815b14fc170820a81531c74437408380da21c488c80ef03bd01b622c82fb010603d4036872509ce087a036cd970372208c036886e81070bec22c84cb015237d43a386ef1b2e208c43685051e2e21a2036c86d00da020a054c54710d5020e282886880d31ffc03d880100d21cd427380671c96200a03dc0730fda019c401853900f61ffc04185e51ff61fd42bb87fb12163a146fb87ef011f0bc4689408380ce200c03987ed05d61fbc74287f480f71fd43fc841b08e21fc403987ed0b42019c40187ff00d604c43f7826d01060b7403d856e810701cc3f6826d0a52019c401854108360e742d085b50d121fec315849d095e0b0c31040738dbe01ac123406d85d208ac344806b890a1224240801a80d3170477987fb00d20a8c04787f480d317043f680a91e21019e3ff87f50bce044403388010ffa0cd471681df0b4a07443f682a30ff5019e2f381110ffa0a4419a8e2d0961006e00d825e80a3006c14a404f8036052a005c01b0015001e00d8006809b006c0ac40238036008a025c01b0865003e00d800e8093006c539403f803605c2013c01b1c69007e00d8082803b02f414d401b818a1e1400d804d003a180401f401d80e6013c025801f091a113c3b8876d018a1e143ba801d1dbe1de4035806d0f0213bc26c845b1b15007e3ba801d009e01241f880270ec9007603980c50f0a013c00f8049009601b4243848308e20fc43b683bb089e0d1c3b2877108ea014200dc01d00e6019c034819b00360c34183803e803701cc062878503be006c24486011ff61e043c386d10ef1006e0ef807300ce03143c2804f0036007c024804b00d601b43448e030ef20d243b683bb015a1d8c19d878104ce09746728b9f1812339c61d8ce11792121c067858319c501ce3c0807303be0a443be4073803a03fc01f83070ea1013606282eb0f090076026806900ce007400d8133033605cc0c8404d8ea204cc0d88787018a1e14026877502d201cc3b284790f02047c24485c682d31d443ba813300ce) (q (ReplayFast.packedGroup 6 0x318c01481950cba00cc00886550cb60eb48688bdd0d5e1ad484581c9080e34fc19583af06b62eb426a8773072e353a02fc02300b31164028404181ae01045d640578046323402b8c1b028a011424d84451a82351421a83730092008c64680590cba19541d686af21c242d469f83292115015e02280230936111c5a180bc808b008c022404d88fe352a009c151004632345a181451a16004c60d404980460124022c0451a95012601183d91a9a351424d83db0099008e04c805300ae10d46a380191a8a0dfc60d80a518c603ec73a8581092601245d683c7004501260298057086a351c00c8d4506fe306c0528c6301f639d42c080db00be42dc1d68023a17201246a680191a8a35041ed805700a605ec0be802307e234f4179883480bf0294631808900a6015c21a8d47003235141bf8c1b01f639d42c086230c9a01240be802302c634f433a82f7159901260248d0a80af3d340ec80531a9a05ec7ef8d4b090e318c60d80fb1a8e051c5ee8d4506fe03541ef8f77016a18bc31983ad0c721b24203811d012e160485c83f080a7120c6a5404d86ca3502024cf6700f23722005c00b1a95011623f800a80832d0c06f80dd01a2351466c8bdd214e14ec1db820903f20794824403f8d423532010c3d907ba1bcc5ee4019890e352a003c045007e127c3bd8b2b00422aa406f8049165e001c591801914e2014c2508b35009a295407c81950caa196c35786410d6a0e7c8178b27086a0102026c0570099010677390b907b20eb44a8804080af012483a8b2e809b2cac00c8a71151e03f402b8a3b0116013202bca8f00be02140448a1701c6001c02b8b2280bf0084554801914e203f40038b230086128c25086050c46415450b80e3011a015e85f8b32809301240108aa8809b03540038b23003229c4021805309461284303804d0c860f641ee812d164e10d4773404d89461284497404988b2064c0564007894212740038045165e0dec02f833f14aa0eb4599804916560ebc50b802d00150126022803f966600de243800a800f00dc554803f165e1a9432b8049006e2aa406e80df15de2cac0038b008093006478c8a7080832c0485e8b38807f02e401bc049006e2cbc2168a55008240f201bc6a70c4e1234595803701ca03ac51d9081142d00de2468b2b02b6013435186af006e0064538803f164e3e9459a403f8d5a0064538804300a60e242ce81c900ca0384577803f160101361bc837d16562ce40268b0080931ab431f801914e201247d18a5480931a8c3208037003229c402180531406128c25081531f9e03dc0828605151e022c0448a3b142e039408b817f025a2cd4590843f054e10ec5938b0115b22cbc0ed859c808309f43558667094612740d68ac105262c0200cc0490032026452a4019809202945478019164600dc25184a101f6015c0bd8a3b0082022c30286a300be024202bc04900322c8c029849f1e9a10d402b86b10db203b45938445165e0dec216846080af01240528a8f01f6006459180370946128424e86a500be2cbc2228b27008e0dc4303833f011602241d68a3b03e6285a024c0ad008b2ccc2408b3c80432ccc2448b3c803301a40308aef003202940c180208033006459a4021808a2aa200cca8f00422cac00c8b2f06fe0124593805702f628ec1ef893d0169015e0108019003501260108b2b00322cbc1bf806115de038425083db087202dc07f8a3a803300645478049015500660108b2b00c22bbc250810b12261f7c0c08b351f3a2c8421a8a3b164e08d486f8fd50031012602b8aa900c22bbc031808b0091018e07d8057155200cc0108b2b00a6128c25080590caa18140239005164d015e0108b2b00c22bbc25184a1093e02940be817b151e2c8459a8a3b022608d4020808b164e1a347ce862d01ee040c303803314a900860108b2f00ae1234554405780d202ac06c8b27008e018457780dd00422cbc0a880530066065432a86af0cd22cd402b8137215a020c0148a8f013e022450b405782a2128424f843500ae0d741b08b3900c60f840698a3b15b2077430440d9a0662cca010c0210171034e251849f037e08c41198b21030e28ea024ca3b030e011618d8b2080430e340308aef00a6128c250814d0b2e029407981c9151e03647a68efd0a0e10d401080f714aa00cc58080491b7a2ce456c8383008a03a451d80d3011636e2074c4a301d210dc59340d9814a2a3c0e4806115de128c24f817d02f62c8451d80d3046a41bc317866d037e2b640ed8b00819f060409d40b988b202b60058b3281573dcc52a40838946128409b80f70c0a08b2030cd751601017e1bd84a1093a10b41a0405981be065202bc4a1093e10d42228b2706ee0d72029c05315520504538814514aa2c040a48b2f027a280c009405380a60294538813f222e2952029cb01151e018452a82b3027e29c40a38b2f01f6016402b805300be280c25184a1093a09f410080d902fa05ec5908a3b0116181c305862d0cce41bc84481ab045e2b640cf8ac080c3018450184a1093e020c35880ab14e23f7c6d9843504020a241ae81bb164d02ae0a18091965e123c59e408380be198480a84a3093a09f414981ab1581007e00781f70a760ac411280ab0366007a040c30b00d101d60b48097015a01d404880b910e2020c04084cb1e2e184205cc5430a521d042c78317021e) (ReplayFast.packedGroup 6 0x24442e8806b00ca07f442040658ba201ac0fe85d50ba20b740268e4b0e8e0bec15c84bb1079018e45e805511a10186035800c80bf002c301405d801619d202dc0a51f6a014202bc1c5051901360398022803f002c488401b823e077a005c5e70016006c05f801b0bce0444005860104820bcc137858f05c208f438e868b0d061a6439382ab0dae0abc18f83210b5e075406e83830c3a032c16087cc8037180403885e70222002c02b8b0f003625d44b98967107e03144b7401b80ae2c3c30085e70222006c05780ba803701f4073400b80b6007c00d808100163bf47a680a5021a16ac45d82da8017006c159801f010201ac86e86d30015007e040801b091e12443008071009a05d40bb805b056605740ef91191c42017400f8331042e086a02ec5551bdd01367128056803f007c14c88568037020400d805d009a08bc0ff85551bde3c94710805f0ae208544a18033175202cc5ec404d8102017403581df05f2344200dc057223238940678e2105ba446402e805b0c022794030801b07f6013400f89bd137e27044a2853f044d007e00f8c43188e10e461f4061a232002422c86010bce27344a589bf01ce127c2d98457083a219a02fc05f1c9e3abc276405f872e0e5400d405d8566016e0408cd280af179c09c81de80a73d54098903d092d01361c38fa08093212c03a8880808f180474e40458dbe0aca021c0a910d9010603982b2807f20f415c8840806f0bec0b3402d87a2121c1ea400b8386002a014c0331a750066016802900321c8401b84e50c0634ea01bc721006740ec812402d84463c0c01482230032180c7dc805080531f24040899b0e0d008e011802912222072014c82d005a1d143078028805b008c7258830805300a40168281105d00b6011806b104e20c4238881f1046392c3a286e3123d00a60118831105a00a440e802d105e14e468f81fb05d607f44148577011e3cda016c58f105a008c491883080532444011c82d00d2009c300882f004620940388821018a20aa013c069105a3f040ef82911055008e014882d00ea207c0138023105e11c476f901109ca3642011c82d004e3ab40ef8029104e20842f385270492008c40e40299d3a009e4f288228047008c268882a804720ac418821d0361008642880751129007e095818e803316fc17f401388fe00da005c36f1a21001e072817b13d50016002800700823232003c005000e2f7406a8018800f001402e80cd0046351c0098c4d003e2d0c003823f011a318c1068d4b217e16040654007800a2eb406d8018800b008c6a38013189a007c60d80f900662d04003802d007e10bc214800b1a820dd400286392206046c13584eb057a074c7434005803e306c0098c4d027e19643628005032a3232002cd4b000a121c6a24005800a008463140058046351c0058d4106ea007c016803f0b02004c6268c1b01f2353401383db17ba101c00284d11a9e13e4685402187f6008c6a3800b1a820dd401680130042101420380751a9a113c1f88243096605dc71681268017008c6a3801f183600b401f8d4b0b02004c62690b9075a0efc1e38d45175a0dfc005804318c600a431386c521ca10145ee83d90de500a60118d470026313400f8c1b006600a4881404381f242dc730802e8017008c005403f8026313400f86ed183500b60118013041900a60e48f031a15008e0098c4d003e306c07c813f1682001c0298c8d0082008c6ed81950caa195c32086370e2a055421a84190b4209ac7f68d0b0cee42f414281d31a9d008e0148023009a3512011c053191a01040098c4d003e306c09f83811a9e065432a86410e2a10d4011402980a632340208013189a007c60d813f0066010c868401f8052007c00cc0191a89007e014801f008e318c06680e517ba0124013cd470026313407e8d4d041a0f7c6d3802e803f01246a3837f0026313402180270286007c5d68fc70c82011c63180fd0059007e01380291a96351c0098c4d0286011c63180fd021234fc00f8bdd0242191c016c20d005d007e023801f0052004c5a1811702fe3d4c1068242804f352c6a3802902a6072402d8027175a042469f802d075a01146a7852f007e3502016c02d0051009e0e4802902a6015c1d683af1a7e01fc68580270526053c6a7405780b6351c1bf8013189a011c63180fd00ae102410683a10d89015e02d8d47002631340238c6301fa00a40a98d4d041a00bc27086471a9e1ad468581e921263502023d1170051007e01491170092351c0098c4d086a00a40a98b4318c603f46a6802f0c8e1ad402b8d4b0b56121c81e8d45008e00b41d68e670d9a2f7408b817f1a7a0dac00f8f6b1a15011e01480491a8e10d40098c4d18c603f40178143008e34fc1bd8d4b090e3514320815300862eb47e381c92155015e014815316860a84094404980a600a2023c02900a6004c2278385065a00a45a18047175a03ac084849307823a7c1a48535046d011e009844f1a8e10d40148c4d222e42e463183ad01fa00bc32386b51a96121c6a2837f01b6276c202404583aa074c66c8213196900a60288013189a32340208029086a41d473b8c62805335340288c8d0082055c0098c4d191a048c83a802918c627540b28d40804742f4685401380be351c8028023191a010402f8d4702a2015c0248d41008e01146a283731fbe1f7c09b80131836))) (q (q (ReplayFast.packedGroup 6 0x6200ac02705ce000c00a82e703f637647338069060e05ba00ac1fb1bb2003400a830700d1005612e81de8017009c0644009a07634ea001c86d00d200ac001816b0012002c7e0830b0029000e01580030b323d0c39d86ef002e00242fc8044802f225c00b802a803b0f641f083651a49006e82980a318c2021c50a8bda8033285400c401785f6163c0018c2b226a0c842d8819308b2009c028400385ca000401182dd00d2391c0ef82a3000617ac3a2860f1de621f4172800100460b740348e4703be000c2f587450c1e3bcc733815f0546130c434400385ba01a400082e500460a8c72381df0006223489d889680070004021800b1bda01a2000c003000201540164003802a00040018027159a3ab411e82428007000c0004015802a16640ef800105c224c200ac0150016002400b8243003e01b40284017847a000200ac9110003005c4228001106600c400a88cf1b31005600080151081005e0008833026a006a000c0690062008400e88451082005c000401d806620f441b8069003a20d449f81df00420b74018858f1076106c17e84f305ca17ac134827b004500ce4208069003a20d449f86d103bd0076018801d10810086420806900422114004830d038d00861078030803b263441d400185c2163c0108023106a000401b803322461a1c01f40018042008c13982dd0002090c062883e800300242de85ab008a00047dc801c802b00f403a801505c220ca01ec041002a163c80089190065005600a803d0083005c034402184fa0082014c30b0013002c755800b0cea17ec01480410012090c42f884103be169c4474009801619d400485fb0052077c121813505e6354c22d80ee808b002c00f805080870204014c00b1c5a010c0228dbb0052002c1d1805b05190116014800b0b56010c01d8f4d21ba015a014c0290087334c15940298016010c1d4803b02ee077c08c8f7d001617f42868571075200ec0bb81191b7e367c0144043801618d42b88e091e82393c4a1905700510106005909c804301041728030802b00540104017802a005a020c015033900f600a81a6806b00545fb4033802a0402018c015108500b600a886e8057005444a4025802a226200fc025003e002c74e85ab190a00ac21080771d9a3bf2015cc8520821082012c015003e002c39b85170a1a3a742d585bd02fa0c2c0cb844f06be3d8c21081cf1bba0e1c7b5802509261c2423981610059007e0ad801f01e200c200fc463091a002c39b85ab0b7a012c185802b004a00cc3ca801e8067002c241848d1d3a3ab435c8033006a01bc4b540358066005422c871d061d00ce00a800b1d5a0b740c982f100660274189403383be0c8c34c860f035100c6005800d006223440198ead04ba2282019c01500622344469800b001a232c12e88a1047a38b445a4031802a002c0068031006a00f401988da807b005401a800b1d5a00cc7f3403591d223640058ead1156096c12c801500163ab44558e9d118e23b42c988df083600d429588e3002a002c75688ab11da16cc21882a3040e22c201ac015083623b424f85b30f1a1e442c985c30e7a1cec38180c30dde1c6c26481ed03e209c42d8835306aa1b92019c00b0b26097429380331d3a3ab4454889f114a133480081a10e7900ce4518e2d039900c600a800b001a00c47f38e2d048100c6005845b001a16f4019896504ba149c01888a902da22bc2aa8fef0f9d00ce46f88e9093e116c20c85b300c61bc422b8727116223cc261402b802a031c7e78201020d009e00a805e804b005401182ef000a067446e401f836643d200ac015009e11c400f802b1d5a017402381df05e2009402486df02b2106c0138033111e210424f807a806701d401e402b805601a400a801f1bca15c484e8fc10616077c79c818b05ba10ac114402b802a013c238801f00561a2416e8025009216dc20d80691f82077c36f8159026a009c0c6826d0cde07bc17982290b260e7427a804c805700540278471003e009402480330b6e106c0338fc103be1b7c0ac813502961994121822908b60ada012c86d00ea211a00ac07300c2009400a8023003e380c75a8e850229009600a807300a6010c01a8025003e01040028023029600ac0228c1880572c7413f82831d8e32c439381e31bf216c200ac06100e60094015801480a70184039802505d6014c00ac023106e21a43b3876b00e20052029c2eb00a601cc0118061004a3a1441e852d0676075a029c2eb00c201cc01280f5004620cc3af876100a60052030c07304a5014e4858e4a809f007c099404d893e0252021c01f00e6014a01ac885004a21f40388880804b01cc00f868905d63b7c238802300d2009442388531d0a20ca012c035003e3b7c02784710b461a24050804300c242e41f890a7009a3f2c01283911e82079a026c035003e3b7c34485a308e2013c0508043009a077a030c035003e3b7c34485a308e2013c050804303be3be4026c21104ba0182021c1f701820fc485c90091df2029c108911b050d00d644b8035108221b47428022806b007c1758688803f00d4035804d00ca007c7fd85b5111221b4440849d083600cc275401f803e01ac03289150162091c15989150b1a15dc2ba85710a7215047fd82cb03f6344c81c82f11e6e37dc3a381b50dde116402186f1162621d40d7844c80e30bec15c40658016) (ReplayFast.packedGroup 4 0xe00a8005000e000c01382b3045e2f6c0598bab03f63d4c16d8203042a08842bb8311049607748388008800f007c0348029000a0054159800d000e002c04980c10021005e1598018801b005400282b3001a005c0498019804e345a00bc01f00d200a4002801505663d3c008c039004e003e028846308ca003c01d400d803e01a40148015000a0acc0fd817705b6002c04980c100723d8c24784831a6d002e005800580d200540028db30566007c15d800d002205e40a9812501ee009c6308bdb1896022c0b186510ca61914318834f1a561234698843b005d0046006801505aa0012006c015000a05fc0138f5500a100161788015004601a4014830703be00140bf8003004e00642a2859500b20e92002c069003e001400a82b3057600340c4801b002e007c00a82b3004e0144645801d06d2004200dc0150566006a006c17d002e003400dcbdb00d62f5200bcc6100d6317a006c08b001a01ac2488d27069e18b4327816301f63052006c08b1832312c07d81630ca2194c32286310e2a0d3c21d8d2b091a34c2002c005030a005a002c015006a0acc03481790306100418381df002a008c1598027191630645ed80050506034404d8cb10cae067c7328cc304660034109801b1755007e0138015056634e200cd1130049005e16685bf022e)) (q (ReplayFast.packedGroup 1 0x1415985bf045e04bc0138bdb01662eac00180090d2208141328f96801308bc01c8435001e065c0928c19014a312c38a86470c621a3469580131a6d) (ReplayFast.packedGroup 0 0x400a80030126001400b4003800e007c0348029002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24267 : (runProg 6 (evenMask 217) (s24267,get4 s24267 0) p24267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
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
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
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
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h28 h32 h46 h60 h64 h78 h86 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s24267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4749 u14 14) u15 15) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1065 117),(R Z5871 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2042,Z7076,Z2042,Z2042⟩,(R u112 Z3293 112)⟩,⟨⟨(R u68 Z173 68),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1296,Z6226,Z1296,Z1296⟩,⟨(R u112 Z2492 112),(R Z7435 u28 28),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3572⟩,⟨⟨(R u1 Z405 1),(R Z5230 u115 115),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u27 Z1566 27),(R Z6493 u28 28),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u53 Z2729 53),(R Z7689 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩,⟨⟨Z742,(R Z5572 u115 115),Z742,Z742⟩,⟨(R u4 Z1837 4),(R Z6702 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2940 121),(R Z7838 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4036 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4788 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1122 86),Z6006,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u121 Z2123 121),(R Z7159 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3359⟩,⟨⟨Z228,(R (R Z4927 u15 15) u106 106),Z228,Z228⟩,⟨Z1340,Z6298,Z1340,Z1340⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7485 u46 46) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3620⟩,⟨⟨Z469,(R Z5298 u115 115),Z469,Z469⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z6533,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u117 Z2752 117),(R (R Z7714 u28 28) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3841⟩,⟨⟨(R u65 Z845 65),Z5707,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),Z6823,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2956 57),(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1160,Z6082,Z1160,Z1160⟩,⟨(R Z2210 u59 59),(R Z7242 u28 28),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3422⟩,⟨⟨Z327,(R Z4993 u15 15),Z327,Z327⟩,⟨Z1455,Z6361,Z1455,Z1455⟩,⟨Z2611,(R Z7586 u28 28),Z2611,Z2611⟩,Z3689⟩,⟨⟨(R u4 Z551 4),Z5357,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1736,(R Z6567 u64 64),Z1736,Z1736⟩,⟨(R u53 Z2808 53),(R Z7753 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3880⟩,⟨⟨(R Z966 u115 115),(R Z5759 u106 106),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1963,Z6940,Z1963,Z1963⟩,Z3158,Z4506⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4857 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1205 u22 22),(R Z6158 u111 111),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2264 u48 48),(R (R Z7352 u28 28) u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3489⟩,⟨⟨(R u4 Z353 4),(R (R Z5042 u15 15) u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1504 32),Z6426,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u60 Z2684 60),Z7660,(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3733⟩,⟨⟨Z619,Z5417,Z619,Z619⟩,⟨Z1791,(R Z6638 u46 46),Z1791,Z1791⟩,⟨(R Z2881 u64 64),Z7806,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4003 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5812 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1995,Z7009,Z1995,Z1995⟩,Z3206,(R (R Z4694 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4772 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1105 86),Z5962,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2056 u48 48),Z7110,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3323⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1317,Z6242,Z1317,Z1317⟩,⟨(R u112 Z2496 112),(R Z7442 u28 28),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3589⟩,⟨⟨(R u65 Z422 65),(R Z5263 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1594,(R Z6506 u28 28),Z1594,Z1594⟩,⟨(R u53 Z2735 53),(R Z7695 u28 28),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩,⟨⟨(R Z753 u111 111),(R Z5579 u115 115),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1853 68),Z6716,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2944 121),(R (R Z7847 u64 64) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4066 u15 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4793 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1126 86),Z6022,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2140,(R (R Z7169 u46 46) u64 64),Z2140,Z2140⟩,Z3376⟩,⟨⟨(R u86 Z264 86),(R (R Z4932 u15 15) u115 115),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z6309,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7512 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5303 u115 115) u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1659,Z6542,Z1659,Z1659⟩,⟨(R u53 Z2756 53),(R (R Z7720 u28 28) u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3860⟩,⟨⟨(R Z887 u22 22),Z5719,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1913 117),(R Z6837 u28 28),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R (R Z2998 u106 106) u124 124),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4840 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1172,Z6102,Z1172,Z1172⟩,⟨Z2230,(R Z7246 u28 28),Z2230,Z2230⟩,Z3428⟩,⟨⟨Z332,(R Z5010 u15 15),Z332,Z332⟩,⟨Z1470,Z6374,Z1470,Z1470⟩,⟨(R Z2639 u59 59),(R Z7634 u28 28),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3696⟩,⟨⟨(R u4 Z564 4),(R Z5376 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1761,(R Z6586 u46 46),Z1761,Z1761⟩,⟨(R u53 Z2818 53),(R Z7764 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3884⟩,⟨⟨Z970,(R (R Z5775 u106 106) u120 120),Z970,Z970⟩,⟨Z1969,Z6974,Z1969,Z1969⟩,(R (R Z3182 u46 46) u64 64),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,Z6174,Z1235,Z1235⟩,⟨(R Z2316 u46 46),(R Z7387 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3498⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5047 u15 15) u115 115) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1533,Z6442,Z1533,Z1533⟩,⟨(R (R Z2715 u115 115) u120 120),Z7665,(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,Z3739⟩,⟨⟨Z639,Z5536,Z639,Z639⟩,⟨(R Z1815 u115 115),Z6654,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u57 Z2918 57),(R Z7819 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4010 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5828 u109 109) u115 115) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2009,(R Z7018 u46 46),Z2009,Z2009⟩,(R (R Z3232 u59 59) u64 64),(R Z4715 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1113 86),Z5978,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u112 Z2067 112),(R Z7119 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3337⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4896 u14 14) u78 78) u115 115),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1327,Z6258,Z1327,Z1327⟩,⟨(R u112 Z2500 112),Z7462,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3595⟩,⟨⟨(R u65 Z430 65),(R Z5277 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6514 u28 28),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2740 117),(R (R Z7701 u28 28) u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3828⟩,⟨⟨(R Z757 u111 111),(R Z5675 u115 115),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1860 68),Z6743,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7851 u46 46) u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R (R Z4107 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4798 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1134,Z6038,Z1134,Z1134⟩,⟨(R Z2157 u46 46),(R Z7191 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3386⟩,⟨⟨Z291,(R (R Z4948 u15 15) u120 120),Z291,Z291⟩,⟨(R (R Z1441 u91 91) u96 96),Z6326,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2582,(R (R Z7521 u28 28) u64 64),Z2582,Z2582⟩,Z3644⟩,⟨⟨Z532,Z5328,Z532,Z532⟩,⟨(R u65 Z1698 65),Z6550,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2784 117),(R (R Z7726 u28 28) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3866⟩,⟨⟨(R u86 Z897 86),(R Z5739 u120 120),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1945 u46 46),Z6861,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4847 u14 14) u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1179,Z6122,Z1179,Z1179⟩,⟨(R Z2238 u111 111),(R Z7286 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3445⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1485,Z6394,Z1485,Z1485⟩,⟨(R u60 Z2671 60),(R (R Z7639 u28 28) u46 46),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3712⟩,⟨⟨(R u68 Z581 68),(R Z5382 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1765,Z6606,Z1765,Z1765⟩,⟨(R u53 Z2822 53),(R Z7783 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R (R Z3976 u14 14) u15 15) u78 78)⟩,⟨⟨(R u4 Z982 4),(R (R Z5784 u106 106) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,(R Z6985 u28 28),Z1973,Z1973⟩,Z3197,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z6193,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u112 Z2388 112),(R Z7412 u28 28),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3506⟩,⟨⟨(R u68 Z377 68),(R Z5056 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1553,Z6462,Z1553,Z1553⟩,⟨(R u53 Z2721 53),Z7676,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3763⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5543 u106 106) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u4 Z1822 4),(R Z6670 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2930 121),(R (R Z7827 u46 46) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4016 u14 14) u78 78)⟩,⟨⟨(R u53 Z1039 53),(R Z5837 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z2025 u111 111),(R Z7028 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3242,(R (R (R Z4739 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4782 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1118 86),Z5990,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2086 57),(R (R Z7127 u28 28) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3352⟩,⟨⟨(R u65 Z214 65),(R (R Z4903 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1336,Z6274,Z1336,Z1336⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7475 u46 46),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3615⟩,⟨⟨Z456,(R (R Z5287 u109 109) u115 115),Z456,Z456⟩,⟨(R u32 Z1609 32),(R (R Z6519 u28 28) u46 46),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2745 117),(R (R Z7708 u28 28) u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3835⟩,⟨⟨(R u112 Z793 112),Z5696,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1871,Z6787,Z1871,Z1871⟩,(R u57 Z2952 57),Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4817 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1151,(R Z6058 u28 28),Z1151,Z1151⟩,⟨Z2194,(R Z7227 u28 28),Z2194,Z2194⟩,Z3415⟩,⟨⟨Z317,(R (R Z4971 u15 15) u109 109),Z317,Z317⟩,⟨(R (R Z1446 u96 96) u124 124),Z6342,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2607,Z7576,Z2607,Z2607⟩,Z3651⟩,⟨⟨(R Z544 u91 91),(R Z5336 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1726,Z6561,Z1726,Z1726⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3875⟩,⟨⟨Z917,Z5752,Z917,Z917⟩,⟨Z1955,(R Z6898 u111 111),Z1955,Z1955⟩,(R u57 (R u53 Z3123 53) 57),Z4418⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1187 32),Z6142,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2242,(R Z7339 u46 46),Z2242,Z2242⟩,Z3471⟩,⟨⟨(R u4 Z346 4),(R (R Z5025 u15 15) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1498,Z6409,Z1498,Z1498⟩,⟨(R u60 Z2677 60),(R Z7651 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3726⟩,⟨⟨(R u68 Z589 68),(R Z5396 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1787,Z6622,Z1787,Z1787⟩,⟨Z2865,(R Z7800 u111 111),Z2865,Z2865⟩,(R (R Z3988 u14 14) u78 78)⟩,⟨⟨(R u68 Z1002 68),(R Z5803 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,(R Z6990 u28 28),Z1977,Z1977⟩,Z3201,(R Z4674 u115 115)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1279 121),Z6210,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2415,(R Z7430 u46 46),Z2415,Z2415⟩,Z3564⟩,⟨⟨(R u1 Z389 1),(R Z5225 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z6486,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u53 Z2725 53),(R (R Z7684 u46 46) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3780⟩,⟨⟨Z734,(R Z5555 u120 120),Z734,Z734⟩,⟨(R u4 Z1831 4),(R Z6686 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2936 121),(R Z7833 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4028 u14 14) u78 78)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z5859 u120 120),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2029 u111 111),(R Z7042 u28 28),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3259,(R (R (R (R Z4743 u14 14) u15 15) u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4750 u14 14) u15 15) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1067 117),Z5914,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,Z7080,Z2046,Z2046⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1305,(R Z6230 u64 64),Z1305,Z1305⟩,⟨(R u112 Z2493 112),(R Z7438 u28 28),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3574⟩,⟨⟨(R u65 Z415 65),(R Z5231 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1568,(R Z6494 u28 28),Z1568,Z1568⟩,⟨(R u53 Z2731 53),(R Z7691 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩,⟨⟨Z743,(R Z5573 u120 120),Z743,Z743⟩,⟨(R u4 Z1838 4),(R (R Z6706 u64 64) u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2941 121),(R (R Z7839 u46 46) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4042 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1123 86),Z6010,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2125 121),(R Z7160 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4928 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u27 Z1352 27),Z6302,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3632⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5299 u120 120),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6537,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2753,(R (R Z7715 u28 28) u111 111),Z2753,Z2753⟩,Z3854⟩,⟨⟨Z864,(R Z5708 u106 106),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z6825 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2977 121),Z4246⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4824 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1161,(R Z6086 u46 46),Z1161,Z1161⟩,⟨Z2219,(R Z7243 u28 28),Z2219,Z2219⟩,Z3424⟩,⟨⟨Z328,(R Z5003 u15 15),Z328,Z328⟩,⟨Z1461,Z6362,Z1461,Z1461⟩,⟨Z2623,(R (R Z7587 u28 28) u64 64),Z2623,Z2623⟩,Z3690⟩,⟨⟨(R u4 Z555 4),Z5371,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1744,(R Z6568 u64 64),Z1744,Z1744⟩,⟨(R u53 Z2809 53),Z7754,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3881⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R (R Z5766 u106 106) u109 109),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1964,Z6964,Z1964,Z1964⟩,(R (R Z3179 u46 46) u64 64),(R Z4514 u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4858 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1209 86),Z6162,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u112 Z2273 112),(R Z7361 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3491⟩,⟨⟨(R u68 Z361 68),(R (R Z5043 u15 15) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,Z6430,Z1507,Z1507⟩,⟨Z2689,Z7661,Z2689,Z2689⟩,Z3735⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5526,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1802,(R Z6642 u111 111),Z1802,Z1802⟩,⟨(R Z2883 u64 64),(R Z7813 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4004 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5823 u109 109) u115 115),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1998,Z7010,Z1998,Z1998⟩,Z3208,(R Z4702 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4773 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z1107 86),Z5966,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u112 Z2058 112),(R Z7114 u46 46),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3325⟩,⟨⟨(R u1 Z186 1),(R (R Z4892 u14 14) u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1319,Z6246,Z1319,Z1319⟩,⟨(R u112 Z2497 112),(R (R Z7443 u28 28) u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3591⟩,⟨⟨(R u65 Z424 65),Z5266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1595,(R Z6509 u28 28),Z1595,Z1595⟩,⟨(R u53 Z2736 53),(R (R Z7696 u28 28) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩,⟨⟨(R Z754 u111 111),(R Z5582 u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1854 68),Z6719,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2945 121),(R Z7848 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4082 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4794 u14 14) u78 78) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1127 86),(R Z6026 u64 64),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2145,(R (R Z7171 u64 64) u111 111),Z2145,Z2145⟩,Z3382⟩,⟨⟨(R u86 Z270 86),(R (R Z4933 u15 15) u120 120),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z6314,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2560,(R Z7513 u28 28),Z2560,Z2560⟩,Z3639⟩,⟨⟨Z493,(R Z5305 u115 115),Z493,Z493⟩,⟨(R u1 Z1663 1),Z6545,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),(R (R Z7722 u28 28) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩,⟨⟨Z888,(R Z5720 u115 115),Z888,Z888⟩,⟨(R Z1919 u109 109),(R (R Z6838 u28 28) u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3037 121),(R Z4299 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1176,Z6110,Z1176,Z1176⟩,⟨Z2235,(R (R Z7247 u28 28) u64 64),Z2235,Z2235⟩,Z3430⟩,⟨⟨Z333,(R (R Z5012 u15 15) u106 106),Z333,Z333⟩,⟨Z1473,Z6378,Z1473,Z1473⟩,⟨Z2666,(R Z7635 u28 28),Z2666,Z2666⟩,Z3707⟩,⟨⟨(R u68 Z574 68),(R (R Z5378 u106 106) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1762 u106 106),Z6594,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2819 53),(R (R Z7765 u46 46) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3885⟩,⟨⟨(R u4 Z973 4),(R Z5777 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,Z6976,Z1970,Z1970⟩,(R Z3183 u46 46),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z4863 u14 14) u78 78) u106 106) u115 115),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6178,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2319 u46 46),(R (R Z7394 u46 46) u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3500⟩,⟨⟨(R u68 Z371 68),(R (R Z5049 u15 15) u115 115),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u86 Z1535 86),(R Z6446 u64 64),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z7666 u64 64),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,Z3741⟩,⟨⟨(R Z646 u78 78),(R Z5538 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1816 u115 115),(R Z6658 u46 46),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u57 Z2927 57),Z7821,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4011 u14 14) u78 78) u106 106)⟩,⟨⟨Z1023,(R (R Z5830 u109 109) u115 115),Z1023,Z1023⟩,⟨Z2010,(R Z7021 u64 64),Z2010,Z2010⟩,(R (R Z3233 u59 59) u64 64),(R (R (R Z4734 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4778 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1114 86),Z5982,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u112 Z2071 112),(R Z7120 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3339⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4897 u14 14) u78 78) u115 115),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,Z6262,Z1328,Z1328⟩,⟨(R u112 (R Z2501 u111 111) 112),Z7466,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3596⟩,⟨⟨(R u65 Z431 65),(R Z5281 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6515 u28 28),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2741 117),(R (R Z7702 u28 28) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3829⟩,⟨⟨Z758,(R Z5686 u109 109),Z758,Z758⟩,⟨(R u68 Z1862 68),(R Z6744 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u60 (R u57 Z2949 57) 60),(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4814 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1135,Z6042,Z1135,Z1135⟩,⟨(R Z2161 u46 46),Z7196,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3390⟩,⟨⟨(R Z302 u15 15),(R Z4968 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6330,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2585,Z7529,Z2585,Z2585⟩,Z3645⟩,⟨⟨(R Z540 u91 91),(R Z5330 u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1700 65),(R Z6553 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2785 117),(R (R (R Z7727 u28 28) u46 46) u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3868⟩,⟨⟨(R u86 Z901 86),Z5741,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1948 u46 46),(R Z6873 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 (R u53 Z3110 53) 57),Z4398⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4848 u14 14) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1180,(R Z6126 u28 28),Z1180,Z1180⟩,⟨Z2239,(R (R Z7289 u46 46) u64 64),Z2239,Z2239⟩,Z3446⟩,⟨⟨(R u4 Z340 4),(R (R Z5019 u15 15) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1495,(R Z6398 u64 64),Z1495,Z1495⟩,⟨Z2672,(R (R Z7640 u28 28) u111 111),Z2672,Z2672⟩,Z3713⟩,⟨⟨(R u68 Z583 68),(R (R Z5392 u109 109) u115 115),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1771,Z6610,Z1771,Z1771⟩,⟨(R u117 Z2846 117),(R Z7790 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R u4 Z986 4),(R (R Z5792 u109 109) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,(R Z6986 u28 28),Z1974,Z1974⟩,Z3198,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z6194,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z7423 u28 28),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3540⟩,⟨⟨(R u68 Z378 68),(R Z5200 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6466,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u53 Z2722 53),(R Z7677 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3775⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5547 u106 106) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1825 4),(R Z6674 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2932 121),(R (R Z7829 u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4018 u14 14) u78 78) u109 109)⟩,⟨⟨(R u53 Z1041 53),(R Z5855 u115 115),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2026,(R (R Z7031 u46 46) u111 111),Z2026,Z2026⟩,Z3244,(R (R (R Z4740 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4783 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1119 86),Z5994,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u57 Z2089 57),(R Z7136 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3353⟩,⟨⟨(R u65 Z218 65),(R Z4921 u15 15),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1337,(R Z6282 u111 111),Z1337,Z1337⟩,⟨(R u112 (R Z2505 u111 111) 112),Z7477,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3616⟩,⟨⟨(R Z461 u14 14),(R (R Z5288 u109 109) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1614 32),(R Z6526 u28 28),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2747 117),(R (R Z7711 u28 28) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3837⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5697,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u53 Z1874 53),(R Z6802 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2953 57),Z4210⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1153,Z6061,Z1153,Z1153⟩,⟨Z2196,Z7230,Z2196,Z2196⟩,Z3417⟩,⟨⟨Z321,(R Z4973 u15 15),Z321,Z321⟩,⟨Z1447,(R Z6346 u64 64),Z1447,Z1447⟩,⟨Z2608,(R Z7577 u64 64),Z2608,Z2608⟩,Z3675⟩,⟨⟨(R Z545 u91 91),Z5338,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1729,Z6562,Z1729,Z1729⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7732 u28 28) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3876⟩,⟨⟨(R u27 Z922 27),(R Z5755 u106 106),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1957,Z6910,Z1957,Z1957⟩,(R u121 (R u117 Z3136 117) 121),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4853 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1190 32),Z6146,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u60 Z2245 60),(R Z7342 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3472⟩,⟨⟨(R u4 Z347 4),(R Z5027 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1499,Z6410,Z1499,Z1499⟩,⟨Z2678,(R Z7656 u46 46),Z2678,Z2678⟩,Z3727⟩,⟨⟨(R u68 Z590 68),Z5407,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1788,(R Z6626 u64 64),Z1788,Z1788⟩,⟨Z2869,Z7801,Z2869,Z2869⟩,(R (R Z3994 u14 14) u78 78)⟩,⟨⟨(R u68 Z1004 68),Z5805,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1982,(R (R Z6991 u28 28) u64 64),Z1982,Z1982⟩,Z3203,(R Z4678 u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4875 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1280 121),Z6214,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2418,(R Z7431 u111 111),Z2418,Z2418⟩,Z3566⟩,⟨⟨(R u1 Z392 1),Z5226,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6489 u64 64),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u53 Z2726 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3782⟩,⟨⟨Z736,Z5557,Z736,Z736⟩,⟨(R u4 Z1833 4),(R (R Z6690 u46 46) u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2937 121),(R Z7834 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R (R Z4029 u14 14) u78 78) u115 115)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z5862,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2030,(R Z7052 u64 64),Z2030,Z2030⟩,(R Z3260 u111 111),(R (R (R Z4745 u14 14) u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4768 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1069 117),Z5954,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u48 48),Z7087,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3317⟩,⟨⟨Z175,(R (R (R Z4882 u14 14) u78 78) u109 109),Z175,Z175⟩,⟨(R Z1310 u28 28),Z6234,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u112 Z2494 112),(R Z7439 u28 28),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3575⟩,⟨⟨(R u65 Z418 65),Z5233,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1571 27),(R Z6497 u28 28),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u53 Z2732 53),(R Z7692 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3799⟩,⟨⟨Z745,Z5575,Z745,Z745⟩,⟨(R u68 Z1848 68),(R Z6709 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2942 121),(R (R Z7841 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4044 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4790 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1124 86),(R Z6014 u46 46),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z7162 u64 64),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,Z3373⟩,⟨⟨(R Z250 u14 14),(R (R Z4929 u15 15) u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u27 Z1355 27),(R Z6305 u28 28),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7501 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩,⟨⟨(R Z490 u106 106),Z5301,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6538,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u53 Z2754 53),(R (R Z7717 u28 28) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3858⟩,⟨⟨Z879,(R (R Z5713 u106 106) u120 120),Z879,Z879⟩,⟨(R u117 Z1907 117),(R Z6828 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2979 121),Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4825 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1163,(R Z6090 u111 111),Z1163,Z1163⟩,⟨Z2224,(R (R Z7244 u28 28) u46 46),Z2224,Z2224⟩,Z3425⟩,⟨⟨Z329,(R (R Z5007 u15 15) u115 115),Z329,Z329⟩,⟨Z1464,Z6366,Z1464,Z1464⟩,⟨(R Z2634 u59 59),(R Z7604 u64 64),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3691⟩,⟨⟨(R u4 Z557 4),(R Z5373 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1750,Z6570,Z1750,Z1750⟩,⟨(R u53 Z2810 53),(R Z7758 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3882⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R (R Z5767 u106 106) u109 109),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1965,(R Z6970 u64 64),Z1965,Z1965⟩,(R Z3180 u64 64),Z4517⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1211 86),(R Z6166 u64 64),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u112 Z2275 112),Z7371,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3493⟩,⟨⟨(R u68 Z365 68),(R Z5045 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1513 32),(R Z6434 u46 46),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),(R Z7663 u46 46),(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,Z3737⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5530,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1813,Z6646,Z1813,Z1813⟩,⟨(R u57 Z2916 57),(R (R Z7816 u64 64) u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4008 u14 14) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5824 u109 109) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2004,(R Z7013 u111 111),Z2004,Z2004⟩,Z3209,(R Z4713 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4774 u14 14) u78 78) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z1108 86),Z5970,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u112 Z2061 112),(R Z7117 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3327⟩,⟨⟨(R u65 Z202 65),(R (R Z4893 u14 14) u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1325,(R Z6250 u28 28),Z1325,Z1325⟩,⟨(R u112 Z2498 112),(R Z7452 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3593⟩,⟨⟨(R u65 Z427 65),(R (R Z5273 u106 106) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1599,(R Z6510 u28 28),Z1599,Z1599⟩,⟨(R u117 Z2737 117),(R Z7699 u28 28),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩,⟨⟨(R Z755 u111 111),Z5586,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1857 68),Z6725,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2946,(R (R Z7849 u46 46) u111 111),Z2946,Z2946⟩,(R (R Z4105 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1128 86),Z6030,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2151,(R Z7172 u64 64),Z2151,Z2151⟩,Z3384⟩,⟨⟨(R Z276 u78 78),(R Z4935 u15 15),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z6318,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨Z2576,(R (R Z7518 u28 28) u46 46),Z2576,Z2576⟩,Z3641⟩,⟨⟨(R Z515 u15 15),(R Z5308 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1689 65),Z6546,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2759 53),(R (R Z7723 u28 28) u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3862⟩,⟨⟨(R Z889 u22 22),(R Z5730 u109 109),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1924,(R Z6847 u64 64),Z1924,Z1924⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64),Z4305⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4843 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1177,Z6114,Z1177,Z1177⟩,⟨(R Z2236 u111 111),(R Z7256 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3441⟩,⟨⟨Z334,(R (R (R Z5013 u15 15) u106 106) u109 109),Z334,Z334⟩,⟨Z1476,(R Z6386 u46 46),Z1476,Z1476⟩,⟨Z2667,(R Z7637 u28 28),Z2667,Z2667⟩,Z3708⟩,⟨⟨(R u68 Z577 68),(R Z5380 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1763 u106 106),(R Z6598 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2820 53),(R (R Z7767 u64 64) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3886⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5779 u106 106) u115 115) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z6981 u64 64),Z1971,Z1971⟩,Z3195,(R (R Z4573 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z4864 u14 14) u78 78) u106 106) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z6182,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R Z7397 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3501⟩,⟨⟨(R u68 Z372 68),(R (R Z5052 u15 15) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1544 86),(R Z6450 u28 28),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),(R Z7672 u64 64),(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,Z3756⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5540,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1817 u115 115),(R Z6662 u111 111),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z2928 57),(R Z7822 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R (R Z4012 u14 14) u78 78) u106 106)⟩,⟨⟨(R u53 Z1036 53),(R (R Z5833 u109 109) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2013,(R Z7023 u46 46),Z2013,Z2013⟩,(R (R Z3234 u59 59) u64 64),(R (R (R Z4735 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4779 u14 14) u78 78) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1116 86),(R Z5986 u28 28),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z2079 u120 120),(R (R Z7124 u28 28) u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3341⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1330,Z6266,Z1330,Z1330⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7468,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3613⟩,⟨⟨Z436,Z5283,Z436,Z436⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z6517 u28 28) u46 46),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2742 117),(R Z7703 u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3830⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5693 u115 115),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u68 Z1863 68),(R Z6747 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u60 (R u57 Z2950 57) 60),Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4815 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1137,Z6050,Z1137,Z1137⟩,⟨Z2189,Z7200,Z2189,Z2189⟩,Z3412⟩,⟨⟨(R Z303 u15 15),(R (R Z4969 u15 15) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6334 u46 46),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2602,(R Z7530 u64 64),Z2602,Z2602⟩,Z3647⟩,⟨⟨Z541,Z5331,Z541,Z541⟩,⟨(R u65 Z1703 65),(R Z6557 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7728 u28 28) u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3873⟩,⟨⟨(R u86 Z908 86),(R (R Z5743 u115 115) u120 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1949 u46 46),(R Z6879 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1181,Z6129,Z1181,Z1181⟩,⟨(R Z2240 u111 111),(R Z7292 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3469⟩,⟨⟨(R u4 Z341 4),(R (R Z5021 u15 15) u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1496,Z6402,Z1496,Z1496⟩,⟨Z2673,(R Z7641 u28 28),Z2673,Z2673⟩,Z3719⟩,⟨⟨(R u68 Z586 68),(R (R Z5393 u109 109) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1777,(R Z6614 u46 46),Z1777,Z1777⟩,⟨(R u117 Z2847 117),(R Z7792 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3984 u14 14) u78 78)⟩,⟨⟨(R u4 Z989 4),(R Z5794 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,(R (R Z6988 u28 28) u46 46),Z1975,Z1975⟩,Z3199,Z4600⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4870 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),Z6202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2412,Z7427,Z2412,Z2412⟩,Z3550⟩,⟨⟨(R u68 Z379 68),(R Z5204 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1555 32),Z6470,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2723 53),(R Z7681 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3776⟩,⟨⟨Z732,(R Z5549 u106 106),Z732,Z732⟩,⟨(R u4 Z1827 4),(R Z6678 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2933 121),(R (R Z7831 u64 64) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4020 u14 14) u78 78) u109 109)⟩,⟨⟨(R u53 Z1043 53),(R Z5856 u115 115),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2027 u111 111),(R (R Z7033 u46 46) u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3246,(R (R (R (R Z4741 u14 14) u15 15) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4785 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1120 86),Z5998,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u57 Z2095 57),(R Z7148 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3355⟩,⟨⟨(R u65 Z219 65),(R Z4925 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1338,Z6286,Z1338,Z1338⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7478 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3617⟩,⟨⟨(R Z462 u14 14),(R Z5290 u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1620 32),(R (R Z6529 u28 28) u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u117 Z2748 117),(R Z7712 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3839⟩,⟨⟨(R u1 Z814 1),(R (R Z5698 u115 115) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R Z6818 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2954 57),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4820 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1157,Z6070,Z1157,Z1157⟩,⟨Z2198,(R Z7237 u64 64),Z2198,Z2198⟩,Z3418⟩,⟨⟨Z322,(R (R Z4975 u15 15) u120 120),Z322,Z322⟩,⟨Z1450,Z6350,Z1450,Z1450⟩,⟨Z2609,(R Z7579 u28 28),Z2609,Z2609⟩,Z3677⟩,⟨⟨Z546,Z5339,Z546,Z546⟩,⟨Z1734,(R Z6565 u64 64),Z1734,Z1734⟩,⟨Z2806,(R Z7740 u64 64),Z2806,Z2806⟩,Z3877⟩,⟨⟨(R u27 Z935 27),(R (R Z5756 u106 106) u115 115),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1959,(R Z6916 u64 64),Z1959,Z1959⟩,(R u121 (R u117 Z3142 117) 121),Z4490⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4854 u14 14) u78 78) u115 115),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1191 32),Z6150,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u60 Z2256 60),(R Z7344 u28 28),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3475⟩,⟨⟨(R u4 Z351 4),(R (R Z5030 u15 15) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1500,Z6418,Z1500,Z1500⟩,⟨(R u60 Z2680 60),(R Z7657 u111 111),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3729⟩,⟨⟨(R u68 Z592 68),(R Z5410 u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,Z6630,Z1789,Z1789⟩,⟨Z2878,(R Z7802 u64 64),Z2878,Z2878⟩,(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5807 u115 115) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R Z7000 u64 64),Z1984,Z1984⟩,Z3204,Z4685⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1288,(R Z6218 u46 46),Z1288,Z1288⟩,⟨(R (R Z2426 u15 15) u48 48),Z7432,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3568⟩,⟨⟨(R u1 Z398 1),(R Z5227 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1562 32),(R Z6490 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2727 53),(R Z7687 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3784⟩,⟨⟨Z737,(R (R Z5562 u109 109) u120 120),Z737,Z737⟩,⟨(R u4 Z1834 4),(R Z6694 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2938 121),(R Z7836 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R (R Z4032 u14 14) u78 78) u115 115)⟩,⟨⟨(R u117 Z1062 117),(R (R Z5864 u115 115) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2033,Z7070,Z2033,Z2033⟩,(R Z3261 u111 111),(R (R (R (R Z4746 u14 14) u15 15) u78 78) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4770 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1104 86),Z5958,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R Z2055 u48 48),(R Z7107 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3319⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4889 u14 14) u78 78) u115 115),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1311 u28 28),Z6238,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u112 Z2495 112),(R (R Z7440 u28 28) u46 46),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3577⟩,⟨⟨(R u65 Z421 65),Z5234,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1593,(R Z6502 u28 28),Z1593,Z1593⟩,⟨(R u53 Z2734 53),(R (R Z7693 u28 28) u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3803⟩,⟨⟨Z748,Z5576,Z748,Z748⟩,⟨(R u68 Z1851 68),(R Z6710 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2943 121),(R Z7842 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4048 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1125 86),(R Z6018 u111 111),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2138,(R Z7168 u46 46),Z2138,Z2138⟩,Z3375⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4931 u15 15),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u27 Z1358 27),(R Z6306 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7511 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5302,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z6541,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u53 Z2755 53),(R (R Z7719 u28 28) u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3859⟩,⟨⟨(R Z885 u22 22),(R Z5715 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u117 Z1909 117),(R (R Z6835 u28 28) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2981 121),(R Z4297 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1165,Z6094,Z1165,Z1165⟩,⟨Z2225,(R (R Z7245 u28 28) u111 111),Z2225,Z2225⟩,Z3427⟩,⟨⟨Z330,(R (R Z5008 u15 15) u120 120),Z330,Z330⟩,⟨Z1469,Z6370,Z1469,Z1469⟩,⟨(R Z2635 u59 59),Z7616,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3692⟩,⟨⟨(R u4 Z561 4),(R (R Z5374 u106 106) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1760 u106 106),Z6578,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2817 53),(R Z7762 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3883⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5774 u106 106) u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1968,(R Z6971 u28 28),Z1968,Z1968⟩,(R (R Z3181 u46 46) u64 64),Z4520⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R (R Z4860 u14 14) u78 78) u106 106) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6170,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7375,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3495⟩,⟨⟨(R u68 Z366 68),(R Z5046 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u86 Z1531 86),(R Z6438 u111 111),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),(R Z7664 u111 111),(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,Z3738⟩,⟨⟨Z637,(R Z5532 u106 106),Z637,Z637⟩,⟨(R Z1814 u115 115),(R Z6650 u64 64),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u57 Z2917 57),(R Z7817 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z4009 u14 14) u78 78) u106 106)⟩,⟨⟨(R u68 Z1015 68),(R Z5827 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2007,Z7017,Z2007,Z2007⟩,Z3211,(R Z4714 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4775 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1110 86),Z5974,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u112 Z2065 112),(R Z7118 u28 28),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3331⟩,⟨⟨(R u65 Z206 65),(R (R (R (R Z4894 u14 14) u78 78) u115 115) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1326,Z6253,Z1326,Z1326⟩,⟨(R u112 Z2499 112),Z7459,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3594⟩,⟨⟨(R u65 Z428 65),(R Z5275 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6513 u28 28),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2738 117),(R Z7700 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩,⟨⟨(R Z756 u111 111),(R Z5670 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1859 68),Z6742,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R (R Z4106 u15 15) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z4797 u14 14) u78 78),Z35,Z35⟩,⟨Z1129,Z6034,Z1129,Z1129⟩,⟨Z2152,Z7190,Z2152,Z2152⟩,Z3385⟩,⟨⟨Z281,(R (R Z4947 u15 15) u115 115),Z281,Z281⟩,⟨(R (R u27 Z1367 27) u59 59),Z6322,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2581,(R Z7520 u28 28),Z2581,Z2581⟩,Z3642⟩,⟨⟨Z523,Z5312,Z523,Z523⟩,⟨(R u65 Z1692 65),Z6549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2761 53),(R (R Z7724 u28 28) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3864⟩,⟨⟨(R u86 Z895 86),(R Z5738 u115 115),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z4306⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1178,Z6118,Z1178,Z1178⟩,⟨(R Z2237 u111 111),Z7276,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3443⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5016 u15 15) u106 106) u115 115),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1479,(R Z6390 u111 111),Z1479,Z1479⟩,⟨(R u60 Z2668 60),(R Z7638 u28 28),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3710⟩,⟨⟨(R u68 Z580 68),(R Z5381 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1764 u106 106),Z6602,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2821 53),(R Z7768 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3919⟩,⟨⟨(R u4 Z980 4),(R (R Z5781 u106 106) u115 115),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,(R Z6983 u28 28),Z1972,Z1972⟩,Z3196,(R (R Z4574 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6190 u28 28),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2321,Z7411,Z2321,Z2321⟩,Z3505⟩,⟨⟨(R u68 Z373 68),(R (R Z5053 u15 15) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6453,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7674 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3757⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z5542 u106 106),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1818,Z6666,Z1818,Z1818⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7824 u111 111),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R (R Z4015 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5834 u109 109) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2024 u111 111),(R Z7026 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R Z3235 u64 64),(R (R (R Z4737 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1117 86),Z5989,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2083,(R Z7126 u28 28),Z2083,Z2083⟩,Z3351⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1335,Z6270,Z1335,Z1335⟩,⟨(R u112 (R Z2503 u111 111) 112),Z7472,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3614⟩,⟨⟨Z440,(R Z5286 u109 109),Z440,Z440⟩,⟨(R u32 Z1608 32),(R (R Z6518 u28 28) u46 46),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2744 117),(R (R Z7704 u28 28) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3833⟩,⟨⟨(R u112 Z791 112),(R Z5694 u120 120),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u68 Z1864 68),Z6781,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2951 57),Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1146,Z6054,Z1146,Z1146⟩,⟨Z2193,Z7220,Z2193,Z2193⟩,Z3413⟩,⟨⟨(R Z306 u15 15),(R Z4970 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6338 u111 111),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2606,(R Z7567 u28 28),Z2606,Z2606⟩,Z3649⟩,⟨⟨(R Z543 u91 91),(R Z5332 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1712,(R Z6558 u111 111),Z1712,Z1712⟩,⟨(R u117 Z2787 117),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3874⟩,⟨⟨Z914,(R Z5745 u115 115),Z914,Z914⟩,⟨Z1954,(R Z6883 u64 64),Z1954,Z1954⟩,(R u57 (R u53 Z3122 53) 57),Z4414⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4850 u14 14) u78 78),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1182,Z6138,Z1182,Z1182⟩,⟨(R Z2241 u111 111),(R Z7332 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3470⟩,⟨⟨(R u4 Z345 4),(R Z5023 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1497,(R Z6406 u28 28),Z1497,Z1497⟩,⟨(R u60 Z2675 60),(R (R Z7642 u28 28) u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3725⟩,⟨⟨(R u68 Z587 68),(R Z5395 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1782,(R Z6618 u111 111),Z1782,Z1782⟩,⟨(R u117 Z2848 117),Z7797,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z3986 u14 14) u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5802 u115 115),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,(R (R Z6989 u28 28) u111 111),Z1976,Z1976⟩,Z3200,(R Z4604 u115 115)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4871 u14 14) u78 78) u115 115),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),Z6206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2413,Z7428,Z2413,Z2413⟩,Z3563⟩,⟨⟨Z387,Z5206,Z387,Z387⟩,⟨(R u32 Z1557 32),(R Z6478 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2724 53),(R Z7683 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩,⟨⟨Z733,Z5553,Z733,Z733⟩,⟨(R u4 Z1828 4),Z6682,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2934 121),(R Z7832 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4026 u14 14) u78 78)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R Z5858 u120 120),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2028 u111 111),(R (R Z7035 u64 64) u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z3258 u111 111),(R (R (R Z4742 u14 14) u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4787 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1121 86),Z6002,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2102 57),(R Z7155 u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3357⟩,⟨⟨Z225,(R Z4926 u15 15),Z225,Z225⟩,⟨Z1339,Z6294,Z1339,Z1339⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7484 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3619⟩,⟨⟨Z464,(R Z5291 u109 109),Z464,Z464⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z6530 u28 28) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u117 Z2751 117),(R Z7713 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3840⟩,⟨⟨(R u65 Z840 65),(R Z5700 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),Z6821,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2955 57),(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4821 u14 14) u78 78) u115 115),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1158,Z6078,Z1158,Z1158⟩,⟨Z2207,(R Z7241 u28 28),Z2207,Z2207⟩,Z3420⟩,⟨⟨Z323,(R Z4977 u15 15),Z323,Z323⟩,⟨Z1453,(R Z6358 u28 28),Z1453,Z1453⟩,⟨Z2610,(R (R Z7584 u28 28) u46 46),Z2610,Z2610⟩,Z3683⟩,⟨⟨(R u4 Z548 4),Z5352,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1735,(R Z6566 u64 64),Z1735,Z1735⟩,⟨(R u53 Z2807 53),(R Z7747 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3879⟩,⟨⟨Z940,(R (R Z5757 u106 106) u120 120),Z940,Z940⟩,⟨Z1961,Z6934,Z1961,Z1961⟩,(R u121 (R u117 Z3149 117) 121),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4855 u14 14) u78 78) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 Z1202 32),(R Z6154 u46 46),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u60 Z2258 60),(R (R Z7349 u28 28) u46 46),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3488⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 Z1501 32),Z6422,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u60 Z2683 60),(R Z7659 u64 64),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3730⟩,⟨⟨Z599,(R Z5413 u120 120),Z599,Z599⟩,⟨Z1790,Z6634,Z1790,Z1790⟩,⟨(R Z2880 u64 64),(R Z7805 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4001 u14 14) u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z5809 u115 115),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,(R Z7008 u64 64),Z1986,Z1986⟩,Z3205,Z4686⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z4878 u14 14) u78 78) u109 109) u115 115),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1294,(R Z6222 u111 111),Z1294,Z1294⟩,⟨(R u112 Z2491 112),(R Z7433 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3570⟩,⟨⟨(R u1 Z401 1),Z5229,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u27 Z1564 27),(R Z6492 u64 64),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u53 Z2728 53),(R Z7688 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3786⟩,⟨⟨Z739,(R Z5564 u109 109),Z739,Z739⟩,⟨(R u4 Z1836 4),(R (R Z6698 u46 46) u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2939 121),(R (R Z7837 u46 46) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R (R Z5865 u115 115) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2036,(R Z7071 u28 28),Z2036,Z2036⟩,(R Z3263 u111 111),(R (R (R (R Z4747 u14 14) u15 15) u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24267 ok24267)
