import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s23723 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 17046757502) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 124807321583628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 999917878962077846) (lf 5903633724897170210836) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3514795) (lf 1153035865627951152) (lf 3514795) (lf 3514795))) (node (node (lf 1646761) (lf 442412) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 1022424878290599968) (lf 12550840499) (lf 12550840499)) (node (lf 141302345490641) (lf 990883187553255446) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 891820485338775620) (lf 3391803) (lf 3391803))) (node (node (lf 7748434236364146507923) (lf 112162266251316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17047216286) (lf 15235252328) (lf 17047216286) (lf 17047216286)) (node (lf 1859755) (lf 6125057710773940551712) (lf 1859755) (lf 1859755)) (lf 3187075)) (node (node (lf 8043618172539877081226) (lf 123158993305676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14698520779) (lf 104466222252044) (lf 14698520779) (lf 14698520779)) (node (lf 2072821) (lf 103365099716644) (lf 2072821) (lf 2072821)) (lf 126452897726510))) (node (node (node (lf 1138823) (lf 1135033558861054054) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 138003608616974) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12765696388194831515674) (lf 7674566191972782178324) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 122060556140600) (lf 3244303) (lf 3244303))) (node (node (lf 9887652990688889487364) (lf 15435874348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447573) (lf 1022431475628900388) (lf 103916265447573) (lf 103916265447573)) (node (lf 9445746396616225063072) (lf 882787997316579350) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211591) (lf 122060556255302) (lf 3211591) (lf 3211591))) (node (node (lf 118208171548823) (lf 8412724202890844700724) (lf 118208171548823) (lf 118208171548823)) (node (lf 11953832472922519257092) (lf 140752723673156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676941) (lf 990888685782564896) (lf 15906676941) (lf 15906676941)) (lf 9060139013)) (node (node (lf 12684796045) (lf 17046683726) (lf 12684796045) (lf 12684796045)) (node (lf 114912724033677) (lf 990873291411587086) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181868248) (lf 999895885439959078) (lf 17181868248) (lf 17181868248)) (lf 102263507337270))) (node (node (node (lf 1220741) (lf 138549069316150) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 1022405086409916438) (lf 7046832169) (lf 7046832169)) (node (lf 16980353243) (lf 990893083023835156) (lf 16980353243) (lf 16980353243)) (node (lf 3244315) (lf 120960239239248) (lf 3244315) (lf 3244315))) (node (node (lf 2214731791) (lf 5234933806) (lf 2214731791) (lf 2214731791)) (node (lf 3825655849) (lf 138003608813606) (lf 3825655849) (lf 3825655849)) (node (lf 9003074083391570215076) (lf 7305631313796454940698) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 17181671528) (lf 3359067) (lf 3359067))) (node (node (lf 10268893333) (lf 15033172022) (lf 10268893333) (lf 10268893333)) (node (lf 98531217821735768226848774) (lf 124809066119256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17248919729) (lf 140750240350240) (lf 17248919729) (lf 17248919729)) (lf 8925855788)) (node (node (lf 122606352326799) (lf 138553095848026) (lf 122606352326799) (lf 122606352326799)) (node (lf 53331750412305) (lf 7305631307199385174030) (lf 53331750412305) (lf 53331750412305)) (node (lf 208915598884980) (lf 7305793449980110340134) (lf 208915598884980) (lf 208915598884980)) (lf 918836587625283642))) (node (node (node (lf 598057) (lf 1144037461258649696) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 1022413882771505178) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008928926708973726) (lf 846761402407534614) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359023) (lf 122059079794758) (lf 3359023) (lf 3359023))) (node (node (lf 11879587985) (lf 15301640238) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 124807321944120) (lf 102816351084699) (lf 102816351084699)) (node (lf 893003) (lf 103364428627994) (lf 893003) (lf 893003)) (lf 3539303)) (node (node (lf 10671579283) (lf 7896125300132025040954) (lf 10671579283) (lf 10671579283)) (node (lf 7047028805) (lf 7231790286609372577804) (lf 7047028805) (lf 7047028805)) (node (lf 811091) (lf 855775199671664676) (lf 811091) (lf 811091)) (lf 98964972404782)) (node (node (lf 8191210140627843072142) (lf 9371981937213971415130) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 981902380672499858) (lf 120958896685070) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153061709118554302) (lf 972880885416919088) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 125353386082382)))) (node (node (node (node (lf 548871) (lf 1135024762902249558) (lf 548871) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1022435872064864268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12691792317210438467608) (lf 855766402504769556) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211529) (lf 1153040263674527792) (lf 3211529) (lf 3211529))) (node (node (lf 1812045835) (lf 13690830892) (lf 1812045835) (lf 1812045835)) (node (lf 12550824083) (lf 124809335013408) (lf 12550824083) (lf 12550824083)) (node (lf 141302345474265) (lf 990888685111476246) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522875) (lf 990910678431367236) (lf 3522875) (lf 3522875))) (node (node (lf 10182836929063844724740) (lf 1135006070466002996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 21475295264) (lf 124807724646468) (lf 21475295264) (lf 21475295264)) (node (lf 9224444023323630321834) (lf 738678306798600224) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3416479)) (node (node (lf 10403094669) (lf 139651667968076) (lf 10403094669) (lf 10403094669)) (node (lf 981896882577490058) (lf 120959030886412) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980549813) (lf 7969885242734605287460) (lf 16980549813) (lf 16980549813)) (lf 139647037456430))) (node (node (node (lf 1204363) (lf 1144052852743716988) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 1022407285298987028) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510733439179) (lf 1153009475469443092) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195157) (lf 140749837238328) (lf 3195157) (lf 3195157))) (node (node (lf 13758505101) (lf 1135024762163740716) (lf 13758505101) (lf 13758505101)) (node (lf 103915996881045) (lf 140752723410980) (lf 103915996881045) (lf 103915996881045)) (node (lf 1892579) (lf 1153030366324899862) (lf 1892579) (lf 1892579)) (node (lf 3457357) (lf 140750776762438) (lf 3457357) (lf 3457357))) (node (node (lf 963853893275631750) (lf 9371981916323250487348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 125907840311491) (lf 124809469542470) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927759) (lf 7305739403486046912544) (lf 7449927759) (lf 7449927759)) (lf 98966650789940)) (node (node (lf 846764701211852940) (lf 1135032458745249870) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 130306960629901) (lf 6124994650483552600078) (lf 130306960629901) (lf 130306960629901)) (node (lf 17181638840) (lf 7231952430489609371686) (lf 17181638840) (lf 17181638840)) (lf 1089590))) (node (node (node (lf 122887) (lf 13691502668) (lf 122887) (lf 122887)) (node (lf 12416524455) (lf 1022418280549646358) (lf 12416524455) (lf 12416524455)) (node (lf 16980353229) (lf 122058408362004) (lf 16980353229) (lf 16980353229)) (node (lf 3244321) (lf 122060287737944) (lf 3244321) (lf 3244321))) (node (node (lf 3288473613) (lf 12482723886) (lf 3288473613) (lf 3288473613)) (node (lf 101716906541208) (lf 138001327194160) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563847118798886) (lf 7674584209669826576410) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 10805780629) (lf 981902372551442486) (lf 10805780629) (lf 10805780629)) (node (lf 963880284776317062) (lf 15235514472) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140753462198448) (lf 990900780410650656) (lf 140753462198448) (lf 140753462198448)) (lf 102263507337260)) (node (node (lf 122606218076311) (lf 138553498501216) (lf 122606218076311) (lf 122606218076311)) (node (lf 15101206733) (lf 7674584203072756809742) (lf 15101206733) (lf 15101206733)) (node (lf 139104127525053) (lf 1153035864956862502) (lf 139104127525053) (lf 139104127525053)) (lf 1026922978548154426))) (node (node (node (lf 1253511) (lf 98959536537644) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 1022431474957811738) (lf 26941189316623) (lf 26941189316623)) (node (lf 1144036915530088606) (lf 6051252714582900473878) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211569) (lf 140751448555600) (lf 3211569) (lf 3211569))) (node (node (lf 1543675923) (lf 1135026961187029038) (lf 1543675923) (lf 1543675923)) (node (lf 9224218816401005428890) (lf 124809469427768) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614443) (lf 120959031001114) (lf 614443) (lf 614443)) (lf 3391851)) (node (node (lf 12550627475) (lf 117660227125306) (lf 12550627475) (lf 12550627475)) (node (lf 13490512069) (lf 7674539165976971395084) (lf 13490512069) (lf 13490512069)) (node (lf 2007267) (lf 1153012775078117412) (lf 2007267) (lf 2007267)) (lf 102263507337262)) (node (node (lf 10805829785) (lf 9371981942711529554020) (lf 10805829785) (lf 10805829785)) (node (lf 122610110882003) (lf 122058542530574) (lf 122610110882003) (lf 122610110882003)) (node (lf 17249067261) (lf 140750106263600) (lf 17249067261) (lf 17249067261)) (lf 139647037456462)))) (node (node (node (node (lf 286739) (lf 1135026961925505114) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 124803965845516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15101272279) (lf 5903651739295679725588) (lf 15101272279) (lf 15101272279)) (node (lf 3326217) (lf 140752387964976) (lf 3326217) (lf 3326217))) (node (node (lf 11476770955) (lf 639020) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741530148) (lf 140752723378208) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 141302345474209) (lf 104466222333974) (lf 141302345474209) (lf 141302345474209)) (node (lf 3473729) (lf 120959433244740) (lf 3473729) (lf 3473729))) (node (node (lf 12147957909) (lf 125356405981236) (lf 12147957909) (lf 12147957909)) (node (lf 13356277955) (lf 15235268712) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 990883188224344096) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 14832328845) (lf 9371954907919625748556) (lf 14832328845) (lf 14832328845)) (node (lf 42336231399437) (lf 1153030365653811212) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 120957285761060) (lf 8523800631) (lf 8523800631)) (lf 1026919680013271092))) (node (node (node (lf 1597587) (lf 138549069316140) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 124807321649172) (lf 2751782949) (lf 2751782949)) (node (lf 9224371956933029675210) (lf 990882087907393556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326229) (lf 118760008024152) (lf 3326229) (lf 3326229))) (node (node (lf 9961593089371192508422) (lf 1135030259721961516) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002839869819446395028) (lf 124807321796646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 57731139018789) (lf 1153040261929697302) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 140752388227152) (lf 3342673) (lf 3342673))) (node (node (lf 3825410071) (lf 13690830902) (lf 3825410071) (lf 3825410071)) (node (lf 1026932878448541828) (lf 124809335406672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449731119) (lf 104466222415904) (lf 7449731119) (lf 7449731119)) (lf 10604306510)) (node (node (lf 990895282450497676) (lf 119861129461846) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8707854109071898132620) (lf 7969669057857863204878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007675) (lf 104466222465062) (lf 1007675) (lf 1007675)) (lf 123154362794038))) (node (node (node (lf 1171591) (lf 138549069316174) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 1022431474689376278) (lf 1400875) (lf 1400875)) (node (lf 140202833862871) (lf 122058542579732) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 17181671612) (lf 3162407) (lf 3162407))) (node (node (lf 5436219409) (lf 1144026463994478638) (lf 5436219409) (lf 5436219409)) (node (lf 1414197357163462682) (lf 1022431476434206768) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 130857387704486) (lf 747682207518474266) (lf 130857387704486) (lf 130857387704486)) (lf 3408225)) (node (node (lf 14563942553) (lf 1135026961187029046) (lf 14563942553) (lf 14563942553)) (node (lf 1035945575395639430) (lf 17181728872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753327751344) (lf 1153035864554209312) (lf 140753327751344) (lf 140753327751344)) (lf 1089580)) (node (node (lf 105014031999119) (lf 139653278580836) (lf 105014031999119) (lf 105014031999119)) (node (lf 1008921229187940496) (lf 1153012773601722382) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089087) (lf 140752253665318) (lf 2089087) (lf 2089087)) (lf 1144016568860000314))) (node (node (node (lf 1253509) (lf 119852807602220) (lf 1253509) (lf 1253509)) (node (lf 3288719405) (lf 138003608715290) (lf 3288719405) (lf 3288719405)) (node (lf 193520556769312) (lf 7969714098252183502870) (lf 193520556769312) (lf 193520556769312)) (node (lf 3473717) (lf 14899970238) (lf 3473717) (lf 3473717))) (node (node (lf 10403094675) (lf 1144052852273938478) (lf 10403094675) (lf 10403094675)) (node (lf 16980091067) (lf 15235268796) (lf 16980091067) (lf 16980091067)) (node (lf 2056429) (lf 7969885237237047148570) (lf 2056429) (lf 2056429)) (lf 3482023)) (node (node (lf 14698373275) (lf 126456320278586) (lf 14698373275) (lf 14698373275)) (node (lf 14564270277) (lf 7674566187574735667212) (lf 14564270277) (lf 14564270277)) (node (lf 1859795) (lf 1153018272636338212) (lf 1859795) (lf 1859795)) (lf 1089582)) (node (node (lf 1008894837821472912) (lf 1022399588180606988) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 119311441649815) (lf 990906276760911886) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105597) (lf 990899681972748336) (lf 2105597) (lf 2105597)) (lf 15033491552)))) (node (node (node (node (lf 1138821) (lf 1035953267681312868) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 124807321600014) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101272217) (lf 693635713455046676) (lf 15101272217) (lf 15101272217)) (node (lf 3260685) (lf 140750106329144) (lf 3260685) (lf 3260685))) (node (node (lf 13624270987) (lf 14362001452) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 124807187562532) (lf 101716973740197) (lf 101716973740197)) (node (lf 141302345375905) (lf 122058408378390) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227973) (lf 1153035867104346182) (lf 3227973) (lf 3227973))) (node (node (lf 10256777027746147745798) (lf 9298122882434240004148) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161600707) (lf 124809335308356) (lf 14161600707) (lf 14161600707)) (node (lf 1941733) (lf 846773497706709024) (lf 1941733) (lf 1941733)) (lf 3441023)) (node (node (lf 14832378005) (lf 15033172046) (lf 14832378005) (lf 14832378005)) (node (lf 114912724082829) (lf 140752387670028) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248985305) (lf 846773498109362214) (lf 17248985305) (lf 17248985305)) (lf 1035926879402246196))) (node (node (node (lf 172037) (lf 138549069316142) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 124809334915092) (lf 3288670245) (lf 3288670245)) (node (lf 9224371956382669815962) (lf 990888684977258516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 17181425852) (lf 3277079) (lf 3277079))) (node (node (lf 86871083442310) (lf 1144052852273938476) (lf 86871083442310) (lf 86871083442310)) (node (lf 11437512781245968695334) (lf 1022435873809694758) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1099008066820260036) (lf 122055857864726) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211609) (lf 140752254074968) (lf 3211609) (lf 3211609))) (node (node (lf 5972893717) (lf 126450682937398) (lf 5972893717) (lf 5972893717)) (node (lf 56630687948871) (lf 140752723771472) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248936145) (lf 103364831281184) (lf 17248936145) (lf 17248936145)) (lf 125354929872996)) (node (node (lf 88521357582479) (lf 139652339056726) (lf 88521357582479) (lf 88521357582479)) (node (lf 12322920481182758551622) (lf 5903651735997144842254) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056379) (lf 882809991709884454) (lf 2056379) (lf 2056379)) (lf 138547391594550))) (node (node (node (lf 204807) (lf 16912728188) (lf 204807) (lf 204807)) (node (lf 3959775267) (lf 138003608682518) (lf 3959775267) (lf 3959775267)) (node (lf 122610245099679) (lf 999917874464882708) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391789) (lf 891820491110137924) (lf 3391789) (lf 3391789))) (node (node (lf 14026940559) (lf 138546787237934) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 124806381764656) (lf 105016045559963) (lf 105016045559963)) (node (lf 1621353597059530792) (lf 1153018271965249562) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3457381)) (node (node (lf 1270064574753816586) (lf 1135033558256894006) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 5973286983) (lf 999877191997177868) (lf 5973286983) (lf 5973286983)) (node (lf 958515) (lf 140752253616160) (lf 958515) (lf 958515)) (lf 125351036813319)) (node (node (lf 7010483411371519295630) (lf 9371927891819419615318) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14430134467) (lf 1153018271159943182) (lf 14430134467) (lf 14430134467)) (node (lf 210015244730478) (lf 104466222546992) (lf 210015244730478) (lf 210015244730478)) (lf 1026932871938015239))) (node (node (node (lf 1384593) (lf 963869282075574316) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1022413883174158368) (lf 1466419) (lf 1466419)) (node (lf 123710025212065) (lf 7674584207470803320854) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473719) (lf 17181687998) (lf 3473719) (lf 3473719))) (node (node (lf 12013723795) (lf 1135006070465806388) (lf 12013723795) (lf 12013723795)) (node (lf 12819316894) (lf 124809066807384) (lf 12819316894) (lf 12819316894)) (node (lf 2056431) (lf 972862188887408666) (lf 2056431) (lf 2056431)) (lf 3506547)) (node (node (lf 120407194820747) (lf 963882476215320652) (lf 120407194820747) (lf 120407194820747)) (node (lf 5302231115) (lf 846773496364531724) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 1153022670682914852) (lf 2007157) (lf 2007157)) (lf 119855827861550)) (node (node (lf 12013838499) (lf 1022408384273760268) (lf 12013838499) (lf 12013838499)) (node (lf 122609976533143) (lf 122060555796494) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227907) (lf 1153030368069730352) (lf 3227907) (lf 3227907)) (lf 15435874309))))) (node (node (node (node (node (lf 90119) (lf 1026938371845161046) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 1022424876948422668) (lf 1351717) (lf 1351717)) (node (lf 999917328870719638) (lf 6051207677487115059220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 990910677089189936) (lf 3547567) (lf 3547567))) (node (node (lf 7379454317793767374980) (lf 138546787041324) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 1022425977802244128) (lf 12148170915) (lf 12148170915)) (node (lf 123710025113761) (lf 999890386807996438) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 1153030369411907652) (lf 3440955) (lf 3440955))) (node (node (lf 1220629) (lf 12080234548) (lf 1220629) (lf 1220629)) (node (lf 139650796044446) (lf 17181728956) (lf 139650796044446) (lf 139650796044446)) (node (lf 2056395) (lf 7305649331493499338784) (lf 2056395) (lf 2056395)) (lf 3219847)) (node (node (lf 10805797013) (lf 125358016593996) (lf 10805797013) (lf 10805797013)) (node (lf 13758980235) (lf 120958896668684) (lf 13758980235) (lf 13758980235)) (node (lf 2007269) (lf 140750106165284) (lf 2007269) (lf 2007269)) (lf 138547391594542))) (node (node (node (lf 1204359) (lf 1135033558995271782) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 140752723230734) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122610379350227) (lf 7969714097152671875092) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260687) (lf 120958627938360) (lf 3260687) (lf 3260687))) (node (node (lf 9887797105876965343236) (lf 16912449580) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973625493) (lf 1022435873675477028) (lf 101716973625493) (lf 101716973625493)) (node (lf 827491) (lf 7969885235038023893014) (lf 827491) (lf 827491)) (node (lf 3227975) (lf 120959567462470) (lf 3227975) (lf 3227975))) (node (node (lf 118208171532435) (lf 9371954894725486215220) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681079912863791333380) (lf 1022431477910601798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980484301) (lf 999895885037305888) (lf 16980484301) (lf 16980484301)) (lf 139647037456389)) (node (node (lf 14832279693) (lf 1144034160575987790) (lf 14832279693) (lf 14832279693)) (node (lf 121510062301325) (lf 1153002877996924942) (lf 121510062301325) (lf 121510062301325)) (node (lf 17181868216) (lf 792724800862027814) (lf 17181868216) (lf 17181868216)) (lf 102263641554998))) (node (node (node (lf 1351813) (lf 12483543098) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 1022407285433204758) (lf 7046897705) (lf 7046897705)) (node (lf 139103322218701) (lf 1153022669609173012) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277083) (lf 122059750867024) (lf 3277083) (lf 3277083))) (node (node (lf 3288473615) (lf 119852807667758) (lf 3288473615) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 124805710676006) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1892455) (lf 7969714100451206758426) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 17181687912) (lf 3391835) (lf 3391835))) (node (node (lf 10805780631) (lf 15301640246) (lf 10805780631) (lf 10805780631)) (node (lf 118210990497987) (lf 140752723837016) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906513073) (lf 7969876233336327274528) (lf 15906513073) (lf 15906513073)) (lf 9060073516)) (node (node (lf 122608365609119) (lf 139652607492186) (lf 122608365609119) (lf 122608365609119)) (node (lf 12396576851988690042896) (lf 7674566188674247294990) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208915598884972) (lf 1153029267886997542) (lf 208915598884972) (lf 208915598884972)) (lf 102263641718842))) (node (node (node (lf 79791760605869320014184452) (lf 1035953269224816740) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 124807187480602) (lf 59926403915789) (lf 59926403915789)) (node (lf 9371954918371161194654) (lf 855768601662275606) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3408175) (lf 140750777466950) (lf 3408175) (lf 3408175))) (node (node (lf 14027071633) (lf 16912449582) (lf 14027071633) (lf 14027071633)) (node (lf 9224227824150620029098) (lf 1022424879901212728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 892971) (lf 140750106083354) (lf 892971) (lf 892971)) (lf 3228009)) (node (node (lf 10671579275) (lf 12482887738) (lf 10671579275) (lf 10671579275)) (node (lf 5973352521) (lf 7674512144379207122956) (lf 5973352521) (lf 5973352521)) (node (lf 679987) (lf 7305658340891777351716) (lf 679987) (lf 679987)) (lf 98965106622510)) (node (node (lf 1318945) (lf 9372081016405773746266) (lf 1318945) (lf 1318945)) (node (lf 1761367) (lf 122058408312846) (lf 1761367) (lf 1761367)) (node (lf 1153061709118423230) (lf 120958896963632) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 126452897726542)))) (node (node (node (node (lf 155659) (lf 1026940570734198874) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 124809334849548) (lf 125906229436579) (lf 125906229436579)) (node (lf 1549287205854838808) (lf 7969669061156398088212) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3227913) (lf 122060556075056) (lf 3227913) (lf 3227913))) (node (node (lf 1812062219) (lf 963882476215304236) (lf 1812062219) (lf 1812062219)) (node (lf 837768498751226002) (lf 124809469231136) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709890961569) (lf 999895884366217238) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 972885278631592004) (lf 3350935) (lf 3350935))) (node (node (lf 1243022086067363844) (lf 117659824472116) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 21475229728) (lf 124808529952848) (lf 21475229728) (lf 21475229728)) (node (lf 1941613) (lf 1153011675298037792) (lf 1941613) (lf 1941613)) (lf 3441021)) (node (node (lf 12684845205) (lf 8043744298613848326220) (lf 12684845205) (lf 12684845205)) (node (lf 1679437) (lf 122058542514188) (lf 1679437) (lf 1679437)) (node (lf 16443547829) (lf 1153030367264423972) (lf 16443547829) (lf 16443547829)) (lf 98965106638900))) (node (node (node (lf 1335435) (lf 10603577388) (lf 1335435) (lf 1335435)) (node (lf 126455112851590) (lf 1022408384810631188) (lf 126455112851590) (lf 126455112851590)) (node (lf 121510733439131) (lf 6493992585651732906004) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227925) (lf 107764891746372) (lf 3227925) (lf 3227925))) (node (node (lf 918813498284261508) (lf 1135026961187029036) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936804533563976614036) (lf 1022413883576811558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1859779) (lf 999913476552523798) (lf 1859779) (lf 1859779)) (node (lf 3457359) (lf 972891875701358672) (lf 3457359) (lf 3457359))) (node (node (lf 963857191877664902) (lf 9372080995515052818484) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 918844288368394372) (lf 138003609075782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927727) (lf 7674674284960909033504) (lf 7449927727) (lf 7449927727)) (lf 98966650806324)) (node (node (lf 990879889287708812) (lf 1144039658134208590) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8707854109071898132676) (lf 846759202847375374) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1024123) (lf 999900283486535718) (lf 1024123) (lf 1024123)) (lf 1105974))) (node (node (node (lf 188423) (lf 963882481047224396) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 124807187447830) (lf 11879653541) (lf 11879653541)) (node (lf 1135030266232520908) (lf 103364025974804) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3277089) (lf 140751985410136) (lf 3277089) (lf 3277089))) (node (node (lf 5435957261) (lf 1144016568389681198) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 124807321878576) (lf 1531963) (lf 1531963)) (node (lf 108203214782563297027211302) (lf 999889287564787738) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539291)) (node (node (lf 12416393365) (lf 1035945568885194806) (lf 12416393365) (lf 12416393365)) (node (lf 1035937878814244998) (lf 17181728988) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857723101360) (lf 999907979665391648) (lf 130857723101360) (lf 130857723101360)) (lf 102263641554988)) (node (node (lf 105014032031887) (lf 139653010145376) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027432081) (lf 1153011674090078222) (lf 14027432081) (lf 14027432081)) (node (lf 9445872513900345131228) (lf 990910676418101286) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1035930177802911802))) (node (node (node (lf 1384583) (lf 112155286683692) (lf 1384583) (lf 1384583)) (node (lf 11142328842871013457958) (lf 1022435873004388378) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1843297) (lf 6125039690877872898070) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 120960776126552) (lf 3309873) (lf 3309873))) (node (node (lf 1812111379) (lf 1144034160575987758) (lf 1812111379) (lf 1812111379)) (node (lf 9224227823600260169882) (lf 138003608961080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 109412288176133264657432618) (lf 122058542628890) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387)) (node (node (lf 14698111123) (lf 119859250413626) (lf 14698111123) (lf 14698111123)) (node (lf 14027399367) (lf 999883789067042828) (lf 14027399367) (lf 14027399367)) (node (lf 2007251) (lf 846773497975144484) (lf 2007251) (lf 2007251)) (lf 102263641554990)) (node (node (lf 10805829777) (lf 9372081023002843512934) (lf 10805829777) (lf 10805829777)) (node (lf 119311441748119) (lf 140750240202766) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105599) (lf 120959031181360) (lf 2105599) (lf 2105599)) (lf 14362402902)))) (node (node (node (node (lf 548883) (lf 1026943867054456839) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 1022405085873045518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564384969) (lf 6051225691885624573972) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 140749300367408) (lf 3178765) (lf 3178765))) (node (node (lf 13624254603) (lf 123151745400876) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 1022408385884373028) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 141302345441489) (lf 882808891124514838) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522881) (lf 140752253911108) (lf 3522881) (lf 3522881))) (node (node (lf 810731505810817156) (lf 126455917625396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13624713411) (lf 1022425980218163268) (lf 13624713411) (lf 13624713411)) (node (lf 8389501005) (lf 999890387479085088) (lf 8389501005) (lf 8389501005)) (lf 3359103)) (node (node (lf 14832607387) (lf 9371972922318135263308) (lf 14832607387) (lf 14832607387)) (node (lf 44535388872717) (lf 1153035863212032012) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 140752253648932) (lf 7986798679) (lf 7986798679)) (lf 1026919677798285319))) (node (node (node (lf 1597603) (lf 98966650126382) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1022424877485293588) (lf 3288670247) (lf 3288670247)) (node (lf 9224371956933029675162) (lf 990883187419037716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 14765506748) (lf 3162391) (lf 3162391))) (node (node (lf 711647915559436422) (lf 1144037459110920236) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857884217955877012) (lf 1022424878693253158) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 107598678076773038304280612) (lf 122060555862038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 140751447851088) (lf 3424599) (lf 3424599))) (node (node (lf 5972893719) (lf 963882476215304246) (lf 5972893719) (lf 5972893719)) (node (lf 1026932878649892996) (lf 124809469624400) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958119) (lf 972880884343177248) (lf 1958119) (lf 1958119)) (lf 1294471)) (node (node (lf 990895282853150860) (lf 123159664394326) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8707854107422429315212) (lf 990874390923231246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2072827) (lf 120958896881702) (lf 2072827) (lf 2072827)) (lf 125353251864630))) (node (node (node (lf 1237127) (lf 14631026778) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 1022435872735952918) (lf 3154485291) (lf 3154485291)) (node (lf 123710025162911) (lf 990899680093700116) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227943) (lf 14899708008) (lf 3227943) (lf 3227943))) (node (node (lf 9731956877) (lf 639022) (lf 9731956877) (lf 9731956877)) (node (lf 1414197357163397146) (lf 1022435874480783408) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 127008761233574) (lf 846773497304055834) (lf 127008761233574) (lf 127008761233574)) (lf 3473761)) (node (node (lf 14564139161) (lf 1144034160575987766) (lf 14564139161) (lf 14564139161)) (node (lf 1646665) (lf 5903597691702104670220) (lf 1646665) (lf 1646665)) (node (lf 974965) (lf 990910676015448096) (lf 974965) (lf 974965)) (lf 1105964)) (node (node (lf 122606218043535) (lf 138553901154406) (lf 122606218043535) (lf 122606218043535)) (node (lf 1728595) (lf 846773496498749454) (lf 1728595) (lf 1728595)) (node (lf 1720444884832141422) (lf 140752387883046) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 13690830853))) (node (node (node (lf 1384581) (lf 139646432821292) (lf 1384581) (lf 1384581)) (node (lf 3288702993) (lf 124804905369626) (lf 3288702993) (lf 3288702993)) (node (lf 193520556703776) (lf 990879889018322966) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522869) (lf 14765506664) (lf 3522869) (lf 3522869))) (node (node (lf 12013707411) (lf 12080037940) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 16845881532) (lf 16980091061) (lf 16980091061)) (node (lf 1941707) (lf 1153030366593335322) (lf 1941707) (lf 1941707)) (lf 3359091)) (node (node (lf 102815008776339) (lf 138550948364346) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564335817) (lf 7969714092754625363980) (lf 14564335817) (lf 14564335817)) (node (lf 1859763) (lf 846777896021721124) (lf 1859763) (lf 1859763)) (lf 1105966)) (node (node (lf 2617548835) (lf 1022401787203895308) (lf 2617548835) (lf 2617548835)) (node (lf 122609976631495) (lf 1153035863346249742) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249050849) (lf 1153029268558086192) (lf 17249050849) (lf 17249050849)) (lf 15301910628)))) (node (node (node (node (lf 1204357) (lf 1135032459349426276) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 1022424877082640398) (lf 56628003282983) (lf 56628003282983)) (node (lf 1008925627905540248) (lf 1153006176934510612) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326221) (lf 122058542874680) (lf 3326221) (lf 3326221))) (node (node (lf 7453250302387237781643) (lf 14630469676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 124807321780260) (lf 101716973740181) (lf 101716973740181)) (node (lf 9445746397716005191840) (lf 140750106050582) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260741) (lf 990910678565584966) (lf 3260741) (lf 3260741))) (node (node (lf 84023517546404981246148614) (lf 8412697181293080428596) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14161633475) (lf 124809469526084) (lf 14161633475) (lf 14161633475)) (node (lf 2072813) (lf 7305703374689027883040) (lf 2072813) (lf 2072813)) (lf 3473791)) (node (node (lf 12684894349) (lf 15301640270) (lf 12684894349) (lf 12684894349)) (node (lf 121509793849541) (lf 5534689832924518449166) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248985273) (lf 7305703377987562766374) (lf 17248985273) (lf 17248985273)) (lf 1135006071070359604))) (node (node (node (lf 303109) (lf 98966650142772) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 124809469132820) (lf 3825541157) (lf 3825541157)) (node (lf 123709890977997) (lf 1153018271562596372) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326231) (lf 120959433932868) (lf 3326231) (lf 3326231))) (node (node (lf 86871016292486) (lf 12080021550) (lf 86871016292486) (lf 86871016292486)) (node (lf 11437512781245968695318) (lf 120957419937830) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1099008066820260004) (lf 140752387751958) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3227993) (lf 140752388292696) (lf 3227993) (lf 3227993))) (node (node (lf 3825475609) (lf 139646433083446) (lf 3825475609) (lf 3825475609)) (node (lf 98530627489893313900199942) (lf 124809335472216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248936113) (lf 140750106132512) (lf 17248936113) (lf 17248936113)) (lf 126454441500774)) (node (node (lf 105014166282391) (lf 123159932829786) (lf 105014166282391) (lf 105014166282391)) (node (lf 1712209) (lf 1153006176531857422) (lf 1712209) (lf 1712209)) (node (lf 2072701) (lf 120959031099430) (lf 2072701) (lf 2072701)) (lf 138547525812278))) (node (node (node (lf 335879) (lf 17046945918) (lf 335879) (lf 335879)) (node (lf 12550758563) (lf 124804636934166) (lf 12550758563) (lf 12550758563)) (node (lf 140202699612319) (lf 140752253517844) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440941) (lf 120959433949252) (lf 3440941) (lf 3440941))) (node (node (lf 10805715085) (lf 14362001454) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648939) (lf 140749300326448) (lf 103916399648939) (lf 103916399648939)) (node (lf 1621353596925313064) (lf 104466222366746) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3408231)) (node (node (lf 1270064576834265106) (lf 1144040757645852726) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 7047028807) (lf 1152999579327774732) (lf 7047028807) (lf 7047028807)) (node (lf 974947) (lf 140752387833888) (lf 974947) (lf 974947)) (lf 126452763508780)) (node (node (lf 8191075032088930599054) (lf 9298167937122211463254) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14430134419) (lf 7674674275065304383502) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884832141422) (lf 882808892869345328) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 1026932874287022156))) (node (node (node (lf 1646737) (lf 1008905279020367916) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 1022418281220735008) (lf 3691421747) (lf 3691421747)) (node (lf 123710025179345) (lf 7969732112650693017622) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178809) (lf 17181425768) (lf 3178809) (lf 3178809))) (node (node (lf 14161207443) (lf 1144013269854765108) (lf 14161207443) (lf 14161207443)) (node (lf 17047216314) (lf 15235514556) (lf 17047216314) (lf 17047216314)) (node (lf 1958091) (lf 122060555894810) (lf 1958091) (lf 1958091)) (lf 3539315)) (node (node (lf 120409073901723) (lf 1144026463994495052) (lf 120409073901723) (lf 120409073901723)) (node (lf 6107537483) (lf 7674638245168773726220) (lf 6107537483) (lf 6107537483)) (node (lf 8389566565) (lf 104466222448676) (lf 8389566565) (lf 8389566565)) (lf 125353251864622)) (node (node (lf 11476983971) (lf 1022413881831981068) (lf 11476983971) (lf 11476983971)) (node (lf 999917878962176198) (lf 140752253468686) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260675) (lf 990906279042613296) (lf 3260675) (lf 3260675)) (lf 15436144742))))) (node (node (node (node (node (lf 155655) (lf 1035945571099918422) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 1022425976460066828) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777753) (lf 6789077440436839301140) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 999917876343930928) (lf 3383707) (lf 3383707))) (node (node (lf 1138699) (lf 12482723884) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 1022431475360464928) (lf 12148170899) (lf 12148170899)) (node (lf 141302345490593) (lf 1153012774138593302) (lf 141302345490593) (lf 141302345490593)) (node (lf 3473723) (lf 7969930296323065118788) (lf 3473723) (lf 3473723))) (node (node (lf 10182836929063844724740) (lf 981883680853704756) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825606689) (lf 17181409403) (lf 3825606689) (lf 3825606689)) (node (lf 2056363) (lf 7969732118148251156512) (lf 2056363) (lf 2056363)) (lf 3375485)) (node (node (lf 12684894363) (lf 126457528238156) (lf 12684894363) (lf 12684894363)) (node (lf 14698504387) (lf 122058408296460) (lf 14698504387) (lf 14698504387)) (node (lf 2007221) (lf 120959031083044) (lf 2007221) (lf 2007221)) (lf 138547525812270))) (node (node (node (lf 1335431) (lf 1144040758115811430) (lf 1335431) (lf 1335431)) (node (lf 92370185240710) (lf 140754333843470) (lf 92370185240710) (lf 92370185240710)) (node (lf 122610379350219) (lf 990879888884105236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 140752253812792) (lf 3326223) (lf 3326223))) (node (node (lf 9887797121270329483268) (lf 17046683692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 134702591025317) (lf 124809335046180) (lf 134702591025317) (lf 134702591025317)) (node (lf 843875) (lf 990900779739562006) (lf 843875) (lf 843875)) (node (lf 3260743) (lf 140752253927494) (lf 3260743) (lf 3260743))) (node (node (lf 711652314142883974) (lf 9371972909123995729972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11953940559313576148996) (lf 1022435875957178438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1957999) (lf 792721502327144480) (lf 1957999) (lf 1957999)) (lf 10604306476)) (node (node (lf 14832607381) (lf 1026943867054456910) (lf 14832607381) (lf 14832607381)) (node (lf 130306155323533) (lf 5682272792713718054926) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753864687800) (lf 1153018272770555942) (lf 140753864687800) (lf 140753864687800)) (lf 112159246352438))) (node (node (node (lf 1613957) (lf 1008908581716361274) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 1022408384944848918) (lf 11342766245) (lf 11342766245)) (node (lf 15101305037) (lf 104466222317588) (lf 15101305037) (lf 15101305037)) (node (lf 3178785) (lf 140751448539216) (lf 3178785) (lf 3178785))) (node (node (lf 5435957263) (lf 138546787041326) (lf 5435957263) (lf 5435957263)) (node (lf 12416622761) (lf 1022418282294476848) (lf 12416622761) (lf 12416622761)) (node (lf 57731273252903) (lf 720660609754202138) (lf 57731273252903) (lf 57731273252903)) (lf 3440987)) (node (node (lf 12416393367) (lf 16912449590) (lf 12416393367) (lf 12416393367)) (node (lf 127008023060679) (lf 15235530972) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248690353) (lf 990899680899006496) (lf 17248690353) (lf 17248690353)) (lf 98964972404780)) (node (node (lf 87421577519247) (lf 125359358771296) (lf 87421577519247) (lf 87421577519247)) (node (lf 12396644407632368042000) (lf 990879888481452046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1711436586065756268) (lf 1153030367398641702) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 12483338298))) (node (node (node (lf 1106053) (lf 1135033560538775654) (lf 1106053) (lf 1106053)) (node (lf 11068532859376786292772) (lf 124807321698330) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1144037465621479582) (lf 7231817313704694988822) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457327) (lf 120960239255632) (lf 3457327) (lf 3457327))) (node (node (lf 14027202705) (lf 17046683694) (lf 14027202705) (lf 14027202705)) (node (lf 9224227824150620029082) (lf 1022431476971077688) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 909387) (lf 891817190159335450) (lf 909387) (lf 909387)) (lf 3309929)) (node (node (lf 12550660251) (lf 981886979388588090) (lf 12550660251) (lf 12550660251)) (node (lf 7047094345) (lf 5903633720499123699724) (lf 7047094345) (lf 7047094345)) (node (lf 111830139851395718072385586) (lf 7674593222366639472676) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 8925921326)) (node (node (lf 6509830161) (lf 9371972933313251541088) (lf 6509830161) (lf 6509830161)) (node (lf 48934106488855) (lf 140750105985038) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555359906676926) (lf 122058408591408) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 138547391594574)))) (node (node (node (node (lf 286731) (lf 1026940570868416602) (lf 286731) (lf 286731)) (node (lf 810740302977712260) (lf 124809469067276) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12691792317210438467608) (lf 675621314945531924) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260681) (lf 120958091067440) (lf 3260681) (lf 3260681))) (node (node (lf 9597722763) (lf 981896874993221676) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 138003608764448) (lf 1482805) (lf 1482805)) (node (lf 141302345474257) (lf 1153018271696814102) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375425) (lf 1153040265016705092) (lf 3375425) (lf 3375425))) (node (node (lf 10268876947) (lf 119858847760436) (lf 10268876947) (lf 10268876947)) (node (lf 1597507) (lf 124809066823768) (lf 1597507) (lf 1597507)) (node (lf 8389501029) (lf 7305658338692754096160) (lf 8389501029) (lf 8389501029)) (lf 3473789)) (node (node (lf 14832328853) (lf 8412679180088710447180) (lf 14832328853) (lf 14832328853)) (node (lf 44535388921925) (lf 104463000731660) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800679) (lf 1153035864822644772) (lf 8523800679) (lf 8523800679)) (lf 918833289090400308))) (node (node (node (lf 1597579) (lf 1294380) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 1022413882368851988) (lf 126455045701766) (lf 126455045701766)) (node (lf 122610245066955) (lf 846766899831537684) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 108864403374150) (lf 3277077) (lf 3277077))) (node (node (lf 1171471) (lf 1144034160575987756) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1022418281623388198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859747) (lf 936831192845123606) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 120960238551120) (lf 3244369) (lf 3244369))) (node (node (lf 1677910037) (lf 918836583665713206) (lf 1677910037) (lf 1677910037)) (node (lf 8412634141899923931268) (lf 124807858159686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523735119) (lf 990893083829141536) (lf 8523735119) (lf 8523735119)) (lf 10604306486)) (node (node (lf 990895282853200020) (lf 1135033558256894030) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8117504253868195217548) (lf 7231799294908138962958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040507) (lf 828753597881057318) (lf 1040507) (lf 1040507)) (lf 117656804573238))) (node (node (node (lf 319495) (lf 1294414) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 1022424877619511318) (lf 12416524453) (lf 12416524453)) (node (lf 140202833862875) (lf 140750106034196) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 14899970236) (lf 3227941) (lf 3227941))) (node (node (lf 3288604689) (lf 13690830894) (lf 3288604689) (lf 3288604689)) (node (lf 32439015923739) (lf 1022424879364341808) (lf 32439015923739) (lf 32439015923739)) (node (lf 131407143297191) (lf 6494001596149522546714) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 14563877013) (lf 1135024762163740726) (lf 14563877013) (lf 14563877013)) (node (lf 8486466154191170060422) (lf 16846143592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153052362329948336) (lf 1153030366995988512) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 112159246352428)) (node (node (lf 122606218076303) (lf 126459138850916) (lf 122606218076303) (lf 122606218076303)) (node (lf 15101206729) (lf 7305658328797149446158) (lf 15101206729) (lf 15101206729)) (node (lf 9445872513900345131196) (lf 972868785957175334) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1135009369605242938))) (node (node (node (lf 1646727) (lf 5234868268) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013457934) (lf 124809334964250) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 53332287299617) (lf 6493974572352735019030) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 122060287754328) (lf 3375413) (lf 3375413))) (node (node (lf 1812127763) (lf 1144039658134208558) (lf 1812127763) (lf 1812127763)) (node (lf 12685107381) (lf 124806918635576) (lf 12685107381) (lf 12685107381)) (node (lf 1958125) (lf 104463940255770) (lf 1958125) (lf 1958125)) (lf 3539307)) (node (node (lf 12550627467) (lf 123157785346106) (lf 12550627467) (lf 12550627467)) (node (lf 14564270279) (lf 6493974566855176880140) (lf 14564270279) (lf 14564270279)) (node (lf 2007219) (lf 990888686051000356) (lf 2007219) (lf 2007219)) (lf 8926117934)) (node (node (lf 15100813471) (lf 1022395190134030348) (lf 15100813471) (lf 15100813471)) (node (lf 122610110881991) (lf 1153029266276384782) (lf 122610110881991) (lf 122610110881991)) (node (lf 17249067233) (lf 122058542809136) (lf 17249067233) (lf 17249067233)) (lf 14630469637)))) (node (node (node (node (lf 548899) (lf 1144037459110920197) (lf 548899) (lf 548899)) (node (lf 1026919682362613892) (lf 1022413881966198798) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564384921) (lf 6789095454835348815892) (lf 14564384921) (lf 14564384921)) (node (lf 3195149) (lf 104466222612536) (lf 3195149) (lf 3195149))) (node (node (lf 10403045515) (lf 138546787237932) (lf 10403045515) (lf 10403045515)) (node (lf 93091568007182266614972436) (lf 1022413883442593828) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123709622460577) (lf 972880883672088598) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 7969930297422576746566) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 1022431477776384068) (lf 14161584323) (lf 14161584323)) (node (lf 8389500973) (lf 747685506053357600) (lf 8389500973) (lf 8389500973)) (lf 3383707)) (node (node (lf 10805747853) (lf 14362001486) (lf 10805747853) (lf 10805747853)) (node (lf 12249124496039062568972) (lf 140752253452300) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7986798647) (lf 122056797388836) (lf 7986798647) (lf 7986798647)) (lf 1026919680147488820))) (node (node (node (lf 7158066364012550996100) (lf 1294382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1022431474555158548) (lf 3825541159) (lf 3825541159)) (node (lf 9224371956933029609626) (lf 1153012774004375572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 14899724476) (lf 3211543) (lf 3211543))) (node (node (lf 711647915559436422) (lf 1135033558256893996) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424645268) (lf 1022425978204897318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 107598678076771388835266596) (lf 120956346236950) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473751) (lf 122060556402776) (lf 3473751) (lf 3473751))) (node (node (lf 2214797333) (lf 1144026463994478646) (lf 2214797333) (lf 2214797333)) (node (lf 1630279) (lf 138003609157712) (lf 1630279) (lf 1630279)) (node (lf 2089199) (lf 120958896832544) (lf 2089199) (lf 2089199)) (lf 117658348478550)) (node (node (lf 105014166282395) (lf 125358687682646) (lf 105014166282395) (lf 105014166282395)) (node (lf 8707854109071898083468) (lf 999881590177972238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2089211) (lf 103365233934374) (lf 2089211) (lf 2089211)) (lf 126452763508790))) (node (node (node (lf 1368199) (lf 15033679968) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 124809334931478) (lf 3959791659) (lf 3959791659)) (node (lf 140202833862815) (lf 1153030366190682132) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 17181687996) (lf 3260711) (lf 3260711))) (node (node (lf 10805715087) (lf 117653516173358) (lf 10805715087) (lf 10805715087)) (node (lf 105016045559987) (lf 124809335144496) (lf 105016045559987) (lf 105016045559987)) (node (lf 1071983720075411622) (lf 7674638252865355120666) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145)) (node (node (lf 1269787) (lf 1135030259721961526) (lf 1269787) (lf 1269787)) (node (lf 4899528773) (lf 6493893502061884063756) (lf 4899528773) (lf 4899528773)) (node (lf 958563) (lf 972865487422292000) (lf 958563) (lf 958563)) (lf 117656670355500)) (node (node (lf 122608365592727) (lf 139653412798566) (lf 122608365592727) (lf 122608365592727)) (node (lf 6107619411) (lf 7674638246268285353998) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884832141422) (lf 846777896827027504) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 13691297868))) (node (node (node (lf 1646725) (lf 918833285130780716) (lf 1646725) (lf 1646725)) (node (lf 11215841098488869093392) (lf 1022407286104293408) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123710025212121) (lf 720658410730946582) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408183) (lf 17181671614) (lf 3408183) (lf 3408183))) (node (node (lf 14161191059) (lf 1026919677798301748) (lf 14161191059) (lf 14161191059)) (node (lf 138551150198964) (lf 124807724630084) (lf 138551150198964) (lf 138551150198964)) (node (lf 1941675) (lf 990906277566218266) (lf 1941675) (lf 1941675)) (lf 3391859)) (node (node (lf 120407194820755) (lf 139650460008506) (lf 120407194820755) (lf 120407194820755)) (node (lf 972891882211819716) (lf 990879888347234316) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1728691) (lf 7305739405685070168100) (lf 1728691) (lf 1728691)) (lf 117656670355502)) (node (node (lf 11208532131) (lf 1022405085738827788) (lf 11208532131) (lf 11208532131)) (node (lf 122609976631447) (lf 990910674807488526) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105569) (lf 7969885249331675054128) (lf 2105569) (lf 2105569)) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 1144039658604183652) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 1022431474152505358) (lf 30239724199971) (lf 30239724199971)) (node (lf 1794139) (lf 6789122476433113088020) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 1153029269094957112) (lf 3162383) (lf 3162383))) (node (node (lf 1155085) (lf 15033172012) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 1022424878559035428) (lf 103915996995749) (lf 103915996995749)) (node (lf 9445746397716005126304) (lf 120959030968342) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342661) (lf 972886378143219782) (lf 3342661) (lf 3342661))) (node (node (lf 10256777044238889312262) (lf 9298140896832749518900) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8338874188302428700867) (lf 138003609059396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941709) (lf 7674638256163890004000) (lf 1941709) (lf 1941709)) (lf 3506559)) (node (node (lf 14832377997) (lf 15435874382) (lf 14832377997) (lf 14832377997)) (node (lf 121509793849485) (lf 6789068429939049660430) (lf 121509793849485) (lf 121509793849485)) (node (lf 16443449529) (lf 7969786164642314584102) (lf 16443449529) (lf 16443449529)) (lf 1135006071204577332))) (node (node (node (lf 565253) (lf 12080889908) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 138003608666132) (lf 7046766629) (lf 7046766629)) (node (lf 15101305051) (lf 7231952420594004721684) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 140750643232836) (lf 3162395) (lf 3162395))) (node (node (lf 1187857) (lf 1135006070465789998) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 124809335062566) (lf 1515577) (lf 1515577)) (node (lf 1062975421309026468) (lf 6051252716781923729434) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3277145) (lf 14899970152) (lf 3277145) (lf 3277145))) (node (node (lf 5972959257) (lf 14362001462) (lf 5972959257) (lf 5972959257)) (node (lf 98531217785703672605851654) (lf 124809469689944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040730801) (lf 120959031050272) (lf 16040730801) (lf 16040730801)) (lf 138549069389948)) (node (node (lf 122606352326807) (lf 125358956118106) (lf 122606352326807) (lf 122606352326807)) (node (lf 53331750412365) (lf 6493974567954688507918) (lf 53331750412365) (lf 53331750412365)) (node (lf 1711436586065756268) (lf 122058542727206) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 139646903238710))) (node (node (node (lf 204817) (lf 1135024764445753430) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 1022405086678351898) (lf 12550758539) (lf 12550758539)) (node (lf 140202699579551) (lf 5903651740395191353366) (lf 140202699579551) (lf 140202699579551)) (node (lf 3457325) (lf 122058945577028) (lf 3457325) (lf 3457325))) (node (node (lf 11879456909) (lf 14630469678) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 140752723509296) (lf 105015911276699) (lf 105015911276699)) (node (lf 909421) (lf 882808891392950298) (lf 909421) (lf 909421)) (lf 3424615)) (node (node (lf 1270064576834265098) (lf 1144052852273938486) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 5436416069) (lf 5903624713299868942348) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 6494001601647080685604) (lf 974931) (lf 974931)) (lf 138547391594540)) (node (node (lf 8191210140627843104918) (lf 9298194958719975735382) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14698569923) (lf 1153022669206519822) (lf 14698569923) (lf 14698569923)) (node (lf 141304358756543) (lf 891816092124102704) (lf 141304358756543) (lf 141304358756543)) (lf 1135019265344110668))) (node (node (node (lf 1384601) (lf 1135006070465789996) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 124807187529760) (lf 3959857203) (lf 3959857203)) (node (lf 141302345490649) (lf 999889287296352278) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277113) (lf 7674737355146901635140) (lf 3277113) (lf 3277113))) (node (node (lf 12013756563) (lf 837768491972378676) (lf 12013756563) (lf 12013756563)) (node (lf 139650796044446) (lf 15235530940) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958059) (lf 140752253567002) (lf 1958059) (lf 1958059)) (lf 3252619)) (node (node (lf 120409073868947) (lf 117661435084876) (lf 120409073868947) (lf 120409073868947)) (node (lf 6107553867) (lf 990888684440387596) (lf 6107553867) (lf 6107553867)) (node (lf 8389566517) (lf 120958896865316) (lf 8389566517) (lf 8389566517)) (lf 125353386082350)) (node (node (lf 12013854883) (lf 1022418279878557708) (lf 12013854883) (lf 12013854883)) (node (lf 999917878962176150) (lf 140752387686414) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3416479) (lf 999913478297354288) (lf 3416479) (lf 3416479)) (lf 16912449541))))) (node (node (node (node (node (lf 286727) (lf 1135024762768031830) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1022431474018287628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 53332287348809) (lf 846759203250028564) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 972874283515314224) (lf 3178761) (lf 3178761))) (node (node (lf 1006739467) (lf 963872580610506796) (lf 1006739467) (lf 1006739467)) (node (lf 12550824099) (lf 1022435873407041568) (lf 12550824099) (lf 12550824099)) (node (lf 123709890961617) (lf 846773497035620374) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506491) (lf 936856481612562500) (lf 3506491) (lf 3506491))) (node (node (lf 1243006692703223812) (lf 1008905279020580916) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 21475295280) (lf 17181925564) (lf 21475295280) (lf 21475295280)) (node (lf 1663147) (lf 990882088712699936) (lf 1663147) (lf 1663147)) (lf 3391869)) (node (node (lf 14832378011) (lf 138552156323916) (lf 14832378011) (lf 14832378011)) (node (lf 14698504331) (lf 140750105968652) (lf 14698504331) (lf 14698504331)) (node (lf 16980549861) (lf 122058542710820) (lf 16980549861) (lf 16980549861)) (lf 139646903238702))) (node (node (node (lf 1597575) (lf 1144040758250029158) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 1022405086275698708) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122610379350171) (lf 999887088138846228) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178773) (lf 140752388030520) (lf 3178773) (lf 3178773))) (node (node (lf 13758472331) (lf 1008923970718318636) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025301) (lf 124805576458276) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876195) (lf 999907978994302998) (lf 1876195) (lf 1876195)) (node (lf 3342663) (lf 140752388145222) (lf 3342663) (lf 3342663))) (node (node (lf 7895918115861830975622) (lf 9298194940028278063156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11953940561512800755716) (lf 124809335324742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8523735143) (lf 1153018272367902752) (lf 8523735143) (lf 8523735143)) (lf 10604306478)) (node (node (lf 14832607373) (lf 1135030259721961550) (lf 14832607373) (lf 14832607373)) (node (lf 121509793800333) (lf 5903633721598635327502) (lf 121509793800333) (lf 121509793800333)) (node (lf 16376332472) (lf 855785095410679846) (lf 16376332472) (lf 16376332472)) (lf 9060335670))) (node (node (node (lf 1105927) (lf 1144016570537721914) (lf 1105927) (lf 1105927)) (node (lf 11879653543) (lf 1022413882503069718) (lf 11879653543) (lf 11879653543)) (node (lf 16980386013) (lf 972880883537870868) (lf 16980386013) (lf 16980386013)) (node (lf 3211553) (lf 120960776110168) (lf 3211553) (lf 3211553))) (node (node (lf 2214731789) (lf 139646432886830) (lf 2214731789) (lf 2214731789)) (node (lf 12416622745) (lf 124807187660848) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798918) (lf 6493992588950267789338) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473755)) (node (node (lf 14563877015) (lf 17046683702) (lf 14563877015) (lf 14563877015)) (node (lf 127008023044291) (lf 16846143708) (lf 127008023044291) (lf 127008023044291)) (node (lf 140753462198480) (lf 7969885240535582031904) (lf 140753462198480) (lf 140753462198480)) (lf 8925921324)) (node (node (lf 105014032031895) (lf 126458870415456) (lf 105014032031895) (lf 105014032031895)) (node (lf 14027432137) (lf 1153009475066789902) (lf 14027432137) (lf 14027432137)) (node (lf 141304224522429) (lf 990906278371524646) (lf 141304224522429) (lf 141304224522429)) (lf 12483354682))) (node (node (node (lf 1187975) (lf 1144052854421438588) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 1022424877887946778) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1144037465621446814) (lf 693636812966674454) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522863) (lf 122059750883408) (lf 3522863) (lf 3522863))) (node (node (lf 1204243) (lf 981902372551442478) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 124809335210040) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 909355) (lf 972881983452151834) (lf 909355) (lf 909355)) (lf 3359083)) (node (node (lf 14698143899) (lf 1008908577555464250) (lf 14698143899) (lf 14698143899)) (node (lf 7047159881) (lf 999881590043754508) (lf 7047159881) (lf 7047159881)) (node (lf 2056437) (lf 747687705076613156) (lf 2056437) (lf 2056437)) (lf 9060139054)) (node (node (lf 1297089471455625232) (lf 9372081019704308629600) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12618104419557713788998) (lf 120959030902798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17249067261) (lf 103365905023024) (lf 17249067261) (lf 17249067261)) (lf 138547525812302)))) (node (node (node (node (lf 548875) (lf 1135026961791287386) (lf 548875) (lf 548875)) (node (lf 1026913085091496068) (lf 138003608600588) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1549291054346862616) (lf 1153003977911222292) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3293449) (lf 140752253747248) (lf 3293449) (lf 3293449))) (node (node (lf 10403029131) (lf 1144026463994478636) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 124805308022816) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890896033) (lf 1153022669743390742) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 122060556238916) (lf 3408193) (lf 3408193))) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (node (lf 4765294659) (lf 16846143678) (lf 4765294659) (lf 4765294659)) (node (lf 7315693645) (lf 7969741125347505913888) (lf 7315693645) (lf 7315693645)) (lf 3506557)) (node (node (lf 12684845197) (lf 9371927886321861476428) (lf 12684845197) (lf 12684845197)) (node (lf 44535388921869) (lf 7969885229540465754124) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800663) (lf 122060555976740) (lf 8523800663) (lf 8523800663)) (lf 12080685108))) (node (node (node (lf 1335443) (lf 123155906297900) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 124807187431444) (lf 1384489) (lf 1384489)) (node (lf 122610245066907) (lf 7231862348601457147924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293461) (lf 114361961513040) (lf 3293461) (lf 3293461))) (node (node (lf 9961448974183116652550) (lf 1035951066443415596) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 124807187578918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1876069) (lf 972859989864153110) (lf 1876069) (lf 1876069)) (node (lf 3293521) (lf 140752254009424) (lf 3293521) (lf 3293521))) (node (node (lf 2214797335) (lf 102259816349750) (lf 2214797335) (lf 2214797335)) (node (lf 1026930679425286276) (lf 1022435876628267088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735087) (lf 1153022670414479392) (lf 8523735087) (lf 8523735087)) (lf 112160790339660)) (node (node (lf 990895282853200012) (lf 1144040757645852750) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8707800064226900869260) (lf 7674521152677973508110) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007707) (lf 1153022670817132582) (lf 1007707) (lf 1007707)) (lf 119855827861558))) (node (node (node (lf 581639) (lf 123155906297934) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 1022425977131155478) (lf 12416589993) (lf 12416589993)) (node (lf 123710025195679) (lf 120959030951956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 14765490280) (lf 3309861) (lf 3309861))) (node (node (lf 5436088337) (lf 963882476215304238) (lf 5436088337) (lf 5436088337)) (node (lf 1414197357163462698) (lf 1022425978875985968) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 130857387704518) (lf 990883187821690906) (lf 130857387704518) (lf 130857387704518)) (lf 3375457)) (node (node (lf 12416458905) (lf 1144031961552699446) (lf 12416458905) (lf 12416458905)) (node (lf 1035945575462789254) (lf 17181925598) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 140753461969072) (lf 990906277968871456) (lf 140753461969072) (lf 140753461969072)) (lf 8926117932)) (node (node (lf 122608365592731) (lf 138553766936676) (lf 122608365592731) (lf 122608365592731)) (node (lf 15101206673) (lf 999890386271125518) (lf 15101206673) (lf 15101206673)) (node (lf 9335178535360133824700) (lf 122060555993126) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 1135009369739460666))) (node (node (node (lf 1187973) (lf 117653515911212) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 124809469181978) (lf 1450033) (lf 1450033)) (node (lf 193520556769360) (lf 6789122477532624715798) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424565) (lf 140751985426520) (lf 3424565) (lf 3424565))) (node (node (lf 10134659219) (lf 1144040757645852718) (lf 10134659219) (lf 10134659219)) (node (lf 139100906021045) (lf 140752723574840) (lf 139100906021045) (lf 139100906021045)) (node (lf 1941731) (lf 882790196339834906) (lf 1941731) (lf 1941731)) (lf 3285391)) (node (node (lf 14698111115) (lf 125356808634426) (lf 14698111115) (lf 14698111115)) (node (lf 14027399365) (lf 7305631306099873546252) (lf 14027399365) (lf 14027399365)) (node (lf 2056419) (lf 792723701350400036) (lf 2056419) (lf 2056419)) (lf 9060335662)) (node (node (lf 15100813457) (lf 1022398488668962828) (lf 15100813457) (lf 15100813457)) (node (lf 122610110881943) (lf 1153030365788028942) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249067233) (lf 140750240481328) (lf 17249067233) (lf 17249067233)) (lf 14630838362)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953267547095140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 124807187382286) (lf 1368103) (lf 1368103)) (node (lf 15101272265) (lf 846761402273316884) (lf 15101272265) (lf 15101272265)) (node (lf 3244301) (lf 122058408656952) (lf 3244301) (lf 3244301))) (node (node (lf 11476787339) (lf 139646433083436) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447603) (lf 1022418281489170468) (lf 103916265447603) (lf 103916265447603)) (node (lf 141302345441441) (lf 120958896750614) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178821) (lf 936857581124190278) (lf 3178821) (lf 3178821))) (node (node (lf 10256632912558071889926) (lf 139650057355316) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624729795) (lf 1022435875822960708) (lf 13624729795) (lf 13624729795)) (node (lf 7315497005) (lf 1153012774809681952) (lf 7315497005) (lf 7315497005)) (lf 3408255)) (node (node (lf 12684894357) (lf 14630469710) (lf 12684894357) (lf 12684894357)) (node (lf 121510062301387) (lf 122055186776076) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986667575) (lf 140748495061028) (lf 7986667575) (lf 7986667575)) (lf 1035926879268028468))) (node (node (node (lf 106501) (lf 125354929586222) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 1022435872601735188) (lf 7046766631) (lf 7046766631)) (node (lf 9224362949183415074970) (lf 846773496901402644) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 12752224360) (lf 3227927) (lf 3227927))) (node (node (lf 79174434898054) (lf 1144040757645852716) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 1022431475763118118) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705543946405) (lf 140752253534230) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178841) (lf 120960775422040) (lf 3178841) (lf 3178841))) (node (node (lf 3825410069) (lf 639030) (lf 3825410069) (lf 3825410069)) (node (lf 47834058006599) (lf 124808529248336) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718439) (lf 122058408460320) (lf 17114718439) (lf 17114718439)) (lf 119857371734106)) (node (node (lf 122606352326811) (lf 138552827412566) (lf 122606352326811) (lf 122606352326811)) (node (lf 44535523106831) (lf 1153003977508569102) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056411) (lf 140750106181670) (lf 2056411) (lf 2056411)) (lf 126452897726518))) (node (node (node (lf 1630343) (lf 15302115428) (lf 1630343) (lf 1630343)) (node (lf 3959808043) (lf 124809469149206) (lf 3959808043) (lf 3959808043)) (node (lf 140202699612375) (lf 999913476418306068) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375405) (lf 17181409384) (lf 3375405) (lf 3375405))) (node (node (lf 11879456911) (lf 126450682937390) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559979) (lf 124809469362224) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273498697) (lf 792718203792261146) (lf 57731273498697) (lf 57731273498697)) (lf 3424613)) (node (node (lf 1270046982567772170) (lf 1135032458745249846) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5436416071) (lf 7674485122781442850828) (lf 5436416071) (lf 5436416071)) (node (lf 958547) (lf 120957017325600) (lf 958547) (lf 958547)) (lf 123151745122311)) (node (node (lf 122608365592719) (lf 139654889193596) (lf 122608365592719) (lf 122608365592719)) (node (lf 14698602707) (lf 990888684574605326) (lf 14698602707) (lf 14698602707)) (node (lf 210015244730486) (lf 1153022671488221232) (lf 210015244730486) (lf 210015244730486)) (lf 963882479503720524))) (node (node (node (lf 1253521) (lf 12080021548) (lf 1253521) (lf 1253521)) (node (lf 11879645328) (lf 1022408385615937568) (lf 11879645328) (lf 11879645328)) (node (lf 123710025212113) (lf 1153009475603660822) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424567) (lf 14899724392) (lf 3424567) (lf 3424567))) (node (node (lf 10403111059) (lf 1035926877187260468) (lf 10403111059) (lf 10403111059)) (node (lf 140200551866527) (lf 124808529936464) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958115) (lf 936833391868379162) (lf 1958115) (lf 1958115)) (lf 3424627)) (node (node (lf 102815008776331) (lf 13690847308) (lf 102815008776331) (lf 102815008776331)) (node (lf 1663051) (lf 7231862344203410636812) (lf 1663051) (lf 1663051)) (node (lf 1126034062429536434) (lf 990893084097576996) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 117656804573230)) (node (node (lf 11476967587) (lf 1022407284762116108) (lf 11476967587) (lf 11476967587)) (node (lf 118211661586583) (lf 1153040261392826382) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 990900781484392496) (lf 3195139) (lf 3195139)) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 1144039658738401380) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 124809334865934) (lf 56628540203047) (lf 56628540203047)) (node (lf 1558312547387064394) (lf 846764700808249364) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3211535) (lf 1153030368606601272) (lf 3211535) (lf 3211535))) (node (node (lf 42334217707533) (lf 15301640236) (lf 42334217707533) (lf 42334217707533)) (node (lf 103916265447589) (lf 1022425978070679588) (lf 103916265447589) (lf 103916265447589)) (node (lf 9445746397715736690848) (lf 999906879482658838) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162439) (lf 1153040265150922822) (lf 3162439) (lf 3162439))) (node (node (lf 87421443301523) (lf 9371927873127721943092) (lf 87421443301523) (lf 87421443301523)) (node (lf 1613893) (lf 124807723941956) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 7969786161343779700768) (lf 16980484325) (lf 16980484325)) (lf 3539327)) (node (node (lf 14832607393) (lf 16912449614) (lf 14832607393) (lf 14832607393)) (node (lf 121510062301381) (lf 7674512145478718750734) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248755897) (lf 990888686185218086) (lf 17248755897) (lf 17248755897)) (lf 1144013270325116980))) (node (node (node (lf 1155205) (lf 1294390) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 124804502716436) (lf 3825606697) (lf 3825606697)) (node (lf 14832853197) (lf 7305739396888977145876) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 140750777450566) (lf 3195163) (lf 3195163))) (node (node (lf 1140973581) (lf 1144013269854748718) (lf 1140973581) (lf 1140973581)) (node (lf 3825655861) (lf 124809469280294) (lf 3825655861) (lf 3825655861)) (node (lf 1099004218327990436) (lf 7231844337501482516506) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342681) (lf 17181688028) (lf 3342681) (lf 3342681))) (node (node (lf 5973155865) (lf 14630469686) (lf 5973155865) (lf 5973155865)) (node (lf 98531217821732469624815622) (lf 138003609223256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17248919761) (lf 122058542678048) (lf 17248919761) (lf 17248919761)) (lf 138549069406332)) (node (node (lf 105014166282383) (lf 126458467762266) (lf 105014166282383) (lf 105014166282383)) (node (lf 53331750412361) (lf 6789122473134578204686) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711436586065756268) (lf 140750240399398) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 139647037456438))) (node (node (node (lf 598033) (lf 1135030262003892320) (lf 598033) (lf 598033)) (node (lf 102266058326154) (lf 1022407285701640218) (lf 102266058326154) (lf 102266058326154)) (node (lf 1144037465621479638) (lf 6051225692985136201750) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3522861) (lf 120959568166982) (lf 3522861) (lf 3522861))) (node (node (lf 14026940557) (lf 15033172014) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 124807187726392) (lf 105015911211163) (lf 105015911211163)) (node (lf 893027) (lf 122058408411162) (lf 893027) (lf 893027)) (lf 3457383)) (node (node (lf 10404369013426299748362) (lf 112162668904506) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5973286981) (lf 6051198665889813790732) (lf 5973286981) (lf 5973286981)) (node (lf 974899) (lf 6789149506826970382372) (lf 974899) (lf 974899)) (lf 139646903238700)) (node (node (lf 8191210140627843104910) (lf 9371972930014716657754) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14698569875) (lf 104466222268430) (lf 14698569875) (lf 14698569875)) (node (lf 1153061709118554334) (lf 936852088397889584) (lf 1153061709118554334) (lf 1153061709118554334)) (lf 1105998))) (node (node (node (lf 1646745) (lf 1144013269854748716) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 124807321747488) (lf 3959873587) (lf 3959873587)) (node (lf 123710025179297) (lf 7305658333195195957270) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 990900782826569796) (lf 3359035) (lf 3359035))) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 139650796044446) (lf 16846143676) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859787) (lf 140752387784730) (lf 1859787) (lf 1859787)) (lf 3449251)) (node (node (lf 120409073868939) (lf 119860458373196) (lf 120409073868939) (lf 120409073868939)) (node (lf 13758980291) (lf 1153018271025725452) (lf 13758980291) (lf 13758980291)) (node (lf 7852564533) (lf 122058408493092) (lf 7852564533) (lf 7852564533)) (lf 126452763508782)) (node (node (lf 12013887651) (lf 124807187365900) (lf 12013887651) (lf 12013887651)) (node (lf 972895731106496662) (lf 140747018665998) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3482023) (lf 936845486496284720) (lf 3482023) (lf 3482023)) (lf 16912539772))))))
set_option maxRecDepth 524288 in
private def p23723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d42f0854d008200fc00c801f1f8a0b6416b81ab0a1210947df4fc5808200fc00c801f036606a421382df0a123efe1cb83889eff3dfc40e4f239eda14d42f081c304ee3c8c0f84fab8a6615227bfc06f00e609dc02187870ebe09c41028d709e730e5c1e84e298b7e3ce47bf4e1d9c3a38da355c6f10d5538762588e2a9b831c443498306896708142594dad851615da6d3c21f057e369a36cc71f1eb519c614082ed056512ce28884a30afe09ec15f84b305221b6437886708daf1b5c37f865a9b5309c47e24d7984f60afc15c4d6384e21d72414cf370d09198638a8660898f131c0218aa9098e01147de881b164212c45a8480f84622b0a3cdcfab00c5178629a85e0898f1ee426380451f7a1e6c40d4807808601146af8dad096236a23f2c53309a11e6e2c2879b00e2010c0228073057e0b247148d790962387239ec45d1ed9131e0228fbd1036159c7df88291eda14d42d08405098e1cf2346ceff0d19131e2518065003a007c021804500e601d422d845d101e201c3f283490f0608943dc83d50a62133c4108339043e131c6b184b11b81370e2518043008a35a426484b11b853f16129826a9f8710442d04fbf80de01cc3ae8fbf104214cc7e0c2770a913efe2c687830b5a168c15e8ed29f7b129c2c184b89f7701bc03982769f731bc436c460b8dfa182c03146ad8d5a018a7dbc6d70dfe1c2a7dac14501053e867d0840c8c671c043194fb38832020a406c14f10191bd638486f50ac9183630680629f3f079c7cf86369f5f3ebc0838fb18d7218a638186289f5f0d7c2074fad80c602847d5cf9d0c113ca607481188c2b3ca430a4fa9879e020a4aec58d0b2a25727d3c2bb0e323e9637f86768def1bfc37b85648d771bf435d4fa38c8a1876380861c9f431aec7cfc6fd0c913e0612a8f3c8d6b3e0434244c78b260f9c35a84c69f3b1c0c30a4f9582a2203607080828acf159c7ca85a29017203440580828c1b183408386ef0c593e6e2078f3180c63cc435e4f9980c60f14356c6ad0c153e5e1b1813d08da103c1e286bb0d5b1bf43564f9589f215242a380e51f27093c13b464d8dfa193240fc81d103e020a7c8ced1060d3e3e0a980829f1b0f5c18c83489f171a2434a86ca84b3095412c82069f1303840f846b38dfe1aca7c3c153049e03940414f858d2a1a227c1c6791f031bc436f45ff89d617fc342426d84e209b27bfc7130cfe16b42ea855f059d3df677f87049e7b16c479e4f7b87aa107a7bcc7090da1132e25284ca9eef13fc2b884369eeb16e476482e91d960a1c1448f4c8c7b1c0431e4f738c963dc679880629d9316e4283825b04ba3b22302c6050cad3dbe28e85468dd71bac2754f6d8a6a177a7b5c5ab0b1e175a7a5c5b90aea0a1c1448f4b08713da62dc84330aea0baa2fec5fd0e0d17162bd85c48d831c5436045d98b5a17620bfc5b904ba05fc1744f678a5a17627b2c7070e121a3a36ac5910bad180630086d49eb314547ac85d29ec716e417b85e49ec316e40bd8f449ebf14bc7aec5ad0b2217522dec5ad0b7a199c7adc5ad0b1a149c2ea4f598cce170a7abc24509751b9e30286e709d53d56229849e8dd313ac13586e90e12198a7a9c4eb0e0a1c543734227895212b411346c98c021b227a8c5130b5a3d3c2de8ef18e0a181436087131de13d3e1be852d0b5a154c2ab85d31df6107a361c7090d853d361c38f4b870a00d27a4c38306fe00d277dcefb0d851b7636e87189e8f12ac25680349e8b0f5c22c84389e87163c2e946a98de21aa27a0c4a70b0e147c25d46679e721c4a301c6030ccd176e2d685da8dbb1bfc36e4f3f84ae09aa265c33909951ad636f86f10d69176e12985da8ccb13ac36385ff8de21baa2edc5db0e3617fc332827104d53cf613f82ce8ba716b42e94f3b8d823ce638a87049e6f1bc43324f3581de044a799c05504493cc6377860c9e5f0c441a542b5808609140fa821085570aac2b682b49e5b015412382249e5718a4794c7030c8d05761eb843282b70574005815a9e4f03d407985769e4b0a041714f23890a120c2a64f2187d215da78fc0410296020a78ec4a9099a142278dc1f5041e08342c582ae9e3307d41074f178b0a0aba68ac057062e0d22680cd011a2a08c46844d01846e08f46804f1580aa09240414f1387021422788c2c91e1f16141594f0d832a066c1594f09848a3c22785c14f03e13c2602a81f504513c1e02a824704551a7e380869e8b8b181438285c49e0b16cc28f85870b993c0e03b841a9e0305d40bc80349dff1c5433f4efd9dda11ba77dc5fd0e2d3b1e7638438896b128c2bf851109693be614082b29def129c25c4ef58c6e1bf43104ef38b6e0e0421b4ef18b5a14b41be85d30aba107a349c6030d253bbe1b885a09ddb3b3c3674eeb8b86138c1674ee9865200d2773c57d0a2a16fa770c5ad1dcd1a062d68ee10c0a1c1476d86810bfa1c5c773c5d70bb2154c26e85be9db70b442ac8eda9dcb1c5c771c7090d013b862d6867f0e260b442af85d69dbf09f416744b5840a12d276ec3bd08dd3b6e16984e30b7d3b662d686c10d8618142fe87050e2e16f426e85d29daf16b429782530baa13ac38b87090dd13b5618883690b060cba769c2710a5e0c1c2ea8ed18d1a3b3e38a87129d9b14542e14ecb886e15d41744ec9886e3b1e1ee83df00693b161bc83390771) (q (ReplayFast.packedGroup 6 0xf6e20083fb07b60492763c3d708613b1606b80b8901b094c34e45d58afe175239ec5ab1eb11c562d58eea8167014405947098b6e3b1a381c0431e351c062d58eda8dff16b476944b9894e12e237ec0cf1f2d176e29785da8df716e476546f98a523b12379c5b11dbd1bc60258f288ddf16d439e46ed849e203212cc03b04b11bae2d78f7a8dcb16ac76646e3828a0b2236ac5ad0da90b4e2d882d2841300ec10442078076081a191c03d06450c8601e8320864b00f419240a1806e0282051c0370145029601b80a48237012c08d41198096046208ec04b0239045e0258116821300e408440af809202ba058c0490161088e026822284430134110410b8072042a193c03d064d041e01c8106867b013c19e433f809e0cfa19dc04f06750d0602783408baf16b42eb46598e121962307c7150c1d005e37780168d371bbc34d46558dde195230cc6ef0c31188e37786228d4b1bbc35245f98dfa17e2351c6fd0dc51a6637e86988ca71bf432946378dfa18da315c6fd0c551a5637e86a28ce71a54339465f8d2a197a34ec6f10dd519be37f866e8d171a2c34e46bf8d161afa358c68b0d611a9e34586a68d9b1b34372466b8d9a19aa327c6cd0c9d17de38185f68c7f1c0c31f46518e0219422b2c6fb0ac9184637c85648c1f1bcc2b244eb8dda13aa031c61100c5182630780628c0f182403145fb8c0e018a00bc5fb002d17e62fc80168bef17dc00b4f678b5a3d9a167c5b1059d0b462d882d08b8716ac2e1441f8b5e107a210c5af08411dd625587748bc316d42f04f8d80ae3e327b6c5b51ed93f061228f329eaf129c7ab4f3580823cd2797c0571e5d3ece2968f429e8b16dc7a2415d8b6e0572792c5b91e493c661228f1884530154114422d80aa08b21a6c05706990d4602b83508697015c1a5434980ae0d221a7c057069d178e2da85e28bbf16d42ef45e58b6a1792115c0550455083e021820e886b16dc21a44338b6e10ca175c5b905d510e62db8438886316dc21844378b6e10da100c4ad04010c76255831c816f014405b40bb80a202ea26ac4a909a9049e02981268253014c094412b80a604aa05cc051017102d602880b4815700fc05541138082044a092c053024912ee25384ba897f129c25f44d38952134a268c4a909a1133e25484ce841b010c106421580860852108c0430421084e0218212865b0114196432b808a0caa198c04506610cbe022832e8667011419942e38b720b8a172c5b905c90b9e2dc82e685d316e41744ee78b563b9a25ec4a70979130625384c08b9f16cc2e745cd8b6617322e5c5b30b95278e2d589e28db3010c36c4faf8a323ef27bbc5b71eed089e02a82269dab011476a4f7f88fe106a059c0b3012e3de604c8508820b018c08286290c113ce615b8c8c9e470d3425583190aed3b462bb81011b853af6280825d04b615dc714c3d907b600d2713cd3b1c8a11b47254dc38a02370a70fc139007a3eba6e1c4ff01363d1a6dccd991baa0adc6434daf9a7638641828de89aeb00a41f04d5f836606b404780aa89670afc25982051aea13146af4da78ad21682389c583094e12ec2d1824d0e25363e2c185a09ac31444102826493c716bc2d689e28eff1dfc683c05708012fae71383051ab527762c6858f13b91f965f582691b7d1f2e75e8d8f09623a3a25cc5831dde12e23cbcd450962341a3bfc40107fa0c641a5477586da0dc418e4729882e3eca389c5a10b461c1e0a982c88db301ac01282108d131a2434a86d88dbf15ec12b86768cff3de438346778a5e19762d58e288c0b181433f45d58cda0a4415e85a28b8b15ec28685bf8b5616fa264c4a90fc90896378865c80df089427b806f00e63f02263ca2f15320a3c56f4225898e01147de85670cee132436f85d100ca0074039822505f61f946df87750a5e16ac3948591043e175440b87130a1a17123b6c2ed0ed91b7e26480451f7a019400e8073044a1f940328073003a089436f87758ef61ad43bf46df8b56010402186df0f2e1ed42c282810b220ac415e8ed30eb51db602080430b0a3be236fcf5b0e361bc436f858d0a5e1ca410f8dc31b6e0bb43c847298f6615ec3ba46b58af61db2264c72900ca01cc00e82250fca01147de84c91eda14d42f082f908aa073c0e1806f008200fc00c801d00e601d40d5827704be153479c850889930194039801d044a010c02287bd0f0e207441282fb0fa2128c2958595043e36e46b0825709623cf435a84c88e53369c2f0804100861f2c17b87289b4f0104021879f0f9716143384677898e01147de8065003a01cc11287e50f9619da184ced106111f2e038828d00e60b243e548078c7a055a3e5c06500e60074112857d0f961dec3b6877e8f9715f42d587750b220afc7698daf043e1d6a3bac7b30f6a1db628685bc8cef0194039801d044a1f940228fbd00e201bc2b386771e4601c414680730592019400e82250f7a1e1c40e8825057e087c403467780ca01cc00e82250fca01c414682c9098e159c7bf86770f7a0bec3c38da7104919de2f082f90e7a019403a801f069a01c41468073059219dc3b2877f0eea1db415f83391c3d19de2be85ab0b821c1433b87150f6a1f2c33f8fbf84ae3cf22e0c5ab0b8119de38587050dfe1c5433b867f1dbe1e842ca821f1af13b7e12b8ede9eff01cc0228fbd00de159c13b8f7f1eda) (ReplayFast.packedGroup 6 0x2a24598846d1675447e25384ab065d44763668608a23712a425583ed0699446677182ce96872d0c59c846d1521445e1cf836f0659445654b84b115c5444e5448ae7060a2b520bcc0df07a105d60bc81751e8d2bbe126821095bb2a44577830515b9442e123822882d705bc0b58034856b012c15a8bb69e633cc42044bed828e0fc40944a2581c60f423c9c311065d0ad60278bef056a0fe45fe46bd8d361af215aca25009a2f445ff82b500fe0204094802f0f2608a215ac2b517fe2fb4888812897db28940278bef00620d343c9c04f17de01345e884cd0b0a3b542c1910b17da2f2c25887f4856b013c5f7804d17a22ffc5128147025203bc2c28ed50b3a160c5d18bed17ba0ad45e5828f09621e4a512c04f17de289451185a1028e0fc486743f787ee15da888c1450b51443e12482289e6b050479a510d83ea0832885c2b509a14426143825b05c535fe5c28d7f04c23792883c59b0aed44160b8843f1ee9440e06a8fcca203150c29e8508a1ff43e417450fd870210ec21a50fb82f643e41754f4b8aea3d2a87cc50704b6097438450f7870210c210ac24d042943d60178210a06713247d590e3048e439276cc6230c850bbe28d82ef206515962c783d51db1154610285648a9f1544276854ea1e714741e48546a1e315d4211842f1d920baa877c5bf1e763b4a307c27b0b2e183a876c14502553d2e21c83871e9543ae1eb83faa1d310bc7ba43b986f20ee2873cf6102f6141c1754669849609da13ac2410192028413a8f9d0cd143960728276a1c714cc2a34565a0ee09ec2b24eef9dde0cca226c44d0bbd438619c8fb30e361aac1dc468d8d1a0c1a86fc255059d43760a890db81c607c286cc285021e0aba86bc4c51d8143560a6841aa1a705c4868c3d72001409e2dc9026a19f04a407dc0fb01f215da353c01300160edc058833b0c4b1a9c31250cd837202d21dad0c90bf50eb6074810887530ed427983ac873b0ea41ce8508a1970a1c12d82e8a16f0d541878107216e0c82864c633022d431e01b80cb0bf543161518112a187162c26050c18d4e18ea85fc04f0096329a335c6090cd609d285ec46d1d751a2e190868b0c353f961b9808100fe3f9285dc08100fa106a008c1170022088246ac3e511a942e627684fb076142de3458630a16b383c859c19f1bd142c61ad860aa15f15f42df50ad8b12173a1d2c399074a1422855c23b0076012c0988f70a1530fb420d50a7873e0f42839c0d320e5429607e8576a147036405b50a181d2041a84fc1f904214276243841aa137042400580a0a133160c25d50978c2e028284ac39f0655424e0758106a123025c05b508f87f20d22846c635211718a4083508981d2421e08386270c661bc2317c64f0c5d420e0439082a09304248248118a10702c4841861ea10b03b40ac81190c6e1902841cf9d0145184e31e8612a103023406980b4a0ff174c83ecee5059d41ee1258210a0f30934107507784f60afc1485075825e419c07686210c6e0462839c08d015541c61eb83fca0df0f544e046598cb20c1a836c55f059d41ae0768116a0d3030c0608d1ca0cf022c0585065819e03145de5063807200f401d8c2e8d5f1b343575061849e416282fcb25157213145a0505d81ba3e4a701c6090d9a136a6fdcd211c0611b46fd505b88da387a48dc57d1235416606b8276a0af11b40748e1ea0ab093c829c07b04ed41462dc82810b0a0ba428085768ccf199c2e1504f828604aa826c0d50171412e08490498c5218d2823c52f0ba5196632c868ea08b09ec80d5043847a3dc2820c6190c590e561bd8394a07f3dc435e840aa07b16042d0503b8a26170a81cc0f7024d13962ae84e5083d0aee15f827b057540de38e870f1dc140d629785d8a06716242e650318b021692817c4e30b7d40b61028290a0570c0480c502985da3c9280cc2ed2031409e1408ebd1e49409675e82e8a047162c77b4f578b063d5a810c27b0afa406a80fc1410249407610f826a9f073e0c15c501b894a165437b501985020b9280bc5311019405612e82e6a02715f42e044df89be16fa808c60f0e09403e10f8dbe8ce7051c09545658ce61592806c2490455402e1388306a0130a0415750078a420cba802c1711ee9400e0b890009ddb3bb42385001870210fc21b46ad850215da1e1c6ad07853ffe2fe85be9ffb15ec2df4ffb8aee3fe618a832a9fef14dc2ef4ed99db2107c27084e51feb16fc7f8c6670ba53d5e26784d309da3d5c7f88f329fe707e41064ff183ea12ea7f7c31106913dee7e483bd1ef61c3a7f6c5bf1efa0b427e7cfed0b41110e2218fce9fdb14dc1b684ce9fd707bc2504d51888e172a6a6cd511a9a0edc5e34fe982960b227f3c6c3083d3f962d085850591018e190868b00c53f8e28f85870b95184636486109fa3147c7e84fe181ee3f7e0a281249eb316047ac4fdd85da0ba27edc24f05913f661f386b30d89330e11b860a998333041f28cc29aab025405d4d0f9a1e13146aa4beb97d638427ebc5150b7d3f5608d8fd38c6617ea7e8c5871ded3f3e29185ca9f9b025405a4fcb8882172a7e4c5130b7d3f1e79d85c08df30ef437c4fc58a263ca479d85be9f2f036405c4f7b8c0211ba7acc5230892172a794c3d51e370dec20f4eeb8e1a16fa76fc24b04293b6e2c085a29da70df420f4ecd80620492765c0f70249))) (q (ReplayFast.packedGroup 6 0x3c466991a301ce033c8dd8f8b16f2470c01e8ddb0002034c19e8de108da3e7c1f191be867b008c00d814d231100068e180011bce047c8dd81ef1a32033c0788cd3005e2f4c8e98ddd22e20edc3108695233a0cf28e9d1c3007a376c01883690656470c01e8ddb01ce468c08f80f119a603bc64381ef1a3246ec7c58b79074e378a8e1c031023e46ec0f78d19019e03bc643812f0096468c07385fb1ee218cc325811907c6470c6ee834906da472c6f051d186da020a8e5c46d03cd470e08f80ef190e039c0f78d1901e2334c30e91a323763e2c5bc80cf1bca45c45e9908103ae37628b8c08b22e146ee1b28de69f17022401b80cf025e012c2fd86070c6618f47ce8117023205640ab914501460f547c08f8b1e3546de08c919f87c60d22866c59d1e4d07be8ca811fa346039c011801b186e379c8e181ef1bc20d9c8e590cd023e050c8cf8ddf01c6020c1b591b71bb9467e8e5811f028643346f381ef1bc20d9c8e18c372346039c011801b0c1a041c0278049000618b46ee8bd30c32035404183691bb6464c8dd411f83de378461b8d19023e467c6ef46158c2a028a08fd1cb01ee06a461b91cb219a379c0f78de106ce470c8d180e70052008c00d80df0c1a013c0248ddd17a60dac041811f0169473606080c717a6473c5bc50cd817a472c011801b219a020c0a18d190182031c5e98b79239e3792866d1cd00fe00a48e590cd16f202f46f291cf17a6030468c8483037a07c28e7c1d32101433605e80c7017e34648668bd2a39b377c06780cb237634628e5cde703de37841b391c3186e468c0738031190e012c306908707c60f946f28ddd06920dac6ef80cf0196031468c8b7917a647260e09080a38f039c35c51bd87420caa8cec4c3098a46720f7c1ef236337741b6803106920fb46f250c79ee236e632581e68e0f00c48d841efa386379c61b8039234607bc6ef83730e0e321c0a3917d017a42c432490c722e63792383cc3703de377c1b991c301ce008c00d802f0e0e02f46dc8083022e054c31a8dd50c520424146828f041a35aa383cc371bce0d6c02791c30072468c38351af81b202d20f7cac7159207bc643916b9bd2166407d41ef809e379c1ad8c370072470c8d181ef1a32033c383c5fb0c66039c08b804f2346379c1ad91c3186e00e47b8862d01ce042414682bf0e0e3752863c46b03de34648e181e683df470c6f38c372346008c00d8151235e377c1b281ef190e012c8e38ddd237a45ac0418b79017a03548638bd30c3a0edc04380b0a37b0dc46ed91bd0072468c85886171bc606740c38b7919a602248c951c79bca3dfe1b6815107da3dfa0f7c1510046006c8e38ddd06da0fc404181ef0835471e07b8cd31bce46bc6ef8151238630dc01c91a30046006c01891c71bb60dc48b5808316f202f404490b10c2e028c1c5832aa38f013c07b8cd306ca00e48d191b916f2471604480cb0f36464a8e1cc37025a04e409b8c871bc2470c6ea51af86e646ba8e1cac7159246828e0c3b71bca2f4c0e980b4a37f0f947f78ddca14b03fc85251bd819646ee5bc91b9833a378a8dbc04f0c1946d605a8bd2a33f033c09a80e7233d46ce6f091b187e20d228d7c15101c645f26dcc1150046006c01780bd0106054c7998db8a35b0e8c6f151aba1820cfa77acef5022d1ae6205908b0d71468e117802f1bce08dc8d151a988da377c8d3c36b069146966f0859f1bd1468e7998d98a343167407d519f88da3caa8cec2291b31466e1888369065546661d083d0a32f0dc420d51958332378a8c9c0cb0726028a8c8c4851bd1463e04480a29f3f04bc7cf8118a31b10742305147825a42348a3518b84920b228c4c3710105461e0db81f0a30b021c05f80b0a30714642a445e18bd617828c0c36d069142c602790b0a2ff16141408f20a2fb006c0118082a2f700640108082854b0a9414c8576a2db07248b64a2586e628928bcc37309920d2a8bbc37307da0d22108c29904210a9e089829b054e15da8bac1352125024e04880930a1145b61f7916ca2e70dcc0a383ef08354436122910ca2e30edc058460d807218328b7c30f098a0cf28b6c147207145ae01f80db010545a632186190145459e2c882bf1f22174a8b2c3150661458e0e49038a2c30f9408c439981be0e6404980aaa2bf03ac1478108a2bb00ec099804b06ce410a8adc12f01da3e7c08b4fb1820e3ec42045159805a02da781c07b1e05455e12684baa11304b484451558a3a0eca795c1e71e56041a7f7c3691fdd454e114802b016d454601e835f1ee142561b79094a29f022c0575075958e0c1456f4b0b961a11b45854a6b818241d2534ca6b08da29a28a6c05301ee3d1c0b18124a297030450e5149944e04e4543514781d2045a89fc4b1153144f689e8b1f06ba2cda407d13f101e2a9a51bc13d026a28da8a2c0c722870224050507b894e12b483d514195ee11b457c513f847a08dc549513d86ca0d8458a513ba276181a503c0c7019e281a84dc60b0c0e185c314909aa27718a40855139807200f45195137854644aa89ac08d016d44ce8998ad904662b0a899c241046e2aaa88dc36d22352cf65458b3308da2cf2898ca3708da28d2897c0eb1c3d44b606380890142185630a81e6a257129c2568aeea25312c45405127825e0462892c04f0096293a891c571095212ac1a583fea243) (q (ReplayFast.packedGroup 6 0x4e435c447d826211f2153c14b054d3cae09a8f2a9d7b16e475e4f2380ae3c8a35ec3590d7943a62dc917e9f3f03b47cf4f8b81da3e2a353c0c50d4d438629690e08e07108c8744245848a1c0a8d2c537099d457e09b915ea2e303148b8516f86c245ba8b0c13322c1468e097912ca2a7035c8a951a1826a041a841c0bf2105467e09983ac9bab0bcc6ea4211849a08428b9c47b22e5289624a8a24a18b052c862519d8a32438a847c36b211d4656125820ea0d30314834506581a24192378c12d0de1110e2f98442a123035c84842b580920ad23c9c3690f2544d60699134a3230dc488f456789e2159a7e0c1f51f813cbe1b48f2e9e33010c78c4de1850a37827d8c1391f611a3634686f2a31307ac0f48082a2fb3bfc1675179870210fc21a51778a66466c2674fe3913a14544e485f1113a14444e285151392145c4c084491fc545ae26e84e320fd3e3e1278f8ea28f0cb401680aaa1f7092c10646bd82660c3c1f283250d7a102a864d0cb1e651bd637a867505714236195908d065d429e1b5834ea143020403f8f33005e04a2845c04b0266182a811c20d2046083a829c08120a53de606b80b721223de27e6c36b099d073606c81cd1f99401e01e86990c1600241904ef581ae3f32763c269229d379e1c5919a9bc30a0c01a4ddf81b20f426eec70902fa00d26edc5eb1ed91ab62dc86ac9bab1124856416982da05a47a344438b02110a6ccc36b0695346683380ed1de9334e38f85d8990f401c1d84c378aea43c487d4bd38a66133a5bcc437036e10c2564c5330a951a8622c8ec68bef056431e8626874303a48a3411f836a070c21a410d825a428200ac3f9024d00065638ac9023e321c000916b1bc100060008359021a3772000d0a7023e321c0778c37000201f403c91a301ce00546ee804f1bca18348e68d19037a07c408f8c87002a37746f290a7009e03bc61b80e7234618348e691911a31005601880010102467c00a43419f3a463a00ac11f190e0d046f080ef186e00546ee810d214e471a1a0c0152361043608f8c87000202040188de706ce46ca00ac01506b6379a00acde5023e321c0778c370072468c02790a7000200546cc82451ad609246ea80f719a6457c3168f7100f200a48e68d19037a04348e083411bbd043608f8c8701de30dc01c91a3009e429c3168f71239a34640de86270d3e000403c802906760c3c6ed83a1236900560008079005200545e980b5023e321c0e98de4802b005408f8c871bb207546f24015823e321c0008079005200548e08ddf1bca047c64380f719a6013c85380ef186e00e400091a3068234640608f710c16192c30b8621021a079a1a0c00100fa01e424181f0802b047c64390a701de30dc0738341002a0cec84586a0868317dc1a084c51bcd0e8600080790052031405f8ddf16f20e8405545f7823e321c07b8cd30116013c85380ef186e00e400080812346039c01886a10d3e17dc2fd830f018a02fc6ed8ddf237a2de2853c11f190e03bc61b8ac7159204e409b8de12342375223ec2c3219219ea08fd177023e0f8c000808100fa429c6f08de508fa047c6f2917707c60004040807d214e37842cc841b08fe36ba23ec5a308fa106a8bbd1a5214f047c1f18001010200c41f283491bb91a56043917c823f047c68c8695232a30da34ac6951bc204cc07381070c4e18cc34a8de10266039c08c4695a14e3754098811f1a321a5424a8115000201f403c808101ce00a4011801b005e00c40f881610836334c71481190c6a3e7431491770382378c0cc8c3722be35ac201824522f145de669849522ed45f605f80a2a2ef2f4c0458de3033a2de405f80a307162892853c11f1a321a5424a8115000201e46ec8f0b038600a4017801b00461254000808100fa106c7148249006245e420146959bbe1a540968131026630dc6ea8de115922b1c866508d8a4212ea34ac695186e047c8ca8d188d2b00e402591a30d2a42348dd8f70a11b032c5bc811f2372346234ac6390de1047e08f8cd301e230dc09780e7211a449a08fc11f17a6000403c833d805202da0f7c03d06ba3dc208fc0c101ce449c31c86230c6a3e74097804b000201e404091a300623e7c2358de5021a37741a483ed1bc211b48a88ddf1bb6429c6f1410d88d6022c03c808122e2377c1e8838b014646b45bc4001a346039c018811f01de321c02581ef1a3204bc0008ddf067a2f4c060810d1bc21a5406f8b79006e45dc6ee917d224e18e47b883551bb642546f1517d87c6379423d8f02a2ef00046ef810d1bc200c48bb8de4821b45f40f78d19067a2f4c06080011bbe047c0778c87025e012c8d180e7006204346ee8de3212a376c8a88639236d04360f78d19067a2f4c06080011bbe047c0778c87025e012c8d180e722c20d6431c8f7122a200dc6ed8b7901be04328bec1ef1a320cf45e980c10002377c08f80ef190e04bc02591a301ce0dac1b9836f1bba37846ed916122a218e219ec0011bbe047c06c833d16f2068c6f1433d823e00046ef86951bc204346ed80ef190e07bc68c812f0096468c0738031018e0cf40f391510c7204648b083e32352377234ac023003605341b98082867b04346ed803d023e03bc64381ef1a3204bc02591a30c92192c305915106a637840a6917c821b00046ef811f06de04348be400183de346408f80ef190e) (ReplayFast.packedGroup 6 0xdac1a652078ab216fa265c5930995480e2c285b709fe0e1c90142b383320aca8f3c5b7240e10e22cac42f0bbd12ee1ee83df09e612ea15cc5950571375605383b2859b0f542d891e7059a3752948c4a30a1a3d4c2e251b3a5221c1283ec57b23653ff612a865d8cba3ff42ac907c9ffb174c2a9865c8a1f143c7fe52ab8a361622954c6c90e3a1b2c7c284e6a54f3efc10f882904d54a96143825b05d54a8e15f8f648dd3094c13886e8899714a42655243811e00d277bc5b71ded45f62b1855d0aae45ac921917d0b7d4a862c2804300820ac286cc1651fb93be62c290d9021e41e477c44bb870e12ea8e3c5ef1ed917e631585f900b204227b7c5351edd17968e385e4a51303ac944528d89464a3294fc1f704bd4a6e94d83aaa53b0e5c2a3529b834e0eba94cc5470a9203941e852979be612c46b8529581ae488a949c2f710914a467678f5ea51f05ec779528d8a22405a836cf5b12e1139e2ec85d709ce41b28fac25723e911362f7844ca517059c8004e1d9c3a35ea825c0e9025a412a7b2cf651fad4a260f281090c4e18b431e8f7100060562403c8070c4d113629a844c887710ec7794f4386fa3d0a25cc5830a6a12e288ed11d09b135462c08d50a3070db41a644b98a32460c6c784b90a8e3e1e7c385a29e8714b47a1528788b6376a7e5c51b0be216047e552859e064752941c4551bb5172e2f885caa5030f5c22c90f6a4ff11746ed527d848e194e0fd8f32802318dc3298010a4f7021c057527981f6049293bc5810b95487e09c80eb020918462d78f2907aa18422e7c5cf0882487a93ac0170c86055a922cee7040a4914385527387aa3b4a369c6d308dd49c63cd9144a4df03a430651f7a3ee3e02936c37b0d3937562d78dd489d314842744f138b6e3c4a353c3570d4d10ce21e8432842307e410845cf88820bc40b882e90ada173c37d526b8a3a1522934c1350c19499e04a80d703c10ae613f82b91f7d17fe12b85ff1f7d47561b983d08a3f147c8ea52658c0a0b3a2e7c4f30b9d498e0459084a4bf17bc92f5049825a4122930c16703b5497e2288f6ca09303a4824525d84ae0b3a91bc441246d496e188832c87730ef41dc5257a4ae1c7277dcefb24a549661b3860aa4af180476e525587261852929c52d0ba5493e297924ea4a313cc27d8548a49f14b446c524d8792153a925c43d246d4926053838307610ca62908f49065200d2923c14102510ca619483aa8b17146425dc58b0975490e8b58ff48047008c92152458cde0a42921c069022549061278f1ea023128c80885c482fb0a240be82e48573087c3418fa5057148fe38c85d2a05f3b8c2fe902f059d48f60a28128a1cf05ec22c8f4b21cd41fe297825720fd42b617990ac8b13162417985cc8dcf14c41bc86e6a3eb0df48fa50f7887e43da0b7c16f070e10e233bc2550a2a19da91dc33106e9454e1239152a473035405a4ec781863b1a91bc16702b90c4e1899165087148d6199836f0a9548ce0bd815d88b2057225dd1d5097548c614e8576886310c40c98438a03b094c138901c86130c247ad522f808601041594f659eca402a916ceff21bd049e0a08126a45704541fe46e9894a14ac10f86e8a45305c48bc4ff18a5e3fc232cd1b704e2196277dcefb1da502560f081dd012a02da913c5151fe948966ac8e25060a383a911c24704ed3756252837d1ba944161769104a4430f1c197521f82e23b2290ec4570bbd486e0548276a3bb116c17b817b23b93d8e22e8f62a433059c8bc521786de0cca8f7c0e9025a47ba7e9cfd302310d1e1a384cea42b05440f8521386e20cca8eac0450086130225dd1d5097548461c083b0a41f052c08951e98a2a3f5c138825323d21c32906c17105da06ba905c4a50a520df434e501982ca40627b9c1e7009a3dca904c0cd0482431a903c4ff0aed48162c282811d7a3f7287ec43b21f90a161418284a40737842bb520189620c8a8ffc419082204a28fec56b0b4d3f761408fdca3f70d9430551f98ada169a8fbcf7d1fad47d6298869c8cab015402b84d48443088432a8638a3e7080c10051f1810208a27d1cfa303cd185604480c70c2947be8258116a3db03ac08451e7894a479a6d6c031006636b2133d08304cd10ce0b3844f086547ae25285290d393bde1eb85769bab14a437344e986523bda169c42109d20b4a291c5231ba947a61128266a1fb113c87e91b91e01479e2c986f6a3cb03c408951c386e20caa0c0d1c303013c4e28e8f12a3c701f403b8276a3c3037405551dfa1f23d2c1744ee98b163ba28eec2eb09fa17928edc4ed09f60eaa189c313066147661b8832ea3af06cc06e8d5e9dd3148477b8ee9097547561058034a3a70c0417251cd829a044a1a3c057068e00d28e3c4fb08710c6e18d83e09ed33da42838434a38700b41f04fe7a1f23d2c1754ee984163ba27a1cf4307aa3f9c38b4679857209ac79b8678a1ff05ec87f412781de049a8e0c5911d9e3bfc2e984e71e793d361c08434850b15d41428f4d087146fe21e91bda37205ac8ddc433086a0f7c1c38034a3730f741c28430a34b0c648d251b784e2094c6b051b584ae17147be8f3ca36716fc3828eff0b223cf42738ff4a2fb1c14273917ca363059c21c465f8cbe1c428d6c5a9235312542a74fa9879a3ea28bfd0af1efa1bca86fc27d21bd40962dc90248d73)))) (q (q (ReplayFast.packedGroup 6 0x106a1a6ca4d095212ac1a98b1f06b62c4c1a683e30de12aae05f927a94ef2c2453b8ddb0bba2c8253bc30103aa2c6a33dca8115ea067c58c4651a0f22a72111c231046604ae54e926515990476070811d056e2934584814304464b3c095925f0601088e0dd8b08823b499458f8a9d03e608d415e84a9095615a497480810b4e29dc161867b0c66194411184c516260d3496f83e3023a293254bd2df16250416074810494ef0a3483d8a77153929fe316913d1ee129de57a828f032e28ca527ca031433066c57a492989fe13bc968907291e304d4084416382c63d1a465c0c1019a28523dfc2fb15e109ce13989468dfb2c2c53f45cba00e185a139c6fd0f7e172c1768873094e23b413984ad042621fc45f45cb8dfa172c47884a711da15ec46591f710e522de0e881008b9722dc27785690b9522de3df85c704e63b6a3dfcaf105f609cc56f88b70f7e0afc3cf92d48f7f15cc28082e915be22dc254856925420ab415792f71e121efa45bc05300aa2c8a412ca4514b6131452747bfa03e2c8a37ec7bf05f62bc425484ad045a1efc17d8ab1043e09cc57082bf12521bf417989ea8dfb12a4256822d0f7e0bec55884a7043e27a48da86fc8f7f28643df9265104a087c25484a713d215cc28082e904e60bb449488b710ff0afc1028a96904b15cc28087bf05d2286413784a9095a08b413984a7155a0afc17882ed10fe24a4492892b04a614ac13592bb0cc51efe25484ad045a1efc55882d9155d1efe25487bf043e20940b44a1984e612a453b87bf043e209455592f706024b1c565910304d22862555c4a9043e09cc280857305d60c045558ac5057e43644944aab8952087c13888b694ef12a4256822d15622aac18084a9095a08b41398aad060a29dc0e18abe9647292c15b8aae8dfb25c410f88ca84e709cc37e85692322168237ec5f50df9205603f808105911bf637e8273102a01fc04082c9094e12ac2918330856715cc277856905e60acc85646fd8dfa275a4c8cb411505205688f82728dfb09cc8c88273094e1e4c37e881504de0af425484a725ae27a240ac27309ee13bc96c854a8dfb09cc40f905f16461bf440a92d916a120561ac804f103e28fc407827309ee13fc2b984a709de12ac2b483bb0a96093c88f807f05920cc41c583b1102a3c345a04815827a11b406788151f311bf640f8273222e2d444c8844b09ee13bc13991170a96093c40f8b51223e01fc1648a3f0ae615a41c586fd1682067c1595117894e12ac88b4b51966e131455b4991947e207c27b857309de15a41dd854b049e26442368b41029e067c15982c8968329dc2628a8e932309cc25384ab13220e2c1984991887e2642591c273223e0dbc59184ab094e0cc459383a7139601ec2368a8316523c2c0de81c125a52a9e25684a7041d09ce553827314d30a7c8954273894e09cc4e844d786c20d9c58b4273895209cc40f8a93154e29a45a084d7153e13144ea4b4182964b12534c273103e2a4c5348a9f098a12a44ea4a6989ee13bc1278549010209cc40f8a93154e12a4255859f09ae0d341508f352245207e25484ad221d135e25489d5103e17d440f8aa70b3e09cc2f884d7046e0af427b84ef16822d4420e92c90326067c894913f00fe02041b582c90a960a341378a6925ae279a534ca37227229a49449130a27f12a4255834a96a3112c9644b4189fe13bc56cc4a90956366494d4aa986962c4a54fcb1309622a7a40fc4ef09ee1524932854701ca093c7f284a71b4e054c554881e954f09cc51f84a713a244fc57a4a3f894e12b483c427396a2167c9798b0104922b0c026824f15b20934553822f163e2d041af803d094e4bb451f89d1114a08141398261243e28440c78a72a5e712b4254822915864bcc47247bf8f7e209c10f878895532d4459084b115514be68948a8ea5ef05cc0bb8f46a5ab14042b992d4a5eb073c17452f393aa087c4a352f189ee13bc2a552ef93fe2bd41c98af6a5db06945a452eb89ee13bc2a34a7593ea29e41308a7494c3297c530826113e54ba60708276a5cf01e403e81f0a5cb13dc2778548a5c72b54552826114154b862b485a6a5bf12a425583f106992a4e54984b115654b7625484ad22154b6e0b482eaa5b30dbc88f52d79b82171296ac16905d144a68948a74a283450453e46118b2618426eac4ff09de37527bbc4ad09563dda148c27d05214b4e03a806d0ae215cc2b785690332061c76852d1833a0eaa967c1bb03e13dde0b58f76a59b0d2c20152cb85e225c283ad07514f9499625384ad2329358612a827d060a49946b052c9954a12c458c52719502280c53380c7026a49c2963cae115960c1453f522f89ea13f42a450278b0a48bc8134d8d81c23e4a5c9ce011b1a09845c952c585420b22961ceb11d4e0edc5fe52c1843e1daa95fc3d725654af6036806908354aee2fe85c48a6f14dc32a51bba3723c048dd470786da1c1c5f652b984923cca95bc2530a2a14bc2d6837b0dca1c34382869d1d9e156c823426d84a609b295ac5911af14ace0298057080547ce10b91f2a3bb059c7a245e582f647742ba85e499770f9465d51d18266421280fc0ef203d3efe02b91d08db7087c26586db1dc63efa8b1c14522c54ac638b8ee321bd18163798605236d1bd615f86f4a54f14ac95352af84aa1976297865c8d831b042b08ed2a55b) (q (ReplayFast.packedGroup 6 0x102602f806f056715146d341498ae2232c1ff40bd95860adc576405f80be1d8c06480bf0196023405e85730ad22a145288a1d15a24b7455b840915ca0adc1598149146a49941588aa1051e23ca204c14f056501be0378763019602fc50e808d150a054402f80bd056707c40e08b3280df017c3b180c9017e02f41b9840900de285454b81510ae207c40e082b280df1d8c05f80bd081201bc35b486381a60c7c2588a93222a0adc52146b78ad218ee2a285a28567100c20d406f86e615145118151049e13bc0288f8f24ca0b24159806e88131d8c064808d14f21514548405f8ec6023402f8409092a121c54444098196023454284971671017e3b180cb011a15c402f83ff07fa2a5c31d8a8480bf1d8c046886313da102402f8a41091e2952204ca87091e2cea02fc46b0192023402e805f01a627c453c8a8325ba0c3c1f28991067e1a7c35b840893e312642478b4a93db1d8c065808d150a2cc423c8b3291970dac8914863895212ac1a84763941602344fa819f13fd023602f80d3018e0304465808d140e27b496e8a1113f22a5c502830f098a1d8c4f88a7713e603b443189fd067e430489349fd952e28141f183e5141a282423d837321a9218e04680c70ec627c402f8a07018227b446592dd13f2284454b8a05098a218c069830f00a202f42b984a90ad227bc50083e514120dcc7c7926513fa0ac44fb828f056e23da53bc1cd141928068d586f090c7034c25384a90086205c25889f68ec7023406388cb018227b496e89f9140e284454b8a05098a034c25384a924ca27dc2588a0103a2218a046c08d019e1d8c069831f14ee2bda046c0c1011a232c2a28a22953b034c18f8a9f098a2a4a046c08d017a02da54bc4a9095636624fdc30f0675088611081169197033406788cb13f62b4456a83a320e5294e1178241047a294a54ac28d094e12b4147821315412a06063917514ff41048c74a6786ae3dc2501c35b1ee1034e06991911405294e25384ad041e2a52358c22f094e12b4107880e8c37186c35883c486830d043034a4d903e24a2519c0eb0c19280e06992d9140527ee06680c713f5286e09e812f14a528661f28f30940713dc277854b01a64b8482a911e9253013c0268ab48cf719ec593487f9f46453a3b1c0cf22951d0e2f582fa8dbf014450f4511894e1d0c3be876310fe1d9a0b1c5110dbd05860b08162916f04b4937467b96760f9452a4651833a066c57d463b890a2ce2206c05301ee089a1a6c36d25bd0abe08c863b0d7e1032111c0c71f3d072e2b8812b80a6015c1ff411d86e6106a069c0d31631040e25484ab2559034e0698a33034a2bd2069c10301a62b8c11f823b0255040e08e80d315c604dc0818a4d01d2088c084834d0395088e0698ae3094e12b4146867a8397012c0698ae3026e00e453f410381a62b8c111862d02062a748af81cb14cd089e25684ab007e490a081c0d315c604dc111862d020615cc2b48aa9051a0abc08480eb1252299a111c11d069a047458a822301a62b8c09b80391ee2013455986510102089a328c039023a2c5411180d315c604dc7b8804f227e2c4a111c35306c60d5c54b8b16823b034c5718137020615cc2b4865114ce03ac08e828d056204249328627159a18741118a1b094e3b1c78c8ab28447034c08185730ad204741589265159a2b8c25384ad01b20c145408b21161206fc24c81f100fa083a08ec0d315c604741118a80823b034c5718137095212b445b811d22162aca45bcaa9153a194453380eb01a62b8c09b88b7021218b430c8acd1432280c1308a4e9553129c2568212949f022406480a0916f034c57184a7095a19ee1478213153919463288abf150119460698ae304470c1433d40d381a6072e4948af481a7088c7ce8a670396280c3288acd01a62aba328c0c90ca2450a069ca670396280c06982231f3a4514328867b959a151459041cb94ce03ac33d82230c522864540813502120a348958a9d116e072c11e8b1e916f12a42558353163e0d6c554467b809a19ea0e5c1cb20ba2b320e5ca81026a299c01c80cd0c1618840e58a1b229e09a433dc81f1565072e01f81030ae215cc25684ab00a2023401a8101239e2c6a069c103007215c42b984ad0956207c559804d069a19ec5668233149e2a0409a8b09159609a450d805103962b8401f80d3011a00d445b80b495c3072c527881f156619ec5668233009a44f401c8a030ca249c20e5c67b159a207c5598039009a0d341198a4f150204d45848acb04d2286c0e58d54959744f430586210cd6194457a8a0309fe13bc94d818f20e6299c8a78a1a949f19ec5668223069a3e7452786512286299c55fc1871631194625384ad04c2194233dcabf0cf52b168458620957f418450d905d1406021c111881f15660d34026913d162a3e7401c813524ca2a7434a82310c16192431080b1077a079a557cd8d150123c607588f094ef13fc27781a7075641ca494c19316310d3658a80c50196033c50d8a0312522a02111c81f0c6a040c01c8ab3009a29dc526812d04460d343038aaf162a032c5628a02955f29dc52680e9155e18d41b9836b157e2c5a562c573094e12b406880cf159a2a0412791950336053c7884aaf94ee293431a80e90ae615bc2548569155e2c5c8918f23157f45845894aaf94ee293431a81530de20f8c58d8aad88f6) (ReplayFast.packedGroup 6 0x648a64175803205d2516c01921e1288e00c8f4a8e0700643814a1d8032409250cc0191c51285600c8ebc941300646af4a0780323b42500c0191b851ca600c872893fb00647ca46ed80321bb24fdc0191d9127ce00c8f7493e300647a449b980323d1a384c0190e11264600c8f14806b006401a40838032020a43fc133143106d60da830110fe038407185eb0a9d21fe2c281b510fe17ac6ed85a30b4211fc785487f836a0c02410c9b90af63f1236ec21f0db9207629a8300903716d42bb46dd89961b747d94817a01a16a23f9c2ed05591f561ee83d706a117e601c85f88f23013c3c847d18502409a3e6c02f1df11f262d791f48f8b15f492247a18af61e823b0c04f0ec11ef6286907c875b04b41d647b986aa27ea3dac45720e11ece060914e8bcb0bdc2f247a98b0a4022356c5850d590ab62c282ac813f012c04f47a18b5640423cfc5851e19006e2fa91ac801f0e4c80386170146000c007801a8f23033c533478f87261d42271c5fd1dc609f485784e3059d1e1e8d98fc88f07006428092da8ef72dd46a783931a891dc62be8bd30e763d6c38b85fd1fae1c923b6c20d00890ac62c282b08ce70fbc33940d581aa3c2a3b4c14524f1007628e8bd3099212a42b38fab21c6007493e8d1522011d96119804b02660d9c335476186b61d021a0c03706811d7e060887e8677188c35280b1001e0cea3aec24d054643d4862475b86ba00f4067813b0c0d1d5672f8be7076e39923a8c0c7231d1d3e1ae83651d011d261348dba8c0b274430288e48e8f0d7c19047458dc6161493c41c7838e3f823a0c03b208519c6099811888431a1c7c286c90e22108432dc4e10b85195e2fa924c88130064204458780323e1a204cf8f0b4501ce6958bbf076e34a2022c5192131010e00c80531f6901067328b890726396a00ec51d0a660f1c2a3401b807a0e4c1ae80628033195c02180450032007400d877a803b19c400c87690eca01042bd91f70e81006632d8409003219c400e80730bc2376c799874705f211742c387550db61d3a32dc4090ce21d22204c65b1f7609c4020867108121f2496b87a100e6007479980190ce217842f58ddb05f2075479c8da48813196c12982710082007403987450b8a3ccc3d9840913211d1632b87050e223bfc34982cf060e09e415e92a08037146486140198cae006c3a2801910391d16020867100361f443c391b50f7919c63b6865680cb1c342e140418cae161402080430ce21d1403287cd0f7201cc00e8f330f06102426488208e8b01946b187828d13141c1d746618326383a32bc6570cc21d8400d879f0bd63eec3a282711c25198600d86570f3e1d8402180450cb61e442f58fbb0e8a09c494b465b8086011425e465780ca01147d786570f06206c2bf875d236e081432d866f20ee1ee232bc0451f5e1fcc3b887510afa46dc102865b0cde41dc3d445d5a1be081477f85d480cb007c17980648813095c953406585e20192038c57f20590196032807100eb0be42f0407180ca179c2c0807300e20b242d284ed00ea1bbc20d40658036102440e875f0cc2195c10280650f3d198600d875f081220743c382f305e21e7c30287d08caf006c3c3875f04e23eec0218d6a89db17cc28d8d5084c7087c26541639f42079a01fc27d20fd006e00d877109da058c129852f04e2195c823871b1e6e09ac330826d1f76010401f8043008a17c46b88c3b1be62dfc56d86ff04c602fc04381371dae0e4405186170c56042a330c2170992208410f87b88caf006c2c887b90b1a164428d85f120661ed2276c1630ee209c4297801b09da163432b851b08123eec02185f1206635c410288168caf208434484c9236e085c32b86611b5113b63b881630036411c38d8717044a3b8c8db86f309da1a2433bc2f1003d058e0b1801b0eba007e28d8581003d058e00d81630eb9130694e929882c70bcc3a2851b0ee217c4819875b1eb61c5c77186f305e21d22032c51b0b0a007e2f885cc803701147d787710ea2006c33b87f304a614bc26085ad0b8a4a443868fb923d20e4425a878e803700643b687710ea21fcc0b187c48033019400d8019003e162a33bc57d0f1d130626087508cbb095c32e44c193e216143ea84c10fe615ec3b882710cee4b5c3e282bd05024a824f8c7710f1e15f47eb87051d9e40d24f6c21f256926460228faf0992205a465cc2718ae11b462c48b78be24aaa260c043008a148426047d99f221762266c51b09991e5e9548f1a8ec73b9c7db84b48eb34ad435bc21709911a260228faf1035194602588b68b0f13243ad44bd8a3212f22a1c04b1fa9147e3cb8d5689db1f2420487cc899b17c493b44098b0e147a1cec68921bd027e04f851d013e42fc28c8409099a32ac0268c83013e146478c8c7d073a2d9c1c987d9096232e2266c04d1906027c28c8f1918fa0e745b390bf06d6150c92d8c8b1972327c13084b10eb10e760248bb5013e13d42768a5914ae41cc1ce8cb28813327c1b4925a813f01245da809f01b2035c03c804d190642fc11584cd0a95027e0248bb5009a320c85f8a5900df02dc016802b012e026478e91f10695017e06c836b22b20d2a02ec05d011a017c03781a714f901be0468a8880bf194402ec08d00ba034c3b180c900de017c0a4810308122b3c53c8a4715a60f9456a8199145a03a485b809f1131))) (q (ReplayFast.packedGroup 6 0x2e7e0258c20963b033458e4b35819e03045cf8bc917b5283e5078b1c958304d459a4a0f81a22b0234cc36109621a6450746138c26055a0fcc1f9042630be25685769843013c0268c7e975301340248ba8983735dc11e8e2297ab012c5ea4c0b80aa091c041479b80921e6a5d9c04917651a6634c8616980b11b470246998d320c9a5eac049174d2f0e11e82371ac92efe01c913a9643033c5904bbd826e04d40968c6e96f701446104b6da2f602aa5abcced02523392161c2b705852d565aa8eb306b63a625aac36506ae3aa25a9c0bf01962f525a7c24b049e0aaa5a6c585058a169a5a3cb47018e033c5bd4b4796da032c68e4aff95fe2ef405f8b6c8d3b1a745a380cb018a2d4a5a3cb71017e2f0a34ec0c7019e03045ab45618d3a158259fc0c11f3d2cd609d812f18092cae26288d6964303045f94b1da0d241945ea410b82161d843164aff818e03045aa4aeb9296174a2d9c1350b652b060618bc294e30d5c74e4a5980ae0da40414a3d88da30ba510cead08da3ada507c2610149280e130889e90ff09845df475b818603245a9411b81d2046a366c04b10fd16ce09c812d18e113e6097813d181504a60278a0281ef03dc09444cf8c521d6a1e1c4f9099e0f0c5a785b70b6611ac59a8a3d019e11b459f8b4706da05340c686cd034629c4225841b141e167c1c583f1169a2bac3a8809f0276306c30b44f9899e2d3c27c8b3508da167c59f44f995d613e4267813500720f0c2358b35019e11b459f8b4706da2bfc0d38193141e29c451086170836051c5a6809f183528863c78b211bce2c7227cc4cf07860f8c59a846d167e0fc452c80e9026a421a267cd5f15190f0e6b484f91abe2d3c2db85b308d62a3459a8b2b019e2d1c6aa859f15d604ec2678b4d0486112c1c583c30d9b00e401b8a3d0346283a1e1c357009e18241e186cd076e136451084c522a62b026b4cd5f151a2cd42368b3e80c700f40314d63898a0adc3db4d5f9abe2d1a6b0c151232d357e0cf8afe9aab13e4278854a9aa30d748e24d2b89de13fc1d74625876e45c431287b898ab032c2fd860b0c3a185c8c283bd014505860dd81610b7216d417e4c43874a02aa60dc24323f52f26146828f21f62f225dcd0150069004613480108d1702240438bb8802706fc826400b9c3e002c009868a97233abc5ca83931d252d8e5ec83b71bf127c65ad83b717211a765d183b718a908fe11d823f1ae1003e1ae800e8ac3310c5d18c1b181e30d40988b628aaf145412985ab06fa14c42b0869d0d8e1c3476985571fad15862b0855521dd0c764f8831d006934a61ea8fd924e534562088f549957095428a9207059d327e1e9928a897317ac25c4c8b8b0a48c263ecf8524b9318e28a92ae98b3163c2eb4c57848600e409b90b0986f00e484d4c3181be0dbc8cc46b987ca03a435c422982a2106a0fec1fd0451252e2c8858d0b1e252a617c363081d308606b808296c70adc68c4b5d98422d8c0678b5c9843032c0638c2083f307e410945d584fa1752613d0bd1d612efe258889e8c0b245c452860512e92dde01e803b006e2dda5dac0eb01d2318a5b3c48723a92d46018803305152d0625883611c052b6e2708557083d18be6bd8e15051e3112104d13503b10436104862f0219206e1eb881a8fe70a043f940b9817602e401580791e6519fe1c28ada88e711cc33f85c2967301dc1644173851205cc1724b3384060af41564b238b2209fc8e0916b0e0a170a2fcc29f04190c5618a832e81eb10dc07a8112868b146c29a85e90a8d010e12380431e0e0d1485040078012001c00280030bf2425a157c133055d2c86065918e8d17464c1c9868a963f03b40ac44e5894e160c2bb42218b92175c2ec86c909c902be01c8135019a17ea008c23300221884057800b001a088258dc14d232d2c661f78b17837a049a58ac24b055923662c185a28b9340dc2e4471d86d6377a387c3ed08bd17262e4871d16291726266870f11b217242e3871d1eb61a1c2ec84e70a4a4b2c2c08fab21c619542d0858786e6161a46cc01f0e1d0b462b182d08e1f1c743878f670bae17642a984dd0a5e16fc46c4b15a49e1762589c2f108952c2e28d85f120652c2608882b095eb024c055466d848e1322148c57f040a3584148922d0cd91ff628c854a8fa716bc936437f86fe0c721cac037007600f401c8c3116be0e9c61740658ffa0e543fc803b0bea019422283c90a3a195c8798af509f642e41d580a91e5e488c6cb8d8b098a35a2032c0650fa52bd62fa84450792195c87990b90496486a576c24d05911fb61e78fea8e2b174c38b8ee30bfa17042ac8714872b1fb42fa843d006e00e45ca8c5b03423942032c51300ca0e523fec4ed0ff92b962c285a08e8b3c9c8e646a9857a16a21cac037007a0e52032c6a900c905860a281bb0e89006600c816082d300640b44ae380324b52570c0191eed2b6e00c920295a700648c44ad180323efa567c0191fcd2b3600c91ba9597006480244b9803212e22e7c0190b9d0d1e00c8346865300641944ac38032477a55fc0191e012ad600c90e69567006487e4aaf80324812554c019237d2a8600c9104953f00647744a938032475a548c01923790a1600c82849507006487f4a7780323ea2533c0191bc1295e00c8ddc94a300647c74a47803230da521c01921f105ae00c816a946b) (q (ReplayFast.packedGroup 6 0x1d142c191cd006247641488edf005e3cd40d081a5082610547ed8f2d09922ddc1a58b9f04763a4c5ca8ec11ab2364c0638b1d1681079611081650522104c0f28cb919da15b484882ea83cb088416b8e1b063a0a441108413082a05940d580dd04ee092c1178c0b05da3f6c2dc9135074a3afc1f783ed18523abc5aa81e50ac2194465b431d84420b5c16a82ed02ca0a442dc84051626069c28e871320663b7c7838201063a3c842bc839b0b821c1476783f19ece23a21cdc893128a18044cf431d84de104c2ae81db063a0fc41cd839f0a124b0c292893722ce240a1d2c0dd07a214f41d2455d99da15ac63b431d98fe076c14ec05307d60fc4091831c84430a742ae84cd088221342ae87bd05e6210c4298221107a4ac4416484d982a15723dec55d052213340cf84130b0217c4676884c8abb157461f82f512a216dc1eb8c8b008a1ef261fc55d10b52f6e3e387ef0abe1ffa56dcc6311b9102620489a580d609da4cec06b00ce09da426c19305f632e214ec5eb0dde01d2148c29d05e20a4429a85eb0dde48742abc859106a20b442985571099115e22b8dda853b0a7403a8290853b49fc148c2911f960a4414e8405133a215441fc3d70d5a434c42c884d107a30fc42447bd9086216441f87bd10ad267614e885b108621644268f670e2e3b8c2fe8cab105911ce28983bd08e5259e27984fb0a950a4614e829110b60bc442988590e7b34bc42645c98d921722148c29d08261cf44a88855080a0a44426495190a6210c2af88588e7b0a7442d46e98892133214ec29d0dd211640bd8f61257e288c68b46e9853a1ba4178873d1273265c49b86d50e2e17f42e486c9133e24762e18adb0b811cf6296873d13923f8c4a085911fea0bb4483c57d121d1cf62968907138224fc2c8873d1135241e2028d2f128a0bb4300c5c90c021b5438c8fa50cde164429688ab1a5e3d3c2378563122a0f041df82bf22ce41dc15d8bdb052523a636a8f5b127122ae2c88efa91272544455891d0b220afc37f88e88dd30a744e186e905e2275a374ce0513410e7637488a485b3078416c81da853b157491b855d0a3617c47d58e23053a25b44dd89c7112616347f192530e3636e412a889c853b104c20282910a3617c47d582f3133a258c481839d11210a4628d85f11f5613342f882f308920a7448385c90c023b74238890111120a444c1490792e238a44af48938be21604266841305e6112414e89a512ce241c2ea88929c53495c7ad4e238aba305620985f1099a0bcc224829d0c09157660a855d1c351c567f1865b8cba237a2aec55d133e258c4cb855fa2fa08849548717083e17f432d455d8a5a1574697896b0e2a3d9c2a9855f205e1c5a2aec97313824aa4769855d0ac641fc4714e1b938626844eb8e05914a155c4724de79d9e3d9a6f0c2c5010534be7a78ef10b81345e77b859924a130fe2be8f7a987b3b941104c1587ae059c22c8f45257e19fc17a4b378e2e088214ec5670b06146414e915711b129ce286889e853b01142c18faf053a3fea52dc0d3063e44f45478b37142229cc7c58a5a973b47840d5474f8e9e04ec09a8c3d182a2e743128c3e99db01446764d0b96aa431a63bc0d7016e074401692cc98d7134496649ad82a23e224d4c9ad135212cc44a443187ae10c2608c36106b6396256cc053024607445004503a536112a201c5710ae615a48f3844b09fe15c42778ad9080513c62788503075d0cfe1878355067d2e9e5d3826918d51bc6378811901da3042614cc291a5e31dc6858d17051e47ba6eec0ed224d370e1eb8ef2801f032c0074c41a01a310260ec47f183936e62d7920a947b04f451e4007818e001a3e6c2ed0f99046e096811a89f304d427c45f9849a17e23c1c5730f05179622d85e48ecb00ec3b24d958072487a1a0c0c70681332e1308cca972f36541308b9698e3013c6384dad88ba177a65cc1d907de077a653cb6504c231a2641cca7197213146414b1f81162c7a53fc0cb14fd2f5e06080cd17ad30866108e1a98833f04116828305592d4e09a8c408b9b16042e64aff81922d4a3adc75b15fd303e09a812f181d365e0a9841a9b2303040638b5a830310bc0c04d8ba34a0f8260dc42708c12ef63a790c7177a306a68bcd2f18ee0adc68b472d8e76087c3964d778ad215cc2b88a068eb703343ad4c8f85ea06b258ec12f0276323a507cb1d141d35ae2d18f27054d1a3615f868c9ad303742044d5f849a3fca6aac2612345347694b8e1299db035c2044ce581ba2bd2643c8291e7d1d263a48dea853b0a747f9401182620042344c4f50d110e0e1d4802d0706321a652c427089531fe1c1809a98e3012c6524c6f89de13fc1d543b389de13fc1d94bb9a21205cc5dc49b98ae615c44dc4c2f81de491a008c2b7002130760a89186977b1d3c60e90c68e931d245f34ac195822ef2610cded060a34fa4f4c4a3094a27a260ec36106b639f2519c13514652f36027804d00922f325b0c039007a00dc5b04b71841a427c61741fd849207f25a3cb4716e1306e74b83551d0d2ef65de8c01026230725a3c0cd168d2dc65a380d101922dc25afc039007600dc5af42dd85ba15da53ad2f914ea227a5edc2390ca108ee60d823b048636424dcc10113712f262558dac83df033c025812f03de36e25d4c04b17511d3e06781e70c92192c30587910e9d) (ReplayFast.packedGroup 6 0x5ec5118a8292bb14bc1388da923e60992380c5850e0107864ae89dd13d503de0f080f703bd1c063c185a48843051486742d1a2fa10843808f3b05a11b6e36d88dc85a715ec4cd42d185a20b4a265c597043e3e0c2654bdb865620542d4466586fa19949394bcf808a2b5c2d44bb1857e1bfa5bec5c50b7e145444f47a184fe1e82357c5830b4d0f161b284db0d5e0f12594cb291a6d05d62b8817496eb0e048aa41758ae605d48f34b5980664602008c0c300212d5627984fb0a8d2d062c285a2965b15ac2d14a0394063762594ce17060a379258ec4f90b66308a589cd91017e2f1a57ac28d05e9269e04580c5134e2c7c1de916895d3034c18f8d2a95c3097404d4181945a10da07fc0ff03012b5e126820c95ab309c6ad4a039c3a35ec5018b80957b07dc8ca4a9586de3fe2545c04b00922ec2539c0e31e15288609981391811287e8d7802d234d281e0268049179d152e27a84fd0a9517de07585f723d927ce8f0802b21f5276e2db8425212214224d6c2a701e6441a4d3c0bf12ab2c7c76c906692a3031c0608b5892732f7c8418b8092430d9c1ad8e9a916322c45fa49119d7232dc1f28ea491d303b48b048b197e211b45e248939a1e351a43ac57d122d21861ad8e9490bf28846ab45d79296175a427c57b0afa244241fc99f107e238a426c51514e521162848093253d20fe4db89450dba274a329c2490ca520be7358e6508da34f207acafb01e91ef60bd89f28a2331cc6a483e51aa503d600f8511159603d44b680f50f7a34d472689cb107e276c41789a6907f38cc0ea8681192e2c8c728915b019e033472085451bc520be4588fb30e2e3b8c7c089548f7b03d442280f5105e218442f85151ffa14b44274783858e378207ace4d01ea1d3e7238d3508da390207ac5111ca203d423347398ad6168236fc3cb078e020a07ac5b702ce06bc0d6839901be157421b8381078e47f478f814b058a03d22aec5390ab9189601d86018092176611e8b408b93059c21a455d8a7e155e06f8af48a931724794451188be39321f5c53907d513de12082390466359a22bcba304d230d2218c28f04c221d2201c53923b50fae29f85088767037c621429d9d4e3b0c2628dd285230d6c1b08e7e84e709cc69080c916e909ce06680c716f908861b98dde83cb0dcc2a7410181a60d841aa8b2c8033006426681e5003211242e384130aad006608087f10202104c0f2911f09ee13bc110801904e6167c148854b21ba444a148c0d3007a129c93289ad0a8a44f45a48ae704762a24964813b011a204c701427383ca08845a5401983ca088408080d3007a104c88f85710ade129c2b483e3003209cc2cf85eb052229b45a48ae706c2090c1d9834d053a2c9c1768783009e07e479a8ad9037607449648a3902f22a243a78a9512410ece069803d00ba2954025884c853b12a41f54291803212b46ea829d052109ce0f2822115c217641f687bc8443079427b84ff0ae215cc2b784ef0ad2104c0d28193034e08842ae843107660fbc2888a068443069c0c9819f034a104c0f2911f01a613fc27784a9095610542a4844b0a06167c2f5838b0796020c1a5822f044211945068a3b165229bc5748a8b026e013c1aa83408443104c0f2911f09de13fc28185490a8a167c0d38193033e06942b885730ade15a41108403140e075c963422195b24b1a080c41303ca13dc27f85710ae615bc25384ef095215a4080855d08ae10c413983ef0442069421f8193034e144450387390e761ad439f455789ee13bc94c45119bbe3b142a542218e662b82080c55703ca15c411084a70ade15a417681f9095212b411686250b3e0404300806b00ce1b7c2888277157a09a456a4601820218942cf81e507c618041f783ed112518060808b4503c904060f285010ae608840b282eb09ee3d8c13984a9095a08b417684130ae212ac20281a5034e2b6463581011272075c3008a008c4b20fc0f2822109ee3d8c13982ed080a15243ef86018fde18043d5422183ca088431285eb12a209ca312c625107f2d2c0f2462584421ccc2a44221a4fe079425483e304420fbc1f686250b3e20fc4498055157a29545938b491ac62b9a449d12500ba034c01e801914aa2c9c5a48ae714da0d54121884d826203b47e9483f83ca09cc209911f09fe13bc25484050a060eec23786d10d9e3b8c7678f5b09ce25c2312c1e5107e2d2a2ecc1e501a615a420983e3003217646768587143e2cc45368625164d20fe0f2827317b61522110c1e50f7a2d142cf81e50ae24acc209911f09fe13bc0cf85030442151461047bd83ca15c495985491689176697281e48a93104c0f2911f09ee13fc27785690a06161c2a4456195ae0c14574455d88b210c21d9c43f15c10a461d98dd5034226e2110c019034e2b6420141e584420bc411081e5052209bc1768fe31392243c4a0857d057e37042df43f18e2e17621f5c9cb1fc625b44e489c70a4e3ff444e43a59f0a334a0f2c1e505e208820f2c405044207940b8883f082611649198f61257e288c27984fb1dee166426041e583ca155a1cdc0eb0c25079611081e50a6a3d8a0f2c291082610540f280e1181613240f184051c363bb41f8431d9d4a435c6e841e58442059414885b903ca166429d8541063a3de465c431d82ca16e416a85771e420fac7bc81da83cb088417685b903ca))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc2438227029110360858adc844f121c110843f08bd05a62b4810b0b4617ac08592f10ad2168c00584890032171c069831f09fe15c42778193081a05a40d38193044d10362b992650562140417582f4844f4af42b7846703aa075c6bb41698872140a0a4c56f08364af40a38d76821f133c8af410b8016042c24383730032365a085c00b0207167c97540a5a5ba24a2005d2e1001602940c5810b15f50296085810f035e042c052800b226e052c1508f35022605240738103149a2c9450d805d16762a945a48a55164e1d0431c9160821f042c696800a8217002c05281a5034644dc6d385450565029600580a503162bec005818d014b002c052810b224206bc1508f351436034c5448b3114da4954505410b8016042c0d291408217369c2f88af9014a002c0d2857301a60c7c27f84ef075e15c42b48a85021e112c3f891e7140218540e9901e814b042c0528a8882172ae4005913715f2034c01e84a7011a02948908b3b154a2d2409e823d0962204c86340a58346002e0858a89021602940058a3702d206cc51f800b014a042c51b8169081a05240818b25148105a62668a69011a05a417a80d3007a12a4256828d058e443c51a880f029229140818b250c0e18a459d8a39233e2952085c227021615140054227844e02940c880d3063e129c51f8a74844f042c2f8822685672b1c06984a713fe2a6443f8b00844f042c005854515f2002c0528193147e0644563808d044e12b4255844b0dc605aa113c38b01a627fc54c86991601042e69980a5814a06b40528b4b0016151454480a5095a17e404680d3063e129c59d8a3914da2d241af80eb103e4b243fa9268814b029400f80a50ad2171c2d040a580162be405281a90746112c15985730ad215c48f38da70bd6042c02e808d239e284c53c410b8a0215cc17480d3063e15c42b784a7095212b42b4810b049a2dc4146910f05f61ac45888ab1161a299451884d7009a3652085ca3701a600f48398a99142e180458040a580160acc0d3800b146e2be406985711b4e1bf4113838b200202945438a5d151e27d41af918f14a6172a052c38b014a28ec5378a81141902961c585010ae612a4256846505d60bd4146829f221e203c54b80d3007a293459286071f3a042c052834114c1042e4fb89ef140a042c5084227834e15c42b985690896479c2f582268dfb023453c80c913e9089e069803d095212b411382f5053e443c17d8a9b16222ac402685d8844f089c371c06d00ce0f422eec46105ee117a232c5dd08be119456c8148844f14042b982eb0bba089c0ea8300844f15bc0a48d7703ae119a005caf91572002c89086e31a56034c3f8822701ce292c59d46e39802002e3718af900162d0c59e84272282034c18f84ff09de29ea005c6e30dfa064400546fd83261b8e4fc914113f22d0c59e92f1049e2be4069831f09fe13bc2e38503083a069c51386e30bd61bf4514c1d505f91b8e17686e2944f499496e880f157228dc069803d00ba291452d86070c7e289c17a828d0bb22a8c5148d9514bd289e02e926501a600f416585d902b6297a4fcca2b25e22ae451b80d3007a49940d38ab7144e4b744fc880f1ee534d60ea90ec8cf719ec3f54d3383262c0a696c1a115f52d761508022965f037c0554b25964a034a57cc5f51b4d2a1679a86159436034c18f8a7d25de27fc30a8a6280172ae40698af915ee27fc0058a2e9497387c51c4a4180ba2c045178a99149608f43284a2b81a62be4517912f14c5286e50d8a40944f2ae40698a87150a28ac5134ab981a60d741af8b2e82d30bb40b4806b00d20b2251bca3722912ade069808d16ba2a1c5428a2b801627d24fcc0d313f22ae455b800b145534ae0698b3b166228e40058a0a9427030c5094a7b8b8e140a520ca8702662902522c04d0096291240fc81f226529265248a7b02622902524c12f0276292268bc1d5024d19c631c86709a1f39a42368e6e99db11946e1846699a70dac0bcc3a302f12c961aa835f164932e67a08fd1041a00cc1954cab8a3a4842645d22116e929c61b2836314e12ee61fe85a082ef2ee40bb8034825308dc09447658e9237ac6dd8d851ce632745f38e6b01861d9263bc0b705b131ae20890308b9b16042e680190b490b8e97a82e298c7385464882b71b6100460088e20984b0d641af8e8297f3090c11e8d7280232fe47058cb30022373a5a9cc2502762d4a612cd2d026e3092564c51d073e2b247974c279c2a309c6ec4c099b6237641348bde94b3302472445b38a3a259c1d744f989f216ca3c9c36706c2350a357c7931daa29648ab86ae87fb15ac1fe4c0181a628e4536912f16752c766a982af18e516ce2d98b1d0266300261fcc63187e3aac1b08e8498c70d8c6314c2d807200ec6164c6386ba0d947454c439886381c1198dcc988708dc1208d9c987f0d7c1b38e86986b105420980829757012c0248baa985316447d38f5c983f30a460f81391a6530a609e8135188d309e5ef8c91002236c2611c2f70bc12ce603c8b38980f04e460349138dba244a60ac2fb1cf13026721846d1a6d249e36e8926874b0e9492e4bf58a32151a521c17b148527ae47589e1043e254a3e9c4a50a561f4a4a4c58f13d5239e4738f5f12912fc6295901c950709c4129826493d714bc13d901b247d277628a901687630f2428e83b09337) (q (ReplayFast.packedGroup 6 0x436487d423b82ca3c1c20c8417082216ac426843103b647fc01787cd232a08ea218c84d1e0e16ac8488b7b21b2092c11dc84f0b7e1c1476785d7047617cc218423b8476263a2b2cddb0bb10c0e19c8d2881ef111c23a8ddb0bea155417d8419082203dc1814555888e121c19ec5f50a9d03de07b926701ae0cf48ff450f9f022242265c9bf136224fc4cb86db12d5111e15985ef15ca0acc2f78ddb08ee16a430a854e8567111c15989d70566111c42c82b3088e251421e84cb0b0a27042fa899f115641bc7e189b689970acc2238945087a24542c889c1133e22ac92983d320de1c644db8fa508a648ac15d42b3888e0acc17d85f515ca0bd471c42d392a6268c47589e109962762159c2b3087a11144e1861b12fe24fc44d899711ba16441bc87870aaa3b5a159c5f5088a0acc16983cf079a1804380884f0a1e2334498888925462402287cf5111a61e1c49b42d3856617342fa84451a2a143c2e585651e860b4a159c5cd087a111c4f18445056510c6218888f132625ec468837d251a3baa287cbf50a9e13f482985a921b22ce430042b3886217d44c489a106f618ec1e783cd0c02274428782b30e1918ee1bd85f51a2a17cc8ce839c8c033ebc022832b0b5200cc3c18ad686070c0c73c45cd8b9a17d42ecc3011cf10f6e3bf911107b517362e684770bea10f42ec8301102e180230dc5150a26223230ad1e31fb5180649f88dd201e26fa2f9c82113a1173623b85f50b9a17662d084c90b0a153c2d491e32315173621e844713c61114424837b0a261cf41cec8e5128e0e744ea45cb92fa226495b88da8b8f0bb43d443db87b60dac6cc8ecd0efd108650c84c68017002c2104577801633922b9c00b13b5155e005855687d7002c1f545718016441a2b7c00b135915a600588448abb002c2ae43b380160eca2b0c00b1ad5142600590ce82c3002c0b045038016206a280c00b0e8913fe005876889e7002c77b44ef801649e226bc00b1e25133e0058f78898f002c35644c1801643a2049c00b012512b600590a4854b002c15242a780160a9a255c00b21990fde00583f681f7002c07d40b3801602ca254c00b1e4d129e0058f208913002c2844465801615da218c5150a26223a206c51d21c50e9627a84fd0a8d0e360168033070a1c2216ec00b0b6a0b721a6c36715890b0e591906c82ef44240bb41818302219a159c9d1114a4a34472423b8a2616ac4f489e113be247c45688eb13d608143b185c50a56094c6b2838d1ea5089e0698d7a8397002c14091070f5106162b685a48303214442e883910821b74432408d86ba02320bac52f074905ae0c08f6882c7058c2e64169813a2c4a053c131014d058e2f98c6a8293125486e411d80923152087c13d02c5042e27984c0820700e46a840d38076176205ec3590d99029e11a82c2814b0d6435c408d8726032c30d919280bb03941b98a508017002c02e8afa8017029400c805d011a01b4005822908fe2d1202ec0a5011a015c02a8053001615cc25384a9033201742cf819f1e2e1b6426387950f321e2c54e80bd1049017602e8b02814b0294053808c814b029497040a780a6015c0e5867a814b002c0cf81990ae6023403584ad094e083c0348f10811b040c053856901a602342a28586811b02340058199014a12b42b98f17094e067410982b281a74b84046c00b014e123c0528a73030e06640ce808d15f9029e08180a50016029c0a885690916061c0cc819d15d2034c7c4808d02ea007c005848b0895034e005819d033215cc25384ad02923c5c10980d2814f029c97040d38ae63c5c57480d3063e2b1c5178a9913fe4bbc2188ade814f029c081c0a515f5029e005814f014a15a46d38491030e06640ce8ae9014e3e2404681750203007c22540a7801606740528a3f0565029600580a502a2006405384950239029e0528019001605442b480a70b46125c0cd819f030a065c78181f1168a02362b7808c814f040c052c00b01a60c7c2b480a50b4e369c534819b033e2d249648545094e4b8c44f40a5a5e2002c0cf80d3063e31bc93284a703362d245988a0b25920e4c4c1408d838206f46bb405d833e002e2b9808d021605a4113808d021605a4005802300aa014c2b984a724ca0ac4263878b0f2a218c580400b811a2bec005818d0a0202342b982e9020202342f587be8017042c080854502160234069831f001631bc549400b80ba05a4085808d0016034c18f84ff09de0ebc93280a703220d345318a7d145e2b7c54c8b0115ee2fe4052810e80bb023400f823b0896042c00585730ad215c425684ab02d6479c88d80a5011a2b8c08080d3063e44f40b485eb00ba28a4578405da4ca131c069803d00ba292496e880f1ee229f45178a630c5a23c211dc5f50201089e93282ac814f029c0c889b882d3002c04681498b3e2c0a085c00b020202342cf907482032c0c046c4a90956002c00c9183029204040b485450b3e02340d080a524ca042c0c580d315122cc4573823b141629b409d83930681023608584a90956002c00c918302d2029493280d3007a05242cf8a89154a2d4c5a4808d0bb105a600581490b3e042c88941499696042e0d2810a8033104400c410b8ad2042c0b4863b001605a42438019029242ec55341498292069c08580d3063e129c2b08a74829310340058169090e00642f581a70326) (ReplayFast.packedGroup 6 0x323405680ed043a022c06080791fd2375c2a38b1f02ae095c2ec866304d60adc11a847d0de61a1c36492731279176612b8ee31e7a1bcc4794547a16a349c09780790c82190c31f86370c8e37742a381e71b4a3ccc7e0802f1ae2473485584071c11159603e827f0a8e3cfc414925c88bb42d469383b1191a03b4097821d0886022c060804914d6419c68c895507aa188430f861d0b2e18dc31f864502ae079c2b2868d04fe375c2a382c11b4a09647e08d70815b055405690b50762076c64680ed1a4e37bc04583e308ba377431a863f02ae0b2c17d421d843a32341d8ce1103aa37ba10ecc3b01d642d4693808b01820ec431086410162055c10e86350c5245d210ec44304ae14c485a80eb1a4e04d401c808b018201246ee807d04fe1a34478862d002e3cfc88c8662802f0f8c10c821d1ee2005c1a98337061a173e1a48df884b30f8c32684190076096430582cf080e1a0c70486b316360f9c1aa8df28b9b0a846f445b1828a462a2a3c2b700f9110e85a8d270f66110c2a38de88acb052c03c82c8888718841d8c62b216a349c8ba8c3a8647052c576407d825e41aa03cc079083242ec00c8de880f31aa403e80790102375c4c8824d1b4a384c85a8d27076215942d88e010b9a37e4221838b1c1e0e9c6f98d1d061e0c8c34b869f22de44d45b144439c0215941268d7100f2020403e89911b4a383c117819119b2110c09a81a31875110e067803b009a17ec30e9171088517366eb83b10aca09346b8803b00f2020403e89911b4a013485a8d270b623804067822f0b9a1064863846d1c2238241f68d968b9b04bc09e8135191a382461d80ef17d916c61d88081083205e470745659c2610641b283611c0230c46f943b19bae42d46938079010201f44c88da5009a384c5bf8def0aca38440ea81cf191a33642d8836706c20d6c1d845b1845e01e404084191f160d04700838b07a11596693812f191a07547084547834a383a25ac13d24b110667078419096742cc6934445834a37a2221d07317b110660f18419191a014c2218e01090e111a221c3bb0a9d106670784191c0211dc70844198832383c0d18b7f083242d469380cf025e11ac0f386450c8e18cc7ce84432326028c6f9838b233637e47088e0f031a11d466c88e91c11110e7078089031a336220cd0b51a4e11ac61d80e9019e3caa208c081045e0d24186806287b708f411b8d711f8236921aec36306ae0d741d8ce091bf237cc1f68fee873b0d7c1ac8df31bf20c44847432f825e04d4646901f18750c7e67d8cf5090233f2169c51b0bd21622159c5190bea1c4a095c4110bea0b4c20885f51f8615ac095925f063e0acc250431f863e114c2fa925f08ee0c0473a431f882217d47e1856b025613aa169c5a91b1a10442fa85a9029e153c1e683cf0906264426481ed07b5066e289884f0b7d01ce03986570bea0f245aa844507623dbc0cd856508fe07b41808e34831f037433440738cae17d41e48b55088a0ec406e89a50cae0f2422285f50942106420b8b55076214741d580dd0e52092c84c832f006600c45288b2d045e302c208849d081a3cbc18f85470a4a3dbc032844308d647fc0c78ab300e616146b44073a26a044c56084b513c62f3416985cd0b9e26a40398b351a150b4e426884f0b62245c15f827b05a60e7444b89ab096626ba1cec37d0739173e15f85cd923224ac45e8927121112d621d85cd1106255c46291b70dae12d22e6c84d109e251c2d8c94b1fe910ee47c88f511f61ad447b418f849611a4180843b0312063c5a78c630c5e20ea2b2c5a91b1a128208ec0870092031c01b811d218d148e5e882b7176d13ae223849a86f716ac4ee42658a2a3f5c32f826486f3014c683426d89ca160c25f91f9054a357a133c26713960de44b685e105ee2152133c26d13922274133890711be14bc91384eb0b1e26ca136c8df04ce250429785910ba61c647d2890f13da1732133c85511be14bc1bc896d1fc61fc42c2828102ca0bb486c894104a222742c885d30e361c5c1128f370d86287413689b30b6226ec1ea856504ce2724291837a84cf09c495b82668b630de44b688df0a5e25042c885d30e2e17f444e87f10b9e1b944e4456586f225b4140858510aa05943f882ed11be25042c88a1d136614bc2e987170d8649ca275c8df10aa0de44b689411ebe1c5c2fe81650fe22abc7f189070b7d0dee78d898086f321541bc89cb1fc61fc49438941137612e44e2899911be128c1be85310ac90de638a8379121e22dc4e443798bde16c47f185d906f2146c4e5889d21be09547c292771616271c25285271eb21104275898106f626ea2f7cfe30bde272c2f8865b139117be1bc85d984fa3f8c4e490af0e0a3bfc92e88de86f309f42d88fe30bce3d6446f89991302497412b83790d0a47ac2e6cb0b138d172e8bc843f19d915962d885fe8aab0f5c33f8f44807f19dc4af88b7120225f42c7803f1199137615f857d22ce0c1c26e8fff0d1d10c642587d712f2233c6ed845b1316178425c82f7126626344b0825706fa16bc79e8685251a222a20fc7110d261c34112826516660c1a19dcfc7083d08ee3f28dee818b03141db833a811b021c04640f781ee13245e985f5088e121c208854f0cda2d6479940f7888e11d46ed84870bea03dc222843d0aaa159411d8faf008a2fd48e184fd0066))) (q (ReplayFast.packedGroup 6 0x19bc7d29077052635e4086c23903e6043202ac04700ae1dc43958021843e009c010853d008e1744013805700aa0144299853905f6398c6df8e7b047613143c040218042087c02382510f9e1e8c3b58f5f0e2e08fc3a5425184a2164413f907f16461e12128c7bb0ece157c32e87af0a26135c3d24021843e0084012825e847f17f4372421f811a3f7410f806709fa011c013805700aa01b41e890d109aa1dcc3d587fb0fbe1b743f5421f808e023417685d100ae2f4c19d87170d8641443ef83d3066e3b4c408415585fe39c2046c73302ca1f1c0b38155043e064c00f808d008d087e02384cd011b02343408810811b0b443ff4047900217ac02388012506113492f8027079213b429b873f0e621cec39b87270e4a1cbc39a85ab0a52129412985170cc9011e013806700da20042da808d07a214d428e843f072e11241cf848904a23ebc10f86ef0e6e14dc7d780470b5e1ffc3fd87df0fee1714294837d0a1a3d4a10fc5350bbe178429b84610bba1f7c10f87ef0fd61fec3fb87c70f560f542c987a0843f14dc411805700aa1bbc404833900d23712046c537011a087c02b8055063a201210fc5370dde015c02a831d0e7502361f192bd00fb015c029891080d31e14411821f0f75009e01385e100d20a743f44069804e0cbc028802300ae39a41db8e62808f128c25288188077094c3e94027853a00ec4008027068a1f9a013c32f053a200429a806700d6009c28e82770a99009e197829d0076200429a8bf5004e1f743ed874d0a36162433b85810f1a17543e0402780d2019c036806b16da009c1968025041e0cbc023875300ce01ac13b8b92808f01440118057076e0ef44f8808d1d0500ee01d832f0e620e7402b8bd30e5a1c9a01dc05717a60cbc01d85351bb61bbc22d82f717ea011c3d387c30ede46d43f04047873a011c4b892c10f45011e03e84a30a1a1714023870d0f5e1f243b3407d80d2019c035806d1006202c11f877c808f09fc28685c50af646d47f6870b0e0a1ddc3bc82cd0f0100ee14e87e9065e0e7402880572586070c6a68b21039e2f4c4138723008e014c3c4821b043e0d746548e9919e604bc03e915b007618e21aec05717a6209c028802300aa0edc1ae8eb2873b0144011805700aa37141db8dc886bb0edc2628dc8853b0cbc02b805500a22f4c1ae92c3053a1f8a1aec32f073a3d643ff85d106b90e762e8832f073a0ec43ff801f0b021334220845f077f00642d043b1873a13b43ff439d80ae2f4c19d87170bfa009c03685c506563ebc3fb432f865e17ac1aec05717a60cde40083370e2e0cee7ad8f670fc50cde2fe86e50ea50cbe2f887fe8593015c02a84d2856f075427f42a98bce40f2147c3d70b6e1392135c541091109962c28a6708c909667e48de70e09095e28c8712847f0df41ea927306761b2c2ac8c7c846b474c17e421d9a1e35020c5c1ad0362036e06d81f0823709c41298264814f0db423a90a880472f94011819f17f5008e5f2802317ba2f1c08d80a716ba2e8a053c053176e04bc01c802317ba015c5f7805517a2014c5db806900d60b2414683ad014e18b20b4c38b144904c6320815a823703344ce8002814f04a45ff402380aa014c5db8523014e008c098811b174504c611a8b5b006e015c5f7823f02d204c41ad8bfe8263029c02a805317a22edc098821d01da2eec0c58be4847f06645fd423583422f92053c0a700470a34012806b00462e8c147820d1795029e0298bb700aa2f4411f82350cfa029a11ac05717de2fcc1ab805500a6148c3908bb717fa0f945fb8bd1046a04c415a87911ee22f1c23f87b107821e9a11fc05717de014c5db83e517ee01b403483e3155a2ff208dd04b0235087611a82b70a8502c602780d2815b013466140039c1e000c259407981b64852001cde90006198466c403b877e3dc200bcc570c2d000e00b80791c1e11147088c3b01d63cac8ba86270c3a18f40568e0100760874001835d016228ca10ec01708320872058c3db1c2500ee01d8e0907c60fbc8448c8c815b00ec00b83bb08de3e5c3688bd90d863b8c04580b10f66055c0ac8ed30ac6497201dcde9007602b210ed18d02b102b65bf866119b2022470880170832383c0d28c3b01d602b42368e0122ea189c31886330c7a1afc0ac841d043a0f8c230421d9c22005c197840b02320e7464640ad987603ac0638f2a80f3031c0608b7f21022f62037c0d90e3a147403740179c22005c5ec81d71bdd00ee0d38e0e802f005c66c86611bd1005e05685850762323407690b51a4e04bc0aa8def043a110c04580c1009201e420c823f0c82190c31b86231bba01f405883e304ae375c0a582a3054235c401d80171b4a432411585a105f63f3c20d425787c642d403c82bd056e36bc6d282a91e6635c401990ab06a60cdc2e7423f815a0a3485a83b1191a03b4693812f043a022c0608049163e055c13581e7047e29ac8338d190b2e0f54310827f0b9a375c6d782c1055209646b8423f87623234076808b02ae02b410e823f0b9a375a11fc4430a6202b414683b1191a03b485a821d057a36bc154823f08fa095c15b8c871e7909ae22183b1191a03b4045815704ae02b485a8d27025e087406080490c8a192c30e86330162377403e853104fe15942cb85311bae19e41518017007635c2056c44308ba14c485a8d270762) (q (ReplayFast.packedGroup 6 0x345c71c44b782521c1c71f4129896e45b467184d5189a34ec09a8039028e043c0a081e70c8a192c30e91731c8a395c8b88791025209045f2822f1b6e37a48508b7a89ab043c61744b7821e30bc72583591a76013c0878141083e114e69a8e38883f0d7c7258c4d007234ec1dac13d218d043e08783ef0b51043e1da810f19c604960c88e50821f043c0928c4d07de392c1fc8e3f06b20f8c0758fb0821f2c1c08784ff0b0a0ed40928c4d07de392c1fc8e3f06b2013c69d81411c4e39441d181911cae338c075841f00060904934441f9cae31344f9841f1b05043e1da83ef1c960fe471f83591a760f8c0a08453021e39447138fe502f10ed61d6812509a9050606380c1170e473c5f24125828203bc09283ad83aa38e2188c3630622423c722437586ce395a1b4c0ed0096033c1da41179a76386409d80390c0e18a42fd8633028e326c07483ad193634ec70c813b057e045a1afce190486395a191c04f061f3fbc71f40098012395a021c1991ca1002634d86231c8a2e1c065806b0012360c18780431c9631348ae8c9b01de060c6718089064638f41b48e3f22e22f940dc8fde864718648c94009970e3914035835f00120a8c191435f8c3239145c380cb00d60dd41b88e3d07260d7a1bace3f160e01ac1ba850d189a1ce42b084b70eb914367258e45170e032c01b8139025236dc728850d030e338a286c62322e24a545f2435fa31e338c193c1871ca1002634d80cb189a0d4c1b683691c9638f409c8393064e1d1c257800922a23c6411b8db680871a6c065806b06a603841878e4b027245743a087611936013471f80431b6d0c3e1a9836d06e238fc71e830f07264802188c35906be38fc1888e3c89d729fc849406d849601b2272c373092a08a2270c241019a194226ed16121820f9419f44d5828a3b2c0d444d386e64272123c24700d9132e3448c7e897712cc4e84025804a154c7bd44b987ae43ac1ff845909fd05de0bd815c82e705cc0bb44818902275a259c4af0c0a245c452867713ae3b9c3868225236e2392240c6770c0911e62c88bb088ab09c4452443188f211d4223441f847a28ca179c14321b5098e0b3846082c7058c2f582f3130a24c446681630a6a25dc13184311b5a2122131c2630dc2180c5f8888882c70bcc466898902c6107c4c2434585da0d1220fc52b0b1a261c2e987170bfa1b944444163919a262417989850b1a17c428d841f12fa058c15e86ff1111107e1f1803e85ef1614140808321b10bce179898905ee4a0c42442f785e626246ed85eb1616261c5e9919b1f5e260c17b895f07da2404286917f11990fb65e985850b42168c1f690bb1e060b1c56842f785e6262494985e085e7132410b89310b2222242ed88cc82370bcc08d841f1385046e17989c1023625ac19d89bd0af60bdc44d441f9382226c08d8adb12d50bce08d896b08aa270c20f82f3121a226c86f8f850e3e3d6c58589be88ab1154429441f8966226c08d896b0a2a107c24089c28967007c4e0441f803e270419d89bd0af6046c4b582f7a3ee24fa08dc2f7003e226c4e0811b11ba09c4140851504a60bdc20f86e48237243425989c10afa046c46e44b38406081402289bc85ef237417b89c30a5e0bb4486889b04e2459c49f42f78bc20bdc42944558bd21bbc22a8b0b1bb617842ee84ca88ab1bbc22a85e31fee0bdc26544818cba237223ec36306ce3a5a059c4fd09ea0364059447784fa05d2154c01f00320aa2132c4a9241d0086010826488df0084275446180421552210c0210841111e010844681ef008407b438d80420e320bbc02102ed0176010805c88bb0084380444d804230d2222c0211485110e010899a82d700840b5444180421ef220cc0212481102e010878281eb008407a440180421b7a1edc0211ad10f0601085868763008433f439d80422b4a1cbc02109750de60108ace86bb0084566434580422b2a19dc02109710ca60108328867300842c5433780422b0a197c021157d0c760108ab485ff008455742d180422aa2166c02115410b260108a9e853b0084548428580420a12149c02114ed097e0108a5684a30084528423f8042291a11dc0211459087e01087d082bb0084511410d80421c0a046c0211439020e0108a1480fb0084394406d804227f2035c0210dd901a601089fa80cf00843844035804200d202bc0210105009e2f5802680ab30146fe40539cda11b4733402785da0a042c285b5004e01467b684a70b41009e01085e105ee01cc6ed84c70e0611846ed4023825e04f4658402180aa1fac010802308a61cca011c051004e0084033802300aa11ac046805700a6100424a848719fa356459f8cb680cf124c240837880ab009c010805500a60234028806703b61cca033c021004e125424c805700a63aec65d8ea680ab120423d847700f9011e59781aa804b3bf42e940218042009c033806d0dd20f42010c2c9004a011c3dd80210f3a208c7ad87191f4a01a495a4025859200840358047004a01543cc86b50eda1e5202ac04700aa009c164808d0776019c036857d021a1edc293858d07a21e9c6978ff50f5e138421f815d21c21eb2086c0470b22137410f810d1eba149429686550fc5043615f827b0afa1c6438b866f1f4a17f483b8293057635e477385c50219087e26e82bf04f616442be85271eb61ad49138c290e32) (ReplayFast.packedGroup 6 0x34a05ac5f50fda02d205ec75b004604fc0728b65017a2dca072c75b027e050434580e4828331b405e8d1e81cb1d6c0728261194e02f468240e586b609d405080e50c2e02f4351889309b104fe5b78d031a362f04686868b04c209a413a4023973e008c09f8367076904fe5c78ca31b1237d46aa8cf080470d6c01190c6826f128c2bf827b0de904a620b85f50ace01cc2a783cf02522822093c14b083247940934129881616742804127a4a210da092c4ed091603dc23a8ddb13ae04ac039848b01ee10f44db840520de163c08d81631e361b1435983e7066a2f4c4e98303133d04665968438822f1284218849e821f049c81c81a882170bd400440678846019a081d2170a9d04066128e8d06aa3a7a072cba718d903664268ff10b85033e2db84b8818f16e40e540c580d21bea060c35908f902ce28280b28163322c65540a5889a16a203cc5ad1291018e27d810a80c316e427740438a3a0eaa00ace5f1cd632740528c4e801f06ac15081ae801300240608e55002a2f940e091c9001d005600480bf0281003e0048b8701963e5c7224009801e326c0218c4d01d204b408380151c96003c64d80631c8a0d8c0218c4d025a00e4025862d1ee20d7c0078c9b0096010c6268039025a005472580631c8a0d8c3168f7100c2394471380090006090472b4063818a38fc1b580b117ca018423580151c96003c64d8043189a03a40258b0500c634ec03c91a107420f8c2038e510c4e18b47f7834924d2334c30e86190d3638f418682c1170e46141908325010e0e4455580a1251a1a44805406380c211ac0628e3f06d60054725800f1936010c626812d0096038c1e8838b00f20f8c2038fef069238f41868411018e018a058ce550162031471f40c786be053c02b40c5802a392c0078c9b07ca01e2058c061008631340078c9b211211ac00a8e4b001e326c0218c4d01d204b41f18fef1c7a041c31686190d3602c47228e272392070491c8b87010a464a058c0d906d6469c1e8830d07161d1a030c06100f3003c64d804321123132030c0151c96003c64d8043189a03a4096804b07c60f9471f81070c5a01848a880b080c3003c64d8043189a03a409681070c621afc00a8e4b00c2103a00ac00f1936010c62680e9014611ac00a8d3b00f23caa00ac01501473954051800f1936010c626908907c6394460d81cf1c71028e0518e45080a003c64d8043189a338c0628d3b22ea42241d086270b2e187431e80c717ca04a40eb8e38818f033c8b88b1f1a52419a062c0a31c8a101406281c31c7103160078c9b00863134074812d020e189c31e908907c6338c13380c5036242045f2918d163d03160078c9b00863134074812d020e189c31e908903c606742388b870da213ac04486c3071e1bac0ac4009833a0022053c3570189028e02183730146394405381e302f206a2053ce51001e326c0218c4d01d204b469d819d170e13941f181190c6a3e740538e39037e2f940b48694814f052469d40a3864e029c1f18d3b01ca028c0928b8681470e2c0078c9b00863134074812d023218d47ce80c70d2a028c5f280852145039605383e3001e326c0218c4d01d204b408c86390c4618d47ce8d3b024a2e1c06380e504422f92072c0871556028413891d501ca37a2053ce55014e038c60e40a786e6106c6cb8e571c3234ec03c8043189a003c64d804b0486029c08b8e3d06b60c3a053ce19008631340078c9b00960d8412181168087010c05340b19fde38f2053ce55014e10c472840a79a76029c0818ce31ca2068c5c382671c96389c0078c9b160e02c41f183e51c7e0dac1a4803106320a9c2d440b18112003c64d812f1bba421431a841d1f3a1d441c58100814f395405384751ca1029e0a6800f193634ec09780a71ca206340d18ce3170e031c11181e707c6191c58d84d31f3a38f43c78e44814f394469d8079029a39540078c9b025e2c1c0c680a719c638fc09b841b1636134c1a98e3d1c8a395c0588d83021e386412183051f1637a40c78b86826f34ec0078c9b031a338c0768e55029a029c71f8405025e0f8c6ee86350c72068c7ce863f0d4a2e1c0448751228a42140ab838b0a2e107412a844b1e0a484c71e87b9067e1e3c6dc86d2821f12ac8624103831a3942060cd3b00f3031c0608b87226a2f9202dc1b9209900562458e50801f395400781bd02c2386402d8ce3002a11fc1f78b19189a04dc7bf8e3f009e45cc722835f020601e45c341038206358471e4015801e06f400a810f170e032c722848305e5005600a8b87021f043c007401582c23864725813f00b6338c0078143037a071c71f83f90622005458b803101ce31348478e4509d60e4c71e832306be18320e3c1611c32392c09f8359006e013c0e48f710c5a016c671800f037a424c626812707c6071a0e4c16106bd071e7258359009e00dc70c813f207d058600781bd160e13fc2b68e39037a058487681c725ce114411a4141970e043e0ce8e5080b70c9c007c10f08a60eb40078ce31c3234ec02d8e4b06ea043c0a08127189a06a48e782b51cae090c519400f801e3944235810f0392306a094d0810351016e71c81d50ce5003e0878453025238fc0878d3b0282386409d84b71c960c4426a81d31fde287c84081271c7a39145c3841f00b6003a26ac1291c7e12dc72583111a76043c0a082b5083e)))) (q (q (ReplayFast.packedGroup 6 0x52409f8093235e03cc17090d10ab903ce14582fd17be38c407980fd01f2288466d9263192105267a28f6116a20cba09fca7316720f440ff83d72006043e14580f301fa06a207fc8150bea0e0459c83d081e306bc0d980ff01e1029e05386a70ce1042e1be8ee70e1a1c14360837a807f007c085403b9af637641308b80803f007c154803f0076226200fc16d007e00ec45b8879021e007c17881c7110d043e01f84cd089222dc0b0810e807f22dc01f813f0b7605a4240413f807619dc15489690b02179c19d82d3136a1754485403f807600fc7e5811b187a09547e5811b059e158c26687970892058a01fc67702da25a201dc03f03a616bc1ea81d5029207bc2f4813f0b022c2c33b817f039617544968f2900761b1a0bfc677161600fc0e981d5029207bc09f857f02c622840bf888483df052414684b282ff09f40bf4149829207ba01dc51712e200ec46441ef851a05a44e841cb8946072a0eac1d30dd2058c45b8f290d963e1433b887711fe3e0447941d39f96046a01fc03f1f96073e2a4811a807f0f8c01f410781d6201c083403f8dd200fa0e5c5970afe15420e4cd311c2a0c146ec41c788ee21ba0c7c2970309062621483b08307051c2844025877a14b4012417f894a18420a4c17f02920cec4b741498bce05220bfc33b1616250c15f88e1057227320b6c5f1003e16041df4169899a11240b0c4ed003e17c47d78d8f003242ec1b88cb882930bc40044129a1b20c02089c089083a0de457a85f68223161414b846480ab0154691410f8966227a078c0f1054d0416120803701920d34555408d825a0412028c0570a9e0a0402b8051074a0ba2028c05102ca015c1d2811280a305940a48111031201440878171031a03c4140814300ae161401385350bbe178419d8eef1dea0b7434e83e11b1600cc1159195028211ac0468e411b66325c7278e3b046e07ba046c77b1a9e355c680851f0789014614085850b72014410f8585050204a40464159850205fc2c285b905d2432c283806708c9052e140814320b105260a58535050205242ef80271e1e063c17781b3086232920a4c2811e1e015c0a482e882970a04787814b031e06a20a5c2811e1e015c0948f2509fa05265fa8abc825305941804117889610c48e3411386023c9202bc05701070b1c08887a880af015c16281290b0a169a02bc129050216142dc805701060234279846507b210042dc816d0296168202bd0e50292376c1498401003e04a4140805721b6044c8e940578292376c1498401003e04a4140844300ae011422580f521b21e7c27a84fd1afe227c91a87ca80af052408b84010546058402b836f1f5e056491790d882c3038c06f81650351045e0a48ddb0526100400f81290f52045c07180f502c2110c2254161831a40aa08bc281055a1ea40a48ddb05261004094805706de16a47d7815921b6045c8e941598b72110c1078033005607dc0a5c38907d5052614982810b0a16e40a0810d08c9050622f85dd0bc104a614085850b7205040948f171e1e054c02e824d0526167c232922f1e4a0ba440e83010bbe165425385dc825316140948545078104a60a085b9050216142548465029205340a58fdd030606340b881290982055e6ed830082530dcc18d841b07d604a42d1414b850205341b9858504ba0b7c041814b09ca134c1e48b2f035d05260a683730b0a3c94884825d0842106c1e78493081248ba0a0c14906e60a040b2814b0282037c0f581a88297053417f841a829316e424a8487079243640b281af09ea13f42ab4143849e2c520a0c40b1e2d04160258039020904fe2f38f58827317d401185a8824f30e461982691741045e0c680f4822703d40b8844a8207052c8f240c38a3a0eba05ec3bb016b014c69f40238bea2b94011406586a248ea011c5f50046053c0f68073025620547ed918b15da413c2a784c9008a123c241834f242e3a3c7508cb31d6a1f2c35e40238bea045c1e783cd081618542fa811708de111c011812b016a073403281d321d901962fa806500e611ac27c8c5b0186354c6908d5718e609040748e1f1a8a02f489a8272818717d475c85f5022e0eec039846b063e03ac89780c3196a383474880cd23363e7c1f28ea281870d9c0618c891be20abc8cd83e51bed030e12080cd017a3a4a05ac023088e019406180b480cb01cc01c803d00ca45dc62940c38bea045c1e783cd088e11bc011812b08d6458c0a28d3513221d246278be71a7a33a473581390ebd02d622385f51d82111c05a8241047a08dc6b68fc11b3d02d622380e709f217d408b8073025611ac05a8bd7017a030c85384c3223a0d9c1b08e8881cf012c5d940c3888e2f5c27c846b18e20a447cd8eb8817b466c0818c71095e248470140b589f2354c5ea8d21178a0d9c0618f9a804717d42b3812b08d6052c09f8117079e0f34149840b0832264439c822f049a111c2378c2f245e13248538065024e044c8f28029004602d42348ec10a6a0ecc05e4023829617d409f8117079e0f34205811301e6039c01484190526093402280730206479422389910992019409590a7245e30bc117846b250602dc0ec82fb05d206843ad8ec100461e4c2888b1c827f01cc0ca85f5025630bc2b3819903da065c39c8d8f054e1d740188029066202d464b804b1afa393c7238b831c762f8409980e5817e) (q (ReplayFast.packedGroup 6 0xf7c91e859b0b6e09942cf881505ae0f4c2f282bd03563e34045809d226a10d42278bd307d6403401c84890ffa142c03c80ab0bae1c5c2fe85c303dd02ae06980ab1245034e22a8dfa815722cc32c89e480f305fc05587051d9e175c47240398bca149401c817f01561c2c3828ecf15d622fc4778079118d02ae80988ba80f316ac81040398bca00e40f08079110205ec0b4815f0dba058203cc2710dfe37ec0be4039941e00e403c8dfb10be22c4069824104d2049c0468c8080f3241c8f4887a807315f401c91e91102229c45780791165022e1c3842d18ed00e62be85ab09f2107427d85390a7610d442f8dfb03ae034c12088b104d217040938d11199e2aec6408dc71b961c1401c808b06d2183c8e840698b3603e42db8061000215c416a831d0016059c0348177033e0764055853b0a8215ca055c5b700c203e400081670ae20b5403482db02ee10941f5859f2516166c40a82870bf201141998c3f034e06945af831d0016067c0ec84f916720b2c20e8b47016e00b4042834917a607f45cf80f301fa02ac089cbbd09ee08f41188da281fb2e7c27c8d010bf618cc31e815b01fa3172055cb47187e2d7c27c80aa81e72e7c5a38c3f16be13e407980ab015903ce27c8d0918d203cc65e40ad977a079c27b86491aba02b46b7401f803e044a08bc01f022d078600f81e08303007c0c041fb803e10ea0f7c01f107d075600f8c8e83a7007c83741cb803e25620e3c01f129906b600f89d68347007c42c417f803e238a0bec01f13cd05ee00f88b882db007c43e416b803e112a0b4c01f1151058600f889482bf007c45a4149803e251209fc01f139d04c600f89d2825b007c4db410f803e2452083c01f114503fe00f897281f7007c4cf40f9803e0bd400040ed967220541e840c98192090401b84f9071a0b2c20e80d30126380c64184af042a0c4c100825f010a03440798cca81a303247d64061803e000403082f481832bb48c5820080c3166c060814500c103060b888350182033e2fa826680d301a4952816b05d60e141c380c5851200d2060c0c10bd6000440a8301254a0de411d85f92006011419940c18b6e167c15e80c50f6a0f5c136801f10b614bc06087d9109a09c441840c588d617ac233830106f1030600f852f206a1f6438b82710bfa170c41840ab8156310c27b846d178637fa055cf710c0e190c7ce815b19ce11b45b48cc919aa098405040a785fa280a024ce31192238b4717804917bd02460488c95025a311a048c133180d019e7178b8119b62f7c4d38c9080a70d0c067404987ca029a002c3331405000603385f50b36167c0008615012205c44b3854b0596205459c85b7083a031419b90cb05ce0adc0298005103a14cc95c8f6103ae0d3c0d18a0f173e0b2c27c804901a202ac0608a711d55034662180d102b618fc32380ed1a4a472c6ff40ed846636d2068ccd704663342055c0ab19c2182c09840ab8072312a024c4f9141e2e7c2a582e921960b2c02480d301a203b407d8f711c0618e42578aef01fa02ac07c40fd99821bc207dc039182d03b6120823719990346076815b0c8218dc35180d1042212bc26d8241046e310c8b08d9a81a70d941b3886081a3190c3208741185a02b430582411ab901265078b9f2196318456b80450092324c055c3a7228d00162a5841d09ae1ff405581a320e6451c56b808509f2283c61f80d101f603f4649804917aa0014545404989f2034c63d8c7918d2012460140fd974a317c3128c6481f713e402580f301f232f40698cbe81f3012c66e80d31826012c06984e1198d03ce025906301da057c32086430c161d041208107185503468318c3f141e13e406880f9009603ca07ccc19198a33dc677905719f103ce076815f0c821aec3058d391b0208e47038a3d1bfd034663a8c67195a30346508caf009303ac82d4005809601240028b9b175e416c5d6409384824472048c00102e2019c2a58001167217d419b82e700a60cdc08685b701f1014e0e18f0a8003019c2fa85eb0b6e166c2cf8091012612a425680fb102a16dc000853b0a8201ac24482fb035a109413380531a6100061ef802f102a259c000843705f638bc71b8e31192231141b180d10482288402580391c0612bc5778e1d087e0cca049c091102a019c2f585b70b36167c17d8e2f1c6e38c41b186151bb203441208093051615c427983dd00163244025813301e6135c3fe832d15ae089c71540f38a664ae47c68db11c5a13143fc911c812738dc7178815167200cc01580930a6602dc806834b17be36c46048e2d076e2caa049c4d70ffa02ac19682151405024603386150a95019e079816700ce14e429f881501fe166c2db8093001612242a285eb0b3e03f41ef83dd012207dc0fd908d06920bec7158e371c6232446d88cdb1c5a131407684dc812300d456b8091008a423417d8a0281fb17d440a8b3901fa03ca033c5f50a7214fc40a80ff167203cc2db848902f6110412e825b00ce03f694583d081f315bc0d440f38bea167c04985eb14e603d42db853f0a7203fc244881501e60bf407c8571084638d207cc1ff02f2043a079c01f0bd616dc29f853901fe12242a282bd04ba096c7cb8ad70602194c022817d181200d41ee857104f220cc41b882b0f8a20e2049c53f0b6e14e407f8489102a17d42f5841d0b36167c1f184f303fe) (ReplayFast.packedGroup 6 0x1c0d781030365001e6ec8d31039200240038c91011604bc02580cd001a023403f400d970200ec6bd82390019001e698800917022bcc066858503920234042803b0116001c62280ef0536167c718813d001a013c71683f72479001e066828d026a001c0064085839234c4004808d0b0a0a64042808b00fd02361208e368117167c71b83671c610216579804f1c5a0fdc005407f819a0a341518c45026a2efa006c037051a03443048c37001a193c6228207054635ea011c125088d006e03985f50012008c00d81628047067c07b401b8bea008c00d903b0e221a4c03f8d590bea389409d801b02723b041218085079e037406b8eaf172a2fec1b2811c810b01cc2fa807d049601146c992131d2612c442b407f84de078c185401b8bea3894001830500363562011c5f500e6008c2ce841700c2484c03f854f08f6055c73a407f87820f6c5c8407980ee1c147679035106901de372882c80d3014c59b401f9e06007a033c171068a0bb40ac402d805a35d2032c07f00ee105422e40618b0601cc2b38faf008a363c1b885a305663fe4152405589c61c5c2738f7d1dc1014e36185fd123901461768050808349241944039a54a0b9c17284fd04ba0a241a3401fa17609da007c5b902ca060c0ed4005825240a2000c005000216dc007801f084e108c088856f087e06a42ae85eb000a16dc007801f084615bc2cf8001087e109c08881a920e615c401c82830b6e044426382c5183e0bec7998e2f1a6238c466d8bdf181211b43af40398a7615042bb401f8002003c0c48005051a16dc2cd859f087e00e4142838d09e6002c02980cf00aa0a8414f81a709f22d7c02085eb008a0bf419880b518a2151429c83eb176a0424316838d057a02cc329875b09a22ea40c08351109a170c3888693060e13dc5ab8f71003e30445c64041800200142cd85b700720a14279800b00a6010202ac0010072014c2cd85b7050a13cc00580050082000401c80050b3e16dc0078189087e166c02980cf00aa06a4151843914b2151454a84bf0bd6029a02ac55d14b1014e176833680831d0c0ee4039801e10fc0b38193085606440b885eb0b3e16dc00082a50bea001417e804504ce02d42a292171405003e2fa80050002166c2cf85eb0072003c1a2804102ce0552020c29d005610d47a681ab073247844b3400f8b3e166c00080050bea17ac01c8345001d00e62db82a109520a9c1eb80f4801f17ac17d859b000200142db803908b2059c007800b041100e62cf859b000200142fa85eb058a0b1c2db804102220f5c01c8267105e10042ae4041858e16dc0c580f5036610bc047802100a6102c13380df0e9d003e0b3800e807316dc90680f10542044421781aa802b113c1ae40058bea00040028039058e3e245398966800b16dc0008039000a00cc0158021002a01542fa8033058e07c403d802b005e036c5398061065601040b1406187520b2418a4055800a00540008039068a0be200ac001006616dc0158021007210ac211819f21960be471a40058072000416380050922036c06a8a73033e06640c3805505f2005202ac0c7021a0cda00ac5b700020b1c2cd84ef083a019c13340058b6e000401c8055002a10dc08882a5058e07c403d8a731f12036c0da8cab008a001200ac0390002015414e859f058e07c403d8a7301aa3e2406d85b70b3613bc16283d707be0f74217803501362b841c184f506560be47de9023069200540cb8a0280ab121414e403980ca015427a8001058a0a342db859b02ce067c1ce8199033a11841a9800b00c20a141c68f0f03ee408c84a8d8d00710186032805500c236342a54061800216dc21185710382070c2cd816708c2002c162839d033e015427e859f0a8a3f340fe806080cb01542838001058a16dc2cd859f0d422de408f800b07ba059c1ce843503823634329854b078e469c2ae806505420052032c1b1054600ec3b2405580aa01942e485eb0002015403291b90b6e0d740158021072e0e04034849909f6038c1e88fcd21b20af40f1816304ce01e442685c30e0a11cc49b8eff0a1e258a03cc131061206b2034cd8d12cd01960008065085a0ec2032c001038206f40e18459036e015416285b70b3e2de41f5839d00d215d4032879f1f8213243ea8755193a39ac72f874911a901961a983dd07be32ac04d8035067201948b284c3099207d45bb8b89193a39cc0738deb1cd62bfc099809280ab000416285b70b3e062403c80550846070c0de81c10ae204441418f3300c30674604808480ab00040c480610002062403c8055236102166488bdf170238c471b81051bb101e62db80698a7609aa030c5b707d501562cd8001033e16dc0cc83d700160b14146839d033a0d4c01ccc99170a394c6248de51c86032c120808c8003000403080f900d215d411f82d70072053c0e180c1033e0d7201cc00101f20184034823f102a0f5c1ef923d05ae166c2db81670aea0f742cf8039084610a421f81a705b20fac1958faf00aa3e345e94055842a16dc1328b61187e2ce47c98b4709f22054165841d1e4640345cf80fd016e0214045805509ee17ec03c866b0c7a056c5cb80c916d5022e08980ac80f32d8461f8b4700f202b45de84f70462368203ccb4700aa232c27b80af0c1618f430b827102b602845b54039800203e40308069047e2ce40b38f9307ae))) (q (ReplayFast.packedGroup 6 0x38d401bc19f030e06640ce81ed038606ec0df816b07160b2c64c8b8517c6337c62480e90112184c34a402988d6007e0428e70803b058c133807d0a5e40d438d8f370d5636a41dc8160800f07bc03e40039d7e099c01b801f15aa001c00d8bb9024200740bc812300520b2c0b2806f00ee16a48c580ed1fb6483c264838b0e720fec02f875b19fe2e640018089231e0e6c22b401d80f602047f280a4800f006c014807700de05941338037003e2b5475f80b5071600741d1839f078e205c1a78b991f5e001c0598d5b1d76040467f8dd3129604f41a080d90432086c0e540b58052006c03b8267006e007c56a80ed0b510046008887480b3004402c4075802201d2059c011097500160088004815f004425940ad8022172a055c01103f5029e00889e88137004438740978022119a046c011128d0216008845e80fb00440d64079802226aa039c011124901ae008891680c700444e840618022229202ec01112e9012e00889a0803f007c023800f0051011e00c8008803f006c75f921902ce012c5b3805d003e011a02ed1dd0826018a025c07b1e06018c8ee4043833a067c1e38401073e01ac1268faf140500de75f819f001100c6596800d0e7100b600882fa8053004460a4023996e412462d40118bd60044377801a803f167c005c00b0a9e007c0928f031f25007e005854f16aa007c021816320ba2e42005c01f0ace16740a9800d06e6134c02e841b000611ac14982c5049209347608e931ab2002c280804b20c60d846079208803f054c1b8841b00e601849094013a176106c20083710085004600985eb0136007c1c58010803f17ac04d8f03217614d40b1827724d5004e2f58ae50136376c04b81410119004694290bb1e0609dc2a7400f8036004400f800e8023308c2fa8022801f05042dc8029006201ec04081e506da0dcc2cc8bd312ce152c0c1822b001e15d43ba808500222ca416a8c208023059401682e700262b840ce8010805b0b540cf8e70801f16e40c1816508ca0ba401680b7001e067c0084031805205040b285b91e06106c114814717d62ca461081db0b320b5405b802d08c900a62cf815300f1008e0f68165004600c46178139035601cc8ff8029173a2cbc2a7403183da008c03b816500fa1fb41e78b39006e0e94018403783560374912403183da127403981630b7200dc8e682e3006206848e18b9080fb07b4011807300ee059403e9073016e06ac01491cd027101f60f6816503b604e4039816300ee01bc03e847b0a9e092c0498045097614bc57587170bfa066c0f740a3857605b2050c17502fd027e23b817e811701bc464407780ee022a04ec43102d501e60f2841a80b324d44ad894f0df224ea023cb55023100be2c2818f08c9005600a844f0035005603c8014805746048fe4015802a492c00d4015802a0b44015802f2146498400d4015802a00be21e85f50939005600d843d002a011c0178493086648f459640478036005424d802b214601642f682fb185e0b44015843d02e248a4023405380a6046a04dd2830035025e6ed845b0035023e59c80ed011d013602690a3012e0faa04cc1670035024e264808fa446153a041cac90b6501e60f6801a809b0264851404b809a012c642407785da015a03ac1710b95006e04d81a3067601dc3868225003620b442b91b71069006e00d883c804f4ad433a85fd2025006e047801b00f201d400dc1a300360bb400485eb05da015c1338093050216e4013858501061d3c72684a708c5020e04182ed05023e248e982ed00ae06d42a5902881270d14013c1a3013a027c04982810b0a009c281811680f3068c03c8846813f068c04f809d05da002424880f6813f027c047826710860bb4004816b004e118c02b902b031a061c2e3859f14b1027e033809d9086023e047809b8346024e03c885a811f0b2c03a408d8bd600fa037cc2311ca05fc037808d011d01be033806e811f023c0bf408d80a61c5c046408f918621c437287051d9e1b52046cd2f0daa2302037c08d011e21a4046806f02fe01a4438406f82fe15f4436888104b23d9c2c8827b10d6327c037408f984621ca046c17f1846023c45f88c70afa3b9c385866f20ee080c022808c811f22ec0bf85151dce1c2c3828fa51d9e05fc2be85bd1ece023c3ac88d6811f3d9c460408d91da081445f408b874a4362042c287018901660f6805881070bb40414007800e281a03fc25312b90106290820b008101be2d587190e2e1bdc2fe84de80b3113c02c405b9eae13447f7910d097901660b381de809f163c0e3403b985e06a2003c03b017200ec7e08007226a027c0e881b9038a01640278e6119d62c3c5c58d870e0e4a546f68261225a11ac03780b4800f027c0dc8a8d009e352c89a81d100764a540038c210b6205142c2829707ee142201dc09f00b6013404f803b03a236f201dc04d1a263b1405d8da10052013404f8fdf060a36aa01bc56d0a020612011c1ed004500366c6800d092e46a2006c00d09ca167c00c80a2801b167c2a780e120a60942003c0090392001c2cf8e30800f07240038d311bb202140068b81006e033409e8e3704820d9c03f803b1c0612bc10a407f8482033401b84b50c2e0d9c09e807f01a2293c236808719b638bc71a81cd17bd0216026804b1b6216c4648407f8eae4822006c009001a123419e400d8392) (q (ReplayFast.packedGroup 6 0x409580010bea000c0078125005a39d2001c1390003001c00180090036001c000800500de0bdc00840038036000400290d302c605c403383d70b72001c001806f08b20574222816f071a13cc00683fd022a048c01a800b029216447af871b0e32089479b8fa50032028a005c001000a05c422c815d09e615e414791dd06ee001c037852f21a6058c03385ad0a26066c06c87870e1a156c4068880800b006c000800b04c6046c00280228017002c087800b0026027c003401381fe002e00d8001000e099c0098017250211640b18b230a2640ec32e870d0d56002c46040178026001c2af801d002e241200ec00700aa004e003801300d2259400bc52d00a60fc2009c01b0002001c133928108b2058c81d870d0e0a1aac767800b11fa24bc01386b70585002e29680250772101419a90ea800b01a40034001801600140b1800720761c147678f6b0016001c034800b000200140b1903b0e0a3b3c4738006801704b400281630002073c00340058002021413380050786006c28e80131cce00a40018267002e02f42cf8c210a76133c0ef81931c690026034811a800b006c0008085000a0f2c1e3800b0012106c0a3802d0129002600980050036002c0018545000202141c58009161e39dc6f68e6d1a7e0e7c1d1804d06ce090409e89511cba2e2c5f4803d0f361a52009c0050059002e0008017005a0026000801e800b0004042800905020bb402b80050a96052c0a1827701c202a400d81650076076a004c0010236001c2d6802f0e2e17f400485330992016c10b80870042043c09f8149006204da004c11b00d207ba000c0070b5a000c000801d02c6002416582cd200601d404583d307ba00ac81a8bd30e321c5c0f785fd0016004c485891311e5004e773857d11024114450400b806e240a004c003003a058c1c0843f000200e42ba83df0066004c0a8814d0036059c0ea81ab001600245848c31008100e602790f68067000c00091fc805f31647b38994803b00bc00e851320761c14767800718b200e2017c01b003a144c003806f0cce31647af893c803b000c0008007003a008c3f98fc1099207ba011c00701fe052413f80a0803b008c003801d01fd008e003801b002201ba00cc51700fd0046083810f08f20522006c59908c9002e021843f059a000c000857507ba02c4016800b001230bc04c8195041202b2005d1d923f9001e003801a801314742db8001087e0e041588b75080615a2003c08d000e01f400486e500c1002603e80090af6018c005804480131c1477f808d0012002e10180610e0a3bfc3868225011a01f428a8a831f02022a004c07d00c23e0402e87f300de0af47b2400780fa0044035827b057e001c83b8203008a018c0388060800f01ac03e866f0e16404a001c01b003201dc001800900320fb400d845902ce001c133800b02c640ec38687050d563b3c77f800d0bae01647c0805c801710fc0058ef2803300fc001800900361164011801902c5008e21f800b251d006600d806f000e0e2c01780191f5e008c01991c317b5006604380190e0900be00d800300121164264808f0b523c0c942809280333b3c81a801900c1008e0018009003611640228bcf2176083200cc2530a2616ac05386e7009500360308f5b11410026006800900920064572803e801b006c00482ed0596022c00680070236095c057807900e6042c44f400d8596022c003800905da01a481a82570e2e21342fe85bf0b8a246a003c007001a095c03e810f01f6052409f8f670a5a0afc13d8c290afe1c64844866f052a0814083401d813e043a003c00707c60122006c00d00a21614146800704ce159c02f83e300ca000c02385a5058a0024150802f07ea008c04e84010039011e023805f800e012200ec02d043900362c285a1001a168a003c01b02fe000c22c800b2516001c5e984c9066a085c00e400b8e72002c596404fa516025a024c0850005010e945801a8073236c32e8968806f3b9c44840318b22013a010c41d03a604b200bc017006e00b200bc017033e38d200bc1ed010a00e428e819f033a07a400b856b07d247f401880210a8a10041cf9157049a280a010c19f002e0fa40de83f30382012200bc1ed03d200e40de81c10332067c0ce8021002e153c2068b5501863cbc1ff800d082601b45a0824711b218bc63180aa802f0e2c0cc819f033a010c2d4809b17be31145c08e371c2a38b405f80170d2900860f48039004206f40408401169a0e7c7d785450332067c0ce805f0ada166c03d8245140502060f6802100720e7c7d78545037a07040cf819d001a026c2cc8bd300be3104613405f95e607e4501402183da07ac0de81c1006e06640cf805f001a104c226809b0b322f4c01080830101021e4278b7c81072bcc5e48b4f05563c246134081801a4234784806d184d00860f6826703c6017c20284710d9e3b3c04d819f033a00e41c581c1030e3ebc1bf84cb09e200840598f671271017e0f481eb007214740de81c10332061c0cf819d07fe1abc04180c3099613c418b80211f5e017a03dcc451922318c1d0405f9dbe2eac5ef8b81012238ac71b80e51af500e60f6816a806f06640c3819f033a07b401b901902e6017c0e081bd010a0b942b690cb059600e4116816b17520c342748213072a2f7c6228b8119b636c46bd808701d607cc93a405f833e) (ReplayFast.packedGroup 0 0x1002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23723 : (runProg 6 (evenMask 217) (s23723,get4 s23723 0) p23723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h46 h47 h64 h78 h86 h87 h91 h96 h103 h106 h116 h120 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23723 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4588 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z5994 u31 31),Z859,Z859⟩,⟨(R Z2240 u123 123),Z7038,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3337,(R Z7677 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z173 68),(R (R (R (R Z5092 u42 42) u86 86) u91 91) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z6318,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2488,(R Z7223 u46 46),Z2488,Z2488⟩,⟨Z3591,(R Z7801 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z436,(R (R Z5353 u42 42) u106 106),Z436,Z436⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z6562 u30 30) u116 116),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u117 Z2748 117),Z7398,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3866⟩,⟨⟨Z651,(R (R Z5665 u42 42) u106 106),Z651,Z651⟩,⟨(R u117 Z1905 117),(R (R Z6839 u30 30) u31 31),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7529 u30 30) u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4236 u87 87)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4702,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R Z6092 u47 47),Z938,Z938⟩,⟨(R Z2320 u46 46),Z7076,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R (R Z7727 u46 46) u47 47),Z3385,Z3385⟩⟩,⟨⟨(R Z249 u14 14),(R (R (R Z5152 u42 42) u86 86) u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1326,Z6378,Z1326,Z1326⟩,⟨Z2506,(R Z7270 u116 116),Z2506,Z2506⟩,⟨Z3644,(R (R Z7827 u46 46) u47 47),Z3644,Z3644⟩⟩,⟨⟨Z526,Z5397,Z526,Z526⟩,⟨(R Z1734 u42 42),(R Z6626 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2785 117),(R Z7430 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1963,(R Z6897 u46 46),Z1963,Z1963⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R Z7575 u47 47),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4964 u15 15) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),Z6174,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u78 Z2384 78),(R Z7124 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3445,(R (R Z7755 u30 30) u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1399 32),(R Z6440 u47 47),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2611,Z7300,Z2611,Z2611⟩,⟨Z3733,(R (R (R Z7851 u46 46) u64 64) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5466 u42 42) u91 91) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1790,(R Z6682 u116 116),Z1790,Z1790⟩,⟨(R u120 Z2900 120),(R (R Z7460 u31 31) u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨Z740,(R (R Z5766 u42 42) u106 106),Z740,Z740⟩,⟨Z2039,Z6939,Z2039,Z2039⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7605,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,Z4376⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5041 u15 15),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,Z6246,Z1088,Z1088⟩,⟨(R Z2449 u103 103),(R Z7178 u30 30),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3536,(R (R Z7779 u31 31) u47 47),Z3536,Z3536⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5271 u42 42) u87 87) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1490,(R Z6498 u31 31),Z1490,Z1490⟩,⟨(R u53 Z2724 53),(R (R Z7360 u30 30) u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3792⟩,⟨⟨(R u78 Z626 78),Z5523,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u4 Z1834 4),Z6740,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2926 57),(R Z7492 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4190 u87 87)⟩,⟨⟨Z756,Z5831,Z756,Z756⟩,⟨(R Z2131 u106 106),(R (R Z6997 u30 30) u46 46),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3259 u123 123),(R Z7647 u30 30),(R Z3259 u123 123),(R Z3259 u123 123)⟩,(R Z4532 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z887,Z6010,Z887,Z887⟩,⟨(R Z2264 u42 42),(R Z7044 u31 31),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3352,(R Z7681 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z5128 u42 42) u86 86) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),(R Z6334 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2492,(R Z7234 u46 46),Z2492,Z2492⟩,⟨Z3596,(R Z7808 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R Z464 u42 42),(R Z5371 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6570 u31 31),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u117 Z2752 117),(R Z7409 u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3875⟩,⟨⟨(R u78 Z683 78),(R (R Z5671 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1919 u103 103),(R (R Z6852 u31 31) u46 46),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2979 121),Z7547,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),Z6114,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2326,(R Z7081 u64 64),Z2326,Z2326⟩,⟨Z3413,(R (R Z7732 u64 64) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z269 78),(R Z5163 u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1331,(R Z6398 u64 64),Z1331,Z1331⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3675,(R (R Z7832 u64 64) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R Z543 u91 91),Z5411,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1744,(R Z6642 u47 47),Z1744,Z1744⟩,⟨(R u53 Z2818 53),Z7437,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4058 u15 15)⟩,⟨⟨(R u78 Z699 78),(R Z5741 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1970,Z6904,Z1970,Z1970⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),Z7580,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,(R (R (R Z4330 u42 42) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4992 u15 15) u42 42) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z6190,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u78 Z2394 78),(R (R Z7134 u30 30) u47 47),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3471,(R (R Z7760 u30 30) u47 47),Z3471,Z3471⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5225 u42 42) u87 87) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6456 u30 30),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2635,Z7314,Z2635,Z2635⟩,Z3739⟩,⟨⟨(R u68 Z583 68),(R Z5473 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1813 u103 103),(R (R Z6694 u46 46) u116 116),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z7470 u46 46),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,(R Z4134 u86 86)⟩,⟨⟨Z744,(R (R Z5772 u42 42) u106 106),Z744,Z744⟩,⟨(R u120 Z2070 120),Z6953,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3204,(R Z7622 u64 64),Z3204,Z3204⟩,Z4398⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5057 u86 86) u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,Z6270,Z1135,Z1135⟩,⟨(R Z2453 u103 103),Z7188,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3546,(R (R Z7786 u31 31) u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z389 1),(R Z5290 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1498,(R Z6522 u47 47),Z1498,Z1498⟩,⟨(R u53 Z2735 53),(R (R Z7366 u31 31) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩,⟨⟨(R u78 Z631 78),(R (R Z5542 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1848 68),Z6773,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2932 121),(R Z7500 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4198 u87 87)⟩,⟨⟨(R u78 Z785 78),Z5856,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z2216,(R (R Z7006 u31 31) u47 47),Z2216,Z2216⟩,⟨(R u120 Z3292 120),(R (R Z7651 u30 30) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩,(R Z4552 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,(R Z6022 u116 116),Z914,Z914⟩,⟨(R u124 Z2274 124),Z7053,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3359,(R (R Z7686 u47 47) u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R (R Z5138 u42 42) u86 86) u103 103) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1310 u30 30),(R Z6346 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2496,(R (R Z7248 u30 30) u31 31),Z2496,Z2496⟩,⟨Z3617,(R (R Z7813 u46 46) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z5376 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u65 Z1689 65),(R (R Z6594 u31 31) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2760 53),(R Z7419 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3879⟩,⟨⟨(R u78 Z687 78),Z5692,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1931,(R Z6868 u64 64),Z1931,Z1931⟩,⟨(R u57 Z3012 57),(R (R Z7562 u46 46) u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4919 u15 15) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z6134 u31 31),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2342,(R Z7091 u46 46),Z2342,Z2342⟩,⟨Z3420,(R (R Z7736 u30 30) u31 31),Z3420,Z3420⟩⟩,⟨⟨(R Z303 u15 15),(R Z5176 u86 86),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1338,(R Z6414 u31 31),Z1338,Z1338⟩,⟨Z2576,(R Z7286 u64 64),Z2576,Z2576⟩,⟨Z3696,(R (R Z7841 u47 47) u64 64),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5444 u42 42) u91 91) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1763 u106 106),(R Z6658 u46 46),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2822 53),(R (R Z7444 u30 30) u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4080 u15 15) u103 103)⟩,⟨⟨(R u78 Z703 78),(R (R Z5753 u42 42) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1974,Z6912,Z1974,Z1974⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7588 u30 30) u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5010 u15 15) u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z6210,Z1023,Z1023⟩,⟨Z2433,(R (R Z7142 u31 31) u47 47),Z2433,Z2433⟩,⟨Z3498,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z353 4),(R Z5257 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6470,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7330 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3759⟩,⟨⟨(R u68 Z590 68),(R Z5486 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1817 u103 103),(R (R Z6710 u64 64) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z7478 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,(R (R (R Z4150 u42 42) u86 86) u106 106)⟩,⟨⟨Z748,(R (R Z5778 u42 42) u106 106),Z748,Z748⟩,⟨(R Z2078 u103 103),(R Z6970 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3211,(R (R Z7629 u46 46) u64 64),Z3211,Z3211⟩,Z4418⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5065 u86 86) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1184 32),(R Z6284 u47 47),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7197,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3568,(R (R (R Z7791 u31 31) u46 46) u47 47),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z418 65),(R Z5312 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u78 Z1536 78),(R (R Z6534 u30 30) u31 31),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2739 117),Z7378,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3830⟩,⟨⟨(R u78 Z635 78),(R (R Z5546 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1859 68),Z6787,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2942 121),(R Z7511 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4214 u42 42) u87 87) u106 106)⟩,⟨⟨(R Z809 u96 96),Z5962,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2224,(R Z7023 u46 46),Z2224,Z2224⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z7663 u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩,(R (R Z4564 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4676,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z6066 u31 31),Z922,Z922⟩,⟨(R u124 Z2287 124),(R Z7066 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3376,(R (R Z7696 u30 30) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5148 u42 42) u86 86) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1316,(R Z6362 u30 30),Z1316,Z1316⟩,⟨Z2500,(R (R Z7254 u30 30) u47 47),Z2500,Z2500⟩,⟨Z3635,(R Z7822 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z515 u15 15),Z5388,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1700 65),(R Z6614 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7424 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3883⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1954,(R (R Z6882 u47 47) u64 64),Z1954,Z1954⟩,⟨(R u124 Z3090 124),(R Z7568 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4296⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4935 u15 15) u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z6154 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2347,(R Z7114 u46 46),Z2347,Z2347⟩,⟨Z3427,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z5192 u86 86),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R Z1363 u31 31),Z6430,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2607 u116 116),(R (R Z7290 u47 47) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3726,(R (R Z7845 u46 46) u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5459 u91 91) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1782,(R Z6670 u64 64),Z1782,Z1782⟩,⟨(R u120 Z2893 120),(R (R Z7451 u30 30) u116 116),(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R Z4100 u15 15)⟩,⟨⟨Z736,(R (R Z5760 u42 42) u106 106),Z736,Z736⟩,⟨(R Z1998 u47 47),Z6917,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7597 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5019 u15 15) u42 42) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R Z6224 u47 47),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2440,(R Z7164 u47 47),Z2440,Z2440⟩,⟨Z3528,(R Z7769 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5266 u87 87) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,(R Z6486 u116 116),Z1476,Z1476⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7342 u64 64),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3780⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5501 u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u4 Z1827 4),(R Z6728 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2918 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4167 u86 86)⟩,⟨⟨Z752,Z5795,Z752,Z752⟩,⟨(R u121 Z2123 121),(R Z6981 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7643 u30 30) u31 31),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,Z4491⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5079 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,Z6302,Z1235,Z1235⟩,⟨Z2484,Z7209,Z2484,Z2484⟩,⟨Z3577,(R (R (R Z7795 u31 31) u47 47) u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z427 65),(R Z5325 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z6550 u30 30),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u117 Z2743 117),(R Z7390 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3840⟩,⟨⟨Z640,(R Z5654 u103 103),Z640,Z640⟩,⟨(R u53 Z1874 53),(R Z6819 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2946,(R Z7521 u64 64),Z2946,Z2946⟩,(R Z4224 u87 87)⟩,⟨⟨(R u65 Z845 65),Z5978,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2233,(R (R Z7031 u46 46) u47 47),Z2233,Z2233⟩,⟨Z3321,(R Z7672 u64 64),Z3321,Z3321⟩,(R (R Z4569 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4600,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,Z5998,Z864,Z864⟩,⟨(R Z2241 u123 123),Z7039,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3339,(R Z7678 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z5100 u86 86) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z6322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2489,(R Z7224 u47 47),Z2489,Z2489⟩,⟨Z3593,(R Z7802 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z440,(R (R (R Z5363 u42 42) u103 103) u106 106),Z440,Z440⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R Z6566 u30 30) u64 64),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u117 Z2749 117),Z7404,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3868⟩,⟨⟨(R u78 Z679 78),(R (R Z5666 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u117 Z1907 117),(R (R Z6844 u30 30) u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7530 u30 30) u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z6098 u64 64),Z941,Z941⟩,⟨Z2322,Z7077,Z2322,Z2322⟩,⟨Z3386,(R (R Z7728 u46 46) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z5155 u42 42) u86 86) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1328,Z6382,Z1328,Z1328⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7273,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3645,(R (R Z7828 u46 46) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z532,Z5402,Z532,Z532⟩,⟨Z1735,Z6630,Z1735,Z1735⟩,⟨(R u117 Z2787 117),(R Z7431 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3970⟩,⟨⟨(R u78 Z696 78),(R Z5731 u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1965,(R Z6900 u64 64),Z1965,Z1965⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),(R Z7576 u116 116),(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),Z6178,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2388,(R Z7127 u64 64),Z2388,Z2388⟩,⟨Z3446,(R (R Z7756 u30 30) u47 47),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z5214 u87 87) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1418 u60 60),(R Z6442 u116 116),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2613,Z7302,Z2613,Z2613⟩,⟨Z3735,(R (R (R Z7852 u47 47) u64 64) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5467 u42 42) u91 91) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1793,(R Z6686 u64 64),Z1793,Z1793⟩,⟨(R u120 Z2901 120),Z7463,(R u120 Z2901 120),(R u120 Z2901 120)⟩,(R (R Z4124 u86 86) u87 87)⟩,⟨⟨Z741,(R (R Z5767 u42 42) u106 106),Z741,Z741⟩,⟨(R Z2053 u56 56),Z6940,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7611 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5042 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1095,(R Z6254 u30 30),Z1095,Z1095⟩,⟨Z2450,(R Z7179 u31 31),Z2450,Z2450⟩,⟨Z3538,(R (R Z7781 u31 31) u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5275 u42 42) u87 87) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1495,Z6502,Z1495,Z1495⟩,⟨(R u53 Z2725 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3795⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u4 Z1836 4),Z6742,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2928 57),Z7494,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4192 u87 87)⟩,⟨⟨Z758,Z5837,Z758,Z758⟩,⟨Z2189,(R (R Z6998 u30 30) u47 47),Z2189,Z2189⟩,⟨(R Z3260 u123 123),(R (R Z7648 u30 30) u46 46),(R Z3260 u123 123),(R Z3260 u123 123)⟩,(R Z4536 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4626,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,(R Z6014 u46 46),Z899,Z899⟩,⟨(R (R Z2266 u42 42) u60 60),Z7048,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3353,(R (R Z7682 u46 46) u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z186 1),(R Z5129 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1282 u91 91),(R Z6338 u47 47),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2493,(R Z7235 u47 47),Z2493,Z2493⟩,⟨Z3613,(R Z7810 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5373 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z6578 u31 31),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2753,(R Z7410 u64 64),Z2753,Z2753⟩,Z3876⟩,⟨⟨(R u78 Z684 78),Z5672,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1924,(R (R Z6853 u31 31) u47 47),Z1924,Z1924⟩,⟨(R u121 Z2981 121),(R Z7551 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z6118,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2328,Z7083,Z2328,Z2328⟩,⟨Z3415,(R (R Z7733 u30 30) u31 31),Z3415,Z3415⟩⟩,⟨⟨(R Z277 u86 86),(R Z5170 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1335,Z6402,Z1335,Z1335⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7280 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3684,(R Z7835 u116 116),Z3684,Z3684⟩⟩,⟨⟨(R Z544 u91 91),Z5417,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1760 u106 106),(R Z6644 u47 47),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2819 53),Z7438,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4060 u15 15)⟩,⟨⟨(R u78 Z700 78),(R Z5742 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1971,(R Z6907 u30 30),Z1971,Z1971⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7585 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R (R Z4332 u42 42) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4993 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z6194 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2395 u106 106),(R (R Z7135 u30 30) u116 116),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3472,(R (R Z7762 u30 30) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z347 4),(R Z5234 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,(R Z6458 u31 31),Z1447,Z1447⟩,⟨Z2639,(R Z7317 u47 47),Z2639,Z2639⟩,Z3741⟩,⟨⟨(R u68 Z586 68),(R Z5476 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1814 u103 103),(R (R Z6698 u46 46) u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z7471 u47 47),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,(R Z4136 u86 86)⟩,⟨⟨Z745,(R (R Z5773 u42 42) u106 106),Z745,Z745⟩,⟨(R u120 Z2072 120),(R Z6958 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3205,(R Z7623 u46 46),Z3205,Z3205⟩,Z4402⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5061 u86 86) u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1151 u31 31),Z6274,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2454,Z7189,Z2454,Z2454⟩,⟨Z3550,(R (R Z7787 u31 31) u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z392 1),(R Z5291 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1499,(R Z6524 u47 47),Z1499,Z1499⟩,⟨(R u53 Z2736 53),(R (R Z7367 u31 31) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩,⟨⟨(R u78 Z632 78),(R (R Z5543 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1851 68),(R Z6776 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2933 121),(R Z7502 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4200 u87 87)⟩,⟨⟨(R u78 Z786 78),Z5868,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z2219,(R (R Z7008 u31 31) u64 64),Z2219,Z2219⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7656 u31 31) u46 46),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩,(R (R Z4556 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4651,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z915 u86 86),Z6042,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u124 Z2276 124),Z7054,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3372,(R (R Z7687 u64 64) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z5141 u86 86) u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1311 u30 30),Z6350,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2497,(R Z7249 u30 30),Z2497,Z2497⟩,⟨Z3619,(R (R Z7814 u46 46) u64 64),Z3619,Z3619⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5377 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u65 Z1692 65),Z6602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2761 53),(R Z7420 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3880⟩,⟨⟨(R u78 Z688 78),Z5697,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1937,(R Z6873 u64 64),Z1937,Z1937⟩,⟨(R u57 Z3013 57),(R (R Z7563 u46 46) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4921 u15 15) u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),Z6138,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2344,(R Z7103 u46 46),Z2344,Z2344⟩,⟨Z3422,(R (R (R Z7737 u30 30) u31 31) u46 46),Z3422,Z3422⟩⟩,⟨⟨(R Z328 u87 87),(R Z5177 u86 86),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1339,Z6418,Z1339,Z1339⟩,⟨Z2582,(R (R Z7287 u46 46) u47 47),Z2582,Z2582⟩,⟨Z3719,(R (R Z7842 u64 64) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z555 4),(R Z5445 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1764 u106 106),(R Z6662 u47 47),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7448 u30 30),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R (R (R Z4084 u15 15) u42 42) u106 106)⟩,⟨⟨(R u78 Z704 78),(R (R Z5754 u42 42) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1975,(R Z6913 u46 46),Z1975,Z1975⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7593 u30 30) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5013 u15 15) u42 42) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z6214,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2434,(R Z7148 u46 46),Z2434,Z2434⟩,⟨Z3501,(R (R (R Z7766 u30 30) u47 47) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z5258 u42 42) u87 87) u103 103) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6474,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7333 u30 30),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3761⟩,⟨⟨(R u68 Z592 68),(R Z5487 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1818,Z6716,Z1818,Z1818⟩,⟨(R u57 Z2914 57),(R Z7479 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4152 u42 42) u86 86) u106 106)⟩,⟨⟨Z749,(R (R Z5781 u42 42) u106 106),Z749,Z749⟩,⟨Z2083,(R Z6972 u30 30),Z2083,Z2083⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7631 u47 47) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,(R (R Z4473 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5072 u86 86) u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1196 32),(R Z6286 u116 116),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7198 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3570,(R (R (R Z7792 u31 31) u46 46) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u78 Z1545 78),(R (R Z6536 u30 30) u31 31),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2740 117),(R Z7382 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3833⟩,⟨⟨Z637,(R (R Z5549 u42 42) u106 106),Z637,Z637⟩,⟨(R u68 Z1862 68),Z6788,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2943 121),(R Z7512 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R (R Z4216 u42 42) u87 87) u106 106)⟩,⟨⟨(R u1 Z814 1),Z5966,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2226,(R Z7026 u64 64),Z2226,Z2226⟩,⟨(R u124 Z3302 124),(R Z7666 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩,(R (R Z4566 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z6070,Z924,Z924⟩,⟨(R Z2290 u106 106),(R Z7067 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3380,(R (R Z7702 u31 31) u47 47),Z3380,Z3380⟩⟩,⟨⟨Z225,(R (R (R Z5149 u42 42) u86 86) u106 106),Z225,Z225⟩,⟨Z1317,(R Z6366 u31 31),Z1317,Z1317⟩,⟨Z2503,(R (R Z7256 u30 30) u64 64),Z2503,Z2503⟩,⟨Z3637,(R Z7823 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z517,Z5391,Z517,Z517⟩,⟨(R u65 Z1703 65),(R Z6618 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7427,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3884⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5711 u42 42) u103 103) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1955,Z6884,Z1955,Z1955⟩,⟨(R u124 Z3091 124),Z7571,(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4937 u15 15) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z6158 u47 47),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2376,(R Z7117 u64 64),Z2376,Z2376⟩,⟨Z3430,(R (R Z7744 u30 30) u46 46),Z3430,Z3430⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R (R Z5198 u42 42) u87 87) u106 106),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R Z1364 u31 31),(R Z6433 u46 46),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2608 u116 116),(R (R Z7291 u47 47) u64 64),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3727,(R (R Z7847 u47 47) u64 64),Z3727,Z3727⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z5463 u91 91) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1787,(R Z6674 u46 46),Z1787,Z1787⟩,⟨(R u120 Z2894 120),(R (R Z7452 u30 30) u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z4104 u15 15)⟩,⟨⟨Z737,(R (R Z5761 u42 42) u106 106),Z737,Z737⟩,⟨Z2030,(R Z6931 u64 64),Z2030,Z2030⟩,⟨Z3158,(R (R Z7601 u31 31) u46 46),Z3158,Z3158⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),(R Z6226 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2443,(R (R Z7169 u46 46) u64 64),Z2443,Z2443⟩,⟨Z3530,(R (R Z7772 u31 31) u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5268 u42 42) u87 87) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1478,(R Z6489 u64 64),Z1478,Z1478⟩,⟨(R (R Z2692 u56 56) u60 60),(R (R Z7353 u30 30) u31 31),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3786⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5502 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u4 Z1828 4),(R Z6730 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2920 57),(R (R Z7487 u47 47) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4170 u86 86)⟩,⟨⟨Z753,Z5800,Z753,Z753⟩,⟨(R u121 Z2125 121),Z6986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7644 u30 30),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩,Z4492⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5081 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),Z6306,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2485,Z7210,Z2485,Z2485⟩,⟨Z3581,(R (R (R Z7796 u31 31) u64 64) u116 116),Z3581,Z3581⟩⟩,⟨⟨(R u65 Z428 65),(R Z5326 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z6554 u30 30) u46 46),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u117 Z2744 117),(R (R Z7392 u46 46) u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3841⟩,⟨⟨Z641,(R Z5662 u103 103),Z641,Z641⟩,⟨(R u53 Z1879 53),Z6823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2951 57),(R (R Z7522 u30 30) u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4230 u87 87)⟩,⟨⟨(R u65 Z849 65),Z5982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2236 u123 123),(R (R Z7033 u46 46) u64 64),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3323,(R Z7674 u46 46),Z3323,Z3323⟩,(R (R Z4572 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4604,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z6002,Z882,Z882⟩,⟨Z2242,Z7042,Z2242,Z2242⟩,⟨Z3341,(R Z7679 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z175,(R (R (R Z5105 u42 42) u86 86) u106 106),Z175,Z175⟩,⟨(R u121 Z1271 121),Z6326,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2490,(R Z7226 u64 64),Z2490,Z2490⟩,⟨Z3594,Z7803,Z3594,Z3594⟩⟩,⟨⟨(R Z461 u14 14),(R Z5365 u103 103),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1623 32),(R (R Z6567 u30 30) u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2750 117),Z7406,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3873⟩,⟨⟨(R u78 Z681 78),(R (R Z5667 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u117 Z1914 117),(R (R Z6845 u30 30) u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7535 u31 31) u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z6100 u64 64),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2323,(R Z7078 u46 46),Z2323,Z2323⟩,⟨Z3390,(R (R Z7729 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z5156 u42 42) u86 86) u106 106),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1329,(R Z6386 u46 46),Z1329,Z1329⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7274 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3647,(R (R Z7829 u46 46) u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z540 u91 91),Z5407,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1736 u42 42),Z6634,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2806,(R Z7432 u116 116),Z2806,Z2806⟩,(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R u78 Z697 78),(R Z5732 u103 103),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1966,Z6901,Z1966,Z1966⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7577 u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4972 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),Z6182,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u78 Z2389 78),(R (R Z7128 u30 30) u31 31),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3469,(R (R Z7758 u30 30) u64 64),Z3469,Z3469⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z5220 u87 87) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u124 Z1435 124),Z6450,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2623,(R Z7305 u116 116),Z2623,Z2623⟩,Z3737⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5471 u42 42) u91 91) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1799,(R (R Z6690 u46 46) u47 47),Z1799,Z1799⟩,⟨(R u120 Z2905 120),(R Z7464 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R Z4126 u86 86)⟩,⟨⟨Z742,(R (R Z5768 u42 42) u106 106),Z742,Z742⟩,⟨(R Z2056 u56 56),(R Z6942 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7617 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,(R (R Z4382 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5049 u15 15),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1098 u30 30),(R Z6258 u31 31),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2451 u103 103),Z7180,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3540,(R (R Z7783 u31 31) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5276 u42 42) u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1496,Z6510,Z1496,Z1496⟩,⟨(R u53 Z2728 53),(R Z7363 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3799⟩,⟨⟨(R u78 Z628 78),(R Z5534 u103 103),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u4 Z1837 4),Z6749,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2929 57),Z7495,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u32 Z778 32),Z5842,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z2198,(R (R Z7000 u30 30) u64 64),Z2198,Z2198⟩,⟨(R Z3263 u123 123),(R (R Z7649 u30 30) u47 47),(R Z3263 u123 123),(R Z3263 u123 123)⟩,(R Z4546 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4628,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z911 u86 86),(R Z6018 u47 47),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2267 u60 60),(R Z7051 u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3355,(R (R Z7683 u46 46) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z202 65),(R Z5130 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,(R Z6340 u47 47),Z1288,Z1288⟩,⟨Z2494,(R Z7237 u64 64),Z2494,Z2494⟩,⟨Z3614,(R Z7811 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z5374 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1659,(R Z6582 u31 31),Z1659,Z1659⟩,⟨(R u53 Z2758 53),Z7416,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3877⟩,⟨⟨(R u78 Z685 78),Z5674,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1925,(R (R Z6854 u31 31) u116 116),Z1925,Z1925⟩,⟨(R u57 Z3010 57),(R Z7556 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4911 u15 15) u42 42) u86 86) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z6122,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2332,(R Z7085 u30 30),Z2332,Z2332⟩,⟨Z3417,(R (R Z7734 u30 30) u31 31),Z3417,Z3417⟩⟩,⟨⟨Z281,(R Z5171 u86 86),Z281,Z281⟩,⟨Z1336,Z6406,Z1336,Z1336⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7281 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,(R (R Z7838 u46 46) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z548 4),(R Z5419 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1761,(R Z6646 u116 116),Z1761,Z1761⟩,⟨(R u53 Z2820 53),(R Z7440 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4064 u15 15) u91 91)⟩,⟨⟨(R u78 Z701 78),(R Z5745 u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1972,Z6909,Z1972,Z1972⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7586 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z5002 u15 15) u42 42) u103 103) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z6202,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2430,(R (R Z7136 u30 30) u64 64),Z2430,Z2430⟩,⟨Z3491,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5248 u42 42) u87 87) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1464,Z6462,Z1464,Z1464⟩,⟨Z2658,Z7320,Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u68 Z587 68),(R Z5479 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1815,(R (R Z6704 u47 47) u116 116),Z1815,Z1815⟩,⟨(R u120 Z2909 120),(R Z7473 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R Z4144 u86 86)⟩,⟨⟨Z746,(R (R Z5774 u42 42) u106 106),Z746,Z746⟩,⟨(R u120 Z2073 120),Z6964,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3206,(R Z7625 u116 116),Z3206,Z3206⟩,Z4414⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5062 u86 86) u87 87) u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1153 u31 31),(R Z6278 u46 46),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2472,Z7190,Z2472,Z2472⟩,⟨Z3563,(R (R Z7788 u31 31) u47 47),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z398 1),(R Z5302 u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u78 Z1532 78),(R Z6526 u116 116),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2737 117),(R (R Z7368 u31 31) u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3809⟩,⟨⟨(R u78 Z633 78),(R (R Z5544 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1853 68),Z6781,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2934 121),(R Z7508 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨(R u78 Z788 78),Z5954,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z2220,(R Z7015 u64 64),Z2220,Z2220⟩,⟨(R u124 Z3296 124),(R (R Z7657 u31 31) u47 47),(R u124 Z3296 124),(R u124 Z3296 124)⟩,(R (R Z4557 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4669,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z916 u86 86),Z6054,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u124 Z2278 124),Z7057,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3373,(R (R Z7688 u30 30) u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z5146 u86 86) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1312,Z6354,Z1312,Z1312⟩,⟨Z2498,(R Z7252 u30 30),Z2498,Z2498⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩,⟨⟨Z493,(R (R Z5380 u42 42) u106 106),Z493,Z493⟩,⟨(R u65 Z1694 65),Z6606,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2762 53),(R Z7421 u116 116),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3881⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1949 u46 46),(R (R Z6880 u46 46) u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3014 57),(R (R Z7564 u47 47) u116 116),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4927 u15 15) u42 42) u87 87) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),Z6146,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2345,(R Z7106 u64 64),Z2345,Z2345⟩,⟨Z3424,(R (R (R Z7738 u30 30) u31 31) u47 47),Z3424,Z3424⟩⟩,⟨⟨(R Z329 u103 103),(R Z5185 u86 86),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1340,Z6422,Z1340,Z1340⟩,⟨Z2585,(R (R Z7288 u46 46) u116 116),Z2585,Z2585⟩,⟨Z3721,(R (R Z7843 u46 46) u47 47),Z3721,Z3721⟩⟩,⟨⟨(R u4 Z557 4),(R Z5453 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1765,(R Z6664 u47 47),Z1765,Z1765⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7449 u30 30) u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4088 u15 15)⟩,⟨⟨Z734,(R (R Z5755 u42 42) u106 106),Z734,Z734⟩,⟨Z1976,(R Z6914 u47 47),Z1976,Z1976⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7595 u30 30) u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z6218 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2437,(R Z7157 u64 64),Z2437,Z2437⟩,⟨Z3503,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5259 u87 87) u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1474,(R Z6478 u46 46),Z1474,Z1474⟩,⟨(R Z2665 u123 123),Z7337,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3762⟩,⟨⟨Z599,(R Z5492 u91 91),Z599,Z599⟩,⟨(R u4 Z1822 4),Z6719,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2916 57),(R Z7481 u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4154 u86 86)⟩,⟨⟨Z750,(R (R Z5782 u42 42) u106 106),Z750,Z750⟩,⟨(R u57 Z2095 57),Z6976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7633 u30 30),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5076 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1205 u56 56),Z6294,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2481,(R Z7200 u116 116),Z2481,Z2481⟩,⟨Z3574,(R (R (R Z7793 u31 31) u46 46) u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z422 65),(R Z5321 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6538 u30 30),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u117 Z2741 117),(R Z7384 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3835⟩,⟨⟨Z638,(R (R Z5550 u42 42) u106 106),Z638,Z638⟩,⟨(R Z1865 u116 116),(R Z6789 u46 46),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2944 121),Z7515,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4218 u87 87)⟩,⟨⟨(R u65 Z840 65),Z5970,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2228,(R Z7027 u46 46),Z2228,Z2228⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7668,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩,(R (R Z4567 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z6078,Z928,Z928⟩,⟨Z2295,Z7071,Z2295,Z2295⟩,⟨Z3382,(R Z7711 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z228,(R (R (R Z5150 u42 42) u86 86) u106 106),Z228,Z228⟩,⟨Z1319,Z6370,Z1319,Z1319⟩,⟨Z2504,(R (R Z7261 u31 31) u46 46),Z2504,Z2504⟩,⟨Z3641,(R Z7825 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R Z518 u15 15),Z5395,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1706,(R Z6620 u47 47),Z1706,Z1706⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7428,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3885⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1959,Z6890,Z1959,Z1959⟩,⟨(R u124 Z3094 124),Z7573,(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4942 u15 15) u42 42) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z6160 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u78 Z2378 78),Z7120,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3441,(R (R Z7747 u30 30) u64 64),Z3441,Z3441⟩⟩,⟨⟨Z334,(R Z5206 u87 87),Z334,Z334⟩,⟨Z1394,(R Z6434 u46 46),Z1394,Z1394⟩,⟨(R Z2609 u116 116),Z7293,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3729,(R (R (R Z7849 u46 46) u47 47) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5464 u42 42) u91 91) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1788,(R Z6678 u47 47),Z1788,Z1788⟩,⟨(R u120 Z2895 120),(R (R Z7457 u31 31) u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R Z4114 u15 15)⟩,⟨⟨Z738,(R (R Z5762 u42 42) u106 106),Z738,Z738⟩,⟨Z2032,Z6934,Z2032,Z2032⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7602 u31 31) u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5027 u15 15),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z6234,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2446,Z7173,Z2446,Z2446⟩,⟨Z3531,(R (R Z7773 u31 31) u47 47),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5269 u42 42) u87 87) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1485,(R Z6490 u64 64),Z1485,Z1485⟩,⟨(R u53 Z2721 53),(R Z7354 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3787⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5508 u91 91),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u4 Z1831 4),Z6733,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2921 57),Z7489,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4182 u86 86)⟩,⟨⟨Z754,Z5809,Z754,Z754⟩,⟨(R u121 Z2126 121),(R Z6991 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3247,(R Z7645 u30 30),Z3247,Z3247⟩,Z4508⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5086 u86 86),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R Z6310 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2486,(R Z7212 u47 47),Z2486,Z2486⟩,⟨Z3585,Z7797,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z430 65),(R Z5329 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z6558 u30 30) u47 47),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2745 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩,⟨⟨Z644,(R (R Z5663 u42 42) u106 106),Z644,Z644⟩,⟨(R u53 Z1885 53),(R Z6825 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2953 57),(R (R Z7527 u30 30) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4232 u87 87)⟩,⟨⟨(R u65 Z851 65),Z5986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2238 u123 123),(R (R Z7035 u47 47) u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3331,(R Z7675 u47 47),Z3331,Z3331⟩,(R (R Z4581 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z885,Z6006,Z885,Z885⟩,⟨Z2247,(R Z7043 u30 30),Z2247,Z2247⟩,⟨Z3351,(R Z7680 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z176 1),(R Z5106 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),Z6330,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2491,(R Z7228 u30 30),Z2491,Z2491⟩,⟨Z3595,(R Z7806 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5366 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z6568 u30 30) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u117 Z2751 117),(R Z7407 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3874⟩,⟨⟨(R u78 Z682 78),(R (R Z5670 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u117 Z1917 117),(R (R Z6847 u30 30) u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2977 121),(R (R Z7536 u31 31) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z6110,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2325,(R Z7079 u47 47),Z2325,Z2325⟩,⟨Z3412,(R (R Z7731 u47 47) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z263 78),(R Z5158 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1330,(R Z6394 u116 116),Z1330,Z1330⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7275 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3651,(R (R Z7831 u47 47) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z541,Z5410,Z541,Z541⟩,⟨(R Z1738 u42 42),(R Z6638 u46 46),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2817 53),(R Z7433 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4056 u15 15) u87 87)⟩,⟨⟨(R u78 Z698 78),(R Z5736 u103 103),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1968,Z6902,Z1968,Z1968⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z7579 u31 31),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z4978 u15 15),Z88,Z88⟩,⟨(R u68 Z1002 68),Z6186,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u78 Z2390 78),(R Z7132 u30 30),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3470,(R (R Z7759 u30 30) u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z5221 u87 87) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 Z1436 124),(R Z6454 u30 30),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2634,Z7308,Z2634,Z2634⟩,Z3738⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1805,(R (R Z6692 u46 46) u47 47),Z1805,Z1805⟩,⟨(R u120 (R Z2906 u116 116) 120),Z7469,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,(R (R Z4130 u86 86) u91 91)⟩,⟨⟨Z743,(R (R Z5769 u42 42) u106 106),Z743,Z743⟩,⟨(R u120 Z2068 120),(R Z6945 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3200,(R Z7619 u46 46),Z3200,Z3200⟩,(R (R Z4384 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5056 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),Z6262,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2452 u103 103),(R Z7186 u116 116),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3543,(R (R Z7784 u31 31) u47 47),Z3543,Z3543⟩⟩,⟨⟨Z387,(R Z5277 u87 87),Z387,Z387⟩,⟨Z1497,(R Z6518 u46 46),Z1497,Z1497⟩,⟨(R u53 Z2729 53),(R Z7365 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩,⟨⟨(R u78 Z629 78),(R Z5535 u103 103),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u4 Z1838 4),(R Z6761 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2931 121),(R Z7499 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5852,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z2210 u47 47),(R (R Z7005 u31 31) u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3291 124),(R (R Z7650 u30 30) u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩,(R Z4548 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4642,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z913 u86 86),(R Z6020 u47 47),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z7052 u64 64),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3357,(R (R Z7684 u46 46) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z206 65),(R Z5137 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1302,(R Z6342 u116 116),Z1302,Z1302⟩,⟨Z2495,(R Z7247 u64 64),Z2495,Z2495⟩,⟨Z3615,(R (R Z7812 u46 46) u47 47),Z3615,Z3615⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5375 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u1 Z1663 1),(R (R Z6592 u31 31) u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2759 53),Z7418,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3878⟩,⟨⟨(R u78 Z686 78),Z5686,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1928,Z6864,Z1928,Z1928⟩,⟨(R u57 Z3011 57),(R (R Z7561 u46 46) u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4274 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4914 u15 15) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z6130 u30 30),Z970,Z970⟩,⟨Z2334,Z7087,Z2334,Z2334⟩,⟨Z3418,(R (R Z7735 u30 30) u31 31),Z3418,Z3418⟩⟩,⟨⟨(R Z302 u15 15),(R Z5173 u86 86),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1337,(R Z6410 u30 30),Z1337,Z1337⟩,⟨Z2560,(R Z7285 u116 116),Z2560,Z2560⟩,⟨Z3694,(R (R Z7839 u46 46) u64 64),Z3694,Z3694⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5420 u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1762 u106 106),Z6654,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2821 53),(R Z7443 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4076 u15 15)⟩,⟨⟨(R u78 Z702 78),(R Z5746 u103 103),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1973,Z6911,Z1973,Z1973⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7587 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5005 u15 15) u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z6206,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2431,(R (R Z7141 u31 31) u46 46),Z2431,Z2431⟩,⟨Z3495,(R (R (R Z7764 u30 30) u46 46) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z352 4),(R Z5249 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6466,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7328 u46 46),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3758⟩,⟨⟨(R u68 Z589 68),(R Z5480 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1816 u103 103),(R (R Z6708 u47 47) u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z7475 u46 46),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,(R (R Z4146 u86 86) u103 103)⟩,⟨⟨Z747,(R (R Z5777 u42 42) u106 106),Z747,Z747⟩,⟨(R u120 Z2076 120),(R Z6968 u47 47),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3209,(R (R Z7627 u46 46) u47 47),Z3209,Z3209⟩,Z4416⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5064 u86 86) u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,(R Z6282 u47 47),Z1182,Z1182⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7191,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3566,(R (R Z7790 u31 31) u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z415 65),(R Z5306 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1533,(R Z6530 u64 64),Z1533,Z1533⟩,⟨(R u117 Z2738 117),(R Z7375 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3823⟩,⟨⟨(R u78 Z634 78),(R (R Z5545 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1857 68),Z6786,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2939 121),(R Z7510 u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4212 u87 87) u103 103)⟩,⟨⟨(R u78 Z799 78),Z5958,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z2222,(R Z7021 u64 64),Z2222,Z2222⟩,⟨(R u120 Z3298 120),(R (R Z7659 u31 31) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩,(R (R Z4560 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z6062 u30 30),Z917,Z917⟩,⟨(R u124 Z2285 124),(R Z7058 u30 30),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3375,(R (R Z7694 u30 30) u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z5147 u86 86) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1315,Z6358,Z1315,Z1315⟩,⟨Z2499,(R (R Z7253 u30 30) u46 46),Z2499,Z2499⟩,⟨Z3632,(R Z7821 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5381 u42 42) u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1698 65),Z6610,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2763 53),(R Z7422 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3882⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1952,(R (R Z6881 u47 47) u116 116),Z1952,Z1952⟩,⟨(R u57 Z3015 57),(R (R Z7566 u64 64) u116 116),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4294⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4931 u15 15) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),Z6150,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2346,(R Z7108 u30 30),Z2346,Z2346⟩,⟨Z3425,(R (R (R Z7739 u30 30) u31 31) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z5186 u86 86),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1349,Z6426,Z1349,Z1349⟩,⟨Z2606,(R (R Z7289 u46 46) u64 64),Z2606,Z2606⟩,⟨Z3725,(R (R Z7844 u46 46) u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z5454 u42 42) u91 91) u103 103) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1770,(R Z6666 u116 116),Z1770,Z1770⟩,⟨(R u117 Z2843 117),(R (R Z7450 u30 30) u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4092 u15 15)⟩,⟨⟨Z735,(R (R Z5759 u42 42) u106 106),Z735,Z735⟩,⟨Z1984,(R Z6916 u64 64),Z1984,Z1984⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7596 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5015 u15 15) u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z6222 u47 47),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2439,(R Z7160 u47 47),Z2439,Z2439⟩,⟨Z3527,(R (R (R Z7768 u30 30) u64 64) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5263 u87 87) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1475,(R Z6482 u47 47),Z1475,Z1475⟩,⟨Z2669,(R Z7341 u116 116),Z2669,Z2669⟩,Z3778⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5497 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u4 Z1825 4),Z6725,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2917 57),(R (R Z7484 u46 46) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4163 u86 86)⟩,⟨⟨Z751,(R (R Z5788 u42 42) u106 106),Z751,Z751⟩,⟨(R u121 Z2121 121),(R Z6978 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7642 u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,Z4480⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5078 u42 42) u86 86) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z6298,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2482,(R Z7201 u64 64),Z2482,Z2482⟩,⟨Z3575,(R (R (R Z7794 u31 31) u47 47) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z424 65),(R Z5322 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1595,(R Z6546 u30 30),Z1595,Z1595⟩,⟨(R u117 Z2742 117),(R Z7386 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3837⟩,⟨⟨Z639,(R (R (R Z5653 u42 42) u103 103) u106 106),Z639,Z639⟩,⟨Z1871,Z6798,Z1871,Z1871⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7518 u46 46),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,(R Z4220 u87 87)⟩,⟨⟨(R u65 Z843 65),Z5974,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2230,(R Z7030 u64 64),Z2230,Z2230⟩,⟨Z3319,(R Z7669 u46 46),Z3319,Z3319⟩,(R (R Z4568 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z6086 u46 46),Z935,Z935⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7072 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3384,(R Z7717 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z244,(R (R (R Z5151 u42 42) u86 86) u106 106),Z244,Z244⟩,⟨Z1325,Z6374,Z1325,Z1325⟩,⟨Z2505,(R Z7269 u47 47),Z2505,Z2505⟩,⟨Z3642,(R Z7826 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z520,Z5396,Z520,Z520⟩,⟨Z1712,(R Z6622 u116 116),Z1712,Z1712⟩,⟨(R u117 Z2784 117),Z7429,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3886⟩,⟨⟨(R u78 Z694 78),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1961,Z6895,Z1961,Z1961⟩,⟨(R u124 Z3097 124),(R Z7574 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z4956 u15 15) u42 42) u91 91) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z6162 u116 116),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u78 Z2383 78),Z7121,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3443,(R (R Z7753 u30 30) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z335 4),(R Z5207 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1395 32),(R Z6438 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2610 u116 116),Z7299,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3732,(R (R (R Z7850 u46 46) u47 47) u64 64),Z3732,Z3732⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5465 u42 42) u91 91) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1789,(R Z6680 u47 47),Z1789,Z1789⟩,⟨(R u120 Z2899 120),(R (R Z7458 u31 31) u47 47),(R u120 Z2899 120),(R u120 Z2899 120)⟩,(R Z4116 u15 15)⟩,⟨⟨Z739,(R (R Z5763 u42 42) u106 106),Z739,Z739⟩,⟨Z2035,Z6935,Z2035,Z2035⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7604 u31 31) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5040 u15 15),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z6238,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2448 u103 103),Z7174,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3534,(R (R Z7778 u31 31) u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5270 u42 42) u87 87) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1487,(R Z6494 u30 30),Z1487,Z1487⟩,⟨(R u53 Z2722 53),(R (R Z7359 u30 30) u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3789⟩,⟨⟨(R Z624 u14 14),(R (R Z5522 u42 42) u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u4 Z1833 4),Z6734,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2922 57),Z7490,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4186 u86 86)⟩,⟨⟨Z755,Z5827,Z755,Z755⟩,⟨(R u121 Z2128 121),(R (R Z6992 u30 30) u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3258 u123 123),(R Z7646 u30 30),(R Z3258 u123 123),(R Z3258 u123 123)⟩,(R (R (R Z4516 u42 42) u103 103) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5087 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R Z6314 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2487,Z7220,Z2487,Z2487⟩,⟨Z3589,(R Z7799 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5330 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z6560 u30 30) u47 47),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u117 Z2747 117),(R (R Z7396 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3861⟩,⟨⟨Z645,(R (R Z5664 u42 42) u106 106),Z645,Z645⟩,⟨(R u117 Z1903 117),(R Z6828 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2955 57),(R (R Z7528 u30 30) u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4234 u87 87)⟩,⟨⟨(R u65 Z854 65),(R Z5990 u30 30),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2239 u123 123),(R (R Z7036 u64 64) u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3335,(R Z7676 u116 116),Z3335,Z3335⟩,(R (R Z4584 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23723 ok23723)
