import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s38603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326265) (lf 7969786154746709934100) (lf 90117)) (node (lf 55528894308389) (lf 113258623828046) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159881) (lf 1144052852273938484) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 1022418279878557708) (lf 1958125) (lf 1958125))) (node (node (lf 1253521) (lf 3457383) (lf 7674593220167616217120) (lf 1253521)) (node (lf 11068532865973654683660) (lf 1026943867054456839) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 62127843434573) (lf 963872580610719802) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107209818288) (lf 124804905369626) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403094675) (lf 119855693643822) (lf 792724800862027814) (lf 10403094675)) (node (lf 101717107859607) (lf 927841584031383598) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 8486511192379956658252) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753998905528) (lf 855787289937690684) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 12550627467) (lf 1080963975187660854) (lf 7969849227131725791292) (lf 12550627467)) (node (lf 17114325179) (lf 918834384642424884) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 1144040757645852756) (lf 17248821457) (lf 17248821457)) (node (lf 3326221) (lf 140746884448268) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204359) (lf 3195205) (lf 882786897804951572) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 117653516222469) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 9371873831031705026614) (lf 14698520779) (lf 14698520779)) (node (lf 8389533805) (lf 1022418280012775438) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 3457393) (lf 7674674284960909033504) (lf 11476770955)) (node (lf 925745) (lf 1035953267547095140) (lf 925745) (lf 925745)) (node (lf 132505178595533) (lf 8412697184591615311930) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007219) (lf 1022413883442593828) (lf 2007219) (lf 2007219))) (node (node (lf 10268876947) (lf 139647037456430) (lf 6936804530807277813808) (lf 10268876947)) (node (lf 3825639465) (lf 1135009369000722478) (lf 3825639465) (lf 3825639465)) (node (lf 1008925627905540248) (lf 1008919572671791182) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153060609606975676) (lf 1022424880303865918) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684796045) (lf 1026922976333217797) (lf 140750239891518) (lf 12684796045)) (node (lf 1597507) (lf 1144016568389681204) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 9298194958719975735382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293463) (lf 1153011674090078222) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1220741) (lf 3178833) (lf 7010555464011580047382) (lf 1220741)) (node (lf 3825541157) (lf 138546787287045) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 8486511180285328752694) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 1022418280415428628) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 936836690403262496) (lf 9961593105863934074886)) (node (lf 12282388627) (lf 1135033558861054054) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9298239979323086733370) (lf 1728595) (lf 1728595)) (node (lf 7852433461) (lf 1022425978204897318) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910037) (lf 125351036878853) (lf 7969849220534656024624) (lf 1677910037)) (node (lf 103916399583387) (lf 1144027563506122798) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402709) (lf 9371954909019137376334) (lf 8389402709) (lf 8389402709)) (node (lf 141304359002353) (lf 124809066119256) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1564833) (lf 112159112200268) (lf 1564833) (lf 1564833)) (node (lf 97926681115943860034904068) (lf 1135020364117164084) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 9371981937213971415130) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309861) (lf 7674728318260832927758) (lf 3309861) (lf 3309861)))) (node (node (node (lf 204817) (lf 3391835) (lf 6936768489915630878746) (lf 204817)) (node (lf 352267) (lf 1026940568519524357) (lf 352267) (lf 352267)) (node (lf 43435743043599) (lf 8043699252721969889338) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129454063665) (lf 1022424877619511318) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956877) (lf 138547391594503) (lf 7674674287159932289060) (lf 9731956877)) (node (lf 1499191) (lf 1144052852877934716) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 17114783959) (lf 936845486160740400) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877013) (lf 837769595309211702) (lf 7010609525898806263864) (lf 14563877013)) (node (lf 8389107765) (lf 1135026961187029038) (lf 8389107765) (lf 8389107765)) (node (lf 1794255) (lf 1008926169741606996) (lf 1794255) (lf 1794255)) (node (lf 3416479) (lf 7674593209172499939340) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 1026932874152804428) (lf 1319065) (lf 1319065)) (node (lf 127008023109831) (lf 1135026961187029044) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 9298240002412830916708) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 720657311219318804) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 7010591491709087449108) (lf 548871)) (node (lf 92370051022980) (lf 981897977524863054) (lf 92370051022980) (lf 92370051022980)) (node (lf 14027399365) (lf 9297996782744185028662) (lf 14027399365) (lf 14027399365)) (node (lf 1941675) (lf 1022424876948422668) (lf 1941675) (lf 1941675))) (node (node (lf 1646745) (lf 3228009) (lf 6789194540624220913696) (lf 1646745)) (node (lf 34637904994319) (lf 1035951066443415559) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412305) (lf 1035930175722389562) (lf 53331750412305) (lf 53331750412305)) (node (lf 958563) (lf 1022418281220735008) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 125351036829701) (lf 7674674288259443916838) (lf 12013723795)) (node (lf 135801968320663) (lf 1008906378532012078) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 8486529206778466173004) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007707) (lf 891816086956720188) (lf 1007707) (lf 1007707))) (node (node (lf 12550627467) (lf 1144014369836744758) (lf 1153029269363392572) (lf 12550627467)) (node (lf 4228358193) (lf 1026920777309929524) (lf 4228358193) (lf 4228358193)) (node (lf 123709622460577) (lf 8265123247394833252438) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260687) (lf 6936651389728249266190) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3342661) (lf 140747421319188) (lf 1335435)) (node (lf 127005875298467) (lf 119855827861588) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504331) (lf 1035927976699134006) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 1022425976594284558) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 3391859) (lf 7010609512704666730528) (lf 13624270987)) (node (lf 131953274978448) (lf 1080989263820882020) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178579145) (lf 9371927876426256826426) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023603) (lf 1022424878559035428) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 102263641554996) (lf 7969822198936891752496) (lf 10256777027746147745798)) (node (lf 12416639129) (lf 963882476215304238) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388194831515674) (lf 1144027563506171982) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141422) (lf 1022425980218163268) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103364831690892) (lf 1080966172666970117) (lf 7969930296323065118788) (lf 103364831690892)) (node (lf 13624713411) (lf 981896874993221684) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 9372081014206750490710) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244315) (lf 6789194530728616263694) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122887) (lf 3490133) (lf 7674674279463350894614) (lf 122887)) (node (lf 7046897705) (lf 139646433132549) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 8486529194683838267446) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 1022424877485293588) (lf 8523735143) (lf 8523735143))) (node (node (lf 927820697673220230) (lf 3383707) (lf 6789149506826970382372) (lf 927820697673220230)) (node (lf 29140480991253) (lf 1144040758115811430) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698602707) (lf 7896134317226884448332) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 140752723427366) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 126450682724357) (lf 7674728336952530599984) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 126450682986542) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101288655) (lf 9298194954321929224270) (lf 15101288655) (lf 15101288655)) (node (lf 141304358904033) (lf 6493893502061884063756) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12819062927) (lf 963882479369502796) (lf 12819062927) (lf 12819062927)) (node (lf 8412634141899923931268) (lf 123151745450036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 8855464099248444571744) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260711) (lf 1153035863346249742) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598041) (lf 3440993) (lf 7674674281662374150170) (lf 598041)) (node (lf 102266058326154) (lf 1035947769988956250) (lf 102266058326154) (lf 102266058326154)) (node (lf 14027448523) (lf 8855355991966666555450) (lf 14027448523) (lf 14027448523)) (node (lf 13577312605488242360368) (lf 124804636934166) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805715085) (lf 100064484048942) (lf 7674692301558441803812) (lf 10805715085)) (node (lf 65425170178103) (lf 113254932578350) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511405016791359471638) (lf 8412679180088710447180) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 124806381764656) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 100061195714565) (lf 7674701319752812838968) (lf 1269787)) (node (lf 4228341815) (lf 1135030259721961518) (lf 4228341815) (lf 4228341815)) (node (lf 2089175) (lf 1135026961187029076) (lf 2089175) (lf 2089175)) (node (lf 3383707) (lf 7231916387398939181068) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1035940073407561804) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 1080987063388209204) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13282128667113555558440) (lf 9372026979807314968678) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473717) (lf 6936714443421567451156) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 828743702276407316) (lf 286739)) (node (lf 125355601207428) (lf 1026933973798649934) (lf 125355601207428) (lf 125355601207428)) (node (lf 1663051) (lf 7896125297933001785398) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 124803965845516) (lf 1958059) (lf 1958059))) (node (node (lf 1812045835) (lf 3359083) (lf 7305703374689027883040) (lf 1812045835)) (node (lf 91277957943850287122137102) (lf 1080987064931844192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418129) (lf 8043744288718243676218) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 1022424878290599968) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 126452897726510) (lf 7231979452087373643814) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1144014369366392878) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 8855473095452583051340) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056411) (lf 972880880249536572) (lf 2056411) (lf 2056411))) (node (node (lf 10805797005) (lf 927843783054671877) (lf 1153035866433257532) (lf 10805797005)) (node (lf 4228259873) (lf 918836583665713204) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 8486511197877514797142) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 6493974567954688507918) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3260743) (lf 7674566193072293806102) (lf 1597603)) (node (lf 1035927981128999046) (lf 125351037140999) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388921869) (lf 8265105215404137693238) (lf 44535388921869) (lf 44535388921869)) (node (lf 893005) (lf 140752723230734) (lf 893005) (lf 893005))) (node (node (lf 9731940491) (lf 3539315) (lf 1153024869437767712) (lf 9731940491)) (node (lf 1466419) (lf 1135032458745249799) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 9298167921729048674362) (lf 132506252353737) (lf 132506252353737)) (node (lf 1728691) (lf 124805576458276) (lf 1728691) (lf 1728691))) (node (node (lf 10268893331) (lf 113258757996596) (lf 7231970450385677025328) (lf 10268893331)) (node (lf 32439015923739) (lf 1135019264605519918) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 8265123242996786741326) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 140752723673156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797007) (lf 1135009369605242938) (lf 140750642544708) (lf 10805797007)) (node (lf 1613893) (lf 1080976068271767604) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 9298167939321234718810) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244321) (lf 1153018271159943182) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3490135) (lf 7969840199041750106134) (lf 1171591)) (node (lf 11879653541) (lf 1008923973335646294) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 9298194941127789690934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 124804502716436) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473615) (lf 3506559) (lf 6789194542823244169252) (lf 3288473615)) (node (lf 33538661720085) (lf 1135039056553410672) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 9298086866831360507980) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 1022420481317765168) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 131950455947316) (lf 7674737344151785357360) (lf 5972959257)) (node (lf 499771) (lf 1035945568885194798) (lf 499771) (lf 499771)) (node (lf 17114603735) (lf 9372081009808703979598) (lf 17114603735) (lf 17114603735)) (node (lf 17248952545) (lf 7674512144379207122956) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 981896877879017548) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 138546787287092) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 9298194964217533874272) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391789) (lf 6789077440436839301140) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187975) (lf 3391845) (lf 1153030366593335322) (lf 1187975)) (node (lf 3288637453) (lf 1080983766396960858) (lf 3288637453) (lf 3288637453)) (node (lf 14027448463) (lf 7896134307331279798330) (lf 14027448463) (lf 14027448463)) (node (lf 132507191877809) (lf 1022413882771505178) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 112159112134702) (lf 7305793448880598712356) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 123151745187886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 9371909871923351961676) (lf 14564384967) (lf 14564384967)) (node (lf 17248985305) (lf 140754334122032) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270064574753816586) (lf 981884783385329718) (lf 7969876246530466807864) (lf 1270064574753816586)) (node (lf 8523341879) (lf 1144039658134208558) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 1080987063388209236) (lf 6510288977) (lf 6510288977)) (node (lf 3260681) (lf 7010609501709550452748) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1080976069815566412) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 1080989262411497524) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 1022395190134030348) (lf 893003) (lf 893003)) (node (lf 3424567) (lf 738671709728833556) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 7969840197942238478356) (lf 1204357)) (node (lf 30239724199971) (lf 1135020364117164037) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107553867) (lf 9298077847537477845046) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 1022405085873045518) (lf 1663147) (lf 1663147))) (node (node (lf 2885804043) (lf 3285391) (lf 1153018272367902752) (lf 2885804043)) (node (lf 7583703087) (lf 1135030260460388448) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 8855401027962940342330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023669) (lf 124805308022816) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 138547391594542) (lf 1153029267886997542) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 963872580610506798) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 9372026965513663807564) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719037) (lf 140750105632828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684845197) (lf 102263641767994) (lf 1153029269497610302) (lf 12684845197)) (node (lf 3825606689) (lf 1008908577555300404) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 8486529212276024311894) (lf 1892579) (lf 1892579)) (node (lf 3162391) (lf 1153009475066789902) (lf 3162391) (lf 3162391)))) (node (node (node (lf 172037) (lf 3408207) (lf 7305658333195195957270) (lf 172037)) (node (lf 3288670247) (lf 126452897726548) (lf 3288670247) (lf 3288670247)) (node (lf 59928820162629) (lf 8855419040162426601526) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 1022405086275698708) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3219847) (lf 1153025968949411872) (lf 1171471)) (node (lf 3959840803) (lf 1144039658738401380) (lf 3959840803) (lf 3959840803)) (node (lf 8855378520966094717072) (lf 9371972912422530613306) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566549) (lf 846767996055027750) (lf 8389566549) (lf 8389566549))) (node (node (lf 118209782145171) (lf 117656804573236) (lf 846773493948710960) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 1026933971449659438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6107603021) (lf 9371927887421373104206) (lf 6107603021) (lf 6107603021)) (node (lf 17114783935) (lf 140752723689542) (lf 17114783935) (lf 17114783935))) (node (node (lf 12819112087) (lf 1144016568994218042) (lf 140750776762438) (lf 12819112087)) (node (lf 55531042086981) (lf 981897974504865844) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 9298185953719744233562) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359011) (lf 7969840194643703595022) (lf 3359011) (lf 3359011)))) (node (node (node (lf 139271) (lf 3277145) (lf 1153030366324899862) (lf 139271)) (node (lf 1400875) (lf 1135024762163740677) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9372080996614564446262) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 1022413882503069718) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957261) (lf 9060384773) (lf 7674638258362913259556) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1144046255808168048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385237) (lf 1008918473160163404) (lf 5973385237) (lf 5973385237)) (node (lf 2023655) (lf 1022421580829409328) (lf 2023655) (lf 2023655))) (node (node (lf 12416393367) (lf 139646432870405) (lf 936845486496284720) (lf 12416393367)) (node (lf 8389107771) (lf 1008926169741606958) (lf 8389107771) (lf 8389107771)) (node (lf 2089185) (lf 1035945568885194836) (lf 2089185) (lf 2089185)) (node (lf 3195139) (lf 7231862344203410636812) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1008918475643289676) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 1135024762163740724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 9372081019704308629600) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522861) (lf 6493974571253223391252) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3539301) (lf 6125057710773940551712) (lf 1187973)) (node (lf 11068316686594471133196) (lf 1135026961925505114) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 8781587041621250719886) (lf 8486430117691059191866) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419117745) (lf 1022421579353014298) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1543675923) (lf 9060384814) (lf 6789194543922755797030) (lf 1543675923)) (node (lf 101717107957927) (lf 138546787024942) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 8855419052257054507084) (lf 14430134471) (lf 14430134471)) (node (lf 140753999134936) (lf 1022424879901212728) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1269899) (lf 1035927976698888197) (lf 140749837238328) (lf 1269899)) (node (lf 69823216705583) (lf 1135039055815114798) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 1135032458745249876) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 7674728317161321299980) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 1144026463994478597) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 1135033558256894004) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 1022405085738827788) (lf 909355) (lf 909355)) (node (lf 3211577) (lf 6936768486617095995412) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 792714905257377812) (lf 155653)) (node (lf 6778429477) (lf 113258758045774) (lf 6778429477) (lf 6778429477)) (node (lf 13490512069) (lf 837769591886659638) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 846753702403866636) (lf 1941731) (lf 1941731))) (node (node (lf 1384593) (lf 3539303) (lf 7969741125347505913888) (lf 1384593)) (node (lf 11068532865974057336844) (lf 1026943869403299936) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 53331750412361) (lf 981886979388637242) (lf 53331750412361) (lf 53331750412361)) (node (lf 1153054011731607728) (lf 1022407286104293408) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12013707411) (lf 119855827861550) (lf 1153018272770555942) (lf 12013707411)) (node (lf 105015642841255) (lf 100061195714606) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076770979996205891734) (lf 8855446073854818779212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753864687800) (lf 1022421581634715708) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 14698373275) (lf 1135007169977434117) (lf 855787290273235004) (lf 14698373275)) (node (lf 17114325175) (lf 100061195714612) (lf 17114325175) (lf 17114325175)) (node (lf 15101206689) (lf 1135039055815114836) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 6493920524759159963662) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335431) (lf 3227973) (lf 1153030366190682132) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 117656670355540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 981884780365381686) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 846754801915494414) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 3482023) (lf 7969822190140798730272) (lf 13624254603)) (node (lf 7583703057) (lf 1035953265466703879) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353743) (lf 8486484160886587736122) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056439) (lf 1022418281489170468) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 100064484048948) (lf 7010591507102250238000) (lf 83572884127876)) (node (lf 3825639449) (lf 1144016568389681198) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1035941170838667342) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910140) (lf 1022431477373730878) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 846764701211852940) (lf 1026922978548154426) (lf 7674737355146901635140) (lf 846764701211852940)) (node (lf 4765294659) (lf 927853678659469364) (lf 4765294659) (lf 4765294659)) (node (lf 64328745918533) (lf 9371981935014948159574) (lf 64328745918533) (lf 64328745918533)) (node (lf 3326231) (lf 6936723447322287325198) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1351813) (lf 3244369) (lf 7674638250666331865110) (lf 1351813)) (node (lf 7046766629) (lf 138547391594580) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 8855446061760190873654) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523751535) (lf 846758100450377748) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 1153035864554209312) (lf 9961593105863866925062)) (node (lf 12550824099) (lf 1135033558256893959) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9372026955618059157562) (lf 5839167571) (lf 5839167571)) (node (lf 2072821) (lf 1022431475763118118) (lf 2072821) (lf 2072821))) (node (node (lf 2214797335) (lf 125353251864628) (lf 855780693203468336) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 119852807913518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402701) (lf 9298185947122674466894) (lf 8389402701) (lf 8389402701)) (node (lf 141304359002337) (lf 140752723837016) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 10403111055) (lf 112155823800327) (lf 10403111055) (lf 10403111055)) (node (lf 125907840311491) (lf 1144027563506122804) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 9298239996915272777818) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162407) (lf 1153029266276384782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 335889) (lf 3490139) (lf 7010555466210603302938) (lf 335889)) (node (lf 3959808043) (lf 1026940570734198874) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 8265060181606887161914) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992464) (lf 1022425977131155478) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805715087) (lf 139647037456389) (lf 828752498369429540) (lf 10805715087)) (node (lf 31339772796951) (lf 100059182432302) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 1144026463994544204) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783927) (lf 1022431476434206768) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416458905) (lf 918834388467810358) (lf 7674692312553558081592) (lf 12416458905)) (node (lf 16980091067) (lf 1144034160575987758) (lf 16980091067) (lf 16980091067)) (node (lf 2089179) (lf 1026940568519524436) (lf 2089179) (lf 2089179)) (node (lf 3482023) (lf 6789194529629104635916) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 1026932871938015239) (lf 1319057) (lf 1319057)) (node (lf 7896134315035445444742) (lf 1144034160575987764) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 9372026978707803340900) (lf 62129454227497) (lf 62129454227497)) (node (lf 3375413) (lf 1153009475469443092) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7231952420594004721684) (lf 155659)) (node (lf 1026913085091496068) (lf 1008919575154917454) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564270277) (lf 9371783759039157452854) (lf 14564270277) (lf 14564270277)) (node (lf 1958115) (lf 1022425976460066828) (lf 1958115) (lf 1958115))) (node (node (lf 1646761) (lf 3260777) (lf 6936768493214165762080) (lf 1646761)) (node (lf 34637770711055) (lf 1035951068658057312) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434513) (lf 1080966172667183162) (lf 62127843434513) (lf 62127843434513)) (node (lf 958547) (lf 846764697520144416) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 125353251864622) (lf 828753597881057318) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1026920777309929518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 8855464088253328293964) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007675) (lf 1022425979681292348) (lf 1007675) (lf 1007675))) (node (node (lf 14698111115) (lf 1144014369970962486) (lf 7969885255928744820796) (lf 14698111115)) (node (lf 4228358177) (lf 1035927976698888244) (lf 4228358177) (lf 4228358177)) (node (lf 141302345441441) (lf 8855419057754612645974) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326223) (lf 7305586271203111387150) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3162439) (lf 5903651740395191353366) (lf 1597579)) (node (lf 819747502366670982) (lf 123154362794068) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1679437) (lf 1080963973643927606) (lf 1679437) (lf 1679437)) (node (lf 893029) (lf 1022431474152505358) (lf 893029) (lf 893029))) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7674692299359418548256) (lf 7453250302387237781643)) (node (lf 16107577488) (lf 1080989263955099748) (lf 16107577488) (lf 16107577488)) (node (lf 132506252353741) (lf 8412724206189379584058) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 1022425978070679588) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 112159112134708) (lf 828759095439196208) (lf 84023517546404981246148614)) (node (lf 101717040758936) (lf 981896874993221678) (lf 101717040758936) (lf 101717040758936)) (node (lf 14698569931) (lf 8855401038958056620110) (lf 14698569931) (lf 14698569931)) (node (lf 14093884496544902529086) (lf 1022431477776384068) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103364428988556) (lf 1080966174076698682) (lf 936856481612562500) (lf 103364428988556)) (node (lf 14161584323) (lf 1008918473160097844) (lf 14161584323) (lf 14161584323)) (node (lf 107598382910851810972958756) (lf 8412724223781565628506) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277083) (lf 6936768483318561112078) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3408215) (lf 828744801788035094) (lf 188423)) (node (lf 11342766245) (lf 139646903238740) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 8855464076158700388406) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 1022425976996937748) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3408255) (lf 7010510435711887654948) (lf 1187857)) (node (lf 33538930286629) (lf 1144040758250029158) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 8043708269816829296716) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 140754334040102) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 126452763508788) (lf 7969876242132420296752) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 131948912214062) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603739) (lf 9371981930616901648462) (lf 17114603739) (lf 17114603739)) (node (lf 17249050865) (lf 7674485122781442850828) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 963882476215304199) (lf 1269903) (lf 1269903)) (node (lf 1026930679425286276) (lf 125351037141044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 9298185957018279116896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309863) (lf 1153040261392826382) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598057) (lf 3490145) (lf 7010609509406131847194) (lf 598057)) (node (lf 3288686605) (lf 1035947770123173978) (lf 3288686605) (lf 3288686605)) (node (lf 14027448519) (lf 9298077849736501100602) (lf 14027448519) (lf 14027448519)) (node (lf 13577312604388730732592) (lf 140754333909014) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11879456909) (lf 100064618266670) (lf 846766896878944292) (lf 11879456909)) (node (lf 31339772698647) (lf 5637570606) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713690646) (lf 8486466156383682871372) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17249001689) (lf 140749300326448) (lf 17249001689) (lf 17249001689))) (node (node (lf 50031738707987) (lf 100064484294710) (lf 7969849224932702535736) (lf 50031738707987)) (node (lf 4228341807) (lf 1144037459110920238) (lf 4228341807) (lf 4228341807)) (node (lf 2089167) (lf 1144034160575987796) (lf 2089167) (lf 2089167)) (node (lf 3178761) (lf 7674638245168773726220) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1035940073541779532) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 1135030259721961524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960348811304) (lf 9372081023002843512934) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522869) (lf 7231862348601457147924) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 7010609506107596963860) (lf 548883)) (node (lf 1368103) (lf 1035941173053407310) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 8043699250522946633782) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 140752723214348) (lf 1859787) (lf 1859787))) (node (node (lf 2885787659) (lf 3391851) (lf 7674638256163890004000) (lf 2885787659)) (node (lf 1450033) (lf 1135030259721961477) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 8265105217603160948794) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 1022425977802244128) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 131950321729582) (lf 7674701309857208188966) (lf 1220629)) (node (lf 9076653869361651826838) (lf 918836583665713198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 9298194953222417596492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056379) (lf 1022435875286089788) (lf 2056379) (lf 2056379))) (node (node (lf 12684894363) (lf 927843783054671879) (lf 972880880585080892) (lf 12684894363)) (node (lf 4094107697) (lf 927843783054671924) (lf 4094107697) (lf 4094107697)) (node (lf 811075) (lf 8855446079352376918102) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 6789122473134578204686) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7969714098252183502870) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 125353386082388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 8486466144289054965814) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 140754333843470) (lf 16175177957) (lf 16175177957))) (node (node (lf 13758472331) (lf 3252619) (lf 7674701306558673305632) (lf 13758472331)) (node (lf 3691421747) (lf 1135032459483644004) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 9371954898024021098554) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224480056518695862450) (lf 140752723410980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12282175639) (lf 5637570565) (lf 7305757426680649449520) (lf 12282175639)) (node (lf 94905178124558541550665770) (lf 1144026463994478638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305365) (lf 8412697195586731589710) (lf 6510305365) (lf 6510305365)) (node (lf 17249067255) (lf 1022431477910601798) (lf 17249067255) (lf 17249067255))) (node (node (lf 12819112091) (lf 1135009369000722439) (lf 936857581124190278) (lf 12819112091)) (node (lf 55531042021443) (lf 1135019264605519924) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820260036) (lf 9371954915616207143002) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277089) (lf 7674674275065304383502) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3178841) (lf 1153024868766679062) (lf 1237127)) (node (lf 12416524453) (lf 1026938371845161046) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697804) (lf 9371981917422762115126) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7449731119) (lf 1022405086409916438) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957263) (lf 3539327) (lf 6936768495413189017636) (lf 5435957263)) (node (lf 64324987297813) (lf 1144046255204073477) (lf 64324987297813) (lf 64324987297813)) (node (lf 981902380672499858) (lf 9371873843126332932172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 846773495223779376) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 138546787024901) (lf 891809490222497840) (lf 5973155865)) (node (lf 8389107771) (lf 1080981565829988398) (lf 8389107771) (lf 8389107771)) (node (lf 1843415) (lf 981902372551442516) (lf 1843415) (lf 1843415)) (node (lf 1157564759124345056) (lf 6493974566855176880140) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1564823) (lf 981896874993221639) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 139646433132596) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108012517094375590) (lf 9371981940512506298464) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440941) (lf 7969669061156398088212) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253511) (lf 3424613) (lf 1153035864151556122) (lf 1253511)) (node (lf 4094042125) (lf 1135026961187028997) (lf 4094042125) (lf 4094042125)) (node (lf 13893198023) (lf 8043708259921224646714) (lf 13893198023) (lf 13893198023)) (node (lf 141303419347153) (lf 1022418280818081818) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14027202705) (lf 113258623778862) (lf 882795693897973796) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 125351036878894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667287) (lf 8265123241897275113548) (lf 16577667287) (lf 16577667287)) (node (lf 17248985273) (lf 846777891659677752) (lf 17248985273) (lf 17248985273))) (node (node (lf 1270064576834265106) (lf 1008906381015384118) (lf 1153029269094957112) (lf 1270064576834265106)) (node (lf 8523341871) (lf 1080990361923141678) (lf 8523341871) (lf 8523341871)) (node (lf 6510288929) (lf 1135030259721961556) (lf 6510288929) (lf 6510288929)) (node (lf 3293449) (lf 1153024868095590412) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1135019264605519877) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 1135032458745249844) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 1022398488668962828) (lf 892971) (lf 892971)) (node (lf 3473719) (lf 6494001592850987663380) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 846758100785922068) (lf 1335429)) (node (lf 56628003266595) (lf 1135020364721520718) (lf 56628003266595) (lf 56628003266595)) (node (lf 5302214667) (lf 9371864823832450269238) (lf 5302214667) (lf 5302214667)) (node (lf 9224444023323630321834) (lf 1022407284896333838) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033287691) (lf 3375473) (lf 6936804522011184791584) (lf 5033287691)) (node (lf 7583703087) (lf 1144037459580928096) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298454544) (lf 9298122885732774887482) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056437) (lf 140752723378208) (lf 2056437) (lf 2056437))) (node (node (lf 10182981044251920580612) (lf 138546786975751) (lf 1153030367398641702) (lf 10182981044251920580612)) (node (lf 31339772813353) (lf 981886979388424238) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 9372081008709192351820) (lf 14564384921) (lf 14564384921)) (node (lf 141304224653501) (lf 140752723607612) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805747853) (lf 963872583899070522) (lf 1153030369009254462) (lf 10805747853)) (node (lf 1441185969646010416) (lf 1026922976333217844) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 9298185951520720978006) (lf 1859779) (lf 1859779)) (node (lf 3211543) (lf 6125057700878335901710) (lf 3211543) (lf 3211543)))) (node (node (node (lf 303109) (lf 3440975) (lf 7674593214670058078230) (lf 303109)) (node (lf 3825541159) (lf 131948912214021) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 9298140897932261146678) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1022407285298987028) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863553039) (lf 3375485) (lf 7674728328156437577760) (lf 43433863553039)) (node (lf 3959840787) (lf 1080990361923141637) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906966672) (lf 8855473085556978401338) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8389566517) (lf 1022420480646676518) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905047) (lf 119855827861556) (lf 1153024870511509552) (lf 14429905047)) (node (lf 105016045559987) (lf 1035941170838618158) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389353557) (lf 8412724217184495861838) (lf 8389353557) (lf 8389353557)) (node (lf 17114718399) (lf 1022435876628267088) (lf 17114718399) (lf 17114718399))) (node (node (lf 1319063) (lf 927853682350473292) (lf 972891875701358672) (lf 1319063)) (node (lf 97926090784102505085681668) (lf 1008919572671742004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 9371972930014716657754) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424547) (lf 1153024868229808142) (lf 3424547) (lf 3424547)))) (node (node (node (lf 204807) (lf 3293529) (lf 1153035863883120662) (lf 204807)) (node (lf 385067) (lf 1135024762768031830) (lf 385067) (lf 385067)) (node (lf 44535523139599) (lf 7600977394952135344186) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 1022418280549646358) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 126452897726469) (lf 792723701350400036) (lf 3288604689)) (node (lf 93091568007182266614972436) (lf 1144052852273938437) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972254741) (lf 1026932871938080844) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 1022424879364341808) (lf 2023639) (lf 2023639))) (node (node (lf 14563877015) (lf 139646903238708) (lf 1153035865627951152) (lf 14563877015)) (node (lf 499765) (lf 1026940568519524398) (lf 499765) (lf 499765)) (node (lf 14698602703) (lf 1080981565829988436) (lf 14698602703) (lf 14698602703)) (node (lf 3227907) (lf 7674584201973245181964) (lf 3227907) (lf 3227907))) (node (node (lf 6509830169) (lf 1008918473160097799) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 1144031961552699444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 8855473108646722584676) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359023) (lf 6789122476433113088020) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253509) (lf 3359079) (lf 6493992592248802672672) (lf 1253509)) (node (lf 11068532865974057386020) (lf 1144034160575987717) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1712209) (lf 8855364999165921312826) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 1022424877887946778) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1812111379) (lf 117656670355502) (lf 6936768496512700645414) (lf 1812111379)) (node (lf 105015777091751) (lf 139646432870446) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 9298140910026889052236) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753999134904) (lf 1022425979412856888) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1532059) (lf 1035927978779656246) (lf 7231979464182001549372) (lf 1532059)) (node (lf 69823216672815) (lf 1144046255204073518) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101272273) (lf 1144039658134208596) (lf 15101272273) (lf 15101272273)) (node (lf 3244301) (lf 882782499758440460) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 1144026464464650316) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 1144040757645852724) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 1022407284762116108) (lf 811051) (lf 811051)) (node (lf 3227961) (lf 7010555462912068419604) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 1153018271562596372) (lf 548869)) (node (lf 88255274414891845003001860) (lf 963883579015348302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 8264979114614571089974) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 1022420478901846028) (lf 2056429) (lf 2056429))) (node (node (lf 1646737) (lf 3178857) (lf 747685506053357600) (lf 1646737)) (node (lf 34637904994343) (lf 1035951066443415557) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 1008908577555513402) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011597390000) (lf 1022408385615937568) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14161191059) (lf 123154228576302) (lf 7010591501604692099110) (lf 14161191059)) (node (lf 100617327796375) (lf 963870381587218478) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 882808887701962812) (lf 1024123) (lf 1024123))) (node (node (lf 12550627475) (lf 1135007170581987382) (lf 1153025970828460092) (lf 12550627475)) (node (lf 139650796044470) (lf 981884780365135924) (lf 139650796044470) (lf 139650796044470)) (node (lf 17248821409) (lf 1144046255204073556) (lf 17248821409) (lf 17248821409)) (node (lf 3211535) (lf 7674512145478718750734) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597575) (lf 3260741) (lf 1153035863748902932) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 117656804573268) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698537163) (lf 1008906378532257846) (lf 14698537163) (lf 14698537163)) (node (lf 925805) (lf 1022420479036063758) (lf 925805) (lf 925805))) (node (node (lf 10403045515) (lf 3539313) (lf 828750299346173984) (lf 10403045515)) (node (lf 11879645328) (lf 1035953267681312868) (lf 11879645328) (lf 11879645328)) (node (lf 123709085573265) (lf 8855419042361449857082) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023651) (lf 846766896543399972) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 100064618266676) (lf 7231952435987167510576) (lf 1237015)) (node (lf 11511025036863824265240) (lf 927853678659469358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107586587) (lf 1080977167783460942) (lf 6107586587) (lf 6107586587)) (node (lf 1139548161054703804) (lf 1022435875420307518) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87971266199692) (lf 1026922976333217799) (lf 891820485338775620) (lf 87971266199692)) (node (lf 97322144410151951708749891) (lf 112155823800372) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 64328208785445) (lf 9298239994716249522262) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162395) (lf 7305658328797149446158) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3260753) (lf 792716004769005590) (lf 1613957)) (node (lf 3825606697) (lf 138546787287047) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 9298167919530025418806) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 1022420479438716948) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 3539325) (lf 1153040262600785952) (lf 13892722831)) (node (lf 12550824083) (lf 1135033558995271782) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9372080998813587701818) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 1022435873809694758) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 125351036878855) (lf 1153025970023153712) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 123151745450030) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389304397) (lf 9371972923417646891086) (lf 8389304397) (lf 8389304397)) (node (lf 17249067249) (lf 17181728872) (lf 17249067249) (lf 17249067249))) (node (node (lf 12819062935) (lf 112159246417996) (lf 12819062935) (lf 12819062935)) (node (lf 125907840344261) (lf 117653516222516) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 9372026973210245202010) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211559) (lf 1153030365788028942) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598033) (lf 3539291) (lf 7674638252865355120666) (lf 598033)) (node (lf 12550758563) (lf 1026940570868416602) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551566) (lf 8412634134196832010298) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510992432) (lf 1022431474689376278) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456911) (lf 8925904942) (lf 1153022670682914852) (lf 11879456911)) (node (lf 34638441930791) (lf 102258474123310) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 8043744298613848326220) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 936845487771353136) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942553) (lf 918834388602028086) (lf 846777891995222072) (lf 14563942553)) (node (lf 16912982202) (lf 1035951066443415598) (lf 16912982202) (lf 16912982202)) (node (lf 17114521807) (lf 1035947767908483156) (lf 17114521807) (lf 17114521807)) (node (lf 3514795) (lf 6936768482219049484300) (lf 3514795) (lf 3514795))) (node (node (lf 1843361) (lf 1026932874287022156) (lf 1843361) (lf 1843361)) (node (lf 8486430125394151096454) (lf 1026943867054456884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040680) (lf 9372081021903331885156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391797) (lf 6125057704176870785044) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 7674674278363839266836) (lf 286731)) (node (lf 1026913085091496068) (lf 1008919575289135182) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564335817) (lf 7600977392753112088630) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 1022431474018287628) (lf 2056431) (lf 2056431))) (node (node (lf 7379454317793767374980) (lf 3309929) (lf 7010555469509138186272) (lf 7379454317793767374980)) (node (lf 91277957943850287122169894) (lf 1080987064797626464) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 1135009369000935482) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 1022420480244023328) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 126450682675205) (lf 7010609516003201613862) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1035927976698888238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 9298185946023162839116) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 936852083230507068) (lf 2072827) (lf 2072827))) (node (node (lf 14698373275) (lf 918836587491065914) (lf 1153030368875036732) (lf 14698373275)) (node (lf 4228325425) (lf 1135007169977434164) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214162190496) (lf 9298140915524447191126) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3178773) (lf 1153003977508569102) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3211591) (lf 6493974572352735019030) (lf 1335443)) (node (lf 1035920284480454790) (lf 125351037140997) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388921925) (lf 1135007169977679926) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 1022435872199081998) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 3473779) (lf 7969840204539308245024) (lf 1155085)) (node (lf 131953274978448) (lf 1135032458745249797) (lf 131953274978448) (lf 131953274978448)) (node (lf 123709085556881) (lf 8486511182484352008250) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 1022431475628900388) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044238889312262) (lf 112155286732807) (lf 1153022671488221232) (lf 10256777044238889312262)) (node (lf 1531963) (lf 1008918473160097838) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 9298122896727891165262) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884832141374) (lf 1022435875822960708) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 103364831641740) (lf 1080966174210916410) (lf 1153035866970128452) (lf 103364831641740)) (node (lf 13624729795) (lf 1026932871938015284) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 8486511200076538052698) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178785) (lf 7010555459613533536270) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3424599) (lf 7010609507207108591638) (lf 319495)) (node (lf 11879653543) (lf 139647037456468) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027697860) (lf 9298185933928534933558) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927727) (lf 1022431474555158548) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973581) (lf 3441023) (lf 7231871364596804927524) (lf 1140973581)) (node (lf 33538930286613) (lf 1135039055815114757) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 8265069198701746569292) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 1022418282294476848) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 126452897726516) (lf 882802290967740464) (lf 5972893717)) (node (lf 1548349) (lf 138546787287086) (lf 1548349) (lf 1548349)) (node (lf 1843419) (lf 9298239990318203011150) (lf 1843419) (lf 1843419)) (node (lf 17249050849) (lf 1152999579327774732) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564827) (lf 963882479503720524) (lf 1564827) (lf 1564827)) (node (lf 1026932878448541828) (lf 126450682986548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720846534) (lf 9371972933313251541088) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3326247) (lf 140747018665998) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 1153024869035114522) (lf 79791760605869320014184452)) (node (lf 4093992973) (lf 1080983764853276677) (lf 4093992973) (lf 4093992973)) (node (lf 114912858267791) (lf 9371864826031473524794) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419363537) (lf 1022405086678351898) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940557) (lf 102263507337262) (lf 1153024869706203172) (lf 14026940557)) (node (lf 34638307581975) (lf 117653515960366) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 8855401037858544992332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249001657) (lf 140752723509296) (lf 17249001657) (lf 17249001657))) (node (node (lf 50031738707979) (lf 963870384875814966) (lf 855785091249979448) (lf 50031738707979)) (node (lf 8523341883) (lf 1080989262411497518) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465285902542) (lf 1026943867054456916) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3211529) (lf 1153018271025725452) (lf 3211529) (lf 3211529))) (node (node (lf 3422871587) (lf 1080976068271767557) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 1144037459110920244) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 9372081028500401651824) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359031) (lf 7305649324896429572116) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 7231970434992514236436) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1080977169192976462) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107537483) (lf 8265060179407863906358) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 1022398488803180558) (lf 1859755) (lf 1859755))) (node (node (lf 5033271307) (lf 3457387) (lf 7969786161343779700768) (lf 5033271307)) (node (lf 401455) (lf 1135030260326170720) (lf 401455) (lf 401455)) (node (lf 62128917192721) (lf 8412679170193105797178) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 1022431475360464928) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 131950455947310) (lf 1153025969352065062) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 927843783054671918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 9371981929517390020684) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072701) (lf 103361073143868) (lf 2072701) (lf 2072701))) (node (node (lf 10403094669) (lf 927843786880041018) (lf 1153040264479834172) (lf 10403094669)) (node (lf 4094107681) (lf 102260219002932) (lf 4094107681) (lf 4094107681)) (node (lf 811043) (lf 9298167937122211463254) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 7674566188674247294990) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3342663) (lf 720658410730946582) (lf 1089541)) (node (lf 1384489) (lf 126450682986501) (lf 1384489) (lf 1384489)) (node (lf 5167996941) (lf 9298122883533751631926) (lf 5167996941) (lf 5167996941)) (node (lf 16980517101) (lf 1022399588717477908) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 3449251) (lf 7969849211738563002400) (lf 13758505101)) (node (lf 3959857203) (lf 1144039658134208517) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966728) (lf 8855464078357723643962) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007157) (lf 1022413883576811558) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 8926167092) (lf 7674692308155511570480) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 981897974504865838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305357) (lf 8855419053356566134862) (lf 6510305357) (lf 6510305357)) (node (lf 17249067247) (lf 1022435875957178438) (lf 17249067247) (lf 17249067247))) (node (node (lf 1319067) (lf 1135009369739460666) (lf 1153035867104346182) (lf 1319067)) (node (lf 55530505183301) (lf 1144026463994478644) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820260004) (lf 8486529214475047567450) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293473) (lf 1153022669206519822) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1368199) (lf 3211609) (lf 7674701301061115166742) (lf 1368199)) (node (lf 12416589993) (lf 1035945571099918422) (lf 12416589993) (lf 12416589993)) (node (lf 1062962225558880396) (lf 9298239977124063477814) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194343) (lf 1022407285433204758) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731789) (lf 9060122629) (lf 7010555471708161441828) (lf 2214731789)) (node (lf 93089501971846011145191444) (lf 1144046255673950320) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385285) (lf 963882476215369804) (lf 5973385285) (lf 5973385285)) (node (lf 7986667575) (lf 1130506872374657072) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 138547391594548) (lf 1153030368069730352) (lf 10268893333)) (node (lf 4094124085) (lf 1135024762163740718) (lf 4094124085) (lf 4094124085)) (node (lf 17114603727) (lf 1008923970718318676) (lf 17114603727) (lf 17114603727)) (node (lf 3162371) (lf 7674566187574735667212) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 981896878013235276) (lf 1564815) (lf 1564815)) (node (lf 56630687948871) (lf 1026938369496236084) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 9298240000213807661152) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 5903651739295679725588) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384583) (lf 3457381) (lf 1153040262198132762) (lf 1384583)) (node (lf 4093943821) (lf 1135026961791287386) (lf 4093943821) (lf 4093943821)) (node (lf 16040714439) (lf 8265069188806141919290) (lf 16040714439) (lf 16040714439)) (node (lf 141303419347121) (lf 846761398985261082) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7674638256168252850316) (lf 113258757996590) (lf 1153029267752779812) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 126450682724398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384919) (lf 8412697194487219961932) (lf 14564384919) (lf 14564384919)) (node (lf 16443449529) (lf 1022420481854636088) (lf 16443449529) (lf 16443449529))) (node (node (lf 1270064576834265098) (lf 1008906381149601846) (lf 7674737348549831868472) (lf 1270064576834265098)) (node (lf 34638576148527) (lf 1135033558256893998) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510223393) (lf 1144037459110920276) (lf 6510223393) (lf 6510223393)) (node (lf 3326217) (lf 7674701295563557027852) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1135019265209892940) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 1144039658134208564) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 1022399588180606988) (lf 909411) (lf 909411)) (node (lf 3522871) (lf 6789149498030877360148) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3457347) (lf 1153024868632461332) (lf 1597573)) (node (lf 56628540203047) (lf 1135020364855738446) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 8265069186607118663734) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1022408384407977998) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3408241) (lf 7010591498306157215776) (lf 9597722763)) (node (lf 401449) (lf 1144037459715145824) (lf 401449) (lf 401449)) (node (lf 101553901350691461164236816) (lf 9371909862027747311674) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007267) (lf 140754333990944) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840614172431630340) (lf 138547525812270) (lf 7969930279830390702118) (lf 83418980840614172431630340)) (node (lf 3825655849) (lf 1008908577555300398) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 963883575726997582) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606975724) (lf 140750105829436) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12684894357) (lf 981886982408585274) (lf 1153035866567475262) (lf 12684894357)) (node (lf 1441185969646010400) (lf 1080966172666970164) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859747) (lf 9371972927815693402198) (lf 1859747) (lf 1859747)) (node (lf 3227927) (lf 6493992582353198022670) (lf 3227927) (lf 3227927)))) (node (node (node (lf 565253) (lf 3457359) (lf 6789194535126662774806) (lf 565253)) (node (lf 7046766631) (lf 131950321729620) (lf 7046766631) (lf 7046766631)) (node (lf 5436448781) (lf 9371927874227233570870) (lf 5436448781) (lf 5436448781)) (node (lf 16980484301) (lf 1022408384810631188) (lf 16980484301) (lf 16980484301))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 882793494874718240) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 1080990363466727526) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906933904) (lf 9298194943326812946490) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7852564565) (lf 1022421580158320678) (lf 7852564565) (lf 7852564565))) (node (node (lf 7896026202252887867526) (lf 123154228576308) (lf 7305766433879904206896) (lf 7896026202252887867526)) (node (lf 105016045559979) (lf 1080977167783411758) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389353549) (lf 8855446074954330406990) (lf 8389353549) (lf 8389353549)) (node (lf 9445881521099734106302) (lf 124808529248336) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819112079) (lf 927853682484691020) (lf 1153040265822011472) (lf 12819112079)) (node (lf 97926681079912863791333380) (lf 1035941170838618164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 8855473103149164445786) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 1153025967741452302) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204805) (lf 3342681) (lf 7305631313796454940698) (lf 204805)) (node (lf 352291) (lf 1135024762902249558) (lf 352291) (lf 352291)) (node (lf 44535523106831) (lf 918836584202731578) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 846759199962005526) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 131950455947269) (lf 1153018272636338212) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 1144052852743716988) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704818709) (lf 1035940071327039564) (lf 5704818709) (lf 5704818709)) (node (lf 2023607) (lf 882802292242808880) (lf 2023607) (lf 2023607))) (node (node (lf 10805780629) (lf 139646432870407) (lf 1153040263674527792) (lf 10805780629)) (node (lf 8389107765) (lf 1035947767908483118) (lf 8389107765) (lf 8389107765)) (node (lf 17114554583) (lf 1135024762163740756) (lf 17114554583) (lf 17114554583)) (node (lf 3260675) (lf 1153011673955860492) (lf 3260675) (lf 3260675))) (node (node (lf 6509830161) (lf 1008918475777507404) (lf 6509830161) (lf 6509830161)) (node (lf 127007486173379) (lf 1008926169741606964) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243913) (lf 9298194966416557129828) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408175) (lf 7674566191972782178324) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384581) (lf 3408231) (lf 738678306798600224) (lf 1384581)) (node (lf 11068532859376584917004) (lf 1144034160575987719) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 44535523156041) (lf 9298086856935755857978) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153054011731837104) (lf 1022425977399590938) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1812127763) (lf 117656804573230) (lf 7010555472807673069606) (lf 1812127763)) (node (lf 105015777091735) (lf 837769590141796398) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650887) (lf 9371927886321861476428) (lf 16577650887) (lf 16577650887)) (node (lf 1153056760913395896) (lf 1022431476971077688) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1794203) (lf 1035927978913873974) (lf 7305766440476973973564) (lf 1794203)) (node (lf 12819325111) (lf 1144052852273938478) (lf 12819325111) (lf 12819325111)) (node (lf 17248821465) (lf 1080990361923141716) (lf 17248821465) (lf 17248821465)) (node (lf 3260685) (lf 1153029266142167052) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 1144026463994478599) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 1135039055815114804) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1022408384273760268) (lf 614443) (lf 614443)) (node (lf 3277113) (lf 7231916391796985692180) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3440955) (lf 6936804515414115024916) (lf 155655)) (node (lf 125905424130211) (lf 981897977390645326) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270279) (lf 8412553067204515938358) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1022421578413490188) (lf 1941707) (lf 1941707))) (node (node (lf 1384601) (lf 3211625) (lf 1153012774809681952) (lf 1384601)) (node (lf 26941189316623) (lf 1035951068523839584) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 1026922976333430842) (lf 62128917192783) (lf 62128917192783)) (node (lf 974965) (lf 1022413883174158368) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 123154362794030) (lf 7231952430489609371686) (lf 10403111059)) (node (lf 105015642742935) (lf 981884780365135918) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9371954907919625748556) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 1022424880169648188) (lf 1040507) (lf 1040507))) (node (node (lf 14698111123) (lf 1135007170716205110) (lf 7969876248729490063420) (lf 14698111123)) (node (lf 4228358201) (lf 1008906378532012084) (lf 4228358201) (lf 4228358201)) (node (lf 141302345441489) (lf 1144052852273938516) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244303) (lf 1153002877996924942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3293509) (lf 972858890352525332) (lf 1204363)) (node (lf 127005875314855) (lf 119852807913477) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504387) (lf 1026920777310175286) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 1022424877082640398) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3359091) (lf 1153022670414479392) (lf 11476787339)) (node (lf 16107577512) (lf 1080989262411497477) (lf 16107577512) (lf 16107577512)) (node (lf 123709085556937) (lf 9298140900131284402234) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 1022420480512458788) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 102263507337268) (lf 7674674293757002055728) (lf 10256632912558071889926)) (node (lf 12416639145) (lf 112155823800366) (lf 12416639145) (lf 12416639145)) (node (lf 6107521051) (lf 1135020364117213262) (lf 6107521051) (lf 6107521051)) (node (lf 2089087) (lf 140752723623998) (lf 2089087) (lf 2089087))) (node (node (lf 103364831690900) (lf 1026922978682372154) (lf 1153030369411907652) (lf 103364831690900)) (node (lf 13356277955) (lf 963882476215304244) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 9372026971011221946454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195163) (lf 1153012773601722382) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3342673) (lf 1153018271696814102) (lf 1105927)) (node (lf 7046832169) (lf 138547525812308) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 9371954895824997842998) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 1022421578950361108) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3359103) (lf 140748226625568) (lf 13892706443)) (node (lf 837769598262853778) (lf 1144040757645852677) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107619411) (lf 927853679062138956) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 124805710676006) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893719) (lf 125353386082356) (lf 7305793455477668479024) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 125351037141038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101288663) (lf 8855473096552094679118) (lf 15101288663) (lf 15101288663)) (node (lf 17249067233) (lf 5903597691702104670220) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269911) (lf 963882476215304197) (lf 1269911) (lf 1269911)) (node (lf 918844288368394372) (lf 119852807913524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 9372081016405773746266) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 7969930266636251168782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335897) (lf 3318163) (lf 1153018271965249562) (lf 335897)) (node (lf 12550758539) (lf 1035947767908483077) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 8486421110491804434490) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510795824) (lf 1022435872735952918) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14026940559) (lf 9060122670) (lf 7010609514903689986084) (lf 14026940559)) (node (lf 34638441930775) (lf 112155286732846) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 8265105227498765598796) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781943) (lf 1022435874480783408) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139161) (lf 927841587856785462) (lf 1153024871048380472) (lf 14564139161)) (node (lf 1564735) (lf 1080987063388209198) (lf 1564735) (lf 1564735)) (node (lf 1761487) (lf 1080983764853276756) (lf 1761487) (lf 1761487)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 15100813457) (lf 1035940071326973957) (lf 15100813457) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 1035951066443415604) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 9298240003512342544486) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424565) (lf 6493992585651732906004) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7969822183543728963604) (lf 548875)) (node (lf 125355399856260) (lf 1026933971449659397) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819716) (lf 918834385179476022) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958091) (lf 1022435872064864268) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 3342697) (lf 7231916398394055458848) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 1080987063388209159) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 1144016568389894202) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 1022421579755667488) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 126452763508782) (lf 1153024869840420902) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 1135007169977434158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 9371972922318135263308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089211) (lf 1022431477239513148) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 918836587625283642) (lf 7969930291925018607676) (lf 10805797013)) (node (lf 4228325409) (lf 1144014369366392884) (lf 4228325409) (lf 4228325409)) (node (lf 827491) (lf 9371927891819419615318) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 1153006176531857422) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3227975) (lf 6789122477532624715798) (lf 1597587)) (node (lf 8486322021408760414342) (lf 125353251864660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436448843) (lf 1144014369366638646) (lf 5436448843) (lf 5436448843)) (node (lf 1024109) (lf 124804100063246) (lf 1024109) (lf 1024109))) (node (node (lf 9887797105876965343236) (lf 3506547) (lf 846764697855688736) (lf 9887797105876965343236)) (node (lf 131953274978448) (lf 1135032459349426276) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178579089) (lf 8855446063959214129210) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 1022435873675477028) (lf 1859763) (lf 1859763))) (node (node (lf 10256777044238822162438) (lf 112159246352436) (lf 7010609521500759752752) (lf 10256777044238822162438)) (node (lf 34638710399003) (lf 1080976068271767598) (lf 34638710399003) (lf 34638710399003)) (node (lf 120410684874907) (lf 9371909873022863589454) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884832075838) (lf 124807723941956) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805797015) (lf 1135009369000722437) (lf 972885278631592004) (lf 10805797015)) (node (lf 14161600707) (lf 1035940071326974004) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 8855446081551400173658) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 7674638246268285353998) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3473751) (lf 7674692293861860409366) (lf 581639)) (node (lf 12416524455) (lf 981902375571374166) (lf 12416524455) (lf 12416524455)) (node (lf 936861435992506508) (lf 9371972910223507357750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523735119) (lf 1022435872601735188) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214731791) (lf 3473791) (lf 7305658340891777351716) (lf 2214731791)) (node (lf 31339638464533) (lf 1135039056419192944) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569923) (lf 8412643151291691417676) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 846773493613166640) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 131950321729588) (lf 1153029268558086192) (lf 3825475609)) (node (lf 4094124085) (lf 139646433132590) (lf 4094124085) (lf 4094124085)) (node (lf 15101255887) (lf 9372026966613175435342) (lf 15101255887) (lf 15101255887)) (node (lf 141304224686305) (lf 6051198665889813790732) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12819030159) (lf 981896874993221637) (lf 12819030159) (lf 12819030159)) (node (lf 1026932878649892996) (lf 131948912214068) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1108016365720846502) (lf 8855473106447699329120) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375405) (lf 5903633724897170210836) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1106053) (lf 3375461) (lf 1153025968546758682) (lf 1106053)) (node (lf 4094042149) (lf 1080983766262743130) (lf 4094042149) (lf 4094042149)) (node (lf 16040730831) (lf 927843783457488954) (lf 16040730831) (lf 16040730831)) (node (lf 141303419363505) (lf 1022407285701640218) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879587985) (lf 102263641554990) (lf 1153025969217847332) (lf 11879587985)) (node (lf 65425170161703) (lf 119852807651374) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384979) (lf 9298122895628379537484) (lf 14564384979) (lf 14564384979)) (node (lf 16577667257) (lf 140749300523056) (lf 16577667257) (lf 16577667257))) (node (node (lf 1270046982567772170) (lf 981884783251111990) (lf 1153025970560024632) (lf 1270046982567772170)) (node (lf 4228309039) (lf 1135032458745249838) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1035951066443415636) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 7674674273965792755724) (lf 3227913) (lf 3227913))) (node (node (lf 87650737709102135901454371) (lf 1080976069681348684) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4899528773) (lf 1035953265466703924) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 138001326563388) (lf 909421) (lf 909421)) (node (lf 3408183) (lf 7674584206371291693076) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 7674692292762348781588) (lf 1138821)) (node (lf 56628003282983) (lf 1080977169327194190) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214723) (lf 8412634131997808754742) (lf 5302214723) (lf 5302214723)) (node (lf 2056395) (lf 1022399588314824718) (lf 2056395) (lf 2056395))) (node (node (lf 1812062219) (lf 3506539) (lf 792721502327144480) (lf 1812062219)) (node (lf 3288719377) (lf 1135030259721961479) (lf 3288719377) (lf 3288719377)) (node (lf 101553310987325458780586000) (lf 8486466146488078221370) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 1022435873407041568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801155093) (lf 138546786975749) (lf 7305793449980110340134) (lf 46732801155093)) (node (lf 1515577) (lf 102260219002926) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 9298239989218691383372) (lf 15101272279) (lf 15101272279)) (node (lf 14020088513050675347516) (lf 124807187071036) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684845205) (lf 102263507550266) (lf 140750105673788) (lf 12684845205)) (node (lf 4094042145) (lf 981886979388424244) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 9371954913417183887446) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 7969714093854136991758) (lf 3326229) (lf 3326229)))) (node (node (node (lf 106501) (lf 3490125) (lf 1153009475603660822) (lf 106501)) (node (lf 2751782949) (lf 126452763508820) (lf 2751782949) (lf 2751782949)) (node (lf 5436448837) (lf 8265123229802647207990) (lf 5436448837) (lf 5436448837)) (node (lf 16175177933) (lf 1022401787740766228) (lf 16175177933) (lf 16175177933))) (node (node (lf 918813498284261508) (lf 3187075) (lf 855771897110446112) (lf 918813498284261508)) (node (lf 3959873587) (lf 1144039658604183652) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 9298185936127558189114) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8389566565) (lf 1022418281623388198) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 9060384820) (lf 7969840213335401267248) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 1008919572671741998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402715) (lf 9298140911126400680014) (lf 8389402715) (lf 8389402715)) (node (lf 17249067199) (lf 124807858159686) (lf 17249067199) (lf 17249067199))) (node (node (lf 10805764239) (lf 1144016568860000314) (lf 1153040265150922822) (lf 10805764239)) (node (lf 55531042054213) (lf 113255335444532) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062975421309026468) (lf 8855464095949909688410) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3326241) (lf 7010609502809062080526) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1630343) (lf 3227993) (lf 1153025968278323222) (lf 1630343)) (node (lf 828759099802173604) (lf 1080981567239487574) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1062963875027648652) (lf 9372026953419035902006) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114734831) (lf 1022408384944848918) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473613) (lf 100064618266629) (lf 7231916400593078714404) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1144046255204073479) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852466261) (lf 981896874993287244) (lf 7852466261) (lf 7852466261)) (node (lf 2089207) (lf 855780692867924016) (lf 2089207) (lf 2089207))) (node (node (lf 10805780631) (lf 138547525812276) (lf 7969930285327948841008) (lf 10805780631)) (node (lf 68723570860085) (lf 1144031961552699438) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843407) (lf 1026938369496236116) (lf 1843407) (lf 1843407)) (node (lf 3187075) (lf 6493992581253686394892) (lf 3187075) (lf 3187075))) (node (node (lf 855771900466610318) (lf 1008918473160097797) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98530627489893313900199942) (lf 1080981565829988404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 9372026976508780085344) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506477) (lf 6493947549655459119124) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646727) (lf 3506533) (lf 140747823972378) (lf 1646727)) (node (lf 7315169293) (lf 1135026961187028999) (lf 7315169293) (lf 7315169293)) (node (lf 13893165199) (lf 8412643141396086767674) (lf 13893165199) (lf 13893165199)) (node (lf 132507057660081) (lf 1022420479841370138) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1204243) (lf 8926167086) (lf 972867686445547556) (lf 1204243)) (node (lf 105015777091763) (lf 131948911951918) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441649815) (lf 8486484170782192386124) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248755897) (lf 1022421581366280248) (lf 17248755897) (lf 17248755897))) (node (node (lf 1269907) (lf 1026920779524898870) (lf 936849884542795832) (lf 1269907)) (node (lf 69823216705591) (lf 1144040757645852718) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1080989262411497556) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 1153025967607234572) (lf 3178765) (lf 3178765))) (node (node (lf 11476983971) (lf 1135019265344110668) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 1080990361923141684) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1022401787203895308) (lf 909387) (lf 909387)) (node (lf 3178809) (lf 6789194534027151147028) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1153025968144105492) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1144027564110495822) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 9298086854736732602422) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 1022413881966198798) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403029131) (lf 3441009) (lf 7305739403486046912544) (lf 10403029131)) (node (lf 401425) (lf 1035953265466703877) (lf 401425) (lf 401425)) (node (lf 123709085573325) (lf 8265123232001670463546) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007251) (lf 1022408385884373028) (lf 2007251) (lf 2007251))) (node (node (lf 10182981059645284720644) (lf 139646903238702) (lf 1153035864956862502) (lf 10182981059645284720644)) (node (lf 3825655833) (lf 1080966172666970158) (lf 3825655833) (lf 3825655833)) (node (lf 15101272217) (lf 981897974504915022) (lf 15101272217) (lf 15101272217)) (node (lf 9445872513900345131196) (lf 140754334220348) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684894349) (lf 1008908580172857402) (lf 1153040264614051902) (lf 12684894349)) (node (lf 1441185969645944864) (lf 1135009369000722484) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876069) (lf 8855473100950141190230) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 7674584203072756809742) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3490127) (lf 6936768487716607623190) (lf 1155205)) (node (lf 3288670245) (lf 131950455947348) (lf 3288670245) (lf 3288670245)) (node (lf 5167947789) (lf 8412724203990356328502) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 1022413882368851988) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 1153030366995988512) (lf 9961593089371192508422)) (node (lf 12282388643) (lf 1135033558256893957) (lf 12282388643) (lf 12282388643)) (node (lf 8855446076609772716176) (lf 9371981919621785370682) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852564533) (lf 1022424878693253158) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253401) (lf 123154362794036) (lf 7674701315354766327856) (lf 1253401)) (node (lf 105016045559963) (lf 1135020364117164078) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510256205) (lf 9298167932724164952142) (lf 6510256205) (lf 6510256205)) (node (lf 17249067261) (lf 140752723771472) (lf 17249067261) (lf 17249067261))) (node (node (lf 1319055) (lf 112155823800325) (lf 140751447851088) (lf 1319055)) (node (lf 97926681115941660810297348) (lf 1080977167783411764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427989127207) (lf 9298194960918998990938) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227941) (lf 7305793436785970806798) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335877) (lf 3359067) (lf 7969714100451206758426) (lf 335877)) (node (lf 483371) (lf 1008926172358901850) (lf 483371) (lf 483371)) (node (lf 61028331806735) (lf 7896125300132025040954) (lf 61028331806735) (lf 61028331806735)) (node (lf 1974385) (lf 1022420479572934678) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 138547525812229) (lf 7305739405685070168100) (lf 5436219409)) (node (lf 93091568025198314593222676) (lf 1144052852273938439) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 1080976068271833164) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 1022425978875985968) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393365) (lf 139647037456436) (lf 140749300367408) (lf 12416393365)) (node (lf 1024061) (lf 1080983764853276718) (lf 1024061) (lf 1024061)) (node (lf 1794263) (lf 1144031961552699476) (lf 1794263) (lf 1794263)) (node (lf 3293443) (lf 6936723446222775697420) (lf 3293443) (lf 3293443))) (node (node (lf 1297089471455625232) (lf 1026932871938015237) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 1080983764853276724) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243881) (lf 9371981942711529554020) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457327) (lf 7969714097152671875092) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1153011675298037792) (lf 1646725)) (node (lf 11068532865974057385996) (lf 1144034161180262490) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 53331750412365) (lf 9371873833230728282170) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 1022435873004388378) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 119852807602181) (lf 7674638259462424887334) (lf 10134659219)) (node (lf 135802505339063) (lf 918834384642424878) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430036119) (lf 8412724216084984234060) (lf 14430036119) (lf 14430036119)) (node (lf 135256306548920) (lf 124806918635576) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12550627475) (lf 1080963975053443126) (lf 7674701321951836094524) (lf 12550627475)) (node (lf 140200551866551) (lf 837769590141796404) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101272225) (lf 1135033558256894036) (lf 15101272225) (lf 15101272225)) (node (lf 3293453) (lf 1153035863212032012) (lf 3293453) (lf 3293453))) (node (node (lf 6778298403) (lf 1144026464598868044) (lf 6778298403) (lf 6778298403)) (node (lf 7047094345) (lf 1144046255204073524) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 1022413881831981068) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3309881) (lf 7674638249566820237332) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p38603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c2629d8db2a60f14f4683530587f21452981d2e70ed94bfe29b92fea60314f429b89dc9ac335842a28cf2a5ff14f429d8cd8a5fb03e409447798ef24bf468285391ae54bf6299853519c11de66d88cfb0a7e35a20bac1750ef14bee259808ca5f31b2c3698c58a5ef0bcc97ac8cd0fe322d43f852f38d7e22ae45a88ab0d2d1f9645f87e490af22cc42b52f18f5a4bbe45b8782a5db215c975c8b30f6130261b6837118114ba644088088b871b4427292390b854b9e45c8778a5cb0c440e9830ca5c714cc64652e182ca4b7e077808ca5bb14cc52352db93ee14e452352d9881a1be296bc0f101194b4634d86a325a21bea532ca6514c602323b8c771023622643c952d58a2a4886036922110b14b4e3b788b310854b46306867d0cf603cc967c25505491efe45987bea59b2adc55c808ca597039c04652c9a39a0e6a963c16701194b1612f8359066d4b0e0a2815309cd4b0626483af07c54afe16282c324bd4af638786df0cb61cf295dc70b06ee21aa956c7092559213645a884ca57321b441f52b782ce095495ac0f301194ace40d880ca5631fcc440c8a311011f7e2ff87df101148d6385837724694abe14a828ea55b0db439743e187c21732955c8c710061cae383872b0d220cca954c4bb11754a9e385836924694a9607984bf01160aba91dc59124754a8e36586490e514a8630986ad0a614a7e1ea85c2a53b175c332529b894211e294cc35f252f0a541cf52618e26471c1a491c905860b1493047a5916e1e9294ad22100d9471e389861904ca099c8e347fb8f6222cc3fd47ff90ce1ffa3b4c7690f9d4a4e31b867aa523190c394528f912a17fa45ec7050d9a1cb23b0c76111794a362408666a5170af492052898ed222ec38b528782f649e242fc8c910bd4a16383872ea507193c3974d9f8e26367a940c8bd117e204a435c6cf0e591d963b2886aa4ff190c93ec6cf0e5148de38982bd246d49ee28384e6a4f31c4c15e837d06890aae91687da854f0aac04182a6a4ef1ba409d8314a4eb226c33352738ca21c1c367837b0e5549c68eb926f8e0e1b2c324872a8b8f16442e3526d8b3219741f086e50ba949ae3a0873ca4d3092c2da5267a3aa1ca2448c769112217fa449c5ff051a224c45f87dca4cb16642ce822c90c71d94431524d8e264932931c8bf10c1498621484270065497e211841f006549761508664a4b721fc46652598b36167401952578d9a1ca292ac185031200ca929c71b0c35494645e88bf11391d5e3ab8783017d493e8e5889aa49b0d8c392524b8c864926383872aa48f0a8433352458b2e1b1c31c85b4a48702e423c52418dd204ec18751d7a45a231a3f0c59123ad1d9e3b387e08ec71c1c3b1523f87260bc243fc8b510fd48f6131828ca45f096c91751d3a3a617fa91dc3d50b8d48e644088a3109d48a607582ac8ec7096c1b987628e631cc4914828c8fbf228c44a47638e62233c3b187df052a0a3291bc37d068548d615b8332a467130c27247298e0e1ca2918c263245f0a6c146522d919222ea915c8a30fbd48a63ef88a3119d489e07f8122a44b0154115522380da1ff4910c8990ee1487e16086b302160c3a90ec3a707c9082e021824b0415486e17e832aa4330154126822aa42f1e3c0bac8b90f5d05ce0ba800b02e5485608281030d65484e27784f30d65484690890890492425a908c245048e4292907c10f0a5a134a906c04102be0232905c1f10411082e0f8820aa413015c1d6841d07c5481e2cb859b0791430690390bd07ee4302903c3ff07f642ea239c473240a0fa41f3846b074e1132902c403080a1132239c4732389421620e861aa0fb41e4842823720f941e611e824320f1480e123824320f5480602a824f011913f6210861a89f313f427c86b2a3ff101423584bca18f431c33090c2a3fb1cdc84c47bd91721ef28fdc24b00aa07c411751f980aa0934118482b916e20aa8fbc70d0c721b1c38f51f3915622d440351eb810214820c5c4c30a0e13920c3c187031600ca25dc8c9100512d625a80850975477e2c786bf0c56477a8edc319073936f62cb85b29b3f0d141a386a10c121c926bec79d11661e1a6a3c6e90d652fde149827e900b367c6f38de9100a476c6de48058e0e05f46a388cb0ec220146be853f1a222fdc8fa4d9f8c5e37a46cf876911761c1c1af91eb0e2d47c638884210a61367e6f488c723e2379c6a385371b79351e383855f0ac2367c6a386cd23ed47c64018de90e0e47c45fbc34d06c632ec5fb825f06da47828f8cde90e1a22448f98dbd02fa47c48fa8d110c621c3438386070c1218e48e48ddb0ac232ec2c78d4704be193c20985fea3ef193c39451f58e1a18f421087250d3e14c28f9c70d0a6a344431e91f18d861c928f7c8d3073e20663b38818a3db102c37c51eb8d7235f28f4c6bb0c5e0d8438b51e38e0e47a28eec70723c61da445d91dd100a1d8446591e98e5a1cbc34385ef0e2d477619a868d23b9479e46591e5917e20128f1c7071006231c19a86910e59478615a8332a3bf080c2d751dd866e17cc38b4b738ca22dca8edc5331af94766383865104b6475e39591d58bfe232c8e9c8bf112547461d384030d8a0f2a8e7c2950ca20dcc1cd872b239b20448e5c8c9118d472629886b10691471e29884cf09a200ca8e2c3ad07d5470e20983d508c547060408087055d) (ReplayFast.packedGroup 6 0x433c472806f00fa49942cc89231d9208744a550cf808a4c748f9894311ca252c4ad86270d6e0dcc86548c7845616641008045263a4b4446393030d4a011498e85992646433a463c20106ba1aec11586a50b32011498e92d123e643c48d383731216243c31388c6a34f0df479350f1956e247c03c804300fa0a9410182951d4108ae10092d121e208aa888d1730e0a250c47289270c4e1adc3288353234d3d7e32c867c845701e403e822b1ebe252a115c22b11ca0dcc022931d12861adc31390cb86be441a115d32500de01f400d9321045643d4022931d0b8a1b5c4b9c783039a0704955496f92de14dc4b945c580de01f400d822b008601144c4891f156e2b241c289b706de163c32686d3043a4444865835304c6168495392e90b894c964ad86d726470e043c153218dba4c36986895aa1e30804022931d00de006c03e826b045643d498190f0a63f47341ce522d8e4e01ec03e832b070a1aec1ae9173245a0c648b753038d760d74981890b11d2243c3138371220d4c0e1ae86bb0e0a0dcc91686cf0632473a916c97712f6189c88350f180de01f400d826b045643d4022931d25a243c486786d72605433e03d807d065601bc00d822b1312247c55b8ac90632087486750f180de01f400d826b045643d403d832b25a248b498f8989070a247c564836f21e14c7e36b8783039a4aae020803f034949c613192a6a3c3098c8f0522d808a4c74968922d0dae1e0c020803f24e20cfc0d25271808200fc0d6522da4e22ada87ac6d91fd909ae91682010d76011498e807900fa0a94944826b12162a841ae8373112b18bc883426b8c4e080c1b0858f00f201f415286bb0e0a00fc02180450e2e43d47ae90dd118609ac14a88a3121e225432485ff087e104422a88f0a45b4b4436e92ab2606011498e922d156d4c0e0e08782a45b080402192d1245a0d94981522d8dba01e4021807d23e6247c152922ca5571b7410086bb008a4c7403c807d25a24aac485835d261a2adc1b982a5251218bc8838aa0a61b0e0c3c152ab8dba080403c807d25a20a9494492ab06ca010c981c361040643b2955c07900fa0a9431386bb23e649c41b08203008641fc86e82950722441c48752898caa19f2938c07900fa0a94021891f245b0a5410190dca3e70dfc3c151a784c645e638b922d255520f6451883ca2e70dcc1b688ec918f1c1436586490e2e22ec46488c70e5144669448802a22f231440c839aa20f1c149388716a20b136c98650f7a23217048d350cd840643327acc2031eb143ce16386b2a1e3087418c9104a1cb234c93750cd8c56163c35f835b05660c642d4887585ae21d445187e89fcb097c1a892a69eb31afc2c7862b052a096c1ad85a904f62a5643988b50fa5296e14a8a9491c30acc18c82f08fc348ac40447dba3e61a5a3b7c8c90fb5080610080431d660804022931d155e3cc42d08f448e5f08dc76345dba60601b2100c045263a2abc521872f040243c44aa85db12321dbc01f8043008a034c06680bb1eb63d6450d83b90fc11dbe03e806f003608b4560801d00fe1dbc1dc89f509ba3f9487283e48edf01f4037801b045a2b0452d88e1007e0074021804500fe3d64866808f07ca1dbc22c80be9f3b1964251867a8fc312844fa45db9232441c7ce42018e5e2b043f089551486011498e8aaf0082010c2ed82011fe243cc26d90f70dea0c84871510792aa011498e8203155d3e7603c801700de010c03e8295054a19f47ce8659019143c61018954a19b010c02290cd21e6170487850e58cb2128433d47838cae1cf23b7c041007e00d402180450f0e1e0c45988b70ede1ddc03681171e9e3fac1dc80ae94b7010c02285d9076e43ca397c7e10d3219542e6867b08d6296c4c287e10d323fb432a867b0b9a01e4037801d00fe0f8c2a984b721ca1cbc56e50e5a57a13c417d870094b7011498e8a5b155d433e02180452192442c2d091069fdb19542e74a5b85c2255403d8043008a01f418c832b22f243942d091728fc3011498e8aaf25a21f8456e86d70cae1be439e850514b529d625d881094b7163c037801b003a010c022807d00fe158c2b4856b070629d452d8a1b07c624641158985098e194c2e68ac107aa08742e190cf0b42445a54ac25b05191f863f08a1b0cb219ec25184a113ea2a5429f8a429f371b6c28b86f88fc3011498e8aaf00f201f43f08ac11ebf1954152867c8fc318ac00b845900de01e40648919003601f42de86cb045a3fb43f089851f360d6c4aa47e180fe007422c806f0b7a0f94365825b0c9e1c1c01f804306f608743f0873104de09c47af4fed8d962464327834d1f36261410e87629f371c1c36e86fb062e473a3f0c6cb0c9e1c1c1bd821d1f36433c23087e09fcb01040218ff11fda17047f2531d8b2e4c82397c4a1143611ec022931d0822183c309872f263e2abc990c6c50b654c7e56086cb0b1e24641b9862b23b120fe03c807d05491cbe32787070db217341e88463107e21b4468872ea63b00fc02284548e5f1cbc1b98918a637228c43a475780921d5a98cc8b30ede01b23dbc84703be203c3db52d3a5a601b298bc873116a230298ac15901194bb69768512a6270ca4046531190a61e6645b8798a61f147c04652df82c64b7a454c8bf11521a5a3b8c77100d94bae0ef92eb0f394c36982811b261721543c7c8b90f1d)) (q (ReplayFast.packedGroup 6 0x4d9e2c886d31155232632988c8a6cb099c1a35363a6321e1a93dc4c324f51fae3f58696a6c3093c118535f852a0e6a9aec081097d4d6e3c7876aa6b318ec1e55261830649829abc18323e14d561a8825f066d4d4e0c18d9ea5a74b4c24c4d9f86c6367a9a8c6d9268d4d3e1d583c6a69b18bc1af8716a68f17342e9860124d24d1c912534ba3ae1c5a9a4c1f504114d1e0f885b4a68b0e9c1f153438e2e4aa419a47bb90a21eea97ec65b0dbe101c2e650bfa18642fc22e8f98905b20b440e83bca5bf057c19552c58776203c036529f8c721b1c38e43c58c760f146de528f9152232a43bc63910ed49ae36191c2a45f0954195521b8eda1f2c10f505f847a4c6282ed05d09c6417a907c2031171482e3ac8784a3e704ac8f0c7990eb921de3638dbc9093212443b48af88fe22ba8e7c63d0e3d472631e8722a38718f438e4f278d861bea41dc83b109a1392464c25b111922fe1d383e691731afc79347318e0e1cc22e1c5910b8522de021920a916b1c1c8e745b38b2e16ca459c6d1253d1d8e328876288e7015c23948b18e264722457c64b238522b638791f2914f1c2c8f048a380964bf2450c25525bd226638592c4912f056490d488f8c8e48ba445c70f24d521ae383886a911313bc90743378e160cda2d3c58f0b4d046601c8118840b00ec10243bd807a0ef21ddc03d07750efe01e83be815f00dc057412b809604aa094c04b025104be025812e825b012c09641278096049a08ec039023902f602480bc817f012405f40c38092030a060c04901810886026822084470134111421f809a087a08fc039023d0f0601e83c0844b0134112411b8072046a1ecc04f07b10f6e02783da87af013c1eb472d8e0e1cb23e8c8bf0fa121c645f88708eeb23243ba477391921dca43dc8c910f51fb646487ec802b226400a4825913220923e4c8990f911df644c877c90db2264445478991321e22422c899108920c644c88308eb722cc3ad482f91662222411c8b310451f1e45987c68f3b22cc3ce479191661e4240dc8b3105d1fd640d87f48fd7206c3f547d990361f62428c86d10a121264368848906f21b441b488d91464a3a1d2c8a3074921ce45188a083df22d40f747e7916a1f9a414c8b510e5203e407882890cf203c447485d901e2172423c80f108d20d640788349043219c44647cb90ce1f2a3e0c8670f811d6645c8758903b22e441047a791721e9a3aac8b70ea91f0e45b87c28d2f22c434b47bb915e1a5a3dcc8ad0d2d1dd645386968bff225c2ff43a5903a0e920f7c7bb03dd1dce3dc81ee80db1dd4036476d8ee601b23b5c76d00d91d763b5806c802b1d7400a475f8ebe00523adc75b00291d663ac8014a683234c9244861919622fc4308528a5071c1c94143338e160cca19ac70b06690ce638583388a531c2429445a98b1e16a22d6c58f0b5916ae2c785aa8b5f163c2d748c78e1e231a3c1c70f0f053fb62cc8feca1cb18dc87242018c6e0802960c05725814cfe1259224a4d3165c93452278082489a90ec05724394cf63279256845b0154116422f80aa08ba119c05504650f9e02b83e687d7015c1f543e580ae0f921f1c05707c50fa602b83e8a38b015c8e2473d8e1e1cf2118c05504610d2e389834a8a631c4429847218e1a1c82064c051019117562cc85d4827b014c09e40b7807e02da091c041024516d62cb85b48b73165c2dc45d38b32174a2e8c5990ba1173e2cc85ce8b9b16642e6420980860822108c04304210836021820c841f010c10743c9808a0f221e3c045078d0f3602283cc879701141e543cf808a0f3a1a1c71306850d163898344868f1c4c1a343498e260d228f4c70523d116de2cb85b68b77165c2dd47258e1a1c92391c70d0e451c7e386871e8e3b1c3438e53298e0a4ca2987c705261d44460219110a67718cc98e52a18e224a82932c05524c9481e0229206a3a301148e84f5d84e609bc7ae47558eaa005299cc57f0a4102a6054861aa66f0a8414a8b78a66b0f9c2cd83af0d654cce3598111265d4cc630a826704ca1acc26584cd00654cbe30a932ea20b053401e9104a65f184c0559258a65b43ec89082eb207d437e8589167073244ea866c1ad034e027c05b50c98632433410190df0b824322995c69d0d4a1be2994c7090e16329a993c6c50b2e16d437d825324594c9636286f8a64718ac101827aa6430af41be9276a61f1c243838dc6a61b1b6c32c83e18b320f82981c58f0b2237728d8c6cb0d9a36828bccfbd050e445287bc32922f11c0e87b91b08b671b148f685b28e031c0434c8702a5d31634955c51d261d48b637c86fb234f059c1955179864e023288cc6dd064e1bea888c0750046083287ac05300aa0c52872c65909421a02099c6dd065204cc187480d901a206c87250f18e0a4462867c70522f1200e4c68545132d1da63b488029e4f1f8c16b8a87862e1bea4b9c6b70c4e1c5e382871692df166487a48c78dae1e0a44ac2d704f61f563f485c591461f52135c371112908ae876901d059e459a100c03f008a12ac22b406f8402011498e92d10456231c13586a50b3225cc03787830b8a45cc793406f870a158c2ac806f00fa49942cc8ec912de240429b890492df25bc10e8a870a6e29a24b9d111261909ae463822b0d4a16641008045263a4b44135922d12e61712463c22b0d4a166410092d1118e) (q (ReplayFast.packedGroup 6 0xc247e585010112022c09e802d01fe13ec117450186123f2c7e68501295204f2280c109009e3f1401780ff07ce13ee7c3804f1f8a01347d385c90d32474436294991f863e8426d85a114610c260278fc5009a3e9c7e6810902b604f407f91d10dea1b147c38fc31f6a082c182cfa1059e16844a24109809a3e9c0278fc51c6638c4084815b09ee101c182813d005e51042e583e6860b0c2418086fa82130c147cc804d1f4e013c7e28501294201347d3804f1f8a38cc71894a5005e00b4084822f09f6022c1f354a582ae01347d3804f1f8a38cc718813d09f606e40fc8fbd045e09341278fb1071a3ed2280c04d294e3e9a182c04f1f8a38cc718830509f652940278fc5009a52847d344fb89f614043594305809a3e9ca56804f1f8a0c140fc94a1045d52b6126824f1f620e647da54ab8f5e1e3c08c54a5809a3e9ca5394a52953056438054a786120c0437e54a5827a00b438094a3849e08baa50c5cb0df1489e0aa9226a93f0a2c87d549d849a174aa4dc6bb0d6e2bcaa4cc20b0b9d0d0e161826506852c9624684871649525e07580f308a1525637686f30d6519de33b86710c35524e2f588210f2952462638528a91f1b3c924548d84a60842a36c96f2512522c126946ca917195433d54898f121eaaa43c6dd061d5216294886311a24cf2a41c62f0fd74d2c394468584061faa341c6850c021a0aa40c637095619ea459c591116514b6358852d238e0d2aa3fd34d24a2519aa3ec2b30daa1dd2a3dc6c30e7e470aa3cd09321660e3485054778dba4df6389937ca8eb472c9515341a5664d02a39c22d061951c62eb864128cd51be12882a4a8db03cc152546ba49217e41995469854209eaa33c62524b91fae9e582b30fd547b68f683cea8cb190c1b693d6a8c70db412f93d2a8c30f5499e88cf107a118aa2fca7507355176150839aa8b7097c199545983e24892438c8711139515e8e59248a8ab1f6445254538c7636f22d3c5d70b4d514635386fea89f1aec1ab8716a89b493c394544b82c21482a24c183288f13248f84dcf900a373aa01d403078d5116145821ea88704f4a20c10b02121acaa1fc8350f1550f6a18875ca877136c07c811c88af18043078450889f115c303844e8f6f03743db8496a8730afc195541587de0e8c08d9415077550de06e94358f62077aa19c2ed0b82088a842c3cb078e18ec84254318f32049aa17c03701b21d72a16c6090c32114aa15c8350f45302e1b9836b06de302aa14c3bb101e1e02a13c08b01120caaa12c2a722b5508e8e08520a84303cc25f541f81da12f2a0ec2ad2837022c04385208023049c008821ea8331dec05754178c02183c2295415901e1e5aa09c60f0c021152a08c08b010612f23abc0970ead503e32f82a6a81b0fd498c540b8c421aeca04c35d0e2d501e4398816a80b110c224861a8627090401d804b028a4a52185c3130d520c2a9e2c0e12789500e290849f07c5500608686b2a7ff039c23680c8a7fb03e408d53fb8c764fe636285b48efb1df408d53f781f6046a053c0a701914fd623584ff07c54fce3cd93f18f1e046a9f7c00b015d4fb607c93eb82361e349f4c79911454f9e3e08794a7cb0bac0f58222a7c7023c9f1539782324e5c09453e3817e4f7c3c253e181fa05c4094879d0f514f7e97380aea7bb1e943bb472ba39612ec39553db902620448f291cb0e554f6635786a506214f5e38593d5111a2024467872aa7ab1a3c34993d3a4924f468f38332a79f094410653cd84a608329e5c2b306320b5a9e4c6dd06194f1e0a193a101fa1e1c3ce8128973f0d445cf53c5813a02da9e1d3c31ade14dc6b253c38a8214ec6d653c1898e130c6b453bf86be32c23edc7db114d4e4e9c9839aa77b1a44199507983aa128432c86370cfe1cdc83c841d277a107423c8567117e4eb422853bd84aa25bc9de9225070a07dc389861aa77b0bfc17d8feca77703f409353b9847208dc86c53b781a2033c84953a1812e02fa9cdc0dd01a63e427f5c039007a00ec7f55079894218dc32c867f04aa4e9432c84a10c6e19fc2cc939b04aa165c2ce820d0942107432c84790b324e8420183ed0856197c83c53b587fa3cf29d9c25527493b1679a8ec50b823d029d7c4d902354eb607592cea0f311640e981c1275a41e474a8ec31e563ab479e8e2b02a2013411e803d0b42033c9d85079a75e3a147488e9920f23a0c7298e19009a00f42d0814701a64ec63b688210bd94ebe06e81510aee1edc24c53ad9c5a3cec7968ec51e82399c74b804901a600f411e814325a54eae26384c31ad54ea631786b90e2d4e9e131828e917f100c45f53a581ca0a929d1c045007e11429d0c59b0ace0f9a9cfc255273b0214152539b85f64d829ccc119272f1e3c3cd53958ca249229c9c7d110254e4623f8ceca71f0af418751dba502476a9c0c24325294dfe15e837f26fe4e029c6c345068e1aa4308873ca7170af41bf8344a6e318a49b8477d8efa1e4a9c4c6c30df14e1e9988342a70b1b34396538398f611fc63453818dc60dfc39e537f8c220d2a9bec2bd0d651cc6328873087c3197437283e08b53080c35f85a8a6f70d5c45353798ca24a129bbc6c30df94dd615f822ca6e7080c16b5371877216ba9b7cbb108fe2efa8edc35d23b54d463629350a6db0274019536b85661aec9b35369843a0a32958d2b105e1) (ReplayFast.packedGroup 6 0x56dc89c8ff92b2e008400c81652b5a44d41ff81e7207e012c99c91332a7a551c0468f650196038ca178fab25de117404780beaa7b03dc2059131086e54f299cc40702ca13c499c41e782ca008400c95b92266101c27b808d03ce1482adcc10720c244e4ad6913502ca56dc7fc80392b2e008400c802f2b7244c42059547011a3d940658091281a1dec057842b078d56e60839061086e54faadbcff9028205340a5903f226e56d489055ad881a56b2adaced11daa56463779590ab67138ca959132ab63561c84543b588560fb42cf83b5079244c2ad7c04f0ee104c6098808c894b0f8c2528520ab5b0594078956cab571e64a9d55a985c204940108019005a032c0468167244a4cb2ad3c4dd077d5696a1583daab47008400c80e102420232ad0cd7d024d4fc60b295468a2314449f8885489f713ec28754aba956077aacfc577226a5676202846b07c5565eacb90d3048644e2acdc44d0ef1566689b86f72275565e11a802d04115656010801908124b5aac9d22521f5564637a9440ab1f08bc87d558b89b60f1c8985581874e100c1e340e981d206ec81f40e9a2620594ac58ff901d213740a080f90a42103420391352b0244caac5c1650336063c7b290610122562c290840d080e44d489980d92a9e561aac5c19b1eca063c830809101fa44c421f803d09c213c489983ef0746561c02580cd017a02bc3bd881b0f3a1d6c1ed812f03d208642de82e1046643ea074d58b0ef603e40a0811309c2228c3cd878f0236136426e9137226203a4ac3c1bf1f5503a627891330afe561c074906103223d9406680af2a9e02fc215913508b2558a074d58709e244cc205857f02d206ac074958f01a644d422385672ac5563eaa780bf226a1164ac6c447096d562e07c81410f221e7408d812909b213742709137226205942bf958988161482ac3c08f012e3d940c89060ab0b036421d80aeab07066c0c78f6520c2036421e9571812202baa83c1492ae14bae0a192eb02514fce0a093f32a0d560621b9414aaff0c04abec24f065555ee205808caaf311642388fab2aef023c06680beaaeb18cc33e48c78e8a231aab9c40707c555c607c921685ff10dc1dd42f785fe0bdc359556fa5ce207421f83bb001e02baa06c04f281955b600c8021011955ae0fa82c6aad3005c00f808caacf10fc05755658102020c17b832aaac7103407884b6aac3103423584f107c5557e36d86d907cd557602783a32589556e1d388bf07c6556632e85cea7ef05249fb40a38142028c30d555781f21e7409582e1058d5556206815b09ea1482aa9c28b0179554612588b6aa9f117405f554d8106022c05b802b078d1dc601c8770aa9700e40a683fd0ee155261d185c107b1551e01f80e9011955162068587097d550e1a7836b114d55061b6825f0e554bfe367837106324b249244779a5fe1de26b0c6331f391de63bc8d610a82150c66b52ffa5fe1de2a9fc0fb2a7b1374a0a553b89c604a2221c0ed0886028c05b43dd81f60b3c08c428380620f74116427984f217cc1415539809a0fd42e0876d0f96088aa9bc03b028e012c2009380aa6b050c07e92eb024d4c2e08d930b0a1d54ce23b83e2a3d702148f55531846e07ac10253ed82824fb2a97c4bd096e54b631b8454a42f077c90b811aaa57100c23b9344aa5308b401480c8aa4f00f41fc92949c97025c05e4e3d9c7a1704725552589c639a2a91c39107163b42a90c5a11ad93bd6a908ed107323bd2a90c395072e3b32a8fc0a524b1547606793c6aa37014c02a93d8aa3301c41565517988e0da4659551586da0dc4602551382f24962a7dd4fb1d463bd41688e40aa23033c715550f8cc23a52a86ce39029a3a5aa85c2cd02960462a84c1412a0f03e409355058d4a1abc18a90f5026a4cbaa7cc6a50d5e06f40db8314a9eb53d479783f71e791cbea7c872f1d61540e0a881491c9d54062cb859d279d53fe06f80d11c5553f61688bcaa9f753ec72282cb1c7553ee16682cf1d4d53e6121823d1d3d53de01e803b1d5153d61ff83fb1e5553ce06a80dd1c1953c63c380bea9df00e401e8e48a9db3cf42bb8f40a9d701340248e1ca9d3027406454e7a9ce3ba411c8ec6a9cf091c11e8eb4951f01345478ec6a987101ca6154e59c96138c71a54e381f64412a70c88d10120ce2988c1292622143aa6fc0cd252953760ba81dea9b7165c2ce93cca9b312ec3f154d788da0f92a6ac5a11d21534e0a18128a9a3013c0258e62a99f1a9435685990b36140c23583e4a99b13745e554b9a99652e474b54cb8aea15cc79d54c99d22136c74b54c78b2e166c1e554c590421db2a61c5990b3613c41f354c1a3ca0ccaa5fc409079152f62eb8f44a9770bac72954b98ae23a52a4cc6a50d5e16642ce9498a96f3ac472882cf1dfd52d620483ca878301b440783c0a96710240768447097d52c62cb85991af636142eb8d80866b232c8f28334a95f06dc18754ad9dfe0e6477454a99d46168477c54a78b2e16645458a830bae2a42547c5970b322a0454485d7151d529607684b6a93308b418852d98d4a1a7496c4699880e1be22e4c24d04590c2636387248213012c0848f8c860b056c27b813c821301347d3830906023ed4084804f1f8a489c7c391d10d8a3f0c10583051f9914061d383ca8613013c7e284ff061113ee4128858861304240268fa71f9a)))) (q (q (ReplayFast.packedGroup 6 0x1e6c97385e483cf13842bd91ea8243079c17f908b02623eac00480ff207e040483081212266033c0a180f7005e15cc0ef92eb0f5a138497783e32af711649d0412185fe422c0988fab019e001489a800901fe40fc0a1804b2b2e03dca9d83f30f3e4a54a93803722623d94076812083cf0bfc84581311f56033c0029135001203fc81f81430096565c07b8405081a10248999137226254eca93879e8263001489a800901ce0484898881b226e0fe40f38f652af61e6c40e958322660e8c0989138ab071014ad1557b8012001489a80e7103644dc07f903f05fe422c0a180f7005e04a4a9d84e12b8644ca0f3c009000a44d440d9137024244c407f903f05fe422c0a1804b2b2e03dc01780d503ce077ca93879f025254ec270959f2265206e010801902c2103404641e7824244c401e800901fe40fc17f908b0286012cacb87b10f664c64a9383ed226e0584ab64121800a44d40048409024255b2002c2ff2116002407f903f02024184acb80f701ba56ac4128f652b2600f4898800501c2079c89b857725d61384ad941e7804200640b0957a800b564c0029139001256ac17f908b01ba03fc81f81430202418407b802d1f56560c899954708ba1e1c40d879d07b2079c0935583ab2600f4898802f08060f1cac9803d2262100c07b800901fe40fc17f908b005e56ac06e8143085615d43db958325d5564e01780092b560bfc84580dd01fe40fc0a1810120c2012cacb80f70eba4a5497787990f6604a42709593226656dc7d593a108b20f8c20395af226d56de00480ff207e0bfc8458143009656ac06e95970eba564c89980f7020241844128f650042006407095b7226e0584ae4c407011956deacb800901fe40fc17f908b2b56050c02580dd252a1eccad7c57703bd564e00480ff207e03dc17f908b028604048308799024e0b8497780dd005a551c7d581d5225e0bb4ac95547812e553a412c091006e03740a1804b0eba4a543b587a50f664b9c0b881df0bcb14d405742ff801200840ae82ff226a1794ab695471eca2094ad5c3ff227120960809061012200dc412558388b213841f15339887a4f8a412c0ff207e038c7d580cb0096565cac1877b0eee4c6497781472a9e44dc99c91328bcb0bfc89a8009005a0fb44129137080e102c89c913322620e8c0cd95831eca1dec21e88230bca0ef2769c6ef0dea4852412c3ed05fe44d400480ff207e012cacb802f028e20948998403226200f4ad584e1076a3b4c3b555ab81fe40fc0a3958b81ee04a43cd8ed3a5ce560a412c00901fe40fc0a382ff226a03dcad587772b050bfe004815d01fe40fc01080192b5a03c4aca9137011a44c40a383ed080a44e489984e307460bfc40f813189aa04c217fc00901fe40fc07b802d10561e641ed812b03cf0b847694131805a17941df4009ab2e03dc01080191ff244e4adb81e7226e1004ac595c90262055c004913501e256540469131080a136cad7913280133fe40f3913709b2562c09881572b9244e40f39137080256dc7fc959701ee008400c87710236013c02480090f2644cc7d5882501c6023420182ff226104c6ae481e7226e56dc7fc908b026244d42bb80f709b2485a9ffd4dd015d04c6ac5810703463fe4ac595c92272079c89b84012b6e565c07b8021003203b49ff913109b61dc40279133080a04c2ae4d58b2b8f07447d595c5819e06ec84555c3880a11b41f155b189fe0ed2ac5d13903ce44dc20095b71ff2565c07b802f207e012cac5913109b61dc49f584e109c644cc1dac3b5080a44d406e80d32b61562e81f913903ce44dc20095b71ff203dcac595c189b24faaaddd2952b532164289558b809600e4acb80f7005e1384271913308060f8c1da845908d64c643b891351086141cac5842b092d563eadb8ff9080203dc26c8510aa7b20d403653ff805e4fa62048447078d469e9f4875c9da716f42e0958e8f7710ac05745e58b3e168410690d2876b0f8c2359533226a034c7d541e7a2720ed489a83ff03ce422c06e91a72266101c28295b71ff200e4acb802f09e20f8c22c85e5207e041c83084771f5601249b193a08bcb037401c959701ee3b4c767804b0eba4a543b887990f2604643608129024e130c36a84e505661eea256d295094b1ecc0ef43b5a34e44cc01393ff1ff2079c84591a7226600bc20395b7227200e4acb80f7004200647d58049019e0ed4046815b02ce40fc890851b07c61164252913107f61d7494a87990f26049c18c8118894b0f1c215844727c63d921dac0cf080e03dc01783b50ade12b490b83c709ba44c21dac4a5207e03b47b2808f019e012401784070072565c07b953d08b20f8c1f284e10b7a534c3d0879b0f3e20849739295015e0ed42f2842b0cbe12d2a9ec0bf0f0e1e748f584e1114512960408407005e13dc25251a7ab6e44e47fc80392b2e56ec89a840d234e40fc0ad956d019650343d8953d2aa9469e7fc95bb226a1034adb80f70042006401691a7019656a4046812702ce1e6c890878f02320b3c10490d2a34f3fe489c83f5009e56dc01c9597234d56ee7688ed52b7640fcadfd13b2b7b1bc43759440ab77013c89c83f51ff200e4adb959703ce422c06e91a78eba1e6407b812705c2013cacb913907ea56dc7fc8039252a1e4c07b81190632469c89055b98aea077aa9ec56f03ce422cadb81de83cf) (q (ReplayFast.packedGroup 6 0x52490b53318e264cc299ac057266948d63679234abab0d3caea40038802000aac1c6212b0555e63109578aa830d44aa052eb81fa4baa412c0fd10494ce60699338aadf0354ab755df8286077aa30c64f28c14f562fa93d4abb30adcaec55b5828e56d2ad5c14b2b55567e204959ea5af014c96b43dd82960f72aa3c0d32a8d553e069954eaa930fecaa4555b8806556aa9dc1472a7554a60729528a7c703349f141ef8b2a07ba3b9c5950ee50e962c983a4aaab15ecaaa55638b12558aaeec15f024522ce32588b2a7eb10149fa53b781a64eda9cdc0df2735228e0a088a29117195c445488987562222914c255245122b637188acabb71d3493540a781ca029a084c049021114062018500a9d30384a7453458816531a9a0c40326894b4630292d0a67f07c499f521d8806487291ac377268248d2aecc25f06ee0cca8eac59123aa49baaebc35d0536445ca05548fa696523aae6d5cd0c4a35c2985c14d261557561b5945f2a85574e0f181e10119574625d8332ab9f56042e655cd8c5e35cc3a5862b1ada18bc94f8d72ab9717bc2f993d2ab8f1b9c2ea52c784aa4b1aae2c3c9005602daadfc25104111fbe45487ef05e10bfe1e382ff0795221e40e8886ab6f101423583e8ab6b138c07e812aab671b942e955b18096051c98c539d81164e72054c0e50192029c05455af8db217329d7c0fb029a4eba001c24902a64c62000c001000605c2ad5c2cf023d568e973810cab43137490b559f808a03b4223808d004a0f22996c0ed265956662159580ab2f03c425f5593888e5602ac8c0f30551563e07384b6ab17196420e86370c354b5e0ab92d689f713ec1dd41818302561e0bf9258ab070a849a69251a4a2199aabcc29b0cc9557e20283e4aa674e8407e95a0a9af4bbc3cc80bf0016049aa1dc647051d50ce2c8864111210c2631c8308a863234c9425359a6b2114a9fed31b0b5d169e30f85a6a7e71884a2745c387aa175c2e153c7836a14c28d3c20321a54216205844c9dab03e49f94bd582824ff227cc4f9268900269a283a7210900167688ed5001240fc00295bf226d0016004903f01fe3fe45ea84d900092f561f993c7226500168d38009207e03fc7fc959701ee0014899804f2b8e1dc2002d1a7001240fc07f8ff92b2e03dca1880051f5601243b84005805e00140458bd509c254caa18c02f001256c481f4bd597aa44e2a01d2e72ae12f565ea9137001240fc07f958ea80318cc2da50fb8b42355a5ead0fb2266002481f80ff1ff20014045802f1da23b54ada84f722420f8c1f3955f0cba51042e791d10d8a092c89890d30b420b3c5ea53c7801240fc0028087011600bcad59135227210041fd9137226213dca0150fba1f60fd489c50fb801240fc07f8ff90072565c02791a7000a4f1c87d824b21a6093c890810720c20f743c995c725294f1e9e38fab001240fc0db8009207e041c07f81a6a78f002481f95c5001240fc0839061012e013c8d380ff1ff200e4acb93190f0e554c0e9912ea65b111c05b51a7801240fc07f8ff91da23b540a6814b226e564489040099da23b540048141028a051c7fc91211da644da074c7871c950026074913700121bac89d481b864a50c43fb45cba98a17a2004c5cb00121384002808b010e03a489b881b0012172c27080050116021c07491370de214842bf90de90371bec2be85208b9703a4acc43b587c655641f3410f821e5002074c00909c20014045802f09c644cc1f1847507ce03a4127955f0b9d04c621e810d811e469a074d1210012138c899802f000a022c27083e308d644d41fe959700960ed4074906102023fe401c92950f3e1e4c086810f07ce049407b8ed11daa049c996824b0b96434c35982cf2876474489840e98012138c899802f000a022c27083e308d644d41fe95331f5611641da804b024a565c07b93a10f0e1e7498c81270076434c129824b265900260749137028e04c4004908b000a020c04580f710363fe4080819b20c23d9404881290f361e7c97387890b0655e425b842b234e561a40dc0e9226e051c07b84d902361e343cc80e9226e051c07b812881d3206c89081450012422c0988589000a021c04580f702ee1484094879b0f3e4b9c3c481bf20c216247d580970ace558c21591a71eca111c07451a7819a02ba40dc0092116206c0e0912e9037001412790fb04a6434c0f591390262022cacb802f05da206c3d087cb044650cca2285bd2266535c7d5481b81ee04ba098d135026205040a281471ff2448489b8ed51da23b4a17fc63b0b6904c60988ff90012562c84541318072012cacb82ff026256ac94a413181a63eac00481bf2115002602595970286002483081011ff200e4098913501ba56ac8d342ff8f3e228a098c00920c204047fc8143000a022c07b802f29a61e6c973878f0236137489883c70856111c7b280d5015e023c0e58faa801300247d58131226a11c40028083004e03220f3c1eb043d04c607b80dd0aea4baa090c03d07ee4a52004c0cf278e116404b80f729a61e7c3c4879b103a4b9c0a18005011600bc9f092eb001244cc1f184f10ae644da004c56f012e020c0459547226a12dc21580af1eca111c89883a307de14cc1dd400581ee002408080ff20c240fc17f908b0286001489a81311f56033c04b8121226e206c0768f6503ce534c9f092eb0bcb) (ReplayFast.packedGroup 6 0x11402185ba85b31d4416c568580e200cab1fc42108a51336317934d052a096cb1f88c2827304e42668110aceb550c599535f86de4d7aac3c6a5057a0df4aff818921ea561a998c6e9266151463c8884295bf151429d8cfc85b3153416c44a788a6129c22a45db89765a0216cc5db05b21d1c29d8dc48bb7153456f82d90e8e176c1b5945095bf59d416c86b90bb6097c1a986210e2e22ec25d856f066e188438b88c51032230c2e282a115be09fc1cf814f2cb15a0e261963aad0317ec34983328eff0c943bf80ae94f71d543bb45db8a9a176c3a38ca90a760b622edca7b0bb559fe2d083bc94f71534389836705b218843a386b90b0a29ec36e82bd02f604ccaff835f04b21854b0a87171186171413f80ad034a489c091830f0de6485253dc53b14f559f61ff84acacf7147c28b813ca8a314ec5b14a7b987a0dbc5b145db8e8e176c16c853b0a9a32a22edc57d05b21d1cb3a8a7b0c421ae40c1835f0e2e230c46285c5245621cc40c961507360e7c18b814f28a2191c148888f04b655e4ac1823b051e09fc1ff80dd021a00dc2ed5451966647c453ec69f28a129eeb3a82d90e8e1ae429d862114f629f41af82a1269a2b7c46188c50b8a48ac4398819073e053c5b18647111e096cabc958304760a3c13f83ff01a6176c086567987fe4c62b3bc69f0a6159d62a282d8ace7096ca345671831a57fa3ffc3ff092d1dfe3ff877e8eaf1d5c4204291809a0124148566f8d421aa437f566d88f6560ab35c39b073e0ffc12480dd029e12b2b34d2a92699599e329888c8bab015402b85d4accb087c3e4c7c90f3d598e14a8af6acc30a545af565f86de0874447565d83e208b256fd34d25022b7ab2dd2f103bd596604880d527fd52ae9cc8126a8bb03ec08c521f81f60524a554adf86be517216cc75105b21d1cb2c874d18025984b2f8adb15be10ac90f965b069e598caa1521f8e8e5974b3045ff8da2164420c83d5243e17fab31c64706d6097c3128809097617149158873102209ecb0393a70cce19941cd839f0482033408683ff029e176ab1dc5912c7559863a68deca1e700bc01890f2acbf1d343a38d1b0a9a1d1c29c8dc6acbb0a6cb2dc74d16f959663a68cc4acaf0dac1318336acab0ec4056844eaca700543cf56518b22192c446564f89921acab26c64b1121592e1e18dbc85830b0401956498dce174ab23c3cb089d59161c98399215d590e1b3839aac830374975563f8b8a09faa2fc35128be516ab1ed3c5034958be915962f111d58ee36888aaac73084c18b830c8f83098c14d945f06651d7e3e0875eac6f196c36f85ceac6b102c1e3500fa63250da805d00f201558ce150839eac63204c1cd562f8426173ab16c4310ccd129e25383caac57127cb14c41d08a54f7e9ef876a89fb18dc27e46e58dca3fb2b13c36f073d588e043808105490b663a882d8a2e318c444642d98e8e0b62807c4d909ba45c2805d00b09aa403a946c64525191116222844b0c354df62c886d3043a1fba894d12909b23fda84ed16122460e5c84e42d98e9a37b416c8de526fa3004150861f0d7a21c41018deb0db2588c2d783b10772346c5be86472be61f3c3ec876f114a223c333821308f6173cb12c6010c1e1132b11c8790fb257cc5be562188160f2a40ac6470cc90b669be82d9061220546f6561f8db2173ab0ec1ad01d6433240ac2a115c22b74930817b261e371c93c84c518021b041ad8814ac1f36f4b0783c6ac370ea41e3536780da211c24b481598b20c64159839b102a1f9c9b393cb1bd607f436293512c3316d42dc8403074e18ec1e347e59ff613648a044f98fca204a16cc34d0b3e4df41b18adf15b637b460084f918b20b645be560b87fe172a27cc37d09f10b6612d86470d821894150831905660e6c40b88150b8a48ac43987e72c0e09ec14686670cca0b6406c8243043a0ffc08b85caa6fb1d1c9be874d2c15585e0b0812287bf015c1ef8032a34f0d6c8d35601849e08b29bec74706c637b4b008de518024df462c961716f921c630f85d728e221c42d4561784060a8430f86bd0c8e57cc3e987d9105222940bd85af0cce57fc1d883b908f6182430c844d1a355856150829516f5584eb09838d071e4252b09d1290722428ab00d6012c230d8c184560f8116583610485b4ac174a1ca20560982f60d1ab03c62504fd581626c838f1fb1580e0bd95feac031d1c1b384f9288331649bec36f16f9487e42884ec89f31d1c5708add0b2e1b74362937d057a1c4c0bd95ff0c12184413282671b7a0eac0199441243e0c54193822d0aae13e42e655ff857a0df41a555fda8ce57ee448889a8fe70bc4146922b0fe557e687782751eed300e601836d06d230ba601cc8f06e2300aabcc6472af1538638594e0abef0d3c30f95ed0ed2516aafac64306b60a8497f55f386b60a54af8c25b264557be1a9826312e64aa495355ed8406097ca3455d1917617e4ae8529d85364a72af5c64d0bae55e2af4c183057a0d228f7c651053647bc94255e786c2096c14c91e9264657963ec88c4a6974d2c92452fb89624beaaf1d44f25524deaa2dc2b506aa516aaabc1412aad57863629452a70f1c4c9c351d58e0e4752a47c621291d56860a495a089f70fe427d44f9880613e2004c403001114460a68510aabb0fbcaae481b828a206aa9cc23d2a71546603a9518a42f))) (q (ReplayFast.packedGroup 6 0x1c5c46188bb0bb65d7a878d0f106714f4612f835906da433e867977f0d1a4f42bbfd2490d0e433aaecc3592bb15df695e822caef7188438b577986ea49c410e87e105190b0e161826506955dde18c94c4a8af1a1ca2b489384b60a54449577584e237e291dc64b24755dce38d85b4abaf0dbcaeb5765813e00cab27c7112c9d5bfe1a88332aba30db4ae596ff2ba21c5ab92c6df0cb65a34b9285cea5334aa4b8c5187a03213748c352938cae4a4a940d34d25024a62b71c58f2ec9595e38596e28557191cb2b804905555dc630c844caedf18dc34e869b2b165a640fb80a304d15db68a785a121b95dae07296a4aed30d4c1b6934aaecf0a0406b827a98e70d4c63957658c562322bb1c6430ca22d2a435c37110d55d8632883732509475e8eb9284a77b1b34b6245f9a50a1cb42fc93bcaebf098cb33575d89561632badc17d23e15d6606a81db0efd4e6607c814127315d5695988d325055d3e3219284a8770a64a1d42ab84c60d4c14d897305560a3aba6c5d72355595e14d86470e0a187c2c7835306d6098c4b988c3117623149158873111a12ec40c923d274e5a2440a965707360e7c11e80d308b617849d0814f26c55a6e2eb8662a98b5a6c9a6489991325b6295bc04f009a171a946c8c310e655e2656c6c50cae1b5c656505ba98a17aa65fc40707cd32f636d86fe995b18ccaba93250b6619ec644d2b70df531e622e905a98cf322465e8c79195a32fcaed8c66997f32fcbaa51ef8e9a4a7a65fcc790a9a32b265dc63523dd325e150928c98f331e429f8c8898f3319c63c974f19765d3464b91cb2dd632fca3d8cbcae9f32f4633863d23df1b0cbac4c7998f2319a651c37323dd31e644d8cbd0c7a32242998ca302fa158c8f88561197e1a7c63c871d0c9e1d2c65d84872d6932f665e974f1912153429d8ca2ae9b5d342a98cacae9b5d342af8ca2aeb31d2c38e575785661b0445457558a72328aba9c1fd24895d3eba78cacaea30c64aeb574f8a823222ba6c53319115d2e12681f7244900463ce87c700215d2604780bcae8f1b0c38e57458816011402880e5258d5d0e8ae900509b6453aba0c39122dd04760a680fb02395cfe1498278ae7b0d6c342573b883a128422656a1ad425c7ab9cc0150f5605bab9bc4a10cb24a4ab9ac1fd04f15cce4398808ae6303e43b85669acd23f92b87d2452aa2173ab26c7092c9959fe1fd967eac9718ecb2544fd8e2213f29d1c6cd2e1d080610093a2a6e31af49b845c78d96171ab4cc6372d31561e30a95868b5318ac2d4571f86c6060c1a486a12e3e22c2a1ec04d287921d631585a9040621d2b97c1490ee15cb65aa8b7507aa2cfa3efc2630fbe49c2b95c53b0a8a33e2b94c40d096d5a3636f968cae4f11ec2295725a67e5862274c04f009613a2b91c6392d0d5c863b48332ae3f181c392571d8a7e346a331c645090e198ab8dc09727c14e5e0a080f9272d5c661318332a51b188c9465717869e0b5ab8ac65908f15c4e2438666ae2312343118666a623051c988448b8916118a3afc03b0ebe54c217ac04d00960bd2b29c1472ca54d6e3158bf0999f121c2468cce974712345d1486388024c62405d2b311a6202c43184c7249217dc294411da6b60472b86c25f2e195c3e3279248ae171944b85570d8c8648d2b85c64f167d5c260809616ae0f12ac341570587a2118ab81c0b30846114ab80c63b24be5c04019415582aa04f2b80c3c308995bfeae5934a84fb096c14c827cadf70084b7d548f8c86523a9d1c63727455bf68f48b98a747011401f969927455bee0398122adf3095490656f78c460a64b16827cadeb190c3278d3ca68f014c02881d69b7b36f4ac09346ade7097c91a56f1898a130c6c456ef82b204f2b71c2632dc55bb61b19608a2e3104c8b856eb8c86495ab74ca9526455b9e31e8724a9b30ad412f82030672536416e560f805e00b4b0753d386f2194413193d2adcb12ec43756e38ca6104c44856678832599ab70c1fd04f95b7e32894568b8f19242e356dd868608b2b6dc45319995b661ac93a8adab187c446440f879a103aa94c24d2a510b06b6a8baa857f0afc16056d7819e077a8eec36d23b95b565f4848117755b4eaa087ceada318d43a0871c91334aa444c56c98c625b22b67d61322d55b363a0929ead034794b4091d2a6d3096c14a9368ad97472c3e756c98c9e104c9eb569ba5025a6ab63c4bb28b55b161b99394a3ab19248ea56c38ca24d2ab60c65116b1573e32a95ce91271644326821d1125573eae78dbcad7f0a8414a8b66a77f0d449df56bdaa862daab5dc37106e62c22b5cc659094219fa34bc7070d2d5ade1b19286ad6b189492356b18ca25ac2a35c35b11694e4e1ad95f3052a4e4a34bd3d50d2e22ac95988cd28d54f562fd93d4ad4f5a9c659837316395ace18b88b4ad63193c59b56af86be0d6c5f556ada32a462426d901cad5718bc1af934aad5305dc08856a786da0dac5b556a5849a0a92b26c59108325932b51c3630e455a860c191c6ad3f0e0c371873c8f071b8c1c18782a74701fc022803f00f254bc9d1569d8c6e1284b14569b86be4d7ab4cc4a1083a1142b4bc409079d5a562ba9156ad271cdc0eb54ab81f20504a5547ed8fda2042b48c2952ba95a3e24393e2ad1b196c2e6481585362052b45c40b079d594eb298128ad130a6c3238666ad0f) (q (ReplayFast.packedGroup 6 0x3afaa39c6a50d5e16642ce9472af8b15042a18ce2af874c4c462951b0b2e3674352869d0df61d44b5ed6bd1b995b762cc859d0b915af62cb8ab72db95a460c0834a918b180c6ce860b118a19f437b94db26265a4435b8627062e5f0446188c126361f9cb5e895b06ba292c1018eaf0b5e136c16f57c18d6e4d32b5ed7c10c06367430588c50cfa1d4433f831726265f0c87b84af2d795f0e96c829512415f063018d9d0c16231433e87510cfe4c4c03b97b389525af6a5e9306ad23180c6ce860b118a19f498985970ea237342a08d7aa73f1024a6348c585260c5c9898d9d0c064b64462806f0ea22a6c2a08a4aa5b31a94357859712be2ae487a835d06ce445c4b948c5a73e367496c867905260c5c2cb88a1118a2fd45b896912b0e32e2787d34d2bca57ca462c6f71b3a1d4498986150d5e2314787964383020d22787c6b70c4e0d7c78987171e1e3a3445d857709762fb4b5e8cb2918b4c4c35b8627062e1854357834d06ca1c5c46288190302590c1a552d98c16180c33d92d901e643da989cd9d0d4a182c301869d15c22b74bd9867b0cfa446437d92d901e64c4abd9cd9d0ea25eca9ecc5990b3a17249ec54d5a9aa3a0abdec19b031e4cbabddc1b906215ece6ec8add15c252f46e385331b0d5e9e1aa8ea6af03080c6f256dd8a6e52f46dd5307adba14dc98356dd9b66150c67e55eb8c26180cbc054bd8b3a166cbd94da38c061a7438e4d9daf4e3674b6e86a50d3a368ca5e86f90e9a0b642cc8d8717a63604a0588c310e657ac5a754bd8dee5eec7a24da3864e1a9435786ab0b2e166434e8ddf1af60b647a2932b0a3a145c99a8f390b8249947644d9dadba165c2cc97bd2f4e52f437b96dd1b3a5f041538da2af8301c403c8085114203c4be185712f815ebe2cb85991a2a343c4388bb49b475b74be297c29b3b5b74bd394bd0ea60c9c1578329062e165c2cc859d0b365adc6ce92cd2ada55a46d180332f5e175c5654d9dadba52f4bd386f72f863674be257c79c7e136c76d57c5854215cc7434d9dadba52f43a997a70dee5f0ca828d9caf870a8477355058c061a740cf87249b4726dc4ad835105425e7a6ced7a7297a1bdc19396dd00fe36741808897035e06dca824d9d8d4a1ab42cb85990ae25f0420285032f32141c6d18d9d10e22f6abe0c2a11dc55ef66e68dd310e22fb2a5ed6dd0b2e1664bde8dcd297a374abdfc2031d615ef6bd396dd064e0a847769229055e039470980f31c623cfc246968eaf77536c75985a1268a3cc2bdcceb31dda09c470957b78c8251fabdac2d91b0d5ec604282aeaf4f1a9434e86fb2dba5e8cbd3951b0d4a165c2ce859b0d3a1bfc3a697b129624d1415082a71d423b6c2d08ab71b9a14cc6dd97b3830e4a82bd8c2a72f5f585477454af8d4a1abc0de94aeaf5b52b474c57ab86c6319abd4c6611dd95e9e352869d0df61bfc2be8752af47165c2ce820e9deb3bd47468e8907263a1a2ffc4c70bfd543e74c950f1d0d5b765ff97a729b65b742cb8de304063acab6ed7a729b6165c6f196dd19860d6c1018ea706c65e8abd3d6dd19865e94bd185971bc61674107835b04060d8c753572184be0ad41cc838f2e424c8abd2c6a50d3a1beabd1c7532f430b646c2579f856a1afc12f820326461f5416b579d8c26165c301859b08125e6e22983ccadbb165c6f18bff16f71da45bd551f820e547a9c4c2d929614e1e77b8ed907323a3a998c2d90ea54c8620684bca597145c9c4528b8c12184433e45c781de4b3a1efc40d25950d06951925b0b8d04e6b5b83412f2a0df4945813b057a4c8412786e921ea157c0bd82c306965b7430486192662099c34f86f50a06154c8e883df02720684b684341af2a1ba415e837d21ea4a2c09d9279246e4e1c1a0869f0dea140abcccbd31b0236144388d7aadbb0b0c1164341830a0624bca932106fa4a2c127834104ca0f7cb6e57978dea484abcac17b2f2946f62ba857323795e5601f804506fa0af42af83450696182430c855306c65b4622a8778ad370a5415089129a8f0afc6a35475843a23ba94dd47518cd3dd603b80730a41269e32c805700a2107494d46df934e265436f807300ee159c29049a7ad36269c0118075041249124d3c4590dbe01c403b89a7097a3dd44da874b1eea26d422c807700e21b7c4d384b7097a18dcba349a7934e5a6e4da8f758dbe3dbe4cf85411331269e4d386df133e3dbc4dc85d518ce1cfc7ba89ad090e175c8df4f758d865b427b7c9a71ede1b7c7ba899f0abe267429989989eeb267c02b805513364cf43a586eb119e174c4d6887318ce187cb4d4f6f8d861b7c03980770a4226642af899d0a72470c4c746df8dbe15344ce46df8afa3dba2eac65b0dbe17527b7c9990a7614e44da926b131d3d867b08f751ede0becbc9c24f24494abe12d92aeaf231b3c1b888e0aeef0a5497f4a17942e28540195725a41602fa64cc55f193157263629724a4e31aecbbb523f872e0e448c2487d80ae57223fac653056e0da436a821d2f0a21f444191e50ece1fd4938923f24795e3e1b6945a8ed3550c3b495f28fdf0acc36083190fdd5de63269778af1b0d64bc5c25f06f21944867480b8d9a202abc4c40507cd5e1e3468716af0b1b4491d578389861b3434b51e7a8b6479c9d156d58b1e5b52bc0c0b308a95dfe263870b2c760cc4b2645db8e16) (ReplayFast.packedGroup 6 0x3aec1ca8e84959323142cc9313043a2b240c056bdad7a166410e811d052a3b34b72c31917f55af62cc859d118a08cc75e8eb50b3216744628233023a3adc1cc81c11d0938f671e8e50823b2314a13811ca98b52c47995389a7123a4a08ed4c702394ed69da840107fe3cea9dad3b51e8152c679e85c11d854e2674285c11d314c2621583cc9e734c246ba4ec980ee531a33ecec91e8916962ce859704190476a6d85a5118a182c2cb8603023a2ae479c92df04aa19f43a587512d7a379279cd4b10dee165c08e8d7b2dca2a6e26a84dd1c9d17ae1fd84011e590476a58811d118a5dd474f979925be2a6cb2185c107ea169432f93890b3237ac35b88c518a65dd474f872f062e360437b85eb1e72221475487c303d653141105799823a2314bba8e9f1536590c2e085990c06169430582550cfa360416c8dd30e9615046f557758b321674a5156e59c9213647964a9b8b4a52c43a894b10b4a4e2402b96e50ef252f454d97c515b95b9630986030b32166c226840509420f92b21cf290b423aaaa58c6030b4a182c33e95010cf603cc12a88c5284e165c99581672d0a4b329c3c2751d41488e95087789e73168475784db1c753b2676485c11e7104767a286f7270e094c12a8eb11dd2488c1278ec7009a095477482531d6208d47978f4107f200f42cb94b11ca2136c6bd8203053e09c408e8e1103323a02a58c2551dd2094c75881a104e238429c3c8c525be16742cc88c5045e3b1c7a08f2f1ca2136c9c38b4ea7131d2c2d2531393162b2c10e89208b4b16742cb93cd0c061a74b2193130b4a4e2439287528b4b4c4c301869d0e4a590ca5886f70b494c4eb2194b126261d4c37b93890b4b165c2cc8eb11e5e3d0426a8d7b1b02361c2d297b6a627590c2cb85992f321bdc9898f2f09aa3d02989d6430e9a1bdc2cb85992f3252c4309860305425b9422a97af2626564477384d51db5564612a9590adcb48a40d0959ea993532471c54b18b2e52c4a768eb0a9635b946eb8ad915aa52c429994bd1b895b96bd09642ad0b3d1479885a11d65590eb218599118a167412a822f0b2e3d147988eb31d9216846ef8c4f043a2dc2a6ad4d51d31590e2cb8f451e623acc77685a11bc60a6c5b8559faf8e3b9aab6d4e31ce153b66f1820317fd51ce30a86af2c854e1e6c0821d185d495646286150d5e16742cd891f162224841b48b2324aa0d2a6cec5a92dca516a462c8c51b3a1a743a586030e394c4e2cb9313156e2ae46e694bd0a6a36ea989d2d90b4210dc75652d99c1210f47954efb9d0e09bc7464cc58ec225ca462d313198a3bec6ce88c525b24e1c03b803f09625eca96cc32702be3674305860325b219fc076956d02454b6601f8317052603ac96c90f6918b23146628efb1b3a165c19383292b3e4e1e9d693078c16180c33f48c5998a00fc77d88c51b3a182c3018e511e5e4eb433e867f0dee1d440768f4109b629346ba90f709525f12662c8c51df64c1ca6d8365198a0d7c78b53079df623146ce86150d5e51ccb42807900e206041a493071df6536c4628597270e3ac41388ee8a60f184c356860301e614c422997750dee1d44a7693071bb15dd630586030cf55a1677d92cf118a165ca6d968516e25efc57d5685918a0a5477455ffafaa37e2a39c61528e648daa57c59d0b3601e4b4254738c2a51cc0c995fea8e7231474c4e739ce239cc1cc8e6c9df7165c46294732f763bd477d80ad270f0d349c394af1bca3d645be54afa3d21aec46184cd263616a45b8538797ea300457d86b709993bee77d94732f763bd41b294af2eea3a1c1c7837d270d5f0e56f8ce2aeeb0e64bba8e82af7751cc46297bb1d323c5c1ca8efeaf770d9430a95ff2a361a94357833f03020c3403c96a4a8e716642ce94730b925eea662c597198a3002bddd47327b21a9435781b906195e9e07782a4a8e7231477d97d728e63ba2bc0c4530ef152be7668ea304e23802a56c241048a3a82662ccc52f025e9aa39ceb1244709bc78b4efb9df6367430586032a0219fa77dd2811df6488a940c6a50d3a1bfa911cd9d118a3a64352869d0df619e4a5648c5af46231277dc043081a546c35286af01e20594046824b2f760c32702ceb70b823bea462c6a5118a1a74a398d9d0df619e4be1875126260b849408e05295e5f4401b859904e2080c7668e8724462fb2a57cea31d420e647414e058082546ca57819d031e066c997835f000a3a9c1388e04a503231498997c30d6e1854be481d92fae53ec91b8afb17420dac94057c99b3a1a9434e88c50df651cc33c97cf2f861bfcbe497d59d0e09c474157c9a68a5f24a5457cfafaa231498997c30d6e5f5ca7d97ceafaf18540c995ff06c95f566ce86a50d3a231437d94730cf25f0c37f934529525354be4c3991d42168476d5223829e09245fd895d064a07742ec9222a8e75f0c6ce86a50d3a231437f860b0c0619fc9ec94732f9654049a297c8afa715d479957d18d6e080cbe7cafb2f9b0d7c26657c98c16180c6ce867f0cbe16642ce85c9295253d49ec82e10d4a1abc18681b92f915f2e2cc859b09ee0f9aa39c6a5118a1a7437f860b0c06367433f93d92f86197c17085990b3a022c1f6840b080e51cc2e481b92a0252a4be4c24929ee53540a78e9f009a5f247568eab01ba170482d57c98b4207ac7958f2901ba54e274fce9f0b42))))) (q (q (q (ReplayFast.packedGroup 6 0xf7473d951f007e5af2bccc1c51df2540475483dd038639eab72c0d301ba5eca9d9c0c124360304795826f038a3be40a58039252a013475f93b3011649929d9c03901823cac13781c51df2052c94a80491c4e013c79485990b3611dc1f2426f87da0ff41f897991e5903060e28ef9018209bc74840c1838a3be40a585990b3a4ecc06085c91d7d4ecebd18ea91db64eccb5ec2711c114ece76d81c51df2067c1c98f069cc70b3c27fc20f1d5109be1cc8f312d223b6a0e2cf311cc63b6c1378e9101b605240e280391e5e091c27f8e612f4a4a5442c86f71e5a13642b9851489ff13fc3c78bd509b25e9a92ac247281909be7318edb04de064c0c88f0704e63822731d2551cc509be1378e091cc64d8c76d925584aa03cc15786791e6109be73d81c504de536c75492552766090c79752559cc616642cd83ed00ca3cbcbd283f52f6e3ca43cf83e50f12116423693a11c4d071602681c52eea3afa137d6bd1db609bc92a80fb09fe1e3c08c82d129b63aa2137ce63007e05340a08f2d1cc2103496b82531d52067c1378f06ad7b398c01f80fb09fe1e3c12a96bd023205340a08f2d1cc2103496b56bd8b3a165c9e78ea905a249529d9d3b3275a3b6a9d9ce91029239ec01c80db26321e1c9d98e271c960a1c1448ebf1e420becbba53b3807e044c35686af0b3a166c028809d006607440884e63822600e435686af0b3a166c3fb8ebf009a486c9d98edb04725af4748814907223c84b7282871c4e0144bde97bf007e02747318032af7f4ecc76d93631c115ef69d98edb0fee3afc01c804d243608e4b5e8e9102920e4479096e5050e072471356e5a9ea4c643c3839726c63c1c70486130c0611340cc93c51cf6392c71356bda7663b6c27f878f0c26180c9b18e09032239eca82844d25424ebcb5e8778a6c7165c2ce827126c54ece9d68e0927663a44a8096e51d514ece9d98e27275a382404784ff0fee3afc90d804d29ea3cac973803902925404754810d046e4c643d88787017e11fc0ef4ebd81f63af2b72d6e504ea3c1ab72ce0909fe486c97381931cf64b64ab8521b9e56034c06c8e271dee38223fbc24f24c913fe3cd84ff0fee5dd227fc79b00723afc02684ff2dca39840a0921b2f6e1dacbde97c71e555ef6b728e6101f25ef43cd840d080a5efc79657c781be037476d8e9104aa058c19557bdadca39843cd80f90d4a1abc35585990d3a5ef479694cf266a5efea9d8f28af7b5b94730879b02ce228cbddc4e10af61482bdbce610b32166c1f68f2f07ea3ca41f397af89c2228aba4c0cd2e915b967988ebf2dca3b6c11c804d00723cbcbd297af0ed6036c06897b39d2206dc71357af829a5e9e37b8f2cadcb09540ac84ff06554c4e33c82ac89ff3afc98984fea79b03740ef531385fa3c8417087c50b2e167490d931303d64d8e9e68ea8a62751140e88e26a43708f479748c59d52540476d44ff85c21e6c27f47f786020b8427fd5091cc1087e026823d0ed50716026804b1d7e0c0473040c18182071417082eb1cc206e40db8f210466389a0e2d5011e5e3aa40f5823b062e1a942cc859b0d3a5e9c04586ff2dca0c943fb87990f86088c2e08f2907ce5f2c270812d1cc1030610f80c1029e05147488e6100a603fc0db88c481834c4c0e280c1047654040268ea929ee07ac90d41c5818208ec02685970b3a0bac1728e611e425ebc0e781c51d22389c73d93cf029e13fc72594f726c5030611d8f312f66398417597b31cc201a403283ed1e5e53d42f583f501e619e42c38f29097a11642368e27018200443c344ff819e073c713421f862e540410f82eb1cc2392475481eb0d3a052ca77823b009a1a9498997b30eba1f0c1108f2f0b823ca427f84070dfd13fe2cc859b09fe0f9abd9cf2f2f4b0fb42f583f52f335f2c794421f9c92052c11d8ea903d60b3c10f87c30fee0c92b72d5011d520b3cbcc56bd9e5a162c79854bb8b823cba989c23b29763aa40f593131db65af4b728e910f865ebc10f56e58fee5af474896e51c4e033470497a524a95ebe17582e51cc206e479057a5ad7a3a44a5d8ea900c208ec1658387064a3c8417581b91cc15e661658e49033a3c1ab72d6bd1d221fdca5d8ea900c208ec0de8f2105ca0e1c1928f07059e067472456bd81ba3cc479596918cf20a9aa5dd5011db64c4e06d80d707263a447049255833e3c1a77bc6130c0611349e24ebd8292046262bd7751d763be41cc8eda95fb0dc457e42338b32167414582331d7d2b2606780db1c3d231602097bc823b231408e836f023a0d9c92a48c5918a2c444628989131604741b386150d5e5a44605411d95920472629ce41073238fa564c8c5159216646298597189e3bdc2eb8c570e9631643a88c47118a26244c58ebc9def23145648597189e5e8c7588203171d3af629b94bd18793aee2cc859d049a08ba5fdcbfb1d11047608e97a4998b01042ce859b014a04040194ac99592165c5b8811d0b3a083c6628afa9cc7073c0884ddf9cae39a42e08e6297f752ec7424ac98b321674462823315920e1475e821d023a5b9477b4ac9ad7a5404564821d0b32165c6ef811d17f6331618c82031d452b26357861515920d241a696bd052616642ce88c5046604742cb8eb706320d8c5fd8bf51802096c326828d198a1f72564c5990b3a2314119811d15923adc75e833f0366) (q (ReplayFast.packedGroup 6 0x1d5c0884b39a9b638da420c59d0b36014404e80330d5a1abc0db81b102211266060849910820304a6384090b36165c03b83cd017203045de80450d4a1ab435786ab0d3a1d5c0dd9333022202cc92c48418b32116490e8e9308ba382224cc0c10b2e210424c85011d251266060939f09311d5e0bb95128933030459c80b90c16184c30a86af0b2e16642f284791e6e34cc62b842b0322067ca828e7d1e160d243ab84991a920d6463347579a860d6463b449987fe034c2eb875709312ce62cb85011e65210606088411c124e7c59c8bbd833634ca59cd39f1e7a0fd430983d10c1602e423c85991c9a348c7918bbd02c62ce40778e61298a3b0c1458b3a9cc301149008ebb08160b841808f3b1cca392626c8ed496733c8c79e860b0b2e180c2cc867f1dc60a2459c8b3b0bae2cf25decf230c260f4430580b908f23bf45de838d1dc52ef677e8e4d008a1a942cc869d2a023ab41678bbd126252c412686ff08164b82691ce4d0c26182c05c84790b32167472485c9298a348c77e95011d5a0b3c5de4d238b32284c72680451142102c79d84d91a45392679e804901723b8ca7f8247268a3cec26c8e270372399271bd3452501389e0a097309c134e7c74a4c7386025dd2420c3d108f60fc406980490182180c4208c731a6606440cd8e3718ae5c0ca6380450b2e16742cd80770116102c019820d1d0239fc07b8e6f029a136412187709a67184c2cb86030b365e6a639ce6d18e6034c23d86130b2e180c2cd84531bf20f24047843d015e102c3c08e97108e15c424b4c738c26182c05c847b08f20114301869d03321c946398a1d02ee5d92639c4ff1ca6065471c86130c1602e423d847901a616742cd8d33030e31cc29d853d0a6e2f54a2884969a67184c30580b908f2166402a9389142531ce0cc8e8d1412060463948418c260f4430580b908f611e435681690a62210469985370a82347a699c8410ae21ab430981690a620f4430580b908f611e42cb859d1c1234cc5dc820f04064d147574e09908215c430983d10c1602e423d84790c0614cc62b84531a4e025c2cb86030b3a1a7438e87252a0a083c0d08e971d0638e4aa787870f2256ac37b8e8898af165c2cd83cc9083165c2cd930907e2034c24b884125de551a462c6270d6e441a40dcf452f523cfa2f2c5970a0113fe02981072ec908be22e93e2818308bc060857d1e6108ce09487a310ba144a060c22f0182160479840c19e5a08cc7488151045e15bc0608e491e56037427f8e7b04de06547138e0925b2537408644ff84663a4479580dd045e3cb40a8856f0b32166c0ef87ad25de154c2ab83eb1e52551c71381d11cc2138c975423383ca08be0608e49244e08bc11984ff0d4a184c35686030d3a39842818edb0bca1c943bc844d240a533a2f2c2331e5a0304724822f09fe3b6c40d8e910ae613840cb81a11cf6382406a92ea89ff1a94356805300ae140a119c22f09c21664a6184f51e52534473084ff00a201547138ebf0bca3a440a180cf1e5e0fd42e0823d11b61d7411987991cf603f409445e58182392430986ad031e14c440d44ff8182392476d881b1d223aa4a618f290c26180c2cc85e526c61de49d984551df2068427f45e58182392411784f51cc23b6c40d8e910bca3aa47908c569037184c301869d11891796754822f09ea398476d94c31e52030472481610082184c2cb86030b3216742cd869d0bca3c1c39293630ef21134af58455081a00cc07680f7011a083c40d93b3aeea52ec75f4ea98c0608bc27a8e610d3a0b842f287251e0e3b6c0608e4902c2010430985970b3a166c3bc844d2bd61154206803301da03dc046820f21ee206e11a8ea91df20b2c40d45e5845e13840608e49033a065c0d08e911cf638240a180d501fa024409395350bca4f829b1d3c31ba235fc2998dbe9e43180c34e86f70e393b6e0608e49008252f2117c0c11c9201043098615045e014c07f81bb038e074c0e892591d223c8405581a107163c1a117c0c11c9216642ce859b1cc208cc73d8edb0112021c0af815d02c20f9c77c94991d223cb4794822f09c63afc1758573186108ce0608e4900821a94357810104de05e40e692591c4e3c8402a90f51d7e08cc17688ea9db74ecc0608e490c26180c34e8edb118b066c0ce845511893b6e0b493b30182392430986150d5e180c34e8e9126c6068478383490e4a3b6ca10959aa6db01449b65421aa520b840a185992b6e3ca4a1081df0f620e5477c94db2eea53dc397940d1e5d54a6a9a94218ae60e547968f310dee3be276dc59901ba036c0678f2b1db6389cadb81d508e23ca479095291e5e0cbc75f85c118cd4d8e748814301fa382404880d526c6049ca9a879b25ce1e9c057853502e14d8e170936318af3be41758c571d7d4d8e9b1922f1db54ece0be92a0a43710342904e638cf25082662c0ff24b12316392877889ff0e54783426f80a233120e2c5990b365e22060c0c1038a3be412282411189030606081c51df2052c1378e6101f2398c08c921b09fd398e0e28ef90b2e167473144ff8096071477c814b00721e4ca7a929484df030479581c51df2052c01c805304de4ecc3c996e509fe389c024876b25ce5e8c75482cf07ba046473d80f72d7a5d962ce859b007e5d92b5ece0925b2043227fc5970b3a13fc9d987932f323b6c02981c51df2) (ReplayFast.packedGroup 6 0x1940688dff1c221eec2d095011bf51eee05284dd077e203c3cb8bd48bcb37d40898df902ba179427084e31c1e15fc3dd8df101a6486c70645e58bca383406987bb1be117960898df9008202941d18df500c201943dd8df101a237fc708818f1bee03f4094879b0f3e1e8c40e883110ba0f6c2e08dfd00aa3aec126932f27b256b418b8e0f0bca144c2d0967f0a7e0efa3ddc113037e37e2089c065014a035406781130f7653cc6f896dd1c2237f471b8e0b074617046da8df5039637dc07e8e011cf60f6ca1594d29cf738dc70584e109c6383c2bd8e6f881a512a700c7bb01aa36d46fa806529e6033c6f881132dba37f47088e371c16170473780a50746014406585991be639ec2718e0f081a4b1ca808e0127b237ec16782eb171539eead288a29cdf02942cb859900862a842d08dfa9b6b1eec06a80cf03a237c23ddcdb50f7602941d88ef69b6b033c6da8e6f0226032c9408255262638c2737c0cf1b6a393471480a5022638bc2ce8597279e386c2d0803f0196166420695551c2e398470e85c1154a4b1c9ec8e2105d63122733c06500c620842f44e6180aa3aec96393d89c9b11ac6ed4e3788da376a704c0a50762590c2e08e9e9bb716642cd955e9b6b02746c8c0cb08e20322564c3a307ad1266b3281268227036c56484991b22014401f809d24b2044c0ea8ed88227548c08981a11c7d044e09286ad0d5e044cb544d9183a23962106c235048e090c1064d7d87e24a52060c3f5252902960609345014908362cb859d041a3a82699cd7d2a11348e11a85970b3a08343974cc59e82090c7574c57a8061daa5a4c4cd18e65342551c0fb0ee121c6123823f048a3ac4a6d8efe8bcb37eca6d8e008b4b014c66240a581824e7c052449981b603546ff426f82a2050c73340a5814a0304a6593b51c12169413787bb10e212647168e1b1b22054401d824300da211c7158e090b2e166ca63808508060f34215849d092e197c15785e48933029406080450b2e180c2ce859b09320544a8181431cce03fc02980332e060f3224cc871014a030470485a504de1eec9da94cb008a315c24c872f048601543ab8e6e8933030470485a50932012405294cb0959126601d84991a4606547374871814a09bc3dd80c11c1216949da94cb1c5e3d04758804902a200ec0ef87b1177a4c622f2c6611c3e117476f426f8182011402894c704de496404e979c899b013c0268ec0894f340c5d58cff10e23402137c0c1298e129c13792812656382426693a5260d133635686af0c061a743a98725284e04d4266979d03320442266c6130b2e180c2cd8d3284df03042f28051008a029499594cb094e1d1439f94bd0b2e07443ab826f099a2a8c2eb8d6d1b5614ec6e54aa3814a532c6b88daf0a763752266c59926c5129e25385590239129e0608e09298e02942f2932b0e9a532c2cc8e37094e1d446f397b10b2e16646ee8abf05423ba47738ee31dbe178c0a880dd281a50da253c0a501824cac02894c71c6e1d440428045297a38242d293b52996165c2cc82af094e2a7c5518db51bb60a847748ee71d423b8c29d81510a2a090c06e9220894f1adc06080511c6e165c02294bd0c26180c2cc859b079a129c0568b490a760d7c2668b5c96931adc2cc835f099a2d2271bd28126564a8c46788cb0b8a1d8471b97c1018238240288751008a184c35686150d5e165c301859d0b360f342539703015a00cc726947303020d2c0d08897022139362cb862f06be1c5c35c8c871aee097c15096069c6f4a0499592a3119e21cc98d874d276a38dc3a891df28e22ff271bc0a52546233c44092b710e619240608e09298e1d3404285e529961d442cb8de1155a0abca3382a10bbe3b9c7718edf02a203742e095bb1d6a138cbba83011cb1382604594c69b23013c2f28e289a670684bcd4d23807600dc6fd4c5780920294060859903be1eb43d992ef2742116490e8bbd252a00ec75695471d552ef611a92650e5d2ce6b2d8e4a8f770374a884499807200ec71d426f9d023cf473496411e82549479b40a58182029413794c70932066cbce4499808a531c420979c84df0294060826f1d92011435286ad0d5e1aac34e87570932067c0dd93328933315c02286ad0d5e06ac059925903760442137d39f1779072607e9310814b12640608e19273e3a6459c8e83048600ec02880451d2a0ffc05293451d2e0724743950f01be09bcad88e5301fe496404e95fe84df037c42193451d2e165c2cd8571261212720e4d3450d4a1a7437f80a500a2166c2ce80451d2a072406c8df9013a00cc07f8e53268a3a5c2b896dd01ca09bc35286ad0c2a1abc2cc8255241a100c74993890a06138c6c8855903aa0474747834b06da319a0e4cb391d065b7474280a5268a3a5c1378e991d2a0ffc121803b00a201142ce859b039237e404e803301ee03fc7298147287a0b841758e8904aa4b7a0e4ce85009a39b474c8e9507fe3a0c121803b0b2e166c04881c90ed64b9c3dd83cc83934d1474b8147244e394a052ce991d2a0ffc71c8d231bf2036469980a50296053474497451d2d029659c8e832dba3a140268e99048600ec02285970b361dac97380a51cda4c24ab840a5adba3a14028859d0b360294a8f80331ca603dca1e82ed03923a3a699cd23167257fa691c0510b361674022809d00661ab435781d118ef))) (q (ReplayFast.packedGroup 6 0x2392493d1730ca2249c13183530e55249e022933b134657cc4934a57807e01144d588bb23965d8452b88f32d3215144784a57a67a5e5447d49ab8d724d324bfc201122625fc71688bb239612ecb6286cd14ae253c7179795135538be1bc937a9c5b47a44a742018402244c328837b0d9e243e35c96aa8403080435c807d00360b84912896f121e192436783712d55080671685451c5e24ac21082009c5f49cc46687f10ca20dec03e801b05c248943678e370c4e38bc71dc21d2f2138de35c8e3186ba4d2a717c045267625bc5504e2d8d9e1ae41b8853b12021944b554e2b8d8a16e2714caa9189227ba713c63700dd38961b882a1259249fa2ddc043008a18ec2dd4e21a5924a1270fc2c91155387632186649c37453c21d8f6c9c33190ca334e17af223856109896e9c230114557933b159d382e0258e269c13190ca33924f24fd16de31985b69c0b0d8c4934e01809647ca6facdf508a937f62c792f29bf710ec0864df5883a12f26f9c3d5246537c64d18a33136136d64bb8a33130936662c788910f9e4c8a63bc1932dce1d4a624c63b189116a62d483552dd13126362968697f71204ba64bef8772477a519c6c72e452036406945a8ebf00dc02494de8bcb4f9c1ee45c9816e0692288c0d30241143e167901a80b3044c05286ad0d5e165c2ce850f00b2394c0cd8191033e38d40888e5f09ba312470b80d11cb239a49e78e550b4253f202cc50f022602941d886130d5a185435786030d3a14440cd8195034239b439285311d1a0d2402c8e95089a034c21b8e190b9231ac19781d51d1d1726746835d175214ec5d240598226143c288819b0b3a165c2f293cf1d06065473680fd0d5e18540d083491d1a180c34e872500b202941d8859929aa28cc70c80971c9a3a4c1d185c91d362fbc742938903d6319c1ab875e97df19e475d959127b117262cb85990b3a37742e49388946716742cb93cf014a0ec40cd94d50d5e065430a81a106923a34301869d0e4a1664b6e8e372712319c5f783571bb9179628785110226066c0d085970b3a083c77d8e828a23143c01f8113014a14440c881991c7213742f28e8701a2386402887568bcb044c7468e39014a0ec42cb859d279e366474145118a22143c08980a507621ab435785970b3a044462485e51c32034c0688e951d0e10349e794d50196143c01f8e61022638e4052859709ba28cc76a92c717f5179635686af02221444287803f00c2032c30985970b3a05940cf95050a6217940688df30b12103429084e118ee4f3c73080a5076216649b18779085657ac92c80571c7a015c05280f909ba505449b8f0b05a23aaa63bc0a51ce238fc07e84dd27d517963578615033e0d2405281651892165c2ce8e1509ba17949e78e1f29fe1624206852109c24fb22f2c0a5189213740cf8e252a0a386c1688b9506b22f42288c50f0bca31dc6da8df1033e16742cb93cf2a0a02946f985111e82393c7578f130b420b44a664df38d5a184c29880a50762180c22681e50ef114462ce8597279e02943dd81c50a2238eca728e5109aa43ea288c0a50762165c26d85111e6e3c2c755964329f9144607c85109be3044c03080a51d2e38e470c84db01f2034c08d8e950f1a1eec0e287992a763a4a6dac59d0b2e4f3c05283b1022606440cc8e971c723a0c74684db1b330b44a6a8bca98ef143c01f86ad0d5e014463b8c488bcb044c2f28e871d2e38e406880df01f2386474a8e371d26144627185108bcb143c30986ad0d5e0644a828531022231242f28d991c5a138c6da4d9989c2034c0688ee31dce07142718ede8bcb01946cc8db501a6034477187bb0bc936d670f8e291b6a53fa6ccc6ad00ca1a941e885030bca034470a80f90a2238b2624c03f0b3a166c9b6451180ca029426d85108bcb02941d88ee71c7e567c07c930b1aba14dc6a9450f8bca035c2878c490f7607146cc8edf1cb23b9c27180a50762184c30184551be936666cc8c490a1e032c9958ddb84aa4c4a6ccc50f25011eee35286ad0f76140a287c50f1893179406c80cd1c56044c0df8e948a1f179406b80cd1b32143c0df8e1e8a1f179406680cb0a1e3664a618c491be25b746ed8dfa9be331249ec8ebb1bbe37c46f98dfb9c5e38a42e08e1c9be33aec2cb80431be238247028943063225da6f8c04100863b1ca5b8eff05d6248a624c40d0b2e1664b6e8df127b231246f9804300822a844bd894b296e37de05283b10b423a7ca5482eb1ca937ce028840d0d4a1a7497086fb0cf211c4a084c49a7b202942cb85991c2e38bc70e8e2105d625f4624897b0b424b841288e1a9be3095415686791c62376e0b2825529f20caa6ccc40d0a1e179406b80cd0226032c70c8e8708e212f433c8e9a8a1f1794287857b01b2044c74a858b1e7d143e2f280d902261a94356850f0a06153c6ed8df08a1f17940898df31bee36646fd850f0b06394a6fdc5831d2d366605283b110a7184c30184548a1f15bc06b811300c2019405285970b32160c7438e932dba0e8c271938907b633ac6cc882b0772214c2874df79be6179406c80a50762184c30184511cca3ccc79d84e31e7602946fac43f09aa33526f9c5e501b2044c0e28df183ca3a522f2c5e51c16044c6fc94c3037e37c40698e0d1b6b07143ddc405299d17960898df90bca06fc6f845e58bca37cc05283a31bea) (q (ReplayFast.packedGroup 6 0x123450582d9140100fe0378079007e011403e82a909720ab470d44b991ca01040378a15053623ca154c8e5008201bc50a88f3053601e4037807d055a2394037807900fe10ac25c915a8083010403789130c8a01ec21a89190d761204ac1404180f201bc03e82a900fe239421584b900f6011449e893500820a5421f9148927b20fc0378435090211fc5678a8d0a9614f45374041808200fc00d80431ea23d6c7b582cf05120a1c7b0493580f201bc03f88e5085612e400b80c9007e01147e0843f1e95247e30c845092030a64af848e58ad620fe01a806f15aa01ec0218045107e38ac55b483f806a247c21a95e715b916de167907a80f710d44aa807b127a150449a407b806a15644ad406f80de01ec472803512b61d1441f829522bd01ee01a806f12b62394021804500f6250c3a2883f052a5db203dc043008a16da037c435006a011499d806f15ba246455788c70d7e1da4af9820306b626c43e9837f0fce4f2c4c2406f808a4cec01a807b00f201f403f806f123e2404966406f808a4cec0378a2f0a76158c531406f80de25dc463835d0d761da4af982030a8a265c3e9837f0fce4f2c4b5406f886a1d140378637118e1aec022933b11e227841ae87692be6080c4c687d306fe1f9c9e58435006a26244b187451c4d24aea2d88b9840612ec45c49018d763c3a47dd13b1eda09d486e45c384c65de221ac5c30dae1cfc361843500f601fc2b485210df1200e35f93728a1f143c8b282d12021170e01a8a33156e200c2e1820312b5200e01a8a33156e247c1b1895b0ed226da2e1c035123e0a5441f804321a60d6c4ad44358e9a10d42dcc6352e8d154610e9784886b200c3a695db006a01e400e807f086a292c4e08a3d0dae15542a88a01097228dc1f284810bae4b2c8d983d5144510d601a85c3123e2b5432388032bb627ec31485b90e9a1b0c03c803f008a01f4390834d0552096c14c8f691dba10d46cc895a8b87576c2a5855511f6170c4788539120123ee4dd8539140d170e03f854b0dae154403c95db0aaa12e440180450ca6170c4e88a6f14d20ee45fd45518aaa007403f865b0aa20f8c2e645c3898a1b5c401874d2bb61b0c37c92cb0a0a14e44f789c90b8627a2401ca33006a01f403d807900fe156496645b9806a27ec1dc8a4a886718ac6cc411fa566234cba74035900600d4131832d11f60a6c2dc8a330ca218941a8954128ca1f3c44d84112c0e5a24218847b0866047c4f04433807e011431e845084031b0c4954035900623ec14d85b90d8601e403e8035055a08041a6835b2dce10cc495c74d0e4110ce4958079007e010c03f893d097e12347b5827521b1080647d86251006096c14d807900fa00d415685b90ca21c1c01f8043008a253c8698f6522623b3c10082030b4257f42088433125618f422a42018b7201e403e8035055a200c47d829b129e0dcc8978a33040237c44a195f506fa36d24a7c5b9040225fc4a783631be125fe70285b8929f23ec40183732be61f3c8e5974e91f701e403e8035055a16e451988030ca21c1c01f8043008a2aa44a7835b04b618ac7ac82032d365db47ab90d721a6366438d8433082211544f748f78c3e0dcc328929d249e49ba2dcc5b9006a01e401f804300fa23ec15690dd11ee3d5a47dc201006a2b3c14d88028b7308044aa820104062abc3628043008a16e247bc201006a2b3c401872700f201f41568753053623ec521804500823ff447b84d5200123ee1008035159e200c14d87270ea601e403e82ad0402290c47b84d911f5252e97681de91f7011426e914a91ef00fc02180450de2161c2dc844f155e27d41dc87bf887a452213bc2b527a5047e401825b0ca224ac4c6932306f21cac3e740358402200c47b837304b6194414a88fb2d8a233c915828d12aa0a44957883f008200fc01a8043008a1c7c3a5834d21ba40148a78f6d1dd622d41208277019a023c0a591d9086602bc3bd87910f7e4c6408f83b72a6123ee47b820112aa1b2c47b86350e9651b44a548f790060a541b98651040223dc36588fb0c6a28cc41f80430e9651b486e8203154123ee32f8ac11c2225bcaf982130f9e1dbc52d48f790060d6c1b9865f04025b1446788cb0b8a4794af988a71be23844476c3630e3f18d4361874b0e3d200e472835b1006244c10089191466242c02288ed11ee1d2c8c483b9239223c2476c20112320d8c4728201123228cc48582031006244c35f88ed056a23dc8b9978f2f0612ec47d86c30e961b6c45c480391ee197c4728201123228cc48580790082010c022807d055a080c2ddc2a121ae13747f3450f8596143a100c8030b760804321897b807e0114b36844e924f0d5cbc545bb8d6a1ae435b85bb145d200e4bd83731346200c10089270d7615144bf896a9347200c10089c112c61ae44bfc35f291d200e401820112fe24ac4d188cb24961b34bca89c8934708043b0940a92ff08044bf88cb0ec21514a05893492ff080492586cd12fe1514511497faf2a200e401897b91e225de2a288f6924f151449a480384021884bc6880292471d84bbd48e98caa56ba100c62f040223dc49a865104b61aec1b0829506e6433c97f934b132e25ac3669795144508064bf8201124e23a41b9807d00364894022933b12de25dc4bd88c506ba248a493ca571356230c45d85c5097645cc49388ed28b6) (ReplayFast.packedGroup 6 0x2964368854b159a1d4426f8aad1ac232b450c8adb07aa48cc42888d110f5137e520803b007a1af431585af1092137a2a5c5170a0a290452c88db0da216b450c83d50a961f4c42692328a9718942a545ad8c82155456d862524ae233c2e2854b9be2245a1a0c8db0682152c52045ab8c3e24322a5c03d0a96233c466931b24561f9c2d58acd0b4e2ab4362803b007216b44c1890b12a60c5c360835b05bd16b6b2f89168b4f1af42d345ab80761d446b08659155a4dc4a4089f28a9715549518ada8683236c50c855314b20d044c18a410b561fa42a589528b571b44440923b043a245a2a5c03b00720c6415986c105b50d0650c88db0b56154c52c83d50da2164401d86dd12a6152c36286f90dfe1d1c18b8adb0e0e4cf446688cb06821f9c42682131482130c36084ed1152272409282b1135e0df418a454b92a61b4446f8aad0bae2b343a8870114820ca41938b390b5a21fc4f9853914e6152c99e8ada90ff4a4c56d887bad8a245a2d6caad007a2aec4674441806e00f42098623090211022d5ca1911b600ec01e85ad159a21fc556861f10f616aa43fc8db14321b1443f8747146521fe2d68acd1f361be452c86d70dba22cc56d898310fe233493f45ad91be1d442d68aad0d8a32b49928f9b15b61b7452c898311660dc451745ad8b5a21ee437887b1166154c52c45ad807600f42d686bd148128ce56d855314b222cc92d933c93cf4854b0b497986f628ca26fc03d0072141428b84df098629624a4c549141d243601d803d0bae16aa46dc94912f22b1c46d89e714ce243455f8c8918ce0d3c51a4979929225e44868abf13ce299c5428309153e236c6448c67007600f401c82b5069e0b5470dc7e915774c6c8ef4a8591b6279c533890d157e3224633803b007a00e41a68949056a097c51a8ac712f20b543f4931b0b8a477c4d88a9f2d9a2aea4bcc90d157e0c5c18c89790dba1b0c39f86fa946b097c15a8037007600e4bc7836d1012201c2e287e705020b7434395ca93cf243455f8a350a6614e454295db13cd384616e87d5050124364a4862f006e00ec1b091e911861714140825b121938163138973262e00ec01e86b70b5d37c601b803b04f936d607e816e90770baca55475781fa4bbc3cc8e4b00c2049a325c6d107aa192c20c84c71076118a00bc0170ead169600b85a487bf005c1ef4181802e06026cec01728e5366600b94bc9083005c4204d7d802e574a43ec01710f9351e00b8d46995b005c6564c89802e5a8262bc0172e010afe00b82be9893005cac34bfb802e587259cc01725f52b7600b92d695ab005c9634acf802e49820c3c017030d14b600b852c9593005c8664ac1802e4cca55bc01725d12abe00b90f69553005c9554aa1802e4b82450c01711412a3600b92be94df005c8e34a69802e497a531c01724b1295e00b92008067005c019408d802e02323dfca57087e1efa52bcf6b086e3da2525c29516c1290e14a8b28946708745194a3da26a44cc22e8faa946f3dcc13890ec94675e14517d25b274528a68eb977a9447005c20692b4943705140934a15888e5532155c36b055517fe32585fe932f013c4cb4a0b86a25c82503c7092ebd274631589d094034d144894875890221d2288c0490a2127ee1aa979e93830d544e04119828204624fac0fb2a1527be1f78ac8806b101c01a41e7846e079a4f4c0cf1c95278631b867e93b317f4b7b49d1869e57b2245c6450915272615a971693831afca6c49bb8e12599a4dbc6332b9d26c63129468934700f4aae411981f204624cbc0dd1af9263621d88f08be71d848f282b5289e17cc19949898d9a57424c2c6c3249925fe361872492f725ec29b92dc92f728a42a08a7892ef01c400f80b692d71804303847892c72a744adc5411499255626e80f9028250524a7ca9d14fe14cc526494382a215cc0ef493d806e315a1ebc0cf1671003e3c48831017e003c1eb4935847e0a140f34919806e03343ae49139da65772485c6dd0dfd140e374813b0a0524161859375061d23ce2068e6291e30354ab848e587ee0ffc8d2487588261914231483f8c4a59ca2d4cd7b0ed22d3a25cc6bf06aa097c2d48875071a367221ac43521720e34853443587325d021ddc3f907750c1601d93808553051c094407f891a120463a407d8ea25c1a03cc01700f101ee00b8c8880f34b1c37d406f833a065c0eb4045a1423e4c22e909e808718cc9fc403f802e014c98a403589ee0c1401783e6803b0b9ca84401b8056108cb8194b508a900667c18ff305163fea00bc435003a01fc03788e5107e00d401f8017159e27d46248aaf0bae2b04b46856907c5005e01a8043008a005c00c8e2b13c1006601a801711ca26ec03789ef11e2188403d940b118621ccb44848713b20a6c01f807900fa0ab441f8043008a1d1cbb64017807e312403d86bb00f201f403782ad107e23940218045002e244c479890b0c8a5a6cac1976d090e1d1c48240178e0a18bc03d8361002e191c35d897a802f096c624806f107e005c472807b0032006c00e8a171552194cb4d8d990832158c537403f80de00d403d803f05523d6471442a9807e00d403d8435008227d47ac8c49155d0106946940a807f01bc472807b086a246448988f30d761914a3f4035807e239402088f300de28543238435143618b403d803528160a6c46188730cce)))) (q (q (ReplayFast.packedGroup 6 0x19848524f8b872a0e6489a4f8381aa10fc49e43c1807616841fd83c09ce30fd47384f7da182382c8184f65809e013481c4aa7954e33fa7b0c7bd04093d7602a824d01193d6e87182cd21d53d5e0e390669ea7123424389bc9dbb037476e4f51829605240a0902e9e973bc477686b29e5b3cb47ff4f499fee0e547fc4abf80a22afa4c6d0671eda26348a74f47aad202da79ec05501193cee8ac83fb22913cce84c913b1e630e548964f2f85d60c92796d127208620ec87f4f2b9e5646fc1fa91b49e570ffc1f891b89e53033406c8fae9e433ec49f18f6c9e1f3c3c06a80dd1ed53c3e7a980d9212519ae3358f91019a3d4a77bcef71fed3c2e893838f227d3c1e89382e7227d3bf68499097205a0ffc7054efba2560e3c8a14ef9a07a0e3c8204ef7871e3fea771c14f02863f4276fc5c116753b760678fc89db74edc9cd8fae9db33ffc2ba8fd89d9315ccb4a4df5881237d2335c0d5019e3d22334c2e7295517be33585ef0cd13b0e2ba915a9d2744b484c838f228937d60768e928c2f37d425f46058c0a185c2294ea98526437c1cb8393214d2c960a48ea8950b197c5928a8516593b060688f949d7f41241cc90308807015c201808c9d7701247c54eb581a2035c7a34ead81f204aa754c14d028240ca74fc14302a23f4a749d56926593a46011808c8183013c0604e8f872642aa083c10702793a1607684be9d033f8470590349cfb18dcb9d4e7b9caa1dea738c04b00721d743cc97af0a4139a601e92c49cc70594ac4460d8e1e1834302870d0cfe1d4a730c45d2a8e50fc4f742399cc2398c12382392215398e73090f9047a44aa730c23b0492091488042fd85fa5bba72cd405016d395612496789c9b0b3cadf8f9e89b74d94019443b81aa013c49e400d850e0032009c28905da0032005d10509b6002c009843a9c7b38f421e84371ef938f68d6843f1efd38de0e0873c9c5f3ec422e91549c5b1cfc36186d703821cf4715c6010e3938a6120824521b908be21e822e946f137470548fb91f63d7451b4e27a28a508c8cf4e1b91d2319a702c35904be18bcbc38332995b1d146564df18a6a04326d0c62f2f190f7e02883de98b707cc104423381fa0ff41194c578c26182c23c4c3388ba551ca1f83d896e703b4204958c96a705942904989856a0d3c35d89888faf0dac1a787d689cf4b0c1ce814302a2139a5a8c20326462a549b84b3d87aa22a44259232956b00a455a4adb9f2a42041439092959b1b3c36586cd18652b1e1fe8514957f03940464abb80a601541854ab5804e0b1a553c5d71a0107d60fa820e953f0ad4495c35512551af635e86c117e92a165b38481166d29d62b681bf12d529b670d880294cf01fc9c18cae80ff01fc631848718b5298683390730cc241da2d4cbd30b52323a52cd5152a2d1a661188a570db21a642e64a498db25c3a51dc5a107f64ec251ac363040128ce31e8984945f439c8b082cf202528b636196e68fdf13143f74a27856a0d3c1994a2186fe231a50cc6c30e7e473a507c02d09a512e6040832a868b0ad425c4185858a06141a24a0b8c86097c150836d06a2550443c93d7113658b24f9c6c1056a5e0a4f6c08926b9277e4b58680939318c492349a9856a37f24c1c6490c862dca4b4c531020a048a4a9c0f92a15252601b80d7252924ce02595b507e64782486c14707e6138c28944fb8ae6054427d49098c4621ccb16888c8467051c11948ff86e24c7c43545f386ae17ca21dd585087650a246fc0fd02e112662cb86c50d65004636686cb02720044b5b8da080231b2c366813900221a1c9a688bb23964de45a840bd8f8e53c2008c6cd0d9604e41b98b50801b08e40088787017a002c006849891bb0584ac4412d85ce04b243dc8d10e5a234443d928491b31b6443fc6c50df521ee468974f0a6e21ec32786510d9a21fa453c40508da563a43dc8a71976234443d48a7914e236465d88d1270a2d5246cccbb11a249bc9868b75114f23449bc487f967a159c5a9487bae164a1243cc25f0c860a84b6996068bb70dac2ed48518d1a5dea2edc3530bb52126125965c906f18d43a5946c8147028c05b47d7873e29d445347c18d7e080c50589fb13920e44b6387e28b5b18cc33f45ab888e02cc62b44df8dd6279a1a0c6251be10b7e1a084df05be16ac29d8a2d06be38122d5c53d0d8a16ac2d687d70f820f143a8975d00fa228438045ad8f82010c2d687d78a7623623e0c53b147516b628e851f0ea212ac03e948104a2505c05a808c8b5714ec4df42df85be236a2aac6d70df90b7e29d8641007600e42aa86bb06ba502c70288c1117628b43f391cb0d8a0b7c9e5831712d21b7448586fb0a2e1d1c51092571491169e01b803b054209e22aac53b1265152e129832a89bf0d042a68a270d7200dcbe688fe88830dac3e0434191b60d042d38cbb09be152c8f78a3b006e00ec15082790fa61f3c3eb8829106e16ac22091cb141e155455a86cb2d8a24222a5d5db137d137e65d95db09be27b4150854b0b4f0d34100454b8e9a576c01b803b007a09e43e988290b4e4a7c4ef44df8a72080401b803b069a137c2a5937110f21f6413c82a114da237464489a88a971d34ba38609253e2984b8f89a089bf0d34318874d006e00ec12f82810fa61f5c414883726e24a7c5308aa7088225221a0c8db11be0d0428285171482) (q (ReplayFast.packedGroup 6 0x115c93581992c4a0a9c2058ec115d20a84802803902923b0c0ef87af0f621e3ca0d852126c6059c7f988890462177411c44579e5a1a640fd81cd0dae1cf481285050cbe115c205852102ce47047135025836a1a662ac86989fb72394256902f1fb54006853903705d6421a269c3ab09a53fbe36292152bba1bea754d2f12a8d398e227863d253e114c20f83ca8d33197c8f586990e7715ac990469983f6158c8f5941b1e76197c156926b1cc6059c37a852110fa4bf42058ea90e760e0c34c8f9ba6c60a8476dcedb22bd3aa636b96250e79398e0fd8f3b24d63e6c32f91eb28360ab48008e631fde0e0479881a11d51400e84c90670aea487a7f7c6d703f61cf40eb86010c1e056c84285209cc71b5c73196251c6d3e6e7cd8f3a9c4f10d47139099071e44b27cdc1fb1f36113c46e81a49f371b5c73184571c6d2b0634e86af0d5a2b0275ac0db1d693cc61b281a69d53197c7cd90df1d523cc27cdd0b11f3647f276dd1030b824552330c66123413b0676d8ec09fc30c64aea4fc19f0227dc29a8a789f03277454c853d14bd1c8636187209e673aa4799407981d601e27bfcf6d1f0219847bf4f91a00a40a433090249f170584b1a8f85805e048a7adc6c313cd3d26075897700f1333e80284dd229d2a169f18fb093f75db48af407f950a01fc1608ccf053627ea79dc5591e5b158c796838328361b5c0fd87790d8648b2796c1fb0dae1cf43008efdae8e1de2072c0e500f12dfe81c8f2c95d3431c84c491f8cc23c2a482c41d0c7a114a0fdc56b03f5111631d85b528a6316c2224889a006411489c895322551cde04f80b68e67182448f45b7a68a40c2211cec11d010b2e227802b08464d620fdc65f0afa47ac99082cb0b6e07ec46e8195089d143e2ba967c83f715f439f82cb0e6e1bdc37885b702f60d948f581b50396197ca0d82af2642423c7858365038e1cdc9cd81fb1d02514c1088f7905423d247e08f3b146e3f820fdc365038e1cd439987370e1e4d1444484450896043c3598c5b0b6a07ec16382e10a1e24147a494ab1f8124167c2866116fe3e441c3908c8a1f0d947ad86610a1d16de2be82cb0e7e05f43bc42cb8afa1bc432f91eb26421c3c84f82cb11ba40c426f43479f223fbc2db42cb8afa1cdc39986f70de21cfc84f82cb034e06948f5865f26421c3c1a390012d2516de77e8f8b1f2216dc334908c868f056c290840b1ffa40c4ade813d2c060d92165d1eb0cbe506c15793210a0a398c5a981bb25fa0f142b1844f1ffa067c1a38905046208447f5904905962ba2824d0a12092412c1b482a12246410417590fca1430a847adcff11eb5427e2be873f206b158c3bc50318c06184c2264ee3871a422a5bfcee3215d136e1a1818509b52ba6b1b830b202240d45bf8b8905562ba2088c6af0d5a04420aac0ff02a93e168188efb1f0a425a847c1ad210306d40d54ebb80963aea817c8e5205e12b2740cefd1d02137485e908f0cc242ea83dc40b2c3508e611c8f6526313d5601e80371ea9401e1f883ff22a5041e0ad81069ef70f8c01892249ef33de47bd90d1048644aa7a4cf4907320e5c8034f7da986315a747cf7d1d1d333e6678d3b199e120467f4ee3a11619848554ba39dc62e8a83bc40707d13fe612f94e09fe30d7c1a791a7196d3d6e8699121059e3fe2287c50f1eb63fc2839cbb3175214dc5d54aef86fe4e3a574caf515de2ba43258aeca0ab31142438c1e9e0f3c1c821504b971a2e1c29b8b84a0932e4c2438b98a07b0c641b79122a077197c1608a67150a0a6c3eb50319ea251e2817c3fb07ea468a7c9c1491f253d467a891690716458a7c9c14f1f25001e2ba80069fdf0e348174f9f8292053c8064f0ba8f23c2c1cc839122d10b2e1659031202e0b3c87440078292485c00388e49def3e7c77b45b79fb216dc84442cba0620b341658feea0733ffc89382cf21b140d65e08bf917c2192c5ec4aa382922a8a819c6bb2ef540c6870900d05a2458a7d2c04f009a01247d24f4f85f249943594f0f9e1e3d3a7edd1b307de46aa7a8c38f072a45fa75dc04f1d752e8e7a88fcf028a3f6a160c65f0582121c5d14efb9df60e441cc916c9fef08d411882389fc33f848984f699ed23fda7bccf7b041d3da60a1814f207a19848254f559ef23da2787c0db1e1d3d3e78780df01ae3d52768c039007600dc7a7430383f20c0c1634dff9bfe4e1c768502fa16e1984859501b883a11e2808d01122d241541759112a023404482482e52075404617382ed221140062b594e89ffb1824bb84ff78286053c8244ff38dc62412088c11114c53f9e2cd90f29fc30e548924fdd829e1eda252c0dd0096050c09084a49f1740b433090349d033a0477e4f858cc259147c84f7d9f16458c1cb91269d0343049088e811ef93a3e8498e8f2141239606e81df0f621ecc98c899711c93d960258f649db7036c76d4e4d81ba033c7c28e4d1f653bf677e8fdc9fa701d415f4ec19d823b6a7e0cef907320e4484e4f9f87320e448044f9b86be4cda771c1491dc53b0606f8ec09ef7091c11f8245116e438a7bccf7b0cc23de279dcf9b1e753e567ca914d07de454a7cac3fb07ea451a107c8b71f2907d60fa820f0b3a1aca45bc235116e08e27cdc3f707fe45327cac2410492436a77ecfd90cc23f82740c47b1d02198477e4f939fee19848084f91a112) (ReplayFast.packedGroup 6 0x1fc00381a10abe1bdc37786f5001a206c4f388b70c0a1de2006c65f0c1a01fc0039617020a040c013802f2df6489c37a86ef0dee06840ce819702ce197c21a866b0ace504425a8f4b0656083c1708d4705f63a747358ecb1c66050c006407f81ea06fc03f40f581ea01fc00381670a32157c0a5809d01c202dc52b926b09e256cc7cd414b8396069207ac6f7000d01fe00380f5033e059c28c86f70dde1bd40a58f910326157c0f18a6114ae01fc3bc8f63089e505c04685cf04a63e6c1d382fe80ff001c37b8f7f1d6a0c5c270929f1cc649ac1b182a10f7e55c43bd879d1146159c27a807f2085052e00386f70a32067c32f95971e5210ac22c822e81eb03d40a580070dee206c0cc843502f20d94389833b2f2d05e621a86f50dee1c34935836309de484c17b9565156a172207ac1a5029603d4760800702ce146437b8a571f222ba40a4817b09e20d947d286f70dea0c5c94f8e630e3a49ac4b5807f291a0a8487f914921b21efc8ac93b909ba0f020a5c65f081a0b2c0a54081a09202020a5c65f0ace12d421581a502ee05e420684bd295e504427781c702f6001c37a86ef0dee13841508ef11eda40147d890471e9608e4801810c81032d145a685371685001e0a581a10296067c0a580070ace53a2003c3a9000e020427884f505423efc8ad40818102197c2b487528103052c0d0814b03f24f140fc83a90296067c38c871b000e146c28c84f509e213cc277814b09c2095c43b842301023aec5d1870d060615d447281f51fd5095e3869207079e1acc2da954d269107e60a5819f0752001c28d851909e213cc27787190e361c34215836304ae589443b80810b9a07d47f584f509e20f0c0ea8ba31e160d1c2ba81f91df62a042eb8a88878713d45d184f109c23aec76084231fb615d418142578a3614642b394e904ad07e67858ef7123e03740fc4257816a13bc27985b70d6615a421a83c32c4207d412b43c381660f0c2da8fd307090c0e7608ebb1746137c1cc8ebf06064034834917722ea0fd497585331545137e8218fff22a239c48ac430387323afc834971b1f65095e012802f011a0c0c12b43a98cbe052c20682cb8ace507a0a5c3a90abe1de436d82cb0296368c43f42cb8296067438c814b09be0b2c78786db116e4d1404092272a1e3da4052803d09e20754a6890451fb522de38689e690ff1c347ad44df829606740a5922705963c3c0a5870d0752138427984f11d763d6c7c5950f29ea3d547b49617010203dc94a8fdb0f3e15d40948e6487530b2c0a5844f0c0a102ca6386db1e76102ca6386f109bd0b2e32f82cb0ace12d2165c65f0c1a001c0a5855f05961b6c0ce84350752197c2b384f12822083c20686fb2c2e1a6c0168f3b282617341b2837d244a3e6a1d4c14b0cbe001c165819d075218362b388b687531d4c913969285971c3436d8f5b041f4d14429414b829606fc534414b8596157c3bc86db041e052c227842b10fe14041508ed08597052c36d8f26841f001c2b3820e845f0a84790420f8cbe3ca40d2414b8ace29a40df8a69037629a47bc865f1e52183437881d90abe15a43a9871b130a146427884e1045e40ec75d82a122b23ebc7ff8f6b20863c1c8939151041e033401c80f902960fd48f9422f89e213cc22785b7282e0b2c22992130b9a0ea417f95511fa63e4c150822f14b2121c6058c030a662cd2117cf67227a08bc7d64f93a0220a8489f915922a243fc60585c116193de60e08a689ec725ec5158a990a76297a794c40d01e212f2534c007034910d627a81d6800f072c0be8567032629a436d800709e207340cc8f270ef210ac21a8ed1a2b638bc7904e93839a3a02748d145208e0b9c8964e81886a3a4a534c0070cbe12d49358f28916f039c99040078396064c0cb800683f300e47c94081916e3de2003c1cd09e61bc40408177033205ec0e3851b0a3213c432f856909de07e4306875314d2484c9208599240e53d4a8794ef1fee001a534c0f51d823a4402a9551011a491476882352d163a0448f8ec11d023e5400341f98cbe03d42db942d282e18143598e9100aa07e453492530ea53be619f83848103159c206865f09c24c84a0f84b50102032caaa84f1039a0a8477c8ba32422425c8168fd91ce2424277cc42b1df23bdc451879b25ce3d8a7d4c5331b8d3d8e803838f1ec604347d450079ece04347d65003aaae1dea7dfce2f2005247e48f8efa91bf025c46f4f938aea401c242c4850959001e7c98ec11dee3c2c2ba8007095a137402780491f7d412682485330a822d82824cb590a762da2822c5751e1540e69358364a0072e8c760915b20ce3ec48969005208e400c18c9532a05f15d49e65007a00e1eda731d29f0816398cb454f9f87fe17a27c9cf931f3d3f4e7e99348a0530dcc1b68b12a04b492c9278e1c975f2eb42eb8bae9fe751343334e91861655ac16382571d213fbe0d08f329e773fbcb0b802f07953cb606980df1f613ca60bd83649d6b035c7944e2783ca2d4a62dc62124a25dea51bc87f2c4119ae75a866a8d331f849d341fb8d3207ec0ca8f3b03f605842ac88dd0a42103422745b198b616c430d41fb8ab207ea444ca371ca51cee0b3852088af033c06a8f4c83f7197c0fd91eb0e7508e637d86b302ce50e20fdcf2d0ad607ec34c81cd257a41dc36b873d0396158c81281c70cbe))) (q (ReplayFast.packedGroup 6 0x278466687531b862d8414d8ae8999b1de44f08dc70d9a15b4614c659083a128473e8b6117ef0dccb6286510ec6233c109922b12de4abc45f924295d30a9c84c857322b92786299835b17a11a5e36e93248b6b1a5c2da89e125c6329a4f0c5b506a21a5c4688753151227846e386cd17c209dc5b049e18ada14cc6c3836d0d9a1cb446788cb0b8a47943bc86592d3a128405689e1008607f4b9f891e93c3097cbc78bf30c562fdc4f04aa3a15a15c48554a899b1a14cc6ae46978b6a14dc2a08c830a8214dc6b585410a6e1a5c6a948d1a32a22f62b990b08d2f0db453488bc8b6b24642da89d9196116d62da8d9517d636c46ec86cd098e0ad41b686970d8235ca2dac8d10a7628ac6aa836d0d9a16d2468c8d117b928ae29d8d7493b3327c29d8c8492330d446588c9f0a760d4c64248d19b1226246d948b793122f22337c66d0cdd20164028541116d201668b853f1b050f0605283c113463aaa3b2cd1908fe353a398c66d2c491b8e229866d0c351ad6052843f086e383233ac295010119c6221866f8ce6186a2fac0ed1cb116d639688cb23ca1d842da8e0528b62faa2dad6fd1961146e206867e815302941fd83ef1e6d00362af80a9001a0d8c6d18cbb0e7e201221aca2b15060ee44ee441f8a6614fc67c426b9b920ee468140a98abe146400694c709ea3d8c00b877910a657ac0d08110801b157c5448363151200343718293069a04e42b480a91aea57346b98bc9184a1aec1b88319222e1c5a054ca890dc60034551813905260d34054841f17ba09ac61b930d25fe193c698441f8a76131437180a9151200342b4930f02720a4c1a68c4517d61b3c1b8831925fe0e6c2fa9757102502a600685691b6615a4006853b1bb1029e9599430801b00341b18a88801b157c2b48aa315121b8c0bd80a7058656fc02185190a3600340778f5d12de04e40cf81d90a0a246457480a911a21d942bc847b0ef218dc20f40a9a54621ac61440a783820036544817b0dc62a8c389800d0de219bc33a80a7086a159c05440a78e260cec909400d951205ec38986e30db600344f386a10b6a10d41a58567014d16d654487130db600344f386c52c2e1b8c016813915460a4c1b3921912de24642b386b50b6a02049b1865104b61b2c39896ab043a30b22dac9d90c9e4a1429988cf0a822d842e28db92be62f82006ca8902f62a8c37186db0a32003421a80e50d420d2c05397372c790036544833d0ace1b8c54485190a362a8c09c817b034a03ac15282511eba25bc91787130ce213d427885b50aea0032574c5330a822ba2338c0eb096e19c4a024a8995122a8a63bc659203530ce5b1876917c528a66d08b42923324645144c0380ea0a925c2c07500e20a9255ad7552f1d2a8e15386e28cc319846c14a0b8a663292371c5690dc519ae2a0866a927b07f40218dca8dc7157c55186e3156a282c1b1893d170a300c6904b85970a347c601c91f0ef12e163bc8537123e349a49ec139069a193c49e8d732b9a309436787eb15df1aec5e4493d827224f46b48c2310d6232c3b091e9178d24f632781390a6e30b41b8886b119e48ac49e936326d20202505caa306c61b8c5778a0a966b0dc4939926f16c92bbe3718aa3127a2ad409c8aef069a2cd4135cdb1186e36b435c826a966b14ec2628707188a37445f583710d820acc18c937d20912bbe49e864f027214cc2a08c3b1b7e0dc443588cf24564da45b04ae998762f84367831928d62d8255acaa3156a35d46b5853706c6361a55acaa306c62ad455181390dc64c3c48c8dd91b663504623930d123e374c5b58d07082a18b40a54ab595460d8c551930f02721b8c49e89191bb236cc6e98c47083218bc0a58b6a954b1c1c365928f25452a8e3718a8999760d92540c36d250629a64658a61a3ca1d847024a299ad614dc6c34a0b941628a43bc4a59999a0ee469d4a29923e34fc29d8d3094171de448f89d98a66150469b493d89e223a248fc6372d7124662a08fa891e712ec472c36b2e31224e18c88fe8dc7001c44983630abe1b8a45bc54319bd224e2af8805800e224c6c28d7119162f3c1b6978f2566234c9379283100a0f846924893800e0d3443f8893195e36bc5f4836d098a0ad4360978f0d2e4acc36588d31b9e0f849418d3c9127001c2998ca517be0db4bc792b311a649bc40283e1250634d243fcdd70a663712371c6e310fe19846b8487f8a7615046d747bf86da0dcc58f46e39baa19ac6c1467d856e0ad45c2466b8a66370a330c5371acd183633e8aa4883f107c22940e580a20392302cf2b095917fe6a490c91a85040e2ff8103090e334a20fc41f2c8d00368da911f001a46fa003c65f054e001a2ffc48d020517de8bc828505123e9a2e7c3f1186517361d183ef07b51726451812901fa3f5a2e1c8a3025203f47ea45b59fc6429c81b907f20020b3ca55400f9146003c3cf44f38f5a1ebc3cc92e727de04a2277c0fd29a5137e14d85c2884736643bc40b38c8628a200dc0b300350f0e38485fe825b050c09643a98c46282a1a3c04912310c0e11b93e485f7050475642f78dc62bba165c1491d3d095e3a88d608473094c104422f8b0e23ca107c6c72ee501ee206807a83f3079463b41f58cb25dba0f1c5f713b105e606a893c82970dbc44941039a82120468340f58cc2467203fc55b0ef100362e09362800f) (q (ReplayFast.packedGroup 6 0xacc18c87f29fab0b645a74fd386de19349b44fc7852a096c13d4fbf895618dc2294fb386e64a5a7d6c0d926cd3ea6312829904b609fa3a7c6350e9e1c72552c59115493e6e1b689f29f2f519433380ad08225c9a7cac74f2f413e4eb9996889f23098c1bc93d69f174be48d88dea9eff1b3461a42278db2089a7bcc26306d650ea7b8c15928852bf61b98afc8fb7130c38582b50d821f6a7b4c80911c90fa690283e88feb1fd45a14c878d721adc6434f678daa08741b792b12f093d6e5ee8c371eab0c64aeb4f4b849e3dea7a1c4df1add3cee32e961e9e6f010c11c87009e570c64a354f29ac020c52793d5f5186d3c86b6595f29e1f18bc38b4aef8d722bba5f2c6bb0d6e2f92785c6d90d8a1bfa430c41910c13c1e307844c9df70c64159836f26f90cd61b6833525093bde4b98dcc9dc71ae4bb44c318d9a30c2768c0312ae5089e11395589d970af4a43460f8c0e183c33d4ec98d521bea75fc69f0d4e1bea755ceab225d03d607a91449d6b0334a99466b85962c947ef445788ae03347cc46618cd61982756c52d0a613a7604580871d393aae87382711ee13a7e04880971e993a7652b83b49d1f181c307867e9d0b4d04904952c9ce339945238e650a7e27da735c4a10cb255d4a5f4e658a82150c4e24e63ad9e584c85a8399228139664bf87529c671824308867e870f0e1c8548ee32135351e91f913b07164512648c8df29124e82173c2e714351ca6b7a872897974bc49d04adba30e135426c901495931aec15a90f0951328ec54485750ae23e5c14390828d47131c20c94848d371a6c35186fe958f18f4b1f4a3b9d9228ec8494a8995b63b242b9911d050e3f1a51dc57121291d9656687288207040c3b24093812a024c4464919af8a5c746c348b7959a1cb22fac6b90d6e1aec5e545b59a4e2d346ae8c2d12f235fa0bfc17f1b3a16d42fa817f0d3a180c392811d014a246478984d51ae622dc64245f582fe1a7430187250bea16d405283b1147639f42b64a3b82fe1a7430187250b6a1de22fac753088516d66cc817e88873d0c2b98e9a82ff110c0bf85b50bea25fc304817b0692069c16295dd2cdd1f0636686cf186117d64bf871f0c7a17d46d98d750a72341a2fac7c106a217d40b48a3b035202b443c4a3b9b5e340c29c8d708f83327c6318539190917d61b693552566234cba78d93101636ba2dac44312fe181c0be8531034e1344544812282ff110c3e085b512fe18f430486010e1a05ec0d38349054e05fc16295dd1d1e15c42fa49ed8d8651da2face8f147615d456490a282ff27b42fa81a9035a05fc09145f58bea3a140138ac68f83110c6a387c1192232a46478539145a31b2648c7c1061225fc38f863d19211f063e08e330a660c242d44e339ad614fc5168cfc8f8328b43e04e058752356a66ac53319a91f0618487c11c0a14d41b6871f1cb138161b686cd098e14d439688cd1196479470289a90a662e923e0c7c11cc61c7c7194e6386da1b3439688cb23ca1c7cbc783a917bd1f0666b8ba919ea3394283834f0f8242b2648cc911cc614d462f4e63992214d46328c6917225bac46785c52be62c4a648cca51922318432196eb091a493c4e44e5999da33a4afb8ba69c67362c1d48ce493531c2c4d44e05af1e2eb26a3ce051cb21c7c6a3835b1c653966702871f06a2351a719cb950a7e2e42702c17d23e9351e2b084b514752b261c99094958f02140448123159116d638f84438b6a2b3c6a384430b6a1d4c0be8561035202b470293bf21622b1c551975a958f46540a884b523220ff406e95b912961ec442b8d61096a464453391952dea0db4366924911961d8456386b90a8a5dec6814e05996237646ea93bf10f13726310864327a135860818dd69a8f110c3a9893d0b6a15840be84b5154647c269dc3511919110e2da8acf0885333690292c097ef19244b4c62f27a1110e22185b512d22fdc6498cb30d9a32c4317856118ea321432786b90fd52fde22185b517ee30a40be81a9015a35d435c97cd16d530a62b0836d2d6229a6534928497ef36546ec8bf70ac234fa5fbc36d23ce2faa45bc8b71aa925a69df84438b6a2b3c22144af895e12a4046444392d224f42da817d0352110c2988aa38d3e1a9c37c49698b6a292c51d871102fa06a40d384430cea25a4bad4a8982be29f24b4ca7d02be25a233ac66d0ce9292e1af835b173d28ee55185730aea463a515c24314750e261239294870f28ac1c48387211128ae84e8393211924f68de90c50ae2430a33ac67301da028a2dac675149616d43a982a72d7e44ea2dac7790b6a19d4525893d145636246d986cd151218bc35c96c10fd528ae49e853b0b6a19d45258a2b1aaa2a2638986cd0ada562cb4e8259015a57340408295151124f649e877893c32ba416a493d8cea292c6ec8db1261e365426389e11a7e106499e88cf11961714931852902d206a40568b69052a5b8c49e827895d307f40214a4b8cea5aba4f0cd950d9a196420e84a11cfa2fdc5b446758b6a27844688753149615b43bc85410a6e1c4cac5969d04b202b46a98d6b0cea0204366862f15130dcc9ca96cb04fd292e2da89e111a21d4c2b6817b035202b493c8a8916c230ec6e392730d9e233c52585c51852096c13f863119f52a2629985b513c205ec93c8d870cea0204616865125fe2f424f0c35f1512) (ReplayFast.packedGroup 6 0x182c3018681103609bc2b78ab7016252bc08880f718ae074cad087bf1c8d09be0528597147e27c41dc8aaa801b145c006426b814a165c13541c58292053c7204113801a1cea005c00b2501027eb6e84cc8017002c08994db0886027c0cb8195265637e42288e57072e37fa04fc0a5094e110c08994db244e1eec13781c51692216427f8e572bfe027c2368573041a39fc7c18e0e813f110c08984ff014a536c91387bb038a2d2472b885904de016401e809f1d423b9c77482431cbd027e089922708861eec0e28b4910b221c404f44ff814a0ec43098603094e1154950800b1df9129e08981a10c2a1abc1a4800b29b61144301897f1495114605285971d1a3c4c7538f1709aa15cca9044438226002c05283b10b2e180c2288197206252e44bf844288a3002c05283b10c26165c301859909fe1144a5c92a10ef21ad465d84a689ff044c00580a50762180c81892a103422ef2089c113151e002c2f581ad29b62a3c99580ed1bb6002c54781130bd613fc3dd81c510b2382c0bd860312fe2e7a2f5c0a50762184c301819908aa17ac65d904b002d17ae0cc80a50762184c30184550bd639c421145eb814a165c221446d8ae63d02221c435084504de6918eec822704dc2218a8f210e02941d885970b3a11b43a582392b22044c74b8e391cda3a0c74c8e8729aa0fe407d920314620a7c3b84113814a0ec42cb81130ae633147278e7f1e823abc26e80fb0bd6168469d446d826e110c54780a5076216742368da31d2e38e47368e991d0e0fe49d78eb10f2608e443682a129aa17b2236c6a50d3a19e423681a49b4704dc9508a8f210e002c05283b10b3625ec3bc8573085657ac7278e7f2a7e04449fa8f349a7728c4b974d23872e3c6a531c3810ad904de5479087001634ec0d281371b461d2c34e86a508da381a09bd2a1022602941d885990ef24d8c7b195eb0222298c6398d231cee04dc0e24e77814a00f45a488591d8a397e26a92d49caf03cc6ed4e07ad7e381c0524d3b9a760292547c00b014a0ec481894b9151e395c35a8a9b19b1395e0528597086a36643018199177b25fc3bc4a8fa54202941d890310016180c3bc8da30e7e26145de81d306ce002c05283b1206206940d392a10ef21a9434e8da30e9611b439f811d0b2e4f142ce8239069a10d49da9087062e04440588a8f0ace5bd4b5f8e2098af1854357889706952ef6b538e78951f394c052803d0d4a1ab435786ab0b32166c34e856d18ae3a7499a94271e9e5afc5de8a8f095a3a1a729c1131d2a037c743400ba65616040054e3f81da02da42ccfd10149002e940885900150cfe2a98154813f0164137833e8017027c00581ac813f536c71f932b0ea21d3405283b1001615bc8189229013d382e02c80a507623c5c7228ea71cbe2b6c1218e0a813f027c39b8071295e367407b8b9f1ca538fe99587510e9a002c2b786150d5e0d2471f94db24522e7a69dce971c72538c7364b9f8b2e0d7c5cf8d3b1fe20e5c7414e53814a3c4c8828e449c7f02947898e4529c639da703cee72ada38fa005c00b250123fe76694ad047e3a8a005c00b10b34ed42b785990b3a536c913960104de01643978e57067d09be1378e52867f029401e84ad252a3a5c42c81808017002c940418189aa4c12005c0a5076216343a3874d0ade53d447f81a5067e060408e80a51df22bf400541818302312603a807306550cfe19f836480173c947238f230016381a19fc6a50d5e060419f90f491ff02941d8858d29ea0c5c3098603089a1d1c3a8856f0d4a16642ce869d08da3124a5194e7210e04741a688ff0226029401e93c529d612b247fce8311fe40da624c58d0e9a31241b25087aa065432741c0a50762532273cc0a51e4a391ca718e789bf33a0c74682751bf13b36a568ecc9ca73a5c0a38e529caf01340258e569d63091c11f94db1d61412e03b8071097d3a260698ff69cb7396c74481451ca5396e0a1814f1cb540a68148b3306d631b27fbc45d1fed3ca6794830ea01303c48ff4ff5a32a15c48c8471dacee1c727e8c3ef07f23cd226dd24510ee082401883c6800f001c0fd418989b60624019466b8cd6412a7e7c23d0181004e06880129f471b6c28b93768dfb1b6c3618723001a1bf2730c1d31d012a36546915a851f194414745f78bee4514881828b1f612a368aa8fb1229e39848334453a85a114c546834a964b3f447fa82ed201119ae1428fa2850f443489782871f6d0b2e165866a88db48a437f40e781ce11b2335cb250cd6051c7e7507fa0fe421c8dd83fb235141fe1fe90889fd300e401d8fe888db11b483f508987ee0ffc8d7508787f210048d54c439882310c47b8c3e9f13012c0248f88a10b0dc436792f724f93e8e1448fa295fb0db457e4d618aee08ca081c1031ac1420e1509662a0ff101425e50698702231a825d49f1f550b062b782c126dd12e604184b8a08b0a6cb134bcd92f22f3281dc2030c560a0281bcb03194630aa7ebc6d30c9a3f5a816c37306e22b8a80ad1cd1f6540461b98fb3239a4e526f9c6d11be540368068cc9091a34aa806c48727210de64bc8bf8814f0de40539718a00f29bcb3850038e0e1944800c25b24cd3fde1f892d29fc718cc33d43c58d8a0f12430c4c710c13f7e16c8d6a9fb302b47d448e18426587a3f6c31905360dbc10e839b0fda23827ebc21d06de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c9de8d528c370a84b3044db86da0d3c4f9420780863cdc9928701040e1b74a1384da8017002c7b84617801619ba30ac00b2929184e00589ec8c1b002c33a460b801619c2301c00b0dc5111600584448b63002c2d845eb8016510a051c00b014516de00589e68b4b002c48945a18016593a27ec00b09f91676005958a821f002c0874009801600222cdc00b2b7916660058ed28b2f002c33b458b801651da2c3c00b242913fe005861a89f7002c35944cd913a199a253c3732d5511b606e936688af18dca45445587460f6a228c6090c2219ea221c86d2b5110eeb62927d161d06261a18188886b45c446140a98152439a211cacd24910fa61ab8ac8878319447c840a78ca2029a1cbd1c507d109beb4e8e8484d739ac341420d86de4da2072c0e50df907163a18f94826f02b422b411d86a6477204fc145013d01ee323807a82230d4443c40e58e9a3e8a058c24f1e9d02ae0a8894a815300ec51540a5828e24ca04fc23b1e5d01ee1b5923080f3135427d40598a6e2f1a013ccdb118a337200bc0f3081a2b52005c0a50762184c35686030016005c01380590b1601e44bf807b08aa4f1c04f407b8c0601e44bf8017004e0164005858b00f5027e7c08fc12602150c4ea40598016184c00b80a50762009c02c8589013e180c22a974701c9027e013800b00b216243019747002e01ee0c8807a80b301e430197470016016404f80a9031e4a847b1801681534204005409f814a0ec48188977002d01e6013800d002e01dc713800a804f005c0058079004e0644a82807ba5423d8a013c027014a0ec403c932b002e01c403b86130c06115430b874b01c9009e34e80a5076201e400b860320620394013872480f34cac2c2800a804f002c00b819d033e009c35a89c4802f005c6cc800b00f6162403c860312fe02941d88613013e066cb68409f80f2027c301897f1b3a02942cb97a329f6292c08e94cd1c89027e00b80790c0625fc37b809e802f4a04995800b00f603c46ed80a9001601e4301897f29b6005c6cc8d9d014a0ec42cb877910a657ac0cd88410222009c5258c7303720474781866b168d02a603d85830015027e6ce80aa80f701e46cc80a5076240c4301897f00b21de203cc00b033e064c0ce86a50d5606fc0dd8ac080b30794005402795360292005c027013e01e400580550162015c05480a5007a011c02980591cb61dac3c796fb00f504760528ea70b423c5a03dd51b00ae015402985970b325404a7d8925128e25346fb8ddf1dfe3c5c4a98e50801701ec04f9691004e180c4bf8d99001602941d890310ef102c60588249047a3ada058ceff04763b1a005c00b0afa01ee352869d0df601e604f800b0d4a1a7437b816704aa536c03c80f30fee01ec43e80b081cb02942cb8e71086902c605283b10b2e1664b42860c80f3002c37b80e50162002c37b94db004e1a7404f86a500f2002c37b86030c1619ec04f82552f6102c674d860b0c0619ec7a28f3f0aea529a03cc07901610396005851d01ca1bdc04f80270d4a1a74b0b96fb020201e40d440e58c06027c05283b10c260394a4b92ce81cb027c0138bfa81633c6c70982751d6502ae5258f1a813f002c04f80270dee3bd204fc027026e3a6a013c0a50762027c1cb809f0016009c055800d038a47aca0d820c8157002c2be80ab0c065d1c0e2809e8157002c04f80270d4a1a7405596fb00f502ae04f800b032e1a9434e80270a3a039430a80b10c2602ac2d28603052616641a6860b0df619ec18b855900de04741b389831c41027e013800b001a02941d886a50c26180c34e809f0b6e214ca4b826b0df619e42c3941c84d7103439d84ab2451027e005800d004e027c8f5941b1eea108c106ccbb055d027e013809f0ea20a9a04fc00b001a08342cc859b0016003465f8027013e540405286a50c16180c34e856f0a3a09ac054867b0df603cc3fb8255007e1cbc02c826f111238e2137c059014a00f42568149028638d2135c027001602c40d29519002d02c628e86a50d3a3d22013c00b001a009c058840d289609ac00580b1081a009c0068f750a42056c1e0874b04de108a1e0c00b001a009c058840d0a42056c7ba91eb04d609bcaa243978342214a135c26b001600340138e6f016109ae00580b1081a009c0068f750a42056c135826f814a0ec442981992bd60442135c00b001a009c106cf750c065d1c21141c5832e488a058c0270016003405886f7038a5eb4301860b0cfe02941d894f5206216642cd8cbf0b3a506c0cb8e73041223fc0d086b52bfe08342ba97d303b610ec706420d8b2e16645538d02838b002c05886f72f5a394c05283b12062009c2cc859b001a32fc2ce941b04d61ad410682092bfe071462984dd13860f02135c00b001a009c05880a5076240c40cc92a10ef21cfc9e28f7d0ad902c6301860b0cfe02941d89031004e5d1c40d880504d635c2013c00b0d4a1a7401380b10b0e1bec0d094db2f7102c6005857d0c06182c33f80a5076240c4013819725425d1c40d81a10d6a337cb958d16804f002c2be800b0af61564352869d0df6536c01381992f71009e08e8e9b014a180c00583b1206206942cc859b001a32fc352869d0df62d2472997470ade00f430a86af0162020c11a80b71fb60d94013814302920d2c17e8e34816302941d89031034a394c352869d0df6) (ReplayFast.packedGroup 6 0x10f4b2c486d80ca077a3edc09701f21eb43d792ef0f321e943c78e4b114605bc08c8bd50daa1f6a42cc32f1b691cf607e82ed024d1c8e1768d332aa51aa67d382eb1f191a7628b81fa8d33161caee467d81f2137408d461d8c5e3c3caf2827a896b2104002c73f253e001222fc36b0d322392002c11f0e7e49ac36186d723da1b5c39f926b0ac61a742b4856b1c5a0d4433e871f0e4612d415396bf0c0218740028f330e7a0bf40ea81cd08bd1a766318539193d117e1a88ec11d9e422c8989135207e3eac8308a590286116c22f83d70d5254d233ec73f24d61b5c2b586c3069a1a7433e8e2b2d3d19f633e8dab0a7233fa33ec67d17561da4596467d8b1e14e43148bdd0cfa34c45ac9657241d1a7658e8c6317321a7465548538e7e1c8208fc11f190a1f7c6ba881510830e040bd83630e7e4e323eac35b2be61f5440148158fbe35d46b988151ae22d14323811f190a210461285632c062bbc30486192b065f3423d80ad2f0121065a2836f2ea22f2240ac7df1aea047c8348c848fbf20546b98aef168a19441b996ab0fbe1b346aa4815968a047c64296b7184a0dec32886cf249223343f88bc92bea38ec6b888371add1f7e5a2811f190a04e4612927311961d84ae68bc915de50222dcc3a90f75047e5e4811f0fbe16e440a47dfab9a1f7c6ba88411ae6249c5a248418e96047e3ef8d7506da35c412f811f144d1f7e3ef8815856a57346b98357289e22ec25d88e516891f7e1a782b50e16573439f856b24d62d146908cd911ca194c1318413101259444468d6f0b1e20dc32d8d6d1ae25a7c3ef45db86a6098c2ed86890d1a26ec7b447df968a3094ae48f42831b06348034331866214a2371c5c50dc51aa638587de8b673fb4aa8940089bf16cc1b18201069216cc26f96b71829137e1a488410b660d8cafa820117550d2614686cd1082137c92588cf10e623342d983630e0e214c26388590c02182430e8639250e05ec1a482b10d5221b4afa8ae7102a58bc5d7486d970237f460b4859930a16ca429c5b3051a210426f88510d9a492c466884d119e21ccb08898519ea1804a388cf72b5e0f440c58cd690a35c7c3048984908316cc1b1871f13e2322467c8a351a0614cc66f45b38b661d3e26f828d0d9a1d3c65d8bb12496233c4398e190e9e0a3426f8cbb17621b3492588d31032232c8f288cf10e6171449687bb8c8618941a8825f02220a849aa89b10736199c1cf824107fe053c0bc474f89be0a341a789f30d9a09dc59345b389be0a345898b910d861b342d98c6323de1d3c6328c691e42492a2d9c6510d9a5b1446785c5245621cc65d8c6906b6189495796892d1e3ea226fc72706e20dcc8148363250e2bfa146c28d19de15543a68433974e10cc60887f719e20a3467784df18be57d44768cec89bf0a34677832d108110ce2198c5f0dba1eea219c28d19de273430986dd1652290c12d8c89051a33bc1ad87f719e2137c664864f0e0e339420c843319d218e42d9934f263921064208cbb19d9210662f834f0fee33c432187bb0dba5bcc60847bb856a1fdc678828d19de0db4361929f0f75137e3fb8cf1165219444208ced174e0a6c4288c5f069e4bfc26f8c1090a30a346778a350aa921062aa828d19de18d47ce47f78ab21552155c6dd0ea24cec24c9325075658d2146c28d0e2a0aaa146c5550ab20a3467847bb925633a22aac55519e21eec59445558aaa0aac2aa8cef051b2e9c8f488bb23960a34608927316510a368f488bb2396230c91596031652290c12c861106e65b14328801111c20a323fac643054218941b6825f2a824f6c44d8743ac6615d4333455599ce1fd462f855519e2137c3a147f5939a322466a8ce48f771fd4673855519de2e9c676864705360d7435d8c5b0ad640322aac73f0f75137e19682ab165215546768a4309bd1556361829b0fee33c439f81fb108215523fbc29b0dba2144673874d0fed214617089cb138e0d44312836b0536191c13193db073e07741cd814f0e56226c40a86670492124c94a80a70ffa0ad419247f78d860d44323836b04c64f6c543839a89bf2ca41b5826309be33c43fb9543174d137e3a587ba8557317c59489c719de0d4c26f8ce90c4e5e2c67882ab0f761d1467647f58e8a1eea26fccef09be317c5948a430fea210618b95d5174d206e8f2876110a223923fac6c512161fd46d08cf08fef194440492b32456234c937828d1c2a33aa3fac9cd195a07ec67644df98be0d4c5948263139627344e38c11056e4a9c40492b3097648ac43988d310221fd4674927319e232b4676829b0c8e188422084df208a3de4abc8667063a053c067960a8feb304459495ef18bd1eee4e6856b19922ca42b18ce50f76231c3c18cad070230446748c5f2bde33bc38f826308321c241a692a72dc620223ddc56b0ab2339c5948ced096a403414d94248e8730441bb86cf0e8633bcaec92b311a61cb23a1c3512de65c343248ced106e33aa397c36d19f919de60586768dcf1b9caac47258c8a224237ecbad07522fd2371c9b103fa083a33bcafd0ced1ad60a380f92b811ace91c8df28d5f073c9e446ada69e1262355c65106e63882352cd651aa6308c68f87f519051a7614a825b16a119fe1b88373160519de5888369164519d661e8d3916c637047b38d8e8ce3588c917414b969e30bc0a58d808cdf)) (q (ReplayFast.packedGroup 6 0x6fc7174035a25a20ec84c803500f2456c06e811304a6437401d80830116021c52b9103009a08d476184ad02860524823900501ff03fcaee4079a25a00d4089883b2132094c86e803b0106022c0438a572206013411a80e102f2453c4fd826b294a507c21584490cbe4a24a748fb1019e179caaf8397074213841de8079103a45743b584f70286411a2f3d15f22aa3b6c1d185e7110e0ef2135d12d04a600d40bc89fb229e044c41d909922be020c045808714ae440c070845904d612fc215867522aa0e8c41695488ceb44b401a81790106038441d909904d647fa2f6c19520cd09ae22c825313f6044c041915f046a197c872873710964f148338fb127421e1c41785ec82f303845b994b30cb219d2089d15f01c20ffc1fd83f522b6453c8aa8b7329660e9c1354035a25a20ec84c825321ba00ec041808b010e295c881804d22be3db401a811303a607340ea904720ce3ec40bc83ff08020fec1fa915b22ba453c8aa882589e223fa0bcc0d5046a020c04580e10eba20940bc92ef22b610acabb8459096d044e84c814303a6411a01ac83b21323db412990dd0076020c045808714ae440c0f58235228a00d47d8811303a2411a089c2350106022c0438a5704a6437488181eb007620ec84c8f6d228a00d47d880d522be050c089915d2a6e1e7c39e81cb20cd044e04580e10226351a01ac0d5220601348af808f0516554c3c387c7288a088417082ed0b7a3b6c823803522ba0544431483b84a620ec0c8819311f520ee041808b010e295c8819067107606740cf90051eda02440dd9047037e07047d89145019a1c8a41dc1bb208e094c86e80830116021c52b9103227620ec80282d129560bb4422c1c1228920ee129819b11f507260dd904701fa03e40e490668a230b3489d433f801a2d4a070c33f03ca426407084f5a08e05241fbd22720090cfe07090471eae0cfc8ae857b07ed12763d3817287ef079484c833f22ba0384823856f22b6037481784f50f5e1ecc40e8845107611640e88fb11c5e55cc9a083a1229e10dc28883f7077a12742f1915e9077079484c915b205e1eb497780dd01c2411c9d0867a867f079484c856f01c2411c41d9005067e071c0e981d120ce45147d883d70516440c1808e8090770384823856f09b2244c84c883b242e03ec7ab491381c206ec823484b81aa033c7b693c51f6103860f280e08b47141480280f901ba577c3d692eb242e4bbc27084e32e86168c8aa477d811608d41f183a11cd11ad60cf913a8b4754ac9a08fb11e5a55ea238d581229d07260c7900482ef1df409840e1a13203842bd817722ba453c2a988ff0392455480284e30d690386070858c82ef42640a1856f0af6457426a81771f62033c0ef87b110ae4c120bbc57b22ba42640e5847120ce05dca748f6c8a4b06846a340e1a132050c8ad902f0f5a1ebc3cc92e70f1e038483381cb1f6204c47b681950332401489d80f902325424a8582d105c244b486e81670a95038684c814322b603742b7816910e254d44898f6d0a4e14942d180e11f61168e06e92eb2a6a1b5427080fd028640bc3d7881d0f5a1e9497785051dde3bacaa3809707ae4e848aa84e502de194c1318459080e4d041f1884f10960adc8a783a1111a22a421b83f70b460ef2070c12500a203840ea91451d220bb4881824f156d244e84c81430af6456c81787ad0f4a15bc83380dd10e23db43d9804b11be00047d8805101c2222494a8235156d0726204857312263db4223819520ce23fc8aa83f309c6072414685450a724d3cb0d96970a624a7c6c649138ae6054406a817703be419c3d687b103964bbc42b8fb12aee11649a0890d22a905de0a8857301aa077c3d78177229e1e3c3d68799275e4014913904701fa4baca9d84e122aa23fe235934082ef0fe426a956e825b45742b9812d032a401426c81cb1f62033c47f412d9eda45740a8857301aa077c3d792e70f5a1e6497781c7039607348238fb1228a05dc0479577225a559c22c812d229e1384271934122a905de8ae85731eda03540ec8177032e401426c88ffaa0e23860e3904682ef05dcaee81ac9123073444848c5a8b24372448c40d0af614840068d4691130ff41f883f722ba45548a7847709e24d0241dc0cf0cf707447d846759de203b422384090c0b028c31995c48bff0b34a5545178d9a1d8cb1c946a88af087414a825b0fe50aae31980430d8a01143a892d1264e0aac88c934886f315640228ade8297171c341407d93fe293429c8a7e808b079403e87510956183c7df80eb180601f43a884ab0c1e3efc075858d0a3e14747ae8aa915aa011436e91190d424b92022c07d09561d442c6851f0a3a183c7df8637089a03ac554825127f20f2c018802f15aa08d47ae851708ae5cdc90e83b10cf618fc94982df2bb615bcb3d854d29d2048c5d1883b06ce0e144488889069a4c3c7d2814b06f223842ff80451c9a18120a5c62f0bea231447f8319056619d40a58d452192352a0a5c53b0832052a47fcbe30a762f4a470c31906f32f646008af906f22f0241dc1d7107605ec0cc867714964132448c367070a22241a6889111c2313458795f3152a477a470c62f0bea2314617853b18792316566934a91232e345c48b8f118a2e2a41dc1d702f6066433b8a4b22c228bc886883b202522260bd8123034d21e60068cbc90e3) (q (ReplayFast.packedGroup 6 0x440c0e4912d05ca0bac05241c9806a426404b89e90326440c0e490dd0f0e1f1c11b81eb04421b4c0ec81e985c2079e0af8001065507663c287a70f0e1e4401a90991dde3bac802814901f64fdca2e83dd02de05c4262834f2eae0da4b1841c9806a42644f487850f4e1e1c3c8809703fa0724802814901f64fdca2e816f069e0ad4360831906d20e6c27c82d683930b84913904705d644b40af854a832700d484c89e90f0e1e7403c90470392064c07d83f6839300d484c89e90f0e1e7403c84f4832700d484c89e90f0a1e9c04b878702e21e7403c90470f220f5c9139005025f14cc9fb40c392864572052d04703a6451203cc143277500d60dd9047036a06fc0e090671f62451404b807922060bb401a87870f0a1e743d39509200a21640ce913a806b06ec82381bf036a419c0e09145006a01e488180a522ba05947d8828b012e00040708e4b2e92030c0658f2d1eda116443e915b22aa103425e83d527e225bc48840a585da3ec414584e1028e138c39e91550f421e7c3e587891c96018c796822522b616f4adb407980aa06fc7d881b520ce000403c915d014a08b42de8193081a102c203812e814b01e48ae8055006a13840dd9047036a419c07e81bf1f6207040258001006207a416181f121ba00ec0528229197e45546be8097081a102c8ad914f2a8e0e8c90540a58382451400080a5046104be8aa915b229e0e8c2e74079836a419c0dd904701fa07048a28001028e01e43cf82e7024e44b4170922526c20b0c052d2bd0ced01e601a84e10376411c271915522be051c0da906701fa07048a281bf1f6200040708789014a01e4202915b1e5a54dc86e81f1025e4cfa03cc0fd038206d403c9225025f0b84bbe81270f3604863d3856d0a46237a052cfb108b211ac9d08f2d22b501e601882c307ce4af41148676806b06d483381bb208e03f403c915d05521e6c01a915b046606fc7d8879f0f12025c79680bf08fe048201ac1c1228a06fc7d880a5025e015401a412f825e064e0008d7c825f06ec82381b520ce03f403c915d05521e7c41881bf1f62025c0258001025d02960dd9047036a419c07e807922ba0aa43cf8831037e3ec404b804b00020294097c3ed081210148a79155007a0e8c22a80150b7a3b6c073c1e9045902962b380f10376411c0da906701fa01e48ae82a90f36038425b842b024101e60dd9047036a419c07e81c1228a06fc7d881d900020384282816501ce01e423d80f1011a3cf4881828b05da241c47e875711d604bc2bc855f0f1a2aec93b81390f4221a4481831705621b7c47387cb0fce14cc1978bd503ce0b5203cc1b5037e039c000807900ae35f203cc1bf22b63cb40dd9047036a419c07e81c1228a3ec47789155151a01e41f880a5001e1e7c80282e7140244b2073c40d0816101c54640a58f1220c4abb954713de3db48ad8179229d00d6881828b11f9000600081bb006900064168001039a419a041c12d213100d6823800120ce00d418b81b3031e064c74890050bfe44ea000c001006a020c04580e1014a10ac0e4826b213206ec823824b03363db4278920904de2374227952f01ce1164542426b839200d418b80e103b209aa125c0e1200a506c270800d0a224e5a0e4c035062e072482381bb1cc1072601a915d014a10ac18b81c92132092c973878f11e23db49d78fef2009092e01a80a50856072484c80fd0096054c11a879b05ce286c8a282eb03aa440c7d8824b019e457c86e840100761daa0e4c0fd02421e6c35a4121a5ce1e3c0908f6d021a0722090c19b275e4012052c1211eda00d40529099029e0004041808b01c20b3425b915b1d8621c2090c035014a42640a78001062e08d404580e1059a52948ad80dd205e1ecc33a8109024211c2166d09908b211ac23b915b1f623b045e5902e814b02940e4c1bf1f61029601a81bb208e05140e48317046a020c04580e1014a3db40e091451d220b9c75a879b0f3e1164973875f096e043423e915a814b06ec8238317033e066c89d9005059a52ac0e08e90800300d42249067000242640dd904701fa1cdc3cd87a7014a3db40df81c11f62451404b819f10b244ea052c037006a455400090990892419c0dd904701fa1cdc3cf8789072e0c5c11a81bf03823ec474880cd2742551c052845922b6558c8ae47378376411c35ac2e7108900060008f6d01aa00dc2248035029e419c1cb9155046a020c04580e10e6e3ec435a915b096e11649d08787281a457a39bc035071e179e0ea9144800300042f390468d6b3aa481745e7806a076439b4001806a053c2249067072e455400085e71075000601a814f0892419c1cb9155009e08d404580e10a461584a52915b1d860fc406e902f095a1eb43d280008bcf049402782350106022c94f95c510964f148a78fb1007a0fbc35a85e7252a14d43d588de907703843bc4449836a1122416c035062e3a021cbc397037600d439bc3171cc11ad6027803d07de12b21cbd155072e00d418b842b208e051484c844920ce179c7d8867583aa3a022f3d047046a038406785e709de5474b8d92eb0f361164761853325ce268c478914f16e63db22f3d04701c21384271941b22b9112601a83171d250e5e1cb81b520cd0e5e0df8fb1208e10ac01a80fd012e07048a282e70f364b9c3d3810d10b21ad47b6426ba836044e0068f3280f3) (ReplayFast.packedGroup 6 0x1c4011807500ee08e47a38fa123920b441af895682433d341a6809f1f6a015c7e280551f4e01cc13a8fa1222247dc7e685c10a9659244a6835d1589042601180750212014c7c6814300ae3f1402a8fa700e601d401d823702de3f0c09b96fb1f0e04843c98df5132e3f220b7c13702de05c6b7d8f8682df014c7c680571f8a01cc038807500ee3d1c2158954826f09d47a6413181b62e14000412b80a63e340a080571f8a01547d38fcf1f99027e02a80531f1a1aa404f816f025604c47c3412b82e23d3401b80571f8a04ac7cc8137032e0fd47e64197813e01540298fa71f1a051409680fd072a3e3c0cb8fba8257027c02a80530d523e340a2819d031e3eec7c78e9f01fa04ac3cd87a710b205e60e08fbc82e3066c0d081711f3105d61c9800082e30e547dd409f813e05be01180752df63e1c167810984123e8204fc16f02e2014c7c680551f4e05bc08487fd013d042602b8fc51f920fc402a80530d52235c7c684e31f963e9c11d81450212265c94a8f990afe25d42448495091e259c4c08c7712c905c67e480571f8a014c02a831706163e347d3823b028a027c3fe88d5132e07047cc416f80ae3f140298f8d09c63f2c03b80732f7504c69cc82fa825b08ec1758e0082430b4408c40e1801a47aa052c04d20bd020e0a085c927da1e6c299849c806b4af483b401d89064a5200ac7a30f3221743d6886d0a25000601a9099003a00040969066800300547d8808322b600d484c81211eda035401b800125ce00748ae80a5208e050c02580e101fa23c421588a722aa0fcca9d879f252a457c182823d21ba5544881408382420004973801d22ba029482380151f6200d484c808320ce26346b084e109c654ac8aa4121803a457401a90990242456c2bb8130824300547d8812109c200748ae80a5208e138c8aa952b229e000440e80e1114e570c21583a109aa0eea098c0151f6200748ae80a5208e07540e59067006a426429285a2825f1164a74412182421e8c42e801d22ba00d484c80a5208e050c04190671ac2456c0bc914f07f215cc2894083803a020a090c0a5208e00d4097909880030294823803521321e6c0008121025f228c27785ed200904860529047000200748ae80151f62138c8aa847729d1000600080350241000601a90991eda03543cd87af014a411c0a180151f6200040ef81cb03aa419c8a2807901220b841b492df0261007601a9099003a04bc76141319b6a07243d4412f806a00547d8800107be059c090ce81002a07547d8401d814a411c00a8fb1000204848ad83df02c2059c802912d025e00742f3412f814a411c80280f9225a00d484c879b0f321e3c3d6950b227604bc06a8f6d02f206648338ccf27ed04be0529047006a577c84c4121814a411c01a909901ba050c02580151f6200040e581d51112419c8a295df2a6a1ecc17082ed2206457c18288c4822750ac27740a58cf6005600a9067039a005483388e1014a005483380352132050c7408d4702ce06644488f6d22b6030e0988175205d029600a9067010700d40414015814a044c32980e1006a42640b8812f208e030c08280fd02860d9c00a8097019e000496f912d03b2237c0b78f3302421e6c3cc92e70f5a077c0d08df11ed9076601a9099028600043d487ab0f4e1e743d784ef0326077c8819225267e00b486e96170626142c8ae412180f20adc0c98395247a1f84b8c411381c200d484c8171025e411c061810501fa050c1b38015012e033c024951d274254cc64884c70f0e1e1497786d50f3a1e9c3d6816f03be079c15b912d03260e5418e910303d24cfc86e41058286033c170838300f254cc3cd84590241030e01a812f208e03f484c814302e20d9c00a80a5012e033c270856909de4baca8e971b0f361e9c0b7832d070a030c08284190ca600d484c8ef103e207642cc811283e320e495c91e510f614ccaa18bd2818700d409790472132138427780cf0f321eb400a9617018507668ae85030aee5c120b8c01502d202e401a922703ad005600a9047025f02940e9803500024514740828b02b2440c180832a802b401407d80352132052401c8169014a025c067804901723bac09281d706ce04bc3d687af0f664bbc3cc87a50f1e02fc277807902de194c36a87db056e005413189f50fe504be80280fb006a42640a48097019e077c0e487870f5202fc0b7817103b21e6c3c7812e83b30294131865302d202e401a812503ae0d9c07d9099029200e404b80cf009213bc03c86d5056e3f8475e8793002a48f43f987dd072a530200ac4e108b2085410c9295002a0fb41e983a107c645520e4c035213240140a480e10f221e749fb945d09de01e4283831909c20b848ae912d02ce509c29040a582d200d484c80b91dde3bac4f487870f0a1e443ce87a7014a084c0e4904703ae050c277807906ce1b540ec900527ee51743f788de83b307648968035213227a43c280a5072a554471490dd0392411c3c3879d00f20b8c27786d502d202e40eb836701fa050c3d38097019e01241eb88df02de131c0f4c4e101c200ec12f93190666142c403915d109a237427283ef229d076601a909913d21e1c3ce81c9208e07a403c41c9a44e029401a81c91d020564abf41c9806a42644f490050f0e1e440528001060e225c89683dd21ba082c46c91fa83270bac03c40a58326)))) (q (q (ReplayFast.packedGroup 6 0x7344b3899511ea57bc50841cd84fa0734633947512c107361a981f90b1e189c4b981cd118625c450388ea83f301cc038807500ee2a0c29b8a64839b0adc1a9862712e61adcaf79343118222ec47e89032efe244200ec07d033a287c037827d00a2015c0e090bf1dba07344748acb11c6011c0298921042e08740fc9059236a41c40a180792a6a00743cf41f980ae23a45658051013e015422e81f9237d09f6028809f00ae015488d845d223d01f60ce805100ae5c5421289a70ad601f20fcc45d0b82447a0cec72700de0674935804504fa01140fc419d80de0674158c05100ae07b632c8b8513bd06760ce8cbb13ee01bc012807712ee0f1c71e419d80de07e42a9802500ee0f1c02b88e906ce0ac4466884d00aa25dc71e843313d626f44e2870309aa37ca037c1ed00de1c540ce81f90ea50ac69519283142507e638a8f630abe07e473289dd04db151408f41f980e6008c01280770c6e1084bad844d0d3e1a9c29082ff04721bfa0f4c2bd21e906762b1806f03da1c547b14083a6a6015c028856d2dda1864b8a406f8042007c0118025060a0c4c39f806f15b2067450b808303da2a4456c80250046007c010819d142e193c4f884130c6214d45388851135a0db412f835127ad067656c856114e206744f88539147d0676028805712d61b0cb73898512a20d3448a89ad056a029a041c63d130a25444d6978f06da5d52037c1ed0e7e020c54e86c3033a2834037848113ba18f44c281d9133d067602b805112d63964028805712d62a741b1899f0ace0ea40ec874e80df2a74506819d0e360d8c4cf81d900dd0676b73806f80de2772041c73f0776020a0ccc89b2e21020e038805700aa008c028805300ea1b0c0ce896b010607e4b7381992c52082415681c103420a8451d86f716fd020e0ce856100a2015c4b584590d860e4c53f853513fe0e94b738367130a0d340f4808283f306740388055003e014403a8643055e02dc1508faf21fe3dac0fc97111136472cb7592a32e9e0a2c488926d11f907e622c93e2833b06740fc8a1f137a190c1d489c9132a226cb5b91cb24fe259a0fcc19d03f209b4037c41300e2007c03a82af016e01ba136c3490abe271429989d480df188c383864500ae01540288053192e0a8444e889b1dc2410c7d790ff1ed6472c8e980cd011e5d3c136872306ce28f40378ffe83f319140388057003e014403a89ff0c46104c15780b703f2325c15089b9113a3b947708f6b06c6474c1368a3c83f31c2c20986230c8a01c403a82af192e097c15082b0833b1b0c038805700a201d431e96e7130a0abc1d8864501061c2c150862504be45447708faf05ce1184afd408380e201d4157805700a61b7c1508a3b22a2455c82181f9033a138c83280831ffd0ec61d88a1e87771cfc24383bb06ce0f5c50f8f532e9e18f4465898512624794a2d899487af07b41dd807100ea0ab4150856703823dd451d43bb891a121c1d28a1f1ea618f44c283b183b226521d2c6c3033227fc2b383488333014402b896b2dce58a40cf8199268d0c4e18281ed15a22a6418985d50e6a2b142b18a79074a15ac2b48a1d14ba192c2838a46874b015c0288487091a287480d89f6862707b43a9430583da1d2c3a2827d948e2b8402b88e9158a2a6413e8a5d0a66157c53c427da546233442685071be628744d38e7083db0c4c175857d0e9a1d440f68ad1060a153453841eda546233c44083bb03da09f42ab8a1c84fb22cc2a98a5c83db153453c92db0bae2acc36285bd05be4a8c46785c5004a01dcaf0863b05fe07f40f68a1d2c561894056827d123907b62eb8ab3148e131401280770d8a578417f83b12546232c93180470046106429481ed14ba08e465e41ed8bba177c95188cd109a233c440883d0c921b2c1ea8df32f0a13b4233848b074a142426b80fd012e1dac55281ed0eb10eee31092a3119e21cc324925d2546232c3b083bb0aae0f7a1ddc5d72546232c3b0940b07ae0f742a383bb0a7a24ea1efc9ab14050f764d58a2487af175c95188cb0ec2502c467883d07aa21d41ddc02300ea251c49786c50c765832175c74705d50e5e927974e8727015c02a8a1f15960cfe32e85d086270cfc3a6831315890e0e0088c6686270c4c51c4369aa82226c70c433f80ae0154197c6d90ba50c4e29d854d14d50c2e5708a7f0a762932182c53b147d0bee4748ac485d70b6452642e78c8a5c4a171c65f0e7e38b4171869d000e0a9c79942e38dae1cfc9bb42d589921c4436d849885a306a4b8481ac859b0a9cb0a800085633b84afd427586d2517a137ca27254e0c92135c35308820e6c34689231025092e311848d04673e4caa142318d825a0a110c6cd17b108664ab8353125107c6319932683d30a84312825f0b2219040f48813113a1d0a0f4c70923ca474c293833683cf1904243964d24e9076632186250542097caa083510222226c7cb41d5854204220e4c405283d065e12282490cc905e612d86e282e34a6438b416f8c860db42dc9466826f0a5412d861c826314ec08f412b853604261538000813f027c0298f8d00aa3e9c08482ed02f104260848fbb00a63e340ce8f8700ee3b5426c8fcb0afe0cfa04fcf99026205c40298f8d01f200e40a1809f05c2049c095879e813f027c6248fb482434cdc000410982123e64090819b1f0e0d3404f8fb500e6) (q (ReplayFast.packedGroup 6 0x62200bc01d002d073600e8452833b00747564187803a5be20bfc01d02fd04b600e84ae823b00742d540a5803a288a04cc01d27e1023600e8d7c80fb00746564077803a0afa03ac01d167101ce00e8ad480e30074296406f803a2b3a02bc01d030d015600e8aae80a700745504051803a2282019c01d14dd009600e920c804700740194021803a023200fc6431fe5007600e80230b06160400f84ab00f9007e04c801d00e6008400f81231c7e0692011c02300a2026403980710042007c091802500a601544b0405380de0074038807701490096029806f00461c9c012832d0709009603786cf004a24dc18c946b11f10096010807300a2048c04c8071003e009402a8928804b01cc028802102460264038801f004a01561b181ab145a02da012c31900a60264011807500e60cac0108123003a009403b86df20160f1c22381c10349014e04c80510046015c03a807306560084091805500a6367c08e812d1252266436f831922d61364592412d823a01bc7f292b311a64aea08ec0510132367c011806f003a01c403b8961014b32ec25f8981013f18f40ec405780de0d9c1b8836d1b3e2582011c0512d6e007404f846908de008c0ce4051803a029402881ed158a01bc3658957123a5b1446591e52a8626d436e81e880a3007402b80a500de261c1b88957158a49bc46687f100a25e42052c1cd00de02940fc801d00ae11ec35d835d042e25f432486cb023a04b44b385370fd625c42f8855f28c225b2096c01d0942150c4b2411d803a015c052806f0e4e1d4c096405780e2015c03b88e903d6047210bc06f10d6232c3b091e883f3015c49f89750d760d741b8948f152223a45458907166a4bd471d40a58dba02947b781e986fa07a2052c01d03da01bc0e680a51516262429b8a550abe29aa052c06f039a0ad435d832d014a1b2cae841ed80e2015c02a80772b8e23a40f5c65d0979073649f8541126d047602b80550ba1026608e8099039a24fc4948183127614cc49b41cd839a07ac0f6806f023a007423d805700aa32ec4d6864305421894afa866712c211bc44d95c7253507b60e68099003a01c403b8985197618f425f41eb839a026404f41cd813207340c18f62839b047404c8f6f13690476037836d013205a400e807100ae015403b811d26aa4acc46981cd0c7a07ac25e926f067e076455e41eb997604720e6c11d0132067400e411d80de0db404c8169023a073444c87de839b01bc0b48099023a0db402b80550a6e29a431f86490ba205f4535411d86da015c54c835126aa1fd49598ad111a649bc17d409982d201bc2ab817d02f6154c04c81cd03d60db408e8a7903da28720f5c99d0d46265204cc55302f605f42ab801d0b0205a4037929f03d602640fc8a09133a479c49d41f990164d544ca81ed90c24e8a0f5ca4f1336281449c8a530832193c15a834f0b1e18ac7fc41cd9336047452e419d9976412a011c70d003e008c31e826909fd02663938373039901be03782eb00de02640ce874b12c62b820cec01d01322a74038801f004601dc25f84bd083a11bc0ce8ae10e1a18f427f898504d106764ad809980de1d1c3a28071003a01dc2b584bc80df01bc2ac8098825b01d403882ad008e2af44c08951122a1b4c1b783190566193422b40a5843202941a789b4814b0d7410c409980e600840128077149a026494f895f02460f2c55c9111040632ec038807515b20abc2dd409980de1534185406f80de15ac04c801d00e201dc25e809f143a1754562805700aa1e0c2b48a5d07aa014488d409f803a01c403b8cbb097902662b485d501322a2c00e847b14a215ac506809f0a0a192c052409f813229442ea8a8b0ad628341ea8715013d02962b18a5e813f015c8db8021102a1c0426c95dd2045026638a856312f5020e0a2812c80df253c54e801d00de020c25089ff0a7e2932041c08315b101be00e807100ee12f425b863708422a740be871d149a1504570401d80de007403ec07d010701c403a82af008d01f60388075055e000414a891480a32474562821d130d011e1508000803b01bc00e807d008e231c02b805103da287c1b988f4808f0074037919d00ae466c028809f01a6015488a805320ae020c03e865f008e008c03a96fb203e00e40a080991fee08dc10490ee8133015c8cd83f100a2027c069865f0132210c2a1849a8133014c82b81410072015488a80a52341020e03e801d0cbe01bc039805700aa011c010802500a2014c03b809f03f2231c94f812322220f2c7f5808320ae467488a919b203e43bc8cc80d307e203e40a081eb046e0e8c3b8806d0ed63fdc3ac8835085a0ee421c809907b2475455c408383f2231c0ce837311ea07342ab8567010507e61588a1c833b24841b7836b13165adc4dc407d80ae01bc00e8051013e01f413e81f905da0a2c0ce891d11d623b43c181cc83f3014404f805700a607e20cec01d00de06720fccc7920b10676463827d00a2027c02b807d051606740f2934702f60736490836d11dd0676483854111f101f68ce845d23350076037819d003a01f432b807100ea073431b82a50d010736037819d003a01f432b8fe30e720d9c0e689f713ca23b4361892f153e263a0e6c07300e201dc03a8f47004a0f240378e3c80fb32ec570401d80ae23a403e836700de007432b85690ac615643c183811fc6) (ReplayFast.packedGroup 6 0x361a0e2c2250ee5010602083930d7e167c2c78709038a16a426283a513fa27e4636862b04060ad41aa825f076207bc99197670502091c08a8359015e045c3bd82dd13821f1c3f487e302d64c6c25d87750b5e516c1d9875b0ee60bbc142822483df0d5415a82030c561afc3e988290fce16bc0b6c4dd05b9045612f8355056a080c31584c50d7e4c643ae877b0f860ee408a83bb05021f4c3e788290fce26a425d82d70672516c0b682e90ed208942d781ef07661d52112c5bf04490eee1ac80ae8773097c1aa82b5040618ac35f89c11c2205b405743b18bb2178468a8d190a7620dc68d435986aa02441ac43a58b3e071429c85a8838b07141c982030c56338c26280410d7e163c384835b074a346c1b18a351a0e23b468c85d7054234549438c1b0d0a4f2c36a87e919e221cc1f082e719a50e9629d8ce2838b148c29c82190761010602083931eb22cca020c539038a0e4c291859f06f2361c0208b4e838b071401383a5076314f46c343a5838a167c2918379843216a20e2c3a50a7234641c98523038a0de468d41c59a3218d40e296a3068a31b21d2c5390a66341a1c9cbb50a722f4a1b4c25f056a0ee45f78b5114da21bc1c696c686b3097c15a89c10672202498d84dd23bd0d4e3678f2a8433086442088ed1b0a2f3cb5b8b4b2ec630ac1ad977685a71cfc0c6421984321b0c0c6874d023e0d4c169802686a715bc16442d386c65b9a164c535034314e408f4047808e2c641b48b1d0abe0d4a023c35916461b341b48b1d008e2c7cb7588cf1196171443983a51636131c29a8b1307260d645918b1f0c860da458e87070d865b9c153834d15ca0a84b5a862505ce11ec58a8905015a067c0d0960704f23b642fd82d3059222a21d2c35916460da458e8047163e5bac46788730ac20a8431282e71629011e023874b16422c5c1b48b1d06b22c8c4d586cd118222ec42691cb03164a8c1e88e1a87272c842a08b16808f011c5908b1706d2150458e436986d22c843a6804799760a9c0238b1e86d32c5c29d854d16350d6658b8359163a158c58d83690ac614ec58d43699642576c29c8b1286b3158c1a9cb1b0a662c5a1a4c4c30b221b4459e433f89be341a189c24b16c50c2e29a8026860b137c68c42eb8b0e048a106c6e3119d05e61a68178804f0394593829b057e338c32f82a7000218940138c5d06e60bac67086430e9a047c18288cf245621cc52d82e70426331c79d820d19b90c1615f8ce3164e0dccba780e4804f0afc671802701c90bae59380e5174a502c45d91cb057e5d8467142bf857e338439f80e50cbe04ac59342bf8e2a156481a40e599be039432b82bf0e8a5a7a15fc2bf19ba303c59380e505d6331c18285690fed0c162a888830ece3f4a175c56b01cb0afc66e8b270c9a338c365837301ca338492488cb0ec247a45d2420d841a5adc60740e599be2c9c67182bf19ba1b2c38f834d0e9618d4175828d2d660392175c4e109bd0afe66f82bf19c6231c1b3883719c223a4ac0933b19b60bac62e8ba50c4e578c59342eb857e41a467142bf85d62c9c15f8c5d12de084c17d813905190bee366876285d725bc1098c0f0d9e1d8c59342bf906e0c12013c0270563190c1b4402786da270c1758cdd0d96009c66f924b119e232c46985c510e6479440c87ba804f0bac158802719c21c7c1a6874b19b60afc66e864906da097c17d9235181d0bee36e8a9f1749009e1b68353004d0bae1758cdb0616337c41b82fa86170bac66d85e10c3e178c593829b04c6190c1b689bf13860d4408893db073e0e6c1e080d5012a053c9ef42eb8db20db44e182b10d8a337c1758ce10c7221dc6de95812c922c9c109807b0fba48ac3b391e50fa2205c45287ba85d70ac466f862105d50c165938ce12f1a18843138cdb0562337a17dcce10c4e0baebc68b26857f1b0c5d282b119b633843138927164d0ac636282b119ba1b644db42b186da49bc46591e5174a550c593428b86b2097c30e427d843209f41458d6a84fb0ac408f82191ad207b4641827d043235a40f68c830e8a01f46b186b72cd21e0c61142b7829e59f2158c5591ad60864145cd6903da28a4641421983da320c10c8d6b06da2f1ca2d92b311a649bc6b2883705150abe22f87dd0d26474a145cd670752027c66b427d9ace2d0c310835306d60a6c1008813113a0e7c11bc5752d1108061a9881a83db07b413e871f04fa080411b8d6a84032d0c6b3829b0c8e09f40f682010d86047cb738cd72e22226c8e59273250e308a13ec27d178e0a2c6b483610d7604dc5a1428b83fa080c0218d6284fb2d0c12d8d690e0a07b46b3864705322f1c35d835d23d2579c15397cd0c3a230c6b18ecf121207f49fd8cd683db2d0c13e8d6b0ca20d341b18d69178e0a5497f81ed184509f613e811f0516308c5108d67046e0abc243856b1a3d0abe6b48b430536191c1a68c5b0d762f1a145cb4320d2359c145873f1ad23d545e3428b9ace04ac5a1427d96862f1c13e8749115a308c15983190faa01f46b1427d96860a5415387470001086611b856b043108de6b38b4305361cfc08442198cae1d042b4969f0ab220dc4638a630d49085e346868706a2518a0fcc6bb0c5a38c20f6d1e91176472c25d978f190604e433741eb82b602920f4c2b5069e029a0eac26307d1063632f81d4803b00740c64189803a))) (q (ReplayFast.packedGroup 6 0xc72e805b03be1eb441580671e12560421587b708b24d0427092eb09e603ec73a40678b26164427183da807f019c788858f0b2600fc0db406daa7650ac09e4067807e164c2c7806d1c86019cad3406d807e00f42c9858f1e2a0fec1de80791d1603fc779806d00063974025805b0b22163c00b8ecf048e036c2e540ff80f23a2c2c9858f007e3c541fd83bd08560e6476784371e1a08bc78c40f78db6148203cc58f0b2600fc78a83fb077a066c21f8e0280db10dc786403f80ce00fc745881f0f32000c72e80f71e220534721816100da036c06e80ff020e3b3c7868eb91cea005c0c98ef280db00f440780031cba012c02d806d00f202ae0a48ece80f3000c72e804b00b6203c01e806d046a03dc788814d1c86058401f8e8b103e1e6440e80a51e1a02ac7118f15043e090c75c8ea503964cfc73a82e100f102ae07b8f11029a390c0b088230ef6207c415803d02aa3c2405580eb1bf6380a0aac5930b2211741ec414d901e1e5c0018e5d00b619f20a4c2471e2904f627185cc820f035407dc1951c0503de01f8e8b103a215402d84d50ae64c1201fc81f007a00fa055c80f104e000c72e804b00b616442c7887d046a01b47338f1480cf0fec78a40619d723bcc1818ea48093000c72e804b0b2a164c0cd818f1c0639d404880fd0ea900fe0018e5d009616542c981b5037e39d471180fd007d000e0dd80031e0a00f42ca85931d16489c72181d103a6071c7118f011cea0124067809701f65ce43ac878506d6392a001c0031d9e06ec0e98e8b07223c0201fc0970ea9000e2ca859100061024079803f1de602ac745815715ba3d7411a8f151d72018478881af110a1f0c11182e503723c02030c15700ce37bc030813d0b363c62055c003007e3bcc03380f702aa390c0558f1103d6041c11a82511cea052475240ab800600fc77980f70ae602ac03381551c86016c3da87952dae4ebc71181c31ce903de001803f1de60184788857301ed01860f5823504a23c540308ea4807f095401f40f789c203dc1aa813b80b6144a07bc85b01572084138405d8802110c0d74003837603dc00184e11d163c34788857707fa037478880ab1d15000e02e8e230092019c0aa8e43007206ec7458f0d01ee3c442bb80dd02763bcc02d943500063c5202ec1bb1d1604ec77981cf00b903de0dd8e8b02763bcc786840b1e2a056c06e806700b616542c9824907fe0564752825100422afc0758e231c06012401b942f011e05343aa80f70279056612480670076053408381551cea390c0a4c5e5059d018601d85910b1e01840a68e67106504ee0ac922f00cf052475c813b00cd00fe20480f3007d019e0338f1106720d562008f1486730b842ca859102923ae4111858f0f9a219c183c5e91e290b3e2ca858f059e0812138c1af1e2906de1fc84d5077d06be2c8858f049210042f4414986023bcc0338f1105c2016c2c8858f1e2a092420085e910ce200419292271c860b3caa88ea480d33d843fc406780d2052475c830100ce3bca0a4c069027708f478a4069a44e390c01c815b05c2016c2ca859102923ae402682230f861eb40348e8b027606bc71180cf0eba0fb4290856f00b65b5a0d7c069244e070c0d3406985c216542c881491d72088c3e2804d244e390c01c8593035e39d407d80690eb1052618083071de63c040a48e8b035e39d40ad85930b220e3476780ef049a21f405281b71e123c342e78e2282a70934029414d89ee3c24027805b00c20fd4a9e4149860e3c04180838f1de503fe06e80db1e1a3b3c12680a480cf092478a40618b26164427084f71e120fd41ed405d871e3c0202dc05b1d16050c72e81491c86053c07f405b80b606bc72e8141031e390a02dc05b1de605140dd8e5c80b739d40308e430282397407d805d00b616542c98067110a1d54034c097036e388a033cf1500d2019c09fc5910b1e17a2030c061027e066c701922f0a963b3c1388ea480c30184788814d028e054c7218e5d01ff03fc7794061837639740a28ef30282390c170805d00b616542c980611d72093c046818f0336102c2068e751c063c1478680fd012229ecac240618282390c02e805b00ce16542c9859104461f143e3878700c2388c0d88e7501fa1d64177c09105d3066c70140618282390c03082dd812e06ce0c78e7480c3018402e805b0b2a164caa987591e0203f40d98e74853f1504013429d8e7e38b442980071279076e19181db07390a1606e850e850313645ea422586da097c1a896c88313053c3bf4185830a06220b5c2e702d6226a08bc041022e01140e2c137022e14ec2998cbb1bb1045e0e28171022e04dc0208a330a6632ca0e2c0412bb604dc29d97b5059905b61508d4e82d71c2420c8724822f010409b816b022e05b45f682d9031905b62998136822f0d3c15a8041026e05ac2cf86bd0406045c4e8416b8b3e1af42158bff29da2b5c56982b5069e18ac12f811504f6045e3e988290fce05b48ef4115868a1da412f834f056a13142c78709053a0a7c1128a6d10060edc1d987e90fc604542e284bb0eea045c81d8fe506720ee41ac816b0ef61f1c0e2875a844b0a7c14e83450c560e34191945b022a20241db93fc82e31d4c16641378b3e148c0f78137191e2f4c35f862706ae0ad45a7836b02e104de5e985230432361c1b082030d7e04dc5a741ef86f2) (q (ReplayFast.packedGroup 6 0x42c401680ab20da02948299195028615cc08f84d52312030400a84ee81834654052905309c2138c06b918c815700b48ca90b1018215cc0ca87211ee6035405290530286077c0be81cb0f5e1de40558fba818342c4067856f005a465405290530286072c7dd81df0f5e1ec49738857032a3dcc086842b087e4624ac0890d231900b68588161005a15ec8c880c12312032c78f85a51f0a28da065c0a520a6050c02586d90dde465c16f806705090306016857b232242c42b780a520a603fc252405383963eea016cf1f01f603048c8802d02c2029482990b10286012c065852111ba101c8c4918d232e00f41248052819742c4060919101ba00b4052905309c24bac83681951ee610f408340c1805a058405290532162103429084e12c2e040483692eb0ace032a016cf1f0b4a058485885752322103407b808f22ce00b4876803b04820b440b0840d0a4213c48c684e1014a414c8588143032a41b4277879f0182465a016cf1f2c2e16dc01686c5279e3cca083c0a520a6050c0ef92eb09e641b40ca8f7281ff3c7c8cb824901f716948b340ed89ba4622067c0dd019e4642071c4d92039035e9a088bf23a2528479d408f81aa023c7b940cf81aa033c0658f731f76127c9e240cb81aa033c7b994e91f75030e0cd8f72814b06ec05240ab8856568a052d227038e069a04ed6bf000102661c68000811f033c7dd809d01ba36448c84083a162459c0a780390ed61e3c3ae879902b6414c07c811900f3414c8589167029e0c640934067a2ce09248cb4061807607f40c7819b20da3dcc07e805f0106443c0a988fa80bf033402ec1bf1f75016e0de81b1230a41b4176873d0f9224d2029c0dd07e2403a024c04904fa15146df40498a7214f46bf403f84a2014a015c61101450096206858916a5000e0018e5d0092390c07c80251e2201e4154879b000639740248e430f1e00941408f10804b0124012802b0359009601281bf1c4500962c98595000639740248e4301f20094025802b1c06023c3ac879b0f0a1d5401f8f0900be016c02e88a32a125d241e982e1068e085475c933f1d4a05241208ecf002e3bca02ec0031cba012472180f9004a012c015805d1c0500fe01f8f05074e558402f405d819a023c09d402b807e3c1402f93e90056017c01f932d1e09012601f8f0500be1024024816100ba380c22380ed2a9a008202ec05d007e3c14024805f1e2a0fd44128f0880bb017401280031cba012c02d80670f86018476780d70eda208478a805d027d01860248161007e3c1402f8409000639742c8801701e602947ae825100c1019e02e85910b1e2214183405d8092058402f8235014a02aa024cf1100ba0124701405d80f2017c01f8f0500063974ac9819b032a3c247458e7507e6044c033404980be00fc78280ad01323a940248253018501267798f1500f2009402d805d035e15cc44280491d15030e0af95dd020256540d44099807e3c1402f8409013208fc1208ecf1de603cc0c34099818615cc745818f013239d2061c07900b63c54200805d1de656a4012803f1e0a017c20480031cba012c02d92951292032c0c38ece813301e401280031cba012c2ca859301fa0244b29407989c2017c01f8f050006397427188ff1e11009601f8f0500be00e472180371c0601e407684470b22236c2048a15079e0094785407981da10240b08a150041017e02d85910b1e3c3403c8e8b0132017c81787b1105e3e7c78a40998186072c04c40c381323c340018e5d1c46030c72180f9029a023c70180031cba03e403c8e8b1c463c3401f8f0500b637bc81787ad10561e64a6984e101f6038c78440fb87e20552071d341117e560428091d108ea3cec22592690889030e03c8e8b1e1a016c0ca80c31c05026678680031cba39d407e80991c46025c0a6409980f23a2c0018e5d1cea3c3406e803f1e0a02640488e030aea4bac27080fb1e1a01e4745805b205e1eb441585930b220fc409783d88133000c72e80fd009616542c987590f5e01e47458f0d00b640ba03cc03f1e0a01e4788840b1e1a000c72e804b00b616542c9816501fe39d407e80991c0600dc06c80910eb21d543bb81071c46038c01082350ed60fc4ab895991e11041e0018e5d01fa053204cc0990336390a04cc03f1e0a01e4788840b0132553401c803f1e0a01e4788840b013208d407f81651e1a000c72e804b00b616442c7844b020e15fc5a980f7288e13c44bf9363293a412478a8ecf052e582a083c03f1e0a102c083800327da397207fc03f1e0a01e4788840b01fe041e2708e2681ff000c72e818f1c8603e401c804b0b2a164c451879b0eb20644701808f0362388a03cc0791d163c340838e430006397407f80fd036503fe78680791d16041c721813d1c4603fc0ab818f05de39d20abc0031cba012c2ca859305521e6c0ab8758827b3c3403c8e8b020e390c09e814d02af00dc174414d81a600fc78280031cba012c02d85950b261d6409d879b08b211740948f0909c24d0209ec10705ba390a083c03f1e0a000c72e804b007203e408384e109c603fc7848e232682034c22c813b011e025c70181911ce904ee2ca85932e49041e0018e5d07fa228c3d1885d0ae204ea03ccf0d01ba15dc03c8e4309b2000ca838e5c81ff00fc78280031cba138427180fbaa563c2203ccf0d0aee03741fe803f1e0a) (ReplayFast.packedGroup 6 0x9c20987071afe1b442c88b4d2d8a18c446488ce80ff15646c3407581d638f202ec049008a009c29e854d04f9012603a807900ea15ec03a875103ca155c65d855308a20174075807f011e25bc024408fa3f2486476888e880ff580c1b282d080bb01d428f851d0ea2155c0398f5d00ba25bc02486dd25c901e63a8857b0d0501d603c808f064e0ca403a807e8107460426c901280f3154c04184b10946023c024896f1e9623a2024ccbb008a154c2a6855900920a3403c853b15be304c5958cf712f2332a047c7510e01020e3a8870100ff1d440a5858c80f30a346688d1b18322cc44bc8d12809314e42a280491b1a371c5b08d3712f230ea035c14f0509019e02185ad03e656fa032c4050d05018e13182af274d0186153812080bf0d94525800e80bb1a84764405b853609aa029c66d0c1500b61c0802c80571824015403f806622c201ec6d30fd900e62d88210806b18dc226402f976631ac13b8b30805b06d49c6401598125ed2007c00f002a023c858401580ba00bc8ca80a520a600d4271918d09c2003c0328063002a40740a080d32322160c47f90092b6e462432f85bd0cfa524c8cb400f805e00b47fa802d005e465445e802d0ade003c01c803d231a10140179195014a414c00a901d0282012c07884b7085600d4270850b26820f8c8c483a10efa39a4010816300cd00f60179195014a414c2718035806a00e60179195002a038a007c0391f7600bc8ca80a520a6005480e8459007a11ac8c684e3001d00f6016802f232a005480e80a520a6142c28693ec807300b40df802f11a100b60179195002a407401684d9006b0294829801527da4072016c02f232a02948298015203a03e40a0804b09c2138c8c6803502361e4c01c954b2a4e00b48c84039814a414c00a901d01f2050401a811b0f2e2174017919500d6145201ac02f232a029482984e3231a138400a80d72d5900be0529053002a407407c81411e3a000c009856f005e42c40678035242e077c3d687af0f321e3c45195090232130c36082b3063651f43f182d70486465a01ac013005e42c4067856f014a414c00a901d028200e402584ad006a15ec8c8402f83ca004e0178013232202948298015203a03e40a0803d007e06c40c88fbb02ee3dca01fc013232242c406e802f014a414c00a901d01f200fa01ec02f002646440529053002a407407c803d2162037401fc575242d00f60178013232241b40529053002a407407c814102363b543c692ef0f4a06fc0e08fbb230a025c01e83751b6900f60698e4a805f005480e802f081603b2017c013232202948298015203a03e40a0802f16a61384094879f007e00f49cb403f814a414c00a901d028200e402580510002465c06f83ff071100f60529053002a40740a080390096459c115803f0002037c1229295006b0ffc8cb402f802646440529053002a407407c8141216240bc3d687af0f321e3c451811909c21cec03c4013805e00540d3801303824612009c40d01e2059401080a520a6005480e8141006a005c02a8a570a96000488790ed0026016c7dd4035814a414c00a901d22ce19a41158251013100be01784e1002a4074052905327da00d401e8f73088e03b201ec42b014a414c00a901d01f20504094879b25ce04340294035805e13840529053002a407407c814102521e7c3c48721081a00f47b9803500a500f603f94a4806b55dcba48459052a5ca4079913a805f06d420685210e76465c8b390b1011e005480e80a520a6012c124802f010646241fa8090805f459c00a901d014a414c02583fb0492020a00ac0150196029482980fd007a00bc02f9188805f00d48c8802f002a02948298061232a54ec048c8ff231901862c488dc80bf005401e80a520a603f401a9191005e018401a9191002a066c7b9843f01e200bc0ae80a520a6012c0a3953b07f213548c6840508d6008402f877c807b00d48c8802f002a00f4030c025232900f601e80911f7500f600a803d019a030a01ec097014a414c0a3879f0f3603f400a8035232203c40ae804b00c244ec8cb953721da09440108409080a46248c6803d074601b47e787590b7a039c8874061814a414c0a38015232e1004123875f018500d60488fbb01a603ec836809700c200bc00a80a520a615fc46e9189006a03047b9956727ba237a01ac01501223eec29180352672030a01ac01500c215fc0488fbb005e116422e856d231a070401a4091837e0052030c0c1232a0ff47b980d9087a11ec7fa80fb20da55c43c08847092e116405290530ef61e7407e802f2a7646349a09189089e1354013402f802a063c052905320da03f4030802f2312138400a819b1ee602448ca80a520a60aa43cd92e700be559a030c519002a063c836802f231200f427080a520a6012c78f819b1ee610fc2d280ab00be459c0309571028a43b43bd9319007e0914000402f802a03fc2bf8f1f002a03fc205815d140203dc51b802f2c2d03fe0608f73232a138400a80cb014a414c07e809105521e7c3c4801502ba06fc0e08fbb230a0334ba495530512443c89d80ef049a3cf42018409231a553c8c840fb831e0052065c18f20d903060cd801481570fe41f7919509e24632016c8ff2311005605290532162050c0169195015641b400a856f019e4bac0ef84e109c61ec48c688570b1a23fc0c09188802b))))) (q (q (q (ReplayFast.packedGroup 6 0xa843128643014a57d493f86cf06e2233c46690250b8a21cc3f896b507fe124406a835f291e024c2d38e250d1a097421e831f063a0bd40ca40d5815e029493f88cf10e6325c1b8922b006e350c5b7888f1fa6084c79d8ddc815f00dc32180d5014a49fc1b888cf245621ccb5a847b015e343409f888f1fa6084c6ee832f0db258bc2809624815f189415086cf06e24094321927f119e21ccb5a83ff11a6206446687f10b8a57d41af948f0126169c712839f0d1a098412e831f063a037417a876b25ce1ef405780f6827f00dc5b740d5806e03b4150862501aa0ac470e889d0ec2063c5b79287027d063e06a82b1006e064a06ac0370542190c393865f031e0dcc12d818d0ea615bc0cc8969022255041a893db155a2ac43e7889b107e3ecc1cd96b50482035415b4199806e063c0c9c0ed03264a1c65b4193832604fc45d91cb2ec1064e0769286831f00dc0768b6f1b92011c0378b5b0a762d1a09fc35f190e3c3a01bc0ed05421894321813f06da097c08882b12a820ea41a893db28ca0e7c1cd889b012a03540a796b50d8600dcb7380af13c639ea09fc13f01da4a1c0c781190542190c65597111136472cb758c950abe14d4650418f827e03b436196e709be04e4632413f81da190c052927f119e21ccb5a813f02321234655811f10a214e46d5413f8d860464b7384df19fe009c2af853319e903b6321834d033203b405295f52de62fcc1b18b9a81db06b41b1811905c2063c0c9834d05421894393818d0e361c6407681af027e26844d280470362325436696eb28d640948088763003e233c46683230642077424984872c1615dc915884d0eba1704a1d94d709d506c60c68719031e0d3415086430362388209fc2a1027e04040d8c31710f106be65583a903b233fa0d6c18f03320d3432187270cbe2ab45588365031a1d4c2b78113027249243668d9a831f06641b98b6f06e606261b6818e81b31a2434380930542189432187072492409446788d30b8a21cc44688192c0e26c4b5a809508620e6c1cf80d904860622049c2a10c4a190c3838e091c4a49fc3678371063e233c466934b0b8a21cc3f886890d1a169cb0396b505ea036448480931caa50620ccc71503260d3415087270cbe0d94389817b0332029415e837d031a1d4c0f286dd026617d4bbd88c30b8a581c05681a5244e048c76586f30b0d066632195f524fe0dc44a08945119e234c0898873103258cc2ba96b4832b1dac7b082788327096c12f804704b6096457995f52c0602920c7c363008d061e0c38a331971061e31281810ac2061c6a24181827a04ec0bb813b0c4a061c6a2818f08f606020c7c25f054218941ad8905015a09fc3e784bb2a862dc20c3c487030308cc5b8417782ee03ae12f954301d620220bbcb4f0a662d8a09ed29f0279057e3209433033104f61538001054204f20acc31904e904ee0aa813b19761cfc0238157852a042209dc73f06b604ea0aac73f065a055481c8a1882ab1cfc65d929f02aa342c29a85631b6d055665d873f02320a7415092a50001054e31c81492b024c720a6c2030b8a20fc023414b8a7208620a4c5d32aa249120a2c219191d050e26f8c6c827f0db4a2f413d852a2db208cc559023104ee1b1800e823347bcaed8119027601042a984de8277046429191ef0e9a1c540248539043207bc2a9812f0d9a131c09d818d191504ee1d48bcf1aee26a4403978e825f3814640412986da2a7a093c36d06e6011a08cc54d023228d465491ef186636ea090c76916c5046651a8119197647bc2a6874d0e420d34aed855309be09f41b683a91b6e2f7c1b495f719f1046665d854d0e9a0464652411b854e186c00041198256011a089c2a10c86233c469887310325ad4b358e18821b0db432193db0e5651941cf839b113610640cb814f0cca199c2f0846c820f1b3400f4101875203fe04f84de81f7080c8ef965504f103e6428821881ef081413c40f386da2032076cb9b013e1bf2075c34d0dc5039e964872c81c75cd410740d781ae46bc26e902681af136426a9020819f1ba42d040cd8c8a5ad2065c66b050d030e18b834d072a0e1a060c387213a0e2c1c8912081630a545a540ab85ce495433140a58156313405280b0815702ac65d8c4a816330fc0558049189502ae0558c4f01620b4c62640b18156313c2ac80a5187d02ae05880ab180e0ea404f8c16816302ac6038b89189a02c49f940ab8c86030461f80a5189a02ac150889b2e2228cc60b40c1971228d462691e9016322ec055d1cb2e9e0dcc58540a58a82309a04cc2670045025e20093b0812315b453188c6811f05840bf407f81e651ba03cc6ad079d01d609181aa80cb18dc2058f0680830104687405d87d6103a024c0490ea20114013805d12de23a4ac080650e02147c28e80791eba12cc03a406580ba0124022802700fe14f413e88e912de1b643a892d10aa601940488549259e021407792c10b1a023c37a80b0812323a44b7875125a2154c25984b1094601541f1974b075a165a032c05d12de093c3a888e90aa61a0c03284b3094601547bd407f9976154c0248d5d0ab2361c366805d12de084c3b18b4c80bb012465d805d00fe32ec2a9804900ba35746bf86d10b22011401387070c92024412b85491af209f4314841520022d32048ccbb009201746938cbb0aa6012402e8d5d008a) (q (ReplayFast.packedGroup 6 0x32cc08c80e517da32ec6eb81031b9a4a7c184813f81d62daa081c76916d503dea03935e81cb32ec07b855f10a2158c0728c9d17b6369c312848704662d5a072c17d01ca18f4210871d0ac603dcbad84cf0d4e47d42af88510ac2040c09f8bd3191e16a46c280eb169d04fe09f895d12b22e845ff80d506d62bea09fc507069a056466180cd113e227442687d11be6319c09f959d0292061c480804682b31b04283870b056a0d240ac815b0c4a08cc5bb415b827e56740a48625046658545b8825f019a515499141599bd204fcace814902872dec6f1413f8c7a11349a081492c4258541539156820705f4072863d0842158c07b975b099e1a9c8fa855f10a2158423d8487158e11346c28cc317fe067c9a085070e161b0415a83491bd20524b109615054e28ea07bc17d01ca18f421091f5069a5d6c26784d10982157c42885630ac234a46978c7f19762f0c12f870b1a9e05b436082b502b2189461080f708f62b1c2269703015a4d04011827f0fa658ec6a582292c9103de3128233168103962b1856101ca34a429f8cd281cb157c2b1811901ca357c29f855481cb157c42885630ac2046407280f71976040c29f830502862ed468789d128aa033207bc0e50ac6158465d8119020603dc086c6d902a503de07b883d10e6033468c88af1bd103de283884f1be614fc68a40e590a2158c5e98027191e32ec6c2824b169d03665cc81d917d1021e36e808b010e0c9c37f88790a41035612f83510e16191424382a12d6a189444e88a523ca1f44b40881926aa0cccb038413082e106c1cf82bb057229ec47840d38d665e1205fc15b0bd502661618099069502f62a1854101c9024e1b18715017a584404940bd8d865b9c42896b7160e052c57f40af80d20d341b18189008e026e15086250c86097c08882b107524f6ca3292352bee02542f1839b2eb20e7a026c0690e4e197c0c68093009a15bc3a9809b06c61b641b9974f119e21cc0c7409b831a1c9c32f856f0ea61c6c03488f706e602bc63383a9013502be0c687270cbe0d8c3a9409b80d20ac4afb81d9175d013604980690136013405780f7017d02be034818d11ee046438d8d0103b25eaa026c06901260d3404d818d06e602bc08c871b01b2013436480d504b60dcc32187070b8a21ccb6a962f1f525ad4208865d015a11ecb6d40af80d2024c1a6809b009a02bc05f404d86e6190c9248763119e01342e2834101a502be0c687270cbe1d4c049834d00d2035415086430d221b3405e80af02224f8c22f40bd80d2197c06a82a706e60a8405e40f78cbe06343938753069a035412d88f70542189416f8ac31a92034c8d8855b1b7e04341c140d381aa0dcc15086250c8649248129011116a233c2f185e1029e17144398fa91f5a5ad205fc06911ee02fc62895f517f102fe06a83730c861b6406980bf0cba58bc467927d1efe492a05fc0d5017d034e1f080bf983e57d45e0409b81260d3403483730b1e0a8432187070136036205ec1391a5a089c5ec821104060df486a40af98fa153c64d409b84b617144848fa8812701a406a88f70cbe024c08c80bf013602bc05e80d307c2310cafa8be681a73074afa8bba817b01a405f809b015e386432186c305425c4407b88cf0b8a57ccb738baf119e1714af9865f0c865ad41f082c0815f046436180bd015e0dcc09f80d311a504fe321927d1862492a069c0d506e61f643b395f3111e084c79d8bba817b046436188f706e6190c2118acd119e232c46987630b8a479440c804d02de319c05796e710a2137c0d08dac815f0a8432197110325026e03480bf1c32178c32196b501aa096c47b83730e0e0b8409f80f7119e02bc2e2922b2daa223ca1d80d3013606540ff80bd0445065636181e303275b9c26f40af8c8623dc1b982a1119e232c46985c52456479440c829102de02ba0c7c64301aa0dcc15088cf1196234c2e2922b2c5e479440c95f3052219740b78b92827f1b741b980f7119e58bc300897e81ef0dccba740bf86e60e5a049c06901aa23dc1b986250c8603dc04980bf2d12226c8e5876f24fa10ec4478c51183e1b34109926d186902fe03480d501ee024c0c687270cbe1d4c1b982a10c4a02fc81286cf0d9a307c2a78c34817f01a406a80f701260634393865f0ea615bc03480d506e6190c05f88cf24fa10ec60f86cd0ace30d205fc25b0c861c1c91596d52876034c04d80bf0f16211c21787fe81ef0634393865f0ea615bc06a825b06e60a8432182b12a820ea41a893db0bc2226c7d9839b1fba5ad206ac3730c4a03541cb968881ab0dcc38380d501b3233cba740d584b648acb71845b2875024e04986dd00d223dc1b9864318fa352409c8d2d0d9a4924467962f0c2248da049c65f031a1c9c3a9854f012502be09c8c668127197c153806911ee0a8405786e7012502be109820b0ec6469c1104093a50e319a034c62501da00dc05783a900d232dc5b7837304b6024c64b8d4301aa37748ea841500de36e206acf3b07c2084c17d8d9a812700dc07680af075201a465b8b6f04b60dcc31286430e0e227444d91cb24961a3c03791d3082a36e2034c093015e0ea4076806906e64a1c023406986be024c17080af00d21a1c059406986be0a84312864303f249249a588cf11a603642e2887310320974b5a839b073e10f40cb814f064a01a413c4093815e) (ReplayFast.packedGroup 6 0x27415a80fb01fe038c07586c30db61c7c3a5800d040e010455281291a1103ae15a835b0dc21d04445836728b61b0c45c813a81c70ad436084c501c634445528d1901d604ea071c25f06b60a8431280e305a604040fe827b0f9e12ecbc7967482030a84312825f0202491401b41019a2a079c2b38cd281ff03ec04e86c1023213143848d0101fe33fc65d8d032ea60a8408c86250b22097c15a835b112a09ec18b87d305c622ac3658d0681ff04644eb89db0d8603ec04e825f056a1b041ad803d0aaa167c3158203068a045444a8aa7062e340c43c871e81f7027408c80fb106e04346818cff2bee12d41b681c481f703ec41b8155021a343c01b8d0a81f720dc075c769165e038e16995f706da045a06cc04d008d027608c853318c500f665d803d013a036429a803d013a038c07d80eb01b20104361803d013a038c07d80eb01b228ccb7380ff022e061a060c58f018103fe0a18cc281d70364363810101d65b9c07f85331b0903fe002853302ee0512075c0ff020203642708005060a03ac6368533043103ae18480eb166504062cf813c81ff14d406c40fb807a027406c85330a6a1b0c39f91c3057d038e01e809d01b214cc01e809d01b20c2c04e947b17a600f404e853301b3001406c80e301d251ec5f140e9800a28cc935873f1b76048465440e381d2001439f80e319f903a665d8005023503662cf80d901d203b407d8cbb027903ee39f800519fa1d2c1898dc481db1b1c2cf80052dce470c39f874b03023712074c0e9000a1cfc5f140e9800a32ec0c68bde81b358440028ca90e7e01f408d40af8d8e00148e196110e7e32a204ec03d000a027436380af01b203b4b7391c32c2232ec0748ca481db0364002827d09c214fc26f40d98d8e0364b7391c32c2232ec2998c8b01d35bac4678179008d0366270853509bd02be01e80af0a661b341b6872d11964794270978f197604045e740af800a09f401e800509b6036465d8bde813b00f404e84e11466137c00280ec813b02bc01e80e9013903b629a80e2813b1b0c27080050e2a2e5c29a84df2dce32ec04e8b9c81d31b0c057803d09c203b429a84df2dce32ec1a680fa8157121c2328463015603a207dc0fb0c86194457b40fb86da1b3439688cb23ca498c26393d50e0e233410b88ab01f60cdc07f85272d0103fe312935a81f717f419840ed8d86138400280fb0e96470c07640fb81b200145ef40ed89be038e29f827c81b31b341b6872d11a6206446591e5119a213446788730b8a001413e8507098613a40b740af8d9a02bc1b6872d11964794bc740af807a02bc06c80050a6a09f206cc03d09c2137c31e80af146632ec4bf8c8b069a1894b7588cf10e6011c11b8ca2815f138426d853f09be14cc31e80050e2a28cc65d897f194a027602680ae807b138400281190d86047c072803d010e02743a588ed0e3e470c1a6833f01f603646d58369193d03662708119023e039401e8087013a1b0c3a591c30a720cfa04ec4e1013a03ec26f863d01b10276270800502321c5404e833f0a7236bc0268b58813b046436196e714660d347cd8cab195e5bac0a688ce810f001408c8db3022e373201ec0e50232047c36186391976027443b80d9007a5b9c519964b010e375c09f8cb2810f0d3408c811f09c200143868f9b01da1b74043820f2692082450784fa81b3138408c8bed01f6137c51980d8807b046408f8cbb0c721b0c2708005067e583c08684d301c6040c07f8cb30b1600f207fc005023214e407f8613193d040e00281191b5e052c657403d823203fc6e98b6b188e0d6c01e40ff800a046429c8f2681f7001408c853917b9038e1a786c109c2046400296f10e160ad47cd8dd304be164436887b901c6375a076c11919662e6465795f51809027608c8cbb054e0272072c1190969038e2e280c3aea626c2060c6d50d7e5cf2027c04f009613b200fc3870182030c1c78399225d0016076863d0abe039400280e3003e158442886250542076463882e71136472cbb0804681db007c08c855f0aaa00140728851197614fc09740e390a2038c00f8cbb1931038e002836d003e32ec2b0855f17ae2ad4695401f800a138407180ed01fe001436680ed2522233c4398c97003d03b600f84e1000a03b426f822501c503b6071801f1976001499e88cb23ca03b4bc78bce81db001400f933d119a2134467922b2eb61a9c36196e7069a038c42886cd01ca32ec39387070232141c6f9818b1b9e0f440a4825f0f7e27cc8418bf115ee0a3c23096e281c7007c42880050d9a03942708cbb01c64cf446788cd0b8a213407684df2eb6322c5ce86a70a0e37cc0c58c6707a2052465a95f3008d03b60728cbb01c6214429f8c8a81c7001407286cd2522233c439801f090e033200fc8510d8600143668cbb0ac2040c93596e7069a05645c98c7b05421894948801f119e11ec98d85c5158e03ec05680e301d9056636181032dce0d3431e84e1197600142b0815903b23e6c5df4159997600142b081588207138400284df10a232ec0728561020614fc0acc1011a49040e29f8c6e81cb157c08c8cbb01ca00142b08103020234f2081c11906da04045f491e71b25039608c86c30abe21440028561192632bc366862505421ca400f88cf08f6299c2e28ac72dce02b41a68fa9008d001608c80e510a2001407288510232))) (q (ReplayFast.packedGroup 6 0x81e0028f30840b001482a41ff800a41ca0fcc00526c507be002972c83d70014b8541e3800a5aba0ecc0050ef1073e00293c08397001499b41c5800a4c0a0e1c005265106f6002930e837300143a941b7800a372a0dac005122d06ce0028a768363001453941af800a37920d6c005123506ae0028a448343001461d4199800a30d20cac00516c1064e0028b74831f001457c4189800a2d520c3c005178106060028dd482f300146d84177800a2a5a0b6c0051525057e0028c9a82bb00144d9415b800a26ba0acc005194d05560028d8c82a700146df414d800a2ff20a5c0051b0d05260028b4c828f00146224145800a2faa0a1c0051ba105060028dd8827f0014587413d800a307a09dc00518b104de0028cb0825f00146ca4129800a3412091c0051a7d04860028b68823300146a44115800a2cfa087c00516f904360028da8820700146f54101800a369207fc00518a903f60028de081f700146a640f9800a2de2079c0051aa103b60028d1a81d700146f640e9800a3302072c0051a6d038e0028dc681bf00146e140d9800a379a06bc00506c9033e0028b8c8197001460040c9800a2f62061c00517c102de0028bf8815f001468b40a9800a2cc2050c00519f5027e0028c18813b00145d9409b800a31aa049c0051a25023e0028db8811b00145b74089800a30b2043c0051af1020e0028d8280fb00146bf4077800a357203ac00517a101b60028c8c80c30014693405d800a2902025c00506ca002201fc0db01ae091c7ed400b80660b0c0ce834b084e10a416280228013158c00286f30dda1c4434c80090ea605f42c281a680131bdc3a287510012157c2e3817e8013001401f800b0dee157c37987450ea2018471995e914960ca417087110dda06ec0e082eb00ba1954ad7800900962b6c03690191daa414202ec0050de61bb4388800b065205f417580611c6600fc0e081bf037657a45258561064e02342af8e8f00ba133c298405d87d638cc37b87450ea257a474782e10cbe1bb429886b1062a21240218fe900ba10ac025806d1f12464c80c9137231e41447dc918b0282091c744406d8ae2413c72490168097047cb538082807f1bdc2af87450ea205fa005c061001619c40c18e8f007d00a682e85c28017018438886ed0de6002c2c3810f284e00a402881a6805313447478530801700140368a4b284e01843a2865f0e221bb437986f7070a19dc8bf918323020ff4338912f01be091c01482c70c2a1684267800b209a012c0a3807509fa16b41e48239015245ea03ac65f0cb21954bc992c1221a45f42e088db20b500a68c1917f284e12e4018802900ea196432a80c926c20f947db910d019645f422e8ede80eb13f42d680b7291a3aaa036c0610ce238ca030c17d00de19b4339806100ea01dc04386f30dda1c442af800b09fe19e43a286f700fa1344267808903e607dc17f83b5070a19dc8bd918323024134886906b22fa170407e806c8113008c11c80a1070a19dc755407d8ea2018403b84b90ac201f2043c00500de292a03ed75b096d01de2af806100aa03c43a887450dee05fa03ac0610ea21d1437986f7084a10842138429096e03c425c8077019e05fa030c711284e01d430c805300c101d604484a902fa14c438884d1024618340d540618e220224213842900ee1854268852f00e9017e0ae808e808348ac1098a5a807b001402f4037800a1d4c0304005807a010401b807d010e097c385800502321c546af811f04fa07bc09b8bd30d8e1b6c65d813d1b0a1894150809302ee5b9a049c00504fa046408f802702a610540af8d80810f00140a2407d808200f400282190ad23204361873f0dae0b4c6ad807d118e355c1b38a9f178900de0208037010e001413e80932566234c9568cbb2ec5024ebc78cbb179d021e00282191976322a01bc041010e024c01b80f9172900de04e835106da026c01b409d84be190c1a895410f9e030a049c64306b6024c12f954106da57dc3e780c300d1024e07c8093253e02bc18440938e2a0362043c0410232047a020c0410d86027451996e7010e024c04f80af808e0d3438a825b009a0834bb04093808202743a580871466024c05780e3196a011caf996cb2ec1038e3a580e32f1e4acc46980050ed219449568db681c7001408c8b5f0a662d9a057c09d0e96001408c80e28127010404e874b010e28cc39f8005023202bc04980e397d214cc5ef40af800a04645058cae81270464bc7836d01e64acc6e788d3149218fc94240878e961cfc002811910fe1cfc36196e7146604640498087196604fc5f640938e7e00142998092813b49ac020409397c603a407680ae808332ec0498041013a038c002841e81c70104049809d007a038c29f800502321554630856504be0d4467e872f0c86550404d87cf018633d2071c04101260274002853f139e274c6308ccb01aa0b4c397409d800a04646798c9f1b5e0ea425a8db2812701044768093000a1cfc08d4093808223b4b5b8005013a024c67c8c132bea2ea2049c0412d6e23b404e80050232024c6d78c372bea2f72049c0412d6e23b404e8005012630e45ef835316bd024e32182a12e22226c8e5927f0125027600281191b6614fc67e40418082046416440418a6604645d5803d02321554020853311da340c0728d072bea04e460a40418d8200f408c8555098a) (q (ReplayFast.packedGroup 6 0x84393854d03720a9c0094021807e1504010855900e201cc058854d007e0d7c35c87171176472c2ab80c1010634d46c58a8102723292060c03f0a764cf469a40b18c5e00fa041c53b007d01ce2ac807280e3153401f853b00e101ce16c82cc80e300fc35c8dc5187200fc36783712d5619445af4021807e14ec6d785451a0601c41b380731b261ae401f85630ac2375c366835f004101ce01f855d2892375c657809917d101c601f853b1b5e1514681842100e232bcb6c88bb239601cc6eb80830abe364a041d33d0ac234f2039c03f0a76158c6d7407183060672007c6c527f2586430095ae80030004007403f807e0604038807301bd00fe2a9803e80e3157c01fc071007e15ac075403f8106037c05880e9007e05a4080836d10164d52058c17b007d01c601f8169020203ec03880eb01621a8c06f40b18162060c01f407180e203fc00380b181f600fc0b4810101d2020c06f841929222194959814d2a8603e2041c17d007f00fc07580830ab20602041c07301be00fc2b180ea80e714cc041403f807e1c9c2b78036807f06042ab80f901f601cc074803f0c9e04043669249119e48ac39381cb255e02ec01b856f04c61b3492488cb23ca5bfc34a876306a2234c40c88cd109a3ecc07384e703be08ec3fd826e80e7193c08086cd007e492446680730e0e01c407f837d057a0b0c15381cb1dae1b749e48315029a020c11c922709861b0486a8e1f1ff501ce10981010d9a1d8c07c4071820201c403980eb070215ac07d82e102f60b0c0a682b3063203e415381cb1ece0dbc89180d92f2658da039c727006e040436a807301be03e41bd86512492233c915870705c21d8c7e9821301b2155c07d84192dc603f49a8961f2682180498e40738a9a1c9c01b407180e203ac08086d501d20ddc39688cb23ca3f92038c5590ac608640c040558d9a066200bc523043100360ca853302910006107834d068600348b783952172064400095bf2bf100361a680010686095410493ad2bf10006000800d04e63dda006c055069a351c85c800d233e058c000819b0322407c83784d9275e1e3497781bf03763ef400b80d11c960b84abe85f680ab05d48b74051898e0302025c09d018614d40a2402d83120434064835303310086b7a9482802f415c76a901e801b0794006401381620002006c02d004a1bdc006801303821bdc2b4802d001a138420680f100aa059401086ef0dea094c00b92d125160bacaaa804b099658247f3404b85fe061406d402d8dee00b4006851900a21a0c009c0130ad20d7c01b402d809603bc01680730dee07040b291eb283601c404d80f51a06341c6e4812881eb0ab410b902901e901c60bd832b2c0600cc03840ef8dee0594a0d8b53081603bc009820f250e0caa077c19f1c7901ce37b868301de4e74039404b8dee0594a0d8b530656012c0cf92870079012e20587332c0600f201fc37301f100b637b803f005a00f201fc6f70dde38dc0e08563118e07ec0cf9417009600fa06dc20f070a19dc826901322f613749f6409782a2036c123809683db18bc1af828b1f8e1a3447987ce82d718940b5410986be5dea070d1eb021100ae389960301c200aa0e4c6c503cd04d61bf88c7000d04ce0ff853d0a862f72092c5410a6e09f2057c371027204fa055d0152ec1028e98e934126a102662f988cb06ae17e495491e280e301c4025c11b054e02bc00040198bfa02aa003c22504560dfc15e85590e1e1cd4117800702f60d2c2b48563026a02640dd81330c12489c0d280190a4255548f5840b1ffa028a00cc1d10376489c153804b060218541d5820b0032137426c914a80970a9c3f291292c0a398a003c17b045e08ac1bf82bd0ab24e2c005834b03da0964913811f024a0a9c2b4856b0376069410c800714760724312968d03f214dc02583c300c108be1bf81cb0ab25afc0bd800b0a6e186a058c2a1016108ae09c82f70ab2089438782bd0c2a002439a837f0dae15acb0186090c32099479495af26820ebcace844d03b108960bd937e84434d341af8295222d026e04d80270a8214ec631854d18c10846299802683cf1bfc00486f882e705cc5f1417f8d8a242a0b9c17f118617140b981711fbe046a0bfd1e901c505ce5b180e30c5e0d7414a95f304b636ec574827a8213506c15240af8a6e5afa038c1cb0211012e68e81e71ab100fe0c080df0a6a02ba014c5630abe05fa004c04b02e601c40e08009009605cc038837d097205f496784c909a20bf437986ed0e221a6437b82cb284e0cf41b384c10ac60cb41a68523062e15840d292c10a5602b4a748ebb0a9a06e4474861726c23b0411084fd0b5a1814a468feb20fe00a410882250ca22a2408f803f1c4108965448bed27263732108c225045222ec8e588b704222daa110c37d06ce158c31f8221044a08a446088bb2396108c57d8b77044e2c42114d1e915d6150457842278e0a4daa112c149032604fc0c7810f0d820acc552422186fa158c1128221052a22d451d8140844b2a2457797cc82e7012c38880090c2a0cec017c17d001500a67b282cb20fa1d743cc87a502e600a48154005800a00ba00ac0050029088e002933082e300140b84221800a3e2a10fc005288108660028660842f00144024215800a16d2108c0051231083e0028a4a841b00149df4081800a0202105c0052091) (ReplayFast.packedGroup 6 0x264001809f004201940b14021813e0a6c323800306be18840b180a104020dac0108027037e1f74409889d032e00ec148839f00d61992050c0030339027e04c856f06be1884093809f2f16154c2ab8993132231c408996ea813f372404e405b8c861884b44805b11361a1cb6f409d8016011a04cc0b100070d7c003856b0132000c2ac8bbb18ea40cc15a88bb0976239459b40038132001c049835f0006027445d84bb0ab22f7464f82b511ca2d6204ed40b0ab22f72001c099000604242ac8aee80071064322800706be188438288c301ae000c446825f04b6011a04cc1250127158c2a680b0804f191c310829914c21332002c027012604a400280ed0ac608440504093804e00142ac80ec804f00140498027013215046834099812600142a697c28127158c2ac81d8800b024c04e88cb0ec20264037834d000a4ea4013409983b20264024409d81265d8400540998126026404dc3730015026601381930009024e04981d70126012404d8027000a188432186cd1dc5024e04d836d000a026c04c829f1755001604e809f10d6233c91580a9000a027404f86cf1fa61d8c1098092800b0014393803681570d6c055409d813a074414681df01360af41be80a90dba145a0efc1d1051a027426d802683a3027409c809b03d202a2002c1d101360d442a9828d0d9a00120e8c553051a1b340e8809f057a0df494380a9069a1d8c10996b32791075e2a9828c83a30b84024809d2bea027a049c0e7012501661ad8058839755cc53e41c1acde0c420dfc29503d906e62a1826c81ef022403a81492f2238ec10980f700f906d6043806d135201d20d6c5c51f8d067e0de802d028e05e402881b6817f02fc0eb419d82d6323a0c9c6b903230d7c059418fadc24fea0c4c1590a6601b20c2c21301cd060606183190341004e83480128163197c05840078cbe001a01bc65f006d00d601a801282eb0aac00941719ebe004a095c65f0255046e32f811a81230244009403f807e004a024c0490025019e033801282d7197c11141638cbe0b320abc5b300250116022801282a33f8c009414d8c1e004a09fd715002504d6a968012825b04b4009413383e2004a08cc7310025045628d801280a7014c0094017802e004a080c91f002503fe73e80128087010c00940fd91d2004a07dd737002503e60fa801281ef1b9400940f58b3a004a078d46d002503be83c801281d74cec00940e9918e004a073c96f0025037e32f81b881b71d1400940d98cb2004a068c637002503063198012815f19e4009408d8942004a040c683002501a608f853b16b1002e0bd8069011a0df4024800b0101025e0e88f28811b00341af806920d20234006835f00d218bc060800d01a2025c06c862f02f647a446088bb0fe2472c057836706e214dc0058b0681b32bc458496bb23b647a204bc0d1001a0d7c0349069012e023657d8b110d7647a446087e7279607f4021808c812f0034317835f00d2025c060d02d15c6030457a896f267e010ca4d8f0f1176472c43540c18182432a04bc097001a18bc0bd806923d2230445d87f1239602bc1b3839106e20b0c06c896f25462c3206cd33f24324894021824f014a080c86840af801a1aec03490cb015e2c2470b8b64815f003403492830a6e03642b080af1c2e2cea06ccb071c2e2d7204bc06920d20e3c04b800d045222ec8e580d90ac2020206cc86b015f4a0c580409795f60c64588408d96e2080c57d400d80d20034834810e801b0344090800d015e06240c7835b0d9a06d40d680690cbe00bc00e856106ce04fc08a81eb0e5a0acc18c889325fe233c46688810fce1fc442688032f220234109804312de07f40c981ef279622cc04b868b09c903460248068815f01a409c8569027e043c0c780af09c2154c090814901a20654264975b0a7e02a2068c31906b60acc367853310d623343f387f110060bcc04693ed13c101a6009800700d206342a981b880d3001c068806902e2019416640d1800e043c03481890026189415096eb119e063c2e295f506b604fcb0182590c1209ec99181fd27f20232034c0130c420d7c0688aed0542502cafa88c3160a1714b0182590c1209ec99181fd27f201a2068c35f0026188432186cd0fd61aec060c6b915d502c600981b90319001e2b1855901020a9c009829b000d01661af80c2800f02c42b1856b0026055c3a380070c8e0304068848700b61aec35c805881a3034429b8bb881a3096c1af86470d763d54af395830c3a029424681fd27f63032060c1311eb502c60ab83810ac615ac3a386d7002604d405881e3028a051c12d83191fae0dbc9af80c1028502c600980b1090e08140c3836f04b60c641ad8fd726be0464060c8170cb658ba058c0130c8e02c409e81872d6a0c641ad80f68163004c05884b9284e12f489f8ee106de03040d040b181620344299808881a30dbc76b80c184b605aa058c1a1207a030a014c54d0051020e4ec813680e70d7c35540658e8e3f5202dc35f18b5012e099804a807f1034032402186d6016a00ac7470029005e31b86028027004c0108d250aae005a009c01300422d2a009c0130832005c010865300e6356c01f8021010615646c240838d9a18bc1b996ab0d12400a039c553002d01c629b811e802f01c400b801280e3008408f40138026008413e4013802600842b18d848027)))) (q (q (ReplayFast.packedGroup 6 0x13e015804f16d6001c5fb809c809f00642af802b000e1c1400c804f2d4e016c6598d9717da0ad4aa188070462047a02dc6cb0c9a0142027c02b0c9a013c5f686cb06e6014657796aa809f00ac32686bb009e365c36584a6809f047c36886bb0c9a1c142618efb009e0dcc35d96aa809f00ac00e8c46809b00fc37d40078056050409083730032001c09b804d028649bc4698819119e48ac36582950ec63f4c1098147057a1b740f1839b062e0df4186404d805605041b986510006039c109825b052a1d8c52d86cf0d9a1f740a3812f0fa20af40f1814505aa4c8c0db401980320134003c02b02820cb40038144809b00ac02d8f388033020c015804d03c604e404e8295003205040a281470ca24bfa00cc02b009a000c0f18139013a00645f69271188d0066317829504b619440138019008607f47e3861d28ae1f3a00cc01917ca1b3c30e80a504062e1a026c04f009a0d44028805b9b4201a2028c12f02421b3413b8144809f000c026809d0ca2009c0f1804f02f2362431786cd15de4d2a027c09d052a096c0268131025e04dc0a286cd00265b143b188cf0426171491580e72646050c0db8fd300861b140a3890b2c06099411c404d80563ce40a040498a6601d2015c569005500fe37b801f800600fc040814d003e00d400293ad1c7900fe0018167081a0124290401f8dde000c0b3840b0a4201140ba968a800315bc00f803f0002007c0158384807f000c37b803f0e75007e0378012800300ac0268001083a15bc2b64001800615bc015803b00be05940d3820f0cee000c8548575003e00040578f50809b15bc0158003084200ec02f816502fa069a01dd41b0a4204b42058034805715ac00185590ac6024406d803c804b0a540874013800600ec00a801301f60762009c6f10dd6004c00a800301d200ec06c8713283647ac07085b7020200ac0f08b53004a21f453a811480571bc4375817b0e26069c0d293c5005602fa009c0030076036438980150042001400980eb0086506c83d80388043000c07081008027000c00a800b06fa004c010842b00060df400a801306ce012c29a80588097013402780a50406012a027c0050096002c18c8203009e14d4047404f8d760882026c005001618c40d6804d0a6a05ca026c8cf26f100ee00a8003012100de0018043018203640b8807f02a100860108be50c5e078c01d87c1006d00ee0de81731b9a311c6cb805117d900deb5d96c28043067c0a240198c5e2f949a5401580060122003c137041a0ad405381208007001c0c680df03ca01ac2a9854d003205ac01b80030542005417086dd00760084389817b06fa0af4b01809d004e503c84690630c12013489f80dd2a6a4c7424c90410216134a01dc6250542190c1b6954102220d4412f83a91022226c9eb839b073e5ad404a814f01ba4ffa010c007003206340b586430006037c2a98063006e009c0104015800e063406f81e50aa600640b580370006019446788cd1196234c2e28873109a479440c855700e2130c366804f02de00ec00a80208077234c40c88cf10e6171446591e502de190cb5a805b09020014039834d0b4e00ea039c17b0c4a0a840d4809d015a013412d818e80e30664afa80c880cb190c93f806480d7001c0c6858101bd019692b819880c7495c0af405d8a72001201bc003000e15bc01b40078032000c003856300ba05642ac8533026d017600180070ac615640e1856b00ba048c0b6817702f2083432284190542189412f812106d65a0403187dd1026227405d807b073e0e6c0669467047a053c242405d8032000c2b1805d0032000c2b1856b06d6019429980e480cb14cc0d881b301a90176299819480b7061cafa813c804305740ad820f02250066001807500ba0084030864500ca01dc02d811f00d601b4385834f056a00640a5856303f609f420c80710da201f40a4954304c6110440496d5062e3c2c043407180c201d402e806500ee016c08f806d0032052c2b1827d0832073c0fd814900ea01b415a834f090e191402e829b2a8611047f087d71012201c18b814f03ba48ac41e8873036a3c2c03d84630bde01f410d953880330ad41a784870c8a1b3499e8335014e0db446788cb11a6572c41e887323ca20640838a2703b60a8c00c406b8006008402d80070161016e03a80610ab2052c03280770c8a495c2b781ab00ba016a032c06500da001c0a581392bea0222032c00f0ad2052a010c5570041016e1ad803b804e044a010c56b0161003e0f481488007016c001809302e6045c0328d7b17a6003c010841906be00ecbbd88bb10be230c43985c50a7a001431d806b02d22d3c1af86210bb65a24647847b06fa3f640e6406b8c4201ac09c8c8f03aa2d3a035d4911abd0196001805b02d60632007c00300b6024c0b9853b0126000c02d817300e20d7c01d977b11821f9c02d800317a630bc9e581fd012605cc08b8d7b001e360411393ab0aa6357a02dc35f0076009c059403b80061ae435d803b172a37245e9403b865a008401d84190d761ae43448687000618845e99003013900ee35c809304f90086001803b01be024c010811a8077024c001802102e6155c0138bb90d760642013c09b024d008604c8021001604ac013856f0a7a0a6c1b9805b06be188465180730166053c34387b707fe4092013c099000605ac2ab8d288043) (q (ReplayFast.packedGroup 5 0x29f2012c00301d6007e267963514f9006626784d1269e015c08e81a48023001c0128541002200941af829504b600bc00180250d7618740fe820300860062006c003006e157c0be800d000e02f400f91f0806f0034013c125000d0036006803f03b10036001803f001a03ec034400d801a141436d932509c2159c01b8027007e011a01bc1390079003601b800d007e001c2b381550a6601da01bc003001a009c01f800700d21b6c01b8133008f011c01280070a6601d40308089010e4a0c32783190566421435f88cd27da1f9c10182da808f000c01280c301ca06040d092830d9e0acc46687f105e2084c07381531c76065201bc1390312009401b85330083003c03a4037804a004e06181e90329003601f84e100d20034002800301f5003601f8025000e1b3401385350e5a2334426800d24f609f2006c03f000e009429a80c3001a056426d827c801b00fc0038025004e14d406186cd0e5a233c915842b09c201a40bd800d0026016483a80370ca2467c05592af020a012a01fc0030ac2001c012855f007e0304020801f01465d6c0228214807f00f42af801f00065d6c002800d02fa0094298801d0c0e104402a80f1038a00fa00fcaa3003e3afa020c6dd0d8a013434b403f8c62400a013c027004b000c0238043007e018c02f8025267e096c07380511fae0102027c045000d011e0358041007e018c15983190faa017a01fc065008e00fc2a68006807f00fc022c53f000900fe00180470dba0114003855f2eb6158402d869f0d62013c283805d01fa0144069821303ce00fc972405d80061584bad842101a23332023c06f000e000c023804500b901be299804680ab1b3c02a402b804e01ba012c02b0049012e015804a805b00ac016406f8056087a035c02b035d01a6015856c80cb00ac0a54063805604ea02fc02b021d016e015810c80a300ac081404f805603ca023c02b01c5010601580ca805f00ac5e94019805635ea008c02b169d001e0018007009e011c008801906e6194402f8687008100660158019008e0144017806300b500be1b3802e80b700ac0038003009e011c008862f06be039c1098a5b0fba1d843e88fc703fa010c77b40518056000c00c8007008e013c00896a700a2016c031c6530ac2350202dc02b000600640038047009e0044b538051196629843ee818514b5014638286511b42096c028800500be1a1c34786cd269a10d402d405f830a1d8a028c17d288e324c08f86cd121d00460158dd3002236846334011802200ac6e983730ca20142008c02b1ba61b3c0088c4080834d34461804101cd016e63a855b1925011e0158019000e002c0238c2916d5) (ReplayFast.packedGroup 4 0x14000800b0ca20404149871301ea099412c841d011a001c90c80e7159a1d9446788cd24562134013802b005a0a3c05c813f07a2062c00c400580d200060018011001a00240008017000a006c196801d26ae158404e84cf039619fc9bc80fd119608543b0801f23d22f145e68b82803f47a45db401b8006005c00284212eb6006c01d816502c205f4103401b801a002453e40178372000403b801700220004020806c802f004400080170016006603a83530111005e00580110dba0af41be851700e900060018007001a002400086dd02fa005c075804500061c4400680d1084247c408c801b0d62133c26884ff004607dc9724017800605f400680010dba002400b91f10d3e1ac4267802f02ae010c42492e4802f0034004801f0006003400480010dba005c00c80430392506c9a44019ad1659ba00bc0032b0203f400680090e2201e424c808b079a00c411692e480030064107800d001200dc2678017005e001c06b80450006108409a800115b6066c0144019800e00340048037099e005c01780450006060c3888421026a00d40198052802f000c01b86a70d3e003400487110022001c0758043004a07240fe8421078a0004a0d85b716a60d3400c81f301ae00e40ab80170c7e02b40058765119e171414a8278806f5d6c027402fac42))) (q (ReplayFast.packedGroup 3 0x600081d9000201a400180210202001400480c7018a4b3c152869b0116094407a8269008600c41e580fe8013000c0048101083a0234068813f001a039c239400d8006034499f96a500861404a4b400980060034010841d0202023400280d10dba035c004813f002e0064b3782f9259e556ca4b40198006040400c92270376071c0d180b5259e5a949e440198006107408080d1061e0c543798327259e5544141808505fe525a00bc00303a603bc0e0817f1216140407c4009818a5dac96781c12cde1aba002c00301a21c4c00280d9011a03d420e826500121b7415e837d00ce113428080fd012e11e2004c0030022) (q (ReplayFast.packedGroup 2 0x2401380030002003400881390016001c06786cf000a1d8a003c003000e0044000800d0012002c09c835303425d8446687f10a6603da006c00d000e004c0248013001a005c003800f0021004e0088009001a004c00b400f8a66003a00bc007001a00240c4400d804e00262af8000800b084c10e80e7016d) (ReplayFast.packedGroup 0 0x2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38603 : (runProg 6 (evenMask 217) (s38603,get4 s38603 0) p38603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h46 h64 h78 h79 h86 h87 h90 h96 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,Z7113,(R u1 Z4 1)⟩,⟨Z879,(R Z4514 u106 106),Z879,Z879⟩,⟨(R u4 Z1838 4),(R Z5417 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z5986,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3789,Z7417,(R u68 Z168 68)⟩,⟨(R u22 Z1101 22),Z4651,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2033,(R Z5542 u106 106),Z2033,Z2033⟩,⟨Z2909,(R Z6286 u116 116),Z2909,Z2909⟩⟩,⟨⟨(R u65 Z418 65),(R Z4222 u87 87),(R Z7576 u116 116),(R u65 Z418 65)⟩,⟨Z1375,(R Z5211 u87 87),Z1375,Z1375⟩,⟨Z2235,Z5688,Z2235,Z2235⟩,⟨(R u124 (R Z3103 u116 116) 124),Z6533,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4356,Z7736,(R u78 Z633 78)⟩,⟨(R u79 Z1595 79),(R Z5315 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2488 111),(R Z5782 u106 106),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3380,(R (R Z6883 u64 64) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7150 u116 116),(R u65 Z25 65)⟩,⟨Z940,(R Z4553 u106 106),Z940,Z940⟩,⟨(R u117 Z1905 117),Z5463,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2755 53),Z6058,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3829,Z7438,(R u65 Z207 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z4674,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2059,Z5560,Z2059,Z2059⟩,⟨(R u121 Z2934 121),Z6354,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4252 u87 87),Z7633,(R u78 Z467 78)⟩,⟨(R u32 Z1405 32),(R Z5233 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2290 u106 106),(R Z5710 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3207 u110 110),Z6570,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z695 78),Z4397,(R (R Z7796 u64 64) u116 116),(R u78 Z695 78)⟩,⟨Z1659,(R Z5339 u90 90),Z1659,Z1659⟩,⟨Z2576,Z5809,Z2576,Z2576⟩,⟨Z3428,(R Z6958 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,Z7229,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R Z4581 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,Z5489,Z1947,Z1947⟩,⟨(R u53 Z2807 53),Z6126,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3876,(R Z7477 u116 116),(R Z306 u15 15)⟩,⟨(R u121 Z1277 121),Z4702,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z5582,Z2083,Z2083⟩,⟨(R u57 Z2956 57),Z6422,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4289 u90 90),Z7655,(R u4 Z548 4)⟩,⟨Z1481,(R Z5267 u87 87),Z1481,Z1481⟩,⟨(R u46 Z2360 46),Z5737,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3292,(R Z6682 u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4474 u106 106),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1738,(R Z5371 u90 90),Z1738,Z1738⟩,⟨Z2623,Z5831,Z2623,Z2623⟩,⟨Z3495,Z7010,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,Z7333,(R u4 Z152 4)⟩,⟨(R u53 (R u22 Z1033 22) 53),Z4625,(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨Z1990,Z5524,Z1990,Z1990⟩,⟨Z2878,Z6202,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z361 68),Z3967,Z7516,(R u68 Z361 68)⟩,⟨Z1341,Z4732,Z1341,Z1341⟩,⟨Z2189,(R Z5670 u106 106),Z2189,Z2189⟩,⟨(R u121 Z3037 121),Z6469,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4316,Z7688,(R u68 Z587 68)⟩,⟨(R u22 Z1518 22),(R Z5290 u87 87),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z5761 u106 106),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4490,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1808,(R Z5395 u90 90),Z1808,Z1808⟩,⟨Z2678,Z5858,Z2678,Z2678⟩,⟨Z3543,(R Z7080 u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z7119,(R u1 Z11 1)⟩,⟨(R (R Z911 u86 86) u90 90),Z4524,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u68 Z1857 68),Z5429,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2741 117),Z5998,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3795,Z7423,(R u68 Z172 68)⟩,⟨Z1137,Z4655,Z1137,Z1137⟩,⟨Z2039,(R Z5546 u106 106),Z2039,Z2039⟩,⟨(R u57 Z2916 57),Z6306,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4229 u87 87),Z7582,(R u65 Z427 65)⟩,⟨Z1387,(R Z5215 u87 87),Z1387,Z1387⟩,⟨Z2246,Z5693,Z2246,Z2246⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6541,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4366,(R Z7747 u64 64),(R u79 Z639 79)⟩,⟨(R u32 Z1608 32),(R Z5321 u90 90),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2498,Z5789,Z2498,Z2498⟩,⟨Z3386,Z6907,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R (R Z7172 u64 64) u116 116),(R u65 Z29 65)⟩,⟨Z958,(R Z4560 u106 106),Z958,Z958⟩,⟨(R u117 Z1917 117),(R Z5468 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),Z6074,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3835,Z7444,(R u65 Z214 65)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4678,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2068,Z5565,Z2068,Z2068⟩,⟨(R u121 Z2938 121),Z6370,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4260 u90 90),Z7638,(R Z515 u15 15)⟩,⟨(R u124 Z1430 124),(R Z5249 u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2321 u47 47),(R Z5716 u106 106),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),Z6602,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4405,Z7803,(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5355 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z5816,Z2582,Z2582⟩,⟨Z3445,Z6971,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3713,Z7242,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4585 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,Z5494,Z1966,Z1966⟩,⟨(R u53 Z2817 53),Z6138,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3881,Z7490,(R Z330 u87 87)⟩,⟨Z1296,Z4706,Z1296,Z1296⟩,⟨(R u121 Z2121 121),Z5654,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,(R Z6446 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),(R Z4293 u90 90),Z7661,(R u4 Z557 4)⟩,⟨Z1498,(R (R Z5272 u87 87) u106 106),Z1498,Z1498⟩,⟨(R u111 Z2429 111),Z5745,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3298,Z6719,Z3298,Z3298⟩⟩,⟨⟨(R u79 Z745 79),Z4478,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,(R (R Z5375 u90 90) u106 106),Z1761,Z1761⟩,⟨Z2658,Z5839,Z2658,Z2658⟩,⟨Z3503,(R Z7026 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3760,Z7347,(R u4 Z156 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4630,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u111 Z2005 111),Z5528,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2884 u64 64),(R Z6226 u116 116),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4194 u87 87),Z7525,(R u68 Z371 68)⟩,⟨Z1348,(R (R Z5197 u87 87) u90 90),Z1348,Z1348⟩,⟨Z2213,Z5674,Z2213,Z2213⟩,⟨(R u121 Z3041 121),(R Z6486 u116 116),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z599,(R Z4329 u106 106),Z7699,Z599⟩,⟨(R u32 Z1554 32),(R Z5296 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z5766 u106 106),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3341,Z6821,Z3341,Z3341⟩⟩,⟨⟨Z811,Z4494,Z811,Z811⟩,⟨Z1816,(R Z5399 u90 90),Z1816,Z1816⟩,⟨(R Z2690 u60 60),Z5865,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3568,Z7085,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R Z7126 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4532,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1871,Z5445,Z1871,Z1871⟩,⟨(R u117 Z2745 117),(R Z6022 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7427,(R u1 Z180 1)⟩,⟨Z1154,Z4660,Z1154,Z1154⟩,⟨Z2046,Z5551,Z2046,Z2046⟩,⟨(R u57 Z2922 57),Z6318,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R Z4236 u87 87),Z7597,Z436⟩,⟨Z1391,(R Z5221 u87 87),Z1391,Z1391⟩,⟨(R Z2266 u60 60),Z5698,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6549,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4377,(R Z7758 u64 64),(R u78 Z680 78)⟩,⟨(R u32 Z1614 32),(R Z5328 u90 90),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5797,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,Z6934,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3647,Z7196,(R u65 Z33 65)⟩,⟨(R Z968 u87 87),(R Z4567 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1928,Z5474,Z1928,Z1928⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z6098 u64 64),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3841,(R Z7452 u64 64),(R u78 Z256 78)⟩,⟨Z1235,Z4687,Z1235,Z1235⟩,⟨Z2073,Z5570,Z2073,Z2073⟩,⟨(R u121 Z2944 121),(R Z6394 u116 116),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4272 u90 90),Z7644,(R u79 Z520 79)⟩,⟨Z1464,(R Z5256 u87 87),Z1464,Z1464⟩,⟨(R Z2346 u110 110),Z5725,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3237 u47 47),(R Z6626 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z733 79),Z4414,(R (R Z7817 u64 64) u116 116),(R u79 Z733 79)⟩,⟨Z1712,(R Z5359 u90 90),Z1712,Z1712⟩,⟨Z2605,Z5821,Z2605,Z2605⟩,⟨Z3471,(R Z6981 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,Z7252,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),Z4596,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,Z5501,Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R Z6162 u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3885,Z7501,(R u4 Z340 4)⟩,⟨Z1305,Z4716,Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z5661,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z6454,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4300 u90 90),Z7667,(R u4 Z564 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z5280 u87 87),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u111 Z2433 111),Z5752,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u124 Z3307 124),Z6742,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4482,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1765,(R (R Z5380 u90 90) u106 106),Z1765,Z1765⟩,⟨(R Z2662 u116 116),Z5845,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3528,Z7042,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R Z7382 u64 64),(R u68 Z160 68)⟩,⟨(R u22 Z1088 22),Z4636,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u111 Z2012 111),Z5533,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2895,Z6246,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z378 68),(R Z4206 u87 87),Z7539,(R u68 Z378 68)⟩,⟨Z1363,(R (R Z5201 u87 87) u90 90),Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z5679,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 Z3090 124),(R Z6492 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4340,Z7707,(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),(R Z5302 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2465 46),(R Z5770 u106 106),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3355,Z6839,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4500,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R Z5404 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z5954,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3575,(R Z7093 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z7132,(R u65 Z21 65)⟩,⟨Z928,Z4545,Z928,Z928⟩,⟨(R u53 Z1885 53),Z5452,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),Z6042,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3823,(R Z7433 u64 64),(R u1 Z187 1)⟩,⟨(R u22 Z1186 22),Z4668,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2053,Z5555,Z2053,Z2053⟩,⟨(R u121 Z2930 121),(R Z6342 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4246 u87 87),(R Z7611 u64 64),(R Z461 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5226 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),Z5704,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3197,(R Z6565 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z686 78),(R Z4384 u106 106),(R Z7775 u64 64),(R u78 Z686 78)⟩,⟨(R u32 Z1623 32),(R Z5333 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5802,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3422,(R Z6945 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3682,Z7220,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R Z4572 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1936,Z5484,Z1936,Z1936⟩,⟨(R u117 Z2784 117),Z6110,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z3868,(R Z7460 u64 64),Z281⟩,⟨(R u57 Z1253 57),Z4692,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2079,Z5576,Z2079,Z2079⟩,⟨(R u57 Z2952 57),Z6409,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z535,(R Z4280 u90 90),(R Z7650 u116 116),Z535⟩,⟨Z1472,(R Z5262 u87 87),Z1472,Z1472⟩,⟨(R u46 Z2353 46),Z5731,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u111 Z3256 111),(R Z6650 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u79 Z737 79),Z4420,(R (R Z7832 u64 64) u116 116),(R u79 Z737 79)⟩,⟨Z1729,(R Z5365 u90 90),Z1729,Z1729⟩,⟨(R Z2610 u116 116),Z5826,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3477,Z6996,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3729,(R Z7277 u64 64),(R u4 Z144 4)⟩,⟨Z1023,Z4613,Z1023,Z1023⟩,⟨Z1977,Z5508,Z1977,Z1977⟩,⟨(R u117 Z2835 117),Z6186,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3934 u106 106),Z7506,(R u4 Z347 4)⟩,⟨Z1311,Z4720,Z1311,Z1311⟩,⟨(R u46 Z2149 46),(R Z5665 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6458,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4309 u90 90),(R Z7676 u116 116),(R u68 Z580 68)⟩,⟨(R u22 Z1509 22),(R Z5285 u87 87),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z5756 u106 106),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3319,Z6798,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4486,Z758,Z758⟩,⟨Z1788,(R Z5388 u90 90),Z1788,Z1788⟩,⟨Z2669,Z5852,Z2669,Z2669⟩,⟨Z3534,Z7070,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3783,Z7398,(R u68 Z164 68)⟩,⟨(R u22 Z1097 22),Z4644,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2026,Z5537,Z2026,Z2026⟩,⟨Z2905,Z6258,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4216 u87 87) u106 106),Z7567,(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5206 u87 87) u90 90),Z1369,Z1369⟩,⟨(R u111 Z2226 111),Z5683,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u124 (R Z3099 u116 116) 124),Z6502,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4349,(R (R Z7732 u64 64) u116 116),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1568,(R Z5308 u87 87),Z1568,Z1568⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z5777 u106 106),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,Z6857,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),Z4509,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z5410 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z5970,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3582,Z7108,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7116 u116 116),(R u1 Z5 1)⟩,⟨(R u22 Z882 22),(R Z4516 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u68 Z1848 68),(R Z5421 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z5989,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3792,Z7418,(R u68 Z169 68)⟩,⟨(R u22 Z1102 22),Z4652,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2035,(R Z5543 u106 106),Z2035,Z2035⟩,⟨(R Z2910 u116 116),Z6294,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4224 u87 87),(R Z7577 u64 64),(R u65 Z421 65)⟩,⟨Z1378,(R (R Z5212 u87 87) u106 106),Z1378,Z1378⟩,⟨Z2239,Z5689,Z2239,Z2239⟩,⟨(R u124 (R Z3104 u116 116) 124),Z6534,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4361,(R Z7739 u116 116),(R u78 Z635 78)⟩,⟨(R u79 Z1598 79),(R (R Z5317 u90 90) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u111 Z2489 111),(R Z5784 u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3382,Z6889,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7157 u64 64),(R u65 Z26 65)⟩,⟨Z941,(R Z4554 u106 106),Z941,Z941⟩,⟨(R u117 Z1907 117),(R Z5465 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),Z6061,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3830,Z7439,(R u65 Z208 65)⟩,⟨(R u32 Z1202 32),Z4675,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2064,Z5561,Z2064,Z2064⟩,⟨(R u121 Z2935 121),Z6358,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4254 u90 90),Z7634,(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 Z1406 32),(R Z5234 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2295,(R Z5712 u106 106),Z2295,Z2295⟩,⟨(R Z3208 u110 110),Z6578,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z699 78),Z4398,Z7797,(R u78 Z699 78)⟩,⟨(R u1 Z1663 1),(R Z5352 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2577,Z5810,Z2577,Z2577⟩,⟨Z3430,Z6961,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,Z7232,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R Z4582 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,Z5490,Z1954,Z1954⟩,⟨(R u53 Z2808 53),Z6129,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z307 u15 15),Z3877,(R Z7478 u64 64),(R Z307 u15 15)⟩,⟨(R u121 Z1279 121),Z4703,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5583,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6426,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4290 u90 90),(R Z7658 u116 116),(R u4 Z551 4)⟩,⟨Z1495,(R (R Z5269 u87 87) u106 106),Z1495,Z1495⟩,⟨(R u46 Z2362 46),Z5741,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3293,(R Z6686 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u79 Z742 79),(R Z4475 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1744,(R Z5372 u90 90),Z1744,Z1744⟩,⟨Z2634,Z5833,Z2634,Z2634⟩,⟨Z3498,(R Z7015 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,Z7334,(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4626,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),Z5525,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2880 u64 64),Z6206,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3970,(R Z7520 u116 116),(R u68 Z365 68)⟩,⟨Z1344,(R (R Z5193 u87 87) u90 90),Z1344,Z1344⟩,⟨Z2198,(R Z5671 u106 106),Z2198,Z2198⟩,⟨(R u121 Z3038 121),Z6470,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4322,Z7691,(R u68 Z589 68)⟩,⟨(R u78 Z1536 78),(R Z5291 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z5762 u106 106),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3335,Z6818,Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4491,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1813,(R Z5396 u90 90),Z1813,Z1813⟩,⟨Z2679,Z5859,Z2679,Z2679⟩,⟨Z3563,(R Z7081 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7120,(R u1 Z12 1)⟩,⟨(R Z913 u86 86),Z4526,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1859 68),Z5430,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2742 117),Z6002,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3797,Z7424,(R u68 Z173 68)⟩,⟨Z1146,Z4656,Z1146,Z1146⟩,⟨Z2040,(R Z5547 u106 106),Z2040,Z2040⟩,⟨(R u57 Z2917 57),Z6309,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4230 u87 87),(R Z7586 u116 116),(R u65 Z428 65)⟩,⟨Z1388,(R Z5216 u87 87),Z1388,Z1388⟩,⟨Z2247,Z5694,Z2247,Z2247⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6542,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4368,Z7749,(R u79 Z640 79)⟩,⟨(R u32 Z1609 32),(R Z5322 u90 90),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2499,Z5792,Z2499,Z2499⟩,⟨Z3390,Z6910,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7173,(R u65 Z30 65)⟩,⟨(R Z964 u87 87),(R Z4564 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1924,(R Z5469 u106 106),Z1924,Z1924⟩,⟨(R u53 (R u22 Z2760 22) 53),Z6078,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨Z225,Z3837,Z7447,Z225⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z4680,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2070,Z5566,Z2070,Z2070⟩,⟨(R u121 Z2939 121),Z6374,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z517,(R Z4266 u90 90),(R Z7641 u116 116),Z517⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5250 u87 87),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u111 Z2332 111),Z5721,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R Z3233 u64 64),Z6606,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4406,(R Z7806 u116 116),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5356 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2583,Z5817,Z2583,Z2583⟩,⟨Z3446,Z6972,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3718,(R Z7246 u116 116),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4586 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1969,Z5495,Z1969,Z1969⟩,⟨(R u53 Z2818 53),Z6142,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z334,Z3882,Z7492,Z334⟩,⟨Z1299,Z4708,Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z5655,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),(R Z6448 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4294 u90 90),Z7662,(R u4 Z560 4)⟩,⟨Z1499,(R (R Z5273 u87 87) u106 106),Z1499,Z1499⟩,⟨(R u111 Z2430 111),Z5746,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u124 Z3301 124),Z6725,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4479,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z1762 u106 106),(R (R Z5376 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,Z5841,Z2659,Z2659⟩,⟨Z3505,(R Z7030 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3762,Z7353,(R u4 Z157 4)⟩,⟨(R u22 Z1079 22),Z4632,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u111 Z2008 111),Z5530,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2885 u64 64),(R Z6232 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4196 u87 87),(R Z7529 u116 116),(R u68 Z372 68)⟩,⟨Z1349,(R (R (R Z5198 u87 87) u90 90) u106 106),Z1349,Z1349⟩,⟨(R Z2214 u47 47),Z5675,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 Z3084 124),(R Z6489 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z618,(R Z4330 u106 106),Z7700,Z618⟩,⟨(R u32 Z1555 32),(R Z5297 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z5767 u106 106),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3351,Z6823,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4496,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R Z5401 u90 90),Z1817,Z1817⟩,⟨(R Z2691 u60 60),Z5868,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3570,Z7087,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z7128,(R u1 Z16 1)⟩,⟨Z917,Z4536,Z917,Z917⟩,⟨(R u53 Z1874 53),Z5446,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),(R Z6026 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3803,Z7428,(R u1 Z181 1)⟩,⟨Z1182,Z4665,Z1182,Z1182⟩,⟨Z2047,Z5552,Z2047,Z2047⟩,⟨(R u57 Z2927 57),Z6322,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,(R Z4238 u87 87),Z7599,Z440⟩,⟨Z1392,(R Z5223 u87 87),Z1392,Z1392⟩,⟨(R Z2267 u60 60),Z5700,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6550,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4379,(R Z7761 u116 116),(R u78 Z681 78)⟩,⟨(R u32 Z1617 32),(R Z5329 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5798,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,Z6935,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,Z7197,(R u65 Z34 65)⟩,⟨(R Z969 u87 87),(R Z4568 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R u117 Z2780 117),(R Z6100 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3854,Z7455,(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),Z4688,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z5571,Z2076,Z2076⟩,⟨(R u121 Z2945 121),(R Z6398 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4273 u90 90) u106 106),Z7645,(R u79 Z525 79)⟩,⟨Z1469,(R Z5257 u87 87),Z1469,Z1469⟩,⟨(R u46 Z2349 46),Z5726,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u111 Z3243 111),Z6630,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u79 Z734 79),Z4415,(R Z7821 u116 116),(R u79 Z734 79)⟩,⟨Z1720,(R Z5361 u90 90),Z1720,Z1720⟩,⟨(R Z2607 u116 116),Z5822,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3472,Z6986,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3725,(R Z7256 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z4600,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u110 110),Z5502,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2822 53),Z6174,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3886,Z7502,(R u4 Z341 4)⟩,⟨Z1308,Z4717,Z1308,Z1308⟩,⟨(R Z2131 u106 106),Z5662,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3014 57),Z6455,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4305 u90 90),(R Z7671 u116 116),(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),(R Z5281 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z5753 u106 106),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R Z3314 u96 96),Z6781,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4483,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1770,(R (R Z5381 u90 90) u106 106),Z1770,Z1770⟩,⟨(R Z2663 u116 116),Z5846,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3530,Z7048,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R Z7387 u64 64),(R u68 Z161 68)⟩,⟨(R u22 Z1090 22),Z4641,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u111 Z2014 111),Z5534,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2899,Z6250,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z379 68),(R Z4210 u87 87),(R Z7544 u116 116),(R u68 Z379 68)⟩,⟨Z1364,(R (R Z5202 u87 87) u90 90),Z1364,Z1364⟩,⟨(R u111 Z2221 111),Z5680,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 Z3091 124),Z6493,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4342,(R Z7711 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1562 32),(R Z5303 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2467 46),(R Z5772 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3357,(R Z6847 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z4505,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R Z5406 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z5958,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3577,Z7095,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7135 u116 116),(R u65 Z22 65)⟩,⟨Z930,Z4546,Z930,Z930⟩,⟨(R u53 Z1887 53),Z5453,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2752 117),Z6046,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z188 1),Z3826,Z7434,(R u1 Z188 1)⟩,⟨(R u32 Z1191 32),Z4670,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2055,Z5557,Z2055,Z2055⟩,⟨(R u121 Z2931 121),(R Z6346 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4247 u87 87),(R Z7617 u64 64),(R Z462 u14 14)⟩,⟨Z1396,(R Z5227 u87 87),Z1396,Z1396⟩,⟨(R u124 Z2278 124),Z5707,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3199,(R Z6566 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z689 78),Z4388,(R Z7781 u64 64),(R u78 Z689 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5334 u90 90),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5805,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3424,Z6946,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3683,Z7221,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R Z4573 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,Z5486,Z1937,Z1937⟩,⟨(R u117 Z2785 117),Z6114,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z291,Z3873,Z7462,Z291⟩,⟨(R u57 Z1254 57),Z4693,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2080,Z5577,Z2080,Z2080⟩,⟨(R u57 Z2953 57),Z6410,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4284 u90 90),(R Z7651 u64 64),(R u79 Z538 79)⟩,⟨Z1474,(R Z5263 u87 87),Z1474,Z1474⟩,⟨(R u46 Z2354 46),Z5732,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u111 Z3257 111),Z6654,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4470,(R Z7835 u116 116),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1734,(R Z5366 u90 90),Z1734,Z1734⟩,⟨Z2611,Z5827,Z2611,Z2611⟩,⟨Z3481,(R Z7000 u64 64),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3730,(R Z7282 u64 64),(R u4 Z145 4)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z4614,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1981,Z5521,Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z6190,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3954,(R Z7510 u116 116),(R u4 Z351 4)⟩,⟨Z1312,Z4729,Z1312,Z1312⟩,⟨Z2151,(R Z5666 u106 106),Z2151,Z2151⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6462,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4310 u90 90),(R Z7677 u64 64),(R u68 Z581 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z5286 u87 87),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u111 Z2438 111),(R Z5757 u106 106),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3321,Z6800,Z3321,Z3321⟩⟩,⟨⟨(R u32 Z777 32),Z4487,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,(R Z5389 u90 90),Z1789,Z1789⟩,⟨Z2670,Z5853,Z2670,Z2670⟩,⟨Z3536,Z7071,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3784,Z7399,(R u68 Z165 68)⟩,⟨(R u22 Z1098 22),Z4645,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2030,Z5538,Z2030,Z2030⟩,⟨(R Z2906 u116 116),Z6262,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4218 u87 87),Z7568,(R u1 Z392 1)⟩,⟨Z1372,(R (R Z5207 u87 87) u90 90),Z1372,Z1372⟩,⟨Z2230,Z5685,Z2230,Z2230⟩,⟨(R u124 (R Z3100 u116 116) 124),Z6506,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4350,Z7733,(R u79 (R u78 Z628 78) 79)⟩,⟨Z1571,(R Z5309 u87 87),Z1571,Z1571⟩,⟨(R u111 Z2485 111),(R Z5778 u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3375,(R Z6861 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),Z4510,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),(R Z5411 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z5974,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3583,Z7109,Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7117 u64 64),(R u1 Z7 1)⟩,⟨Z888,Z4520,Z888,Z888⟩,⟨(R u68 Z1851 68),Z5424,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z5990,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3793,(R Z7421 u116 116),(R u68 Z170 68)⟩,⟨Z1134,Z4653,Z1134,Z1134⟩,⟨Z2036,(R Z5544 u106 106),Z2036,Z2036⟩,⟨(R Z2911 u116 116),Z6298,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4226 u87 87),Z7579,(R u65 Z422 65)⟩,⟨Z1381,(R Z5213 u87 87),Z1381,Z1381⟩,⟨Z2242,Z5691,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6537,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4362,(R Z7740 u64 64),(R u79 Z637 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5319 u90 90),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u111 Z2490 111),(R Z5785 u106 106),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,(R Z7162 u64 64),(R u65 Z27 65)⟩,⟨Z942,(R Z4556 u106 106),Z942,Z942⟩,⟨(R u117 Z1911 117),(R Z5466 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6062,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3832,(R Z7442 u116 116),(R u65 Z212 65)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z4676,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2065,Z5562,Z2065,Z2065⟩,⟨(R u121 Z2936 121),Z6361,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R Z4256 u90 90),Z7635,Z493⟩,⟨(R Z1418 u60 60),(R Z5247 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2302 46),(R Z5713 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3209 u110 110),Z6582,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4399,(R Z7801 u116 116),(R (R u78 Z700 78) u110 110)⟩,⟨Z1680,(R (R Z5353 u90 90) u106 106),Z1680,Z1680⟩,⟨Z2580,Z5812,Z2580,Z2580⟩,⟨Z3441,Z6964,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3692,(R Z7236 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4583 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z5492,Z1957,Z1957⟩,⟨(R u53 Z2809 53),Z6130,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3879,(R Z7482 u64 64),(R u79 Z316 79)⟩,⟨(R u121 Z1280 121),Z4704,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5586,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6430,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4291 u90 90),(R Z7659 u64 64),(R u4 Z554 4)⟩,⟨Z1496,(R (R Z5270 u87 87) u106 106),Z1496,Z1496⟩,⟨(R u46 Z2365 46),Z5742,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3295 124),(R (R Z6710 u64 64) u116 116),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4476 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1750,(R (R Z5373 u90 90) u106 106),Z1750,Z1750⟩,⟨Z2635,Z5834,Z2635,Z2635⟩,⟨Z3500,(R Z7021 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3741,Z7337,(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),Z4628,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2001 u47 47),Z5526,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2881 u64 64),Z6210,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4190 u87 87) u90 90),(R Z7521 u64 64),(R u68 Z366 68)⟩,⟨Z1346,(R (R Z5194 u87 87) u90 90),Z1346,Z1346⟩,⟨(R Z2210 u47 47),Z5672,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),Z6471,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4324,(R Z7695 u116 116),(R u68 Z590 68)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5293 u87 87),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u111 Z2444 111),(R Z5763 u106 106),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3337,Z6819,Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4492,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1814,(R Z5397 u90 90),Z1814,Z1814⟩,⟨(R Z2688 u60 60),Z5862,(R Z2688 u60 60),(R Z2688 u60 60)⟩,⟨Z3564,Z7082,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7122,(R u1 Z13 1)⟩,⟨(R Z914 u90 90),Z4528,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1862 68),Z5443,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z6006,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3799,Z7425,(R u68 Z174 68)⟩,⟨Z1151,Z4658,Z1151,Z1151⟩,⟨Z2044,(R Z5549 u106 106),Z2044,Z2044⟩,⟨(R u57 Z2918 57),Z6310,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4233 u87 87),Z7588,(R u65 Z430 65)⟩,⟨Z1389,(R Z5217 u87 87),Z1389,Z1389⟩,⟨Z2253,Z5696,Z2253,Z2253⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6545,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4374,(R Z7753 u64 64),(R u79 Z641 79)⟩,⟨(R u32 Z1611 32),(R Z5325 u90 90),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2506 u110 110),Z5794,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3412,(R Z6916 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,Z7190,(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R Z4565 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1925,(R Z5471 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2761 53),Z6082,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z3839,Z7448,Z228⟩,⟨(R (R Z1233 u87 87) u96 96),Z4685,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2071,Z5567,Z2071,Z2071⟩,⟨(R u121 Z2942 121),Z6378,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4267 u90 90),(R Z7642 u64 64),(R Z518 u15 15)⟩,⟨Z1447,(R Z5251 u87 87),Z1447,Z1447⟩,⟨(R u111 Z2334 111),Z5723,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6610,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4408,(R Z7807 u64 64),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5357 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,Z5818,Z2584,Z2584⟩,⟨Z3469,Z6973,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,Z7248,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4588 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1971 u110 110),Z5497,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2819 53),Z6146,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3883,Z7493,(R u4 Z335 4)⟩,⟨Z1300,Z4713,Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z5656,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z6450,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4296 u90 90),(R Z7665 u116 116),(R u4 Z561 4)⟩,⟨Z1500,(R (R Z5275 u87 87) u106 106),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5748,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u124 Z3302 124),(R Z6730 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4480,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R Z1763 u106 106),(R (R Z5377 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2660 u116 116),Z5842,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3506,(R (R Z7036 u64 64) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R Z7361 u64 64),(R u4 Z158 4)⟩,⟨(R u22 Z1084 22),Z4633,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2010,Z5531,Z2010,Z2010⟩,⟨Z2893,Z6234,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z373 68),(R Z4198 u87 87),(R Z7530 u64 64),(R u68 Z373 68)⟩,⟨Z1358,(R (R Z5199 u87 87) u90 90),Z1358,Z1358⟩,⟨(R Z2215 u47 47),Z5676,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 Z3085 124),(R Z6490 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z619,Z4336,(R Z7703 u116 116),Z619⟩,⟨(R u32 Z1557 32),(R Z5299 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2448 111),(R Z5768 u106 106),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3352,(R Z6828 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z825 1),Z4497,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R Z5402 u90 90),Z1818,Z1818⟩,⟨(R Z2692 u60 60),Z5871,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3572,Z7088,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7129,(R u1 Z18 1)⟩,⟨Z922,Z4538,Z922,Z922⟩,⟨(R u53 Z1879 53),Z5447,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),Z6030,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3806,Z7429,(R u1 Z182 1)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z4666,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2050,Z5553,Z2050,Z2050⟩,⟨(R u57 Z2928 57),Z6326,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z450,(R Z4240 u87 87),(R Z7604 u64 64),Z450⟩,⟨Z1393,(R Z5224 u87 87),Z1393,Z1393⟩,⟨(R Z2268 u60 60),Z5701,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3158,(R Z6561 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z683 78),Z4380,(R Z7762 u64 64),(R u78 Z683 78)⟩,⟨(R u32 Z1618 32),(R (R Z5330 u90 90) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5800,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,Z6940,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7200 u116 116),Z35⟩,⟨Z970,(R Z4569 u106 106),Z970,Z970⟩,⟨(R u46 Z1933 46),Z5479,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2781 117),Z6102,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3861,Z7456,(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),Z4689,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2077,Z5573,Z2077,Z2077⟩,⟨Z2946,Z6402,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4274 u90 90) u106 106),Z7646,(R u79 Z531 79)⟩,⟨Z1470,(R Z5260 u87 87),Z1470,Z1470⟩,⟨(R u46 Z2350 46),Z5728,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u111 Z3245 111),Z6634,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4416,(R Z7822 u64 64),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1724,(R Z5362 u90 90),Z1724,Z1724⟩,⟨(R Z2608 u116 116),Z5823,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3473,(R Z6991 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3726,Z7259,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z4604,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1975 u110 110),Z5504,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2833 117),Z6178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z3910 u90 90),Z7503,(R u4 Z345 4)⟩,⟨Z1309,Z4718,Z1309,Z1309⟩,⟨(R u46 Z2147 46),(R Z5663 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3015 57),Z6456,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4306 u90 90),(R Z7672 u64 64),(R u68 Z574 68)⟩,⟨(R u22 Z1505 22),(R Z5283 u87 87),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u111 Z2435 111),(R Z5754 u106 106),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3317,Z6787,Z3317,Z3317⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4484,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1782,(R Z5384 u90 90),Z1782,Z1782⟩,⟨Z2665,Z5848,Z2665,Z2665⟩,⟨Z3531,Z7053,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R Z7391 u64 64),(R u68 Z162 68)⟩,⟨(R u22 Z1093 22),Z4642,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u111 Z2020 111),Z5535,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2900,Z6253,Z2900,Z2900⟩⟩,⟨⟨Z384,(R Z4212 u87 87),(R Z7545 u64 64),Z384⟩,⟨Z1367,(R (R Z5203 u87 87) u90 90),Z1367,Z1367⟩,⟨(R u111 Z2222 111),Z5681,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 Z3094 124),Z6494,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4344,Z7712,(R (R Z623 u14 14) u15 15)⟩,⟨Z1564,(R Z5305 u87 87),Z1564,Z1564⟩,⟨(R u46 Z2469 46),(R Z5773 u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3359,Z6850,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4506,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5407 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z5962,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3627,(R Z7136 u64 64),(R u65 Z23 65)⟩,⟨Z935,Z4548,Z935,Z935⟩,⟨(R u117 Z1900 117),Z5457,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z6050,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z202 65),Z3827,Z7435,(R u65 Z202 65)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z4672,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨Z2056,Z5558,Z2056,Z2056⟩,⟨(R u121 Z2932 121),(R Z6348 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z464,(R Z4248 u87 87),Z7618,Z464⟩,⟨(R u32 Z1399 32),(R Z5228 u87 87),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2285 124),(R Z5708 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3205 u110 110),(R Z6567 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z690 78),Z4392,(R Z7786 u64 64),(R u78 Z690 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5336 u90 90),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5806,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3425,Z6947,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3684,Z7227,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z4574 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u46 Z1939 46),Z5487,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2787 117),Z6118,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3874,(R Z7466 u116 116),(R Z302 u15 15)⟩,⟨(R u121 Z1274 121),Z4696,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2081,Z5579,Z2081,Z2081⟩,⟨(R u57 Z2954 57),Z6414,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z543,(R Z4286 u90 90),Z7653,Z543⟩,⟨Z1475,(R Z5264 u87 87),Z1475,Z1475⟩,⟨(R u46 Z2356 46),Z5734,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3259,(R Z6666 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z739 79),Z4472,(R Z7836 u64 64),(R u79 Z739 79)⟩,⟨Z1735,(R Z5368 u90 90),Z1735,Z1735⟩,⟨Z2613,Z5828,Z2613,Z2613⟩,⟨Z3489,(R Z7008 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3732,Z7300,(R u4 Z149 4)⟩,⟨(R u53 (R u22 Z1030 22) 53),Z4616,(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨Z1984,(R Z5522 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6193,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3958,(R Z7511 u64 64),(R u4 Z352 4)⟩,⟨Z1313,Z4730,Z1313,Z1313⟩,⟨(R u46 Z2154 46),(R Z5667 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6463,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4311 u90 90),(R Z7681 u64 64),(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),(R Z5287 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 Z2439 111),(R Z5759 u106 106),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3323,(R Z6805 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z778 32),Z4488,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1803,(R Z5390 u90 90),Z1803,Z1803⟩,⟨Z2672,Z5855,Z2672,Z2672⟩,⟨Z3538,Z7076,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,(R Z7409 u116 116),(R u68 Z166 68)⟩,⟨(R u22 Z1099 22),Z4647,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2031,Z5540,Z2031,Z2031⟩,⟨(R Z2907 u116 116),Z6266,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4220 u87 87),Z7569,(R u1 Z398 1)⟩,⟨Z1373,(R Z5208 u87 87),Z1373,Z1373⟩,⟨(R u111 Z2232 111),Z5686,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u124 Z3101 124),Z6510,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4352,Z7734,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u79 Z1591 79),(R Z5312 u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2486 111),(R Z5779 u106 106),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3376,(R Z6862 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z864,Z4511,Z864,Z864⟩,⟨(R u4 Z1836 4),(R Z5413 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z5978,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3585,Z7110,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3593,Z7118,(R u1 Z9 1)⟩,⟨Z894,Z4522,Z894,Z894⟩,⟨(R u68 Z1853 68),Z5425,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z5994,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3794,(R Z7422 u64 64),(R u68 Z171 68)⟩,⟨Z1135,Z4654,Z1135,Z1135⟩,⟨Z2038,(R Z5545 u106 106),Z2038,Z2038⟩,⟨(R u57 Z2914 57),Z6302,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4228 u87 87),Z7580,(R u65 Z424 65)⟩,⟨Z1384,(R Z5214 u87 87),Z1384,Z1384⟩,⟨Z2243,Z5692,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6538,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4364,Z7743,(R u79 Z638 79)⟩,⟨(R u32 Z1607 32),(R Z5320 u90 90),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2497,(R Z5788 u106 106),Z2497,Z2497⟩,⟨Z3385,(R Z6900 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7165 u116 116),(R u65 Z28 65)⟩,⟨Z952,(R Z4557 u106 106),Z952,Z952⟩,⟨(R u117 Z1914 117),(R Z5467 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z6070,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3833,(R Z7443 u64 64),(R u65 Z213 65)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z4677,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2067,Z5564,Z2067,Z2067⟩,⟨(R u121 Z2937 121),Z6362,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4258 u90 90),Z7637,(R Z514 u15 15)⟩,⟨(R u124 Z1429 124),(R (R Z5248 u87 87) u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2304 46),(R Z5715 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3211,(R Z6598 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4400,(R Z7802 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5354 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,Z5813,Z2581,Z2581⟩,⟨Z3443,(R Z6970 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3696,(R Z7237 u64 64),Z88⟩,⟨(R u4 Z989 4),(R Z4584 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,Z5493,Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6134,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3880,(R (R Z7488 u64 64) u116 116),(R u79 Z322 79)⟩,⟨(R Z1282 u90 90),Z4705,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2095 57),(R Z5653 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),(R Z6442 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4292 u90 90),Z7660,(R u4 Z555 4)⟩,⟨Z1497,(R (R Z5271 u87 87) u106 106),Z1497,Z1497⟩,⟨(R u111 Z2428 111),Z5743,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u124 Z3296 124),Z6716,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4477,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R Z1760 u106 106),(R (R Z5374 u90 90) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,Z5837,Z2639,Z2639⟩,⟨Z3501,Z7022,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3756,(R Z7342 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1069 117),Z4629,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2003 u47 47),Z5527,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2883 u64 64),Z6214,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4192 u87 87) u90 90),Z7522,(R u68 Z367 68)⟩,⟨Z1347,(R (R Z5196 u87 87) u90 90),Z1347,Z1347⟩,⟨(R Z2212 u47 47),Z5673,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3040 121),Z6474,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4328,(R Z7696 u64 64),(R u68 Z592 68)⟩,⟨Z1553,(R Z5294 u87 87),Z1553,Z1553⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z5764 u106 106),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3339,Z6820,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z799 78),Z4493,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1815,(R Z5398 u90 90),Z1815,Z1815⟩,⟨Z2689,Z5864,Z2689,Z2689⟩,⟨Z3566,Z7083,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7123,(R u1 Z14 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4529,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1865 u116 116),(R Z5444 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2744 117),Z6010,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3800,Z7426,(R u1 Z176 1)⟩,⟨Z1153,Z4659,Z1153,Z1153⟩,⟨Z2045,(R Z5550 u106 106),Z2045,Z2045⟩,⟨(R u57 Z2920 57),Z6314,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4234 u87 87),(R Z7596 u64 64),(R u65 Z431 65)⟩,⟨Z1390,(R Z5220 u87 87),Z1390,Z1390⟩,⟨Z2264,Z5697,Z2264,Z2264⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6546,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4376,Z7754,(R u78 Z679 78)⟩,⟨(R u32 Z1612 32),(R Z5326 u90 90),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5795,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z6931 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,Z7191,(R u65 Z32 65)⟩,⟨Z967,(R Z4566 u106 106),Z967,Z967⟩,⟨(R u46 Z1926 46),(R Z5472 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6094 u116 116),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3840,(R Z7451 u116 116),(R Z250 u14 14)⟩,⟨(R (R Z1234 u86 86) u96 96),Z4686,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2072,Z5568,Z2072,Z2072⟩,⟨(R u121 Z2943 121),Z6382,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4268 u90 90),Z7643,(R Z519 u15 15)⟩,⟨Z1450,(R Z5254 u87 87),Z1450,Z1450⟩,⟨Z2339,Z5724,Z2339,Z2339⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6622 u116 116),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4413,(R Z7810 u116 116),(R u79 Z732 79)⟩,⟨(R u65 Z1700 65),(R Z5358 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z5819,Z2585,Z2585⟩,⟨Z3470,Z6976,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,Z7251,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),Z4592,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1972 u110 110),Z5498,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2820 53),Z6150,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3884,Z7494,(R u4 Z339 4)⟩,⟨Z1302,Z4714,Z1302,Z1302⟩,⟨(R u121 Z2126 121),Z5657,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),Z6453,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4298 u90 90),(R Z7666 u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 Z2432 111),Z5749,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3304,Z6734,Z3304,Z3304⟩⟩,⟨⟨(R u79 Z748 79),Z4481,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1764 u106 106),(R (R Z5378 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2661 u116 116),Z5843,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3527,Z7038,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3775,(R Z7369 u64 64),(R u68 Z159 68)⟩,⟨(R u22 Z1087 22),Z4634,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u111 Z2011 111),(R Z5532 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2894,Z6238,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z377 68),(R Z4200 u87 87),(R Z7538 u64 64),(R u68 Z377 68)⟩,⟨Z1359,(R (R Z5200 u87 87) u90 90),Z1359,Z1359⟩,⟨(R u111 Z2216 111),Z5678,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 Z3088 124),(R Z6491 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4338,(R Z7704 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R Z5301 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2454,(R Z5769 u106 106),Z2454,Z2454⟩,⟨Z3353,Z6833,Z3353,Z3353⟩⟩,⟨⟨Z833,Z4498,Z833,Z833⟩,⟨(R u4 Z1822 4),(R Z5403 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z5914,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3574,Z7089,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7131,(R u65 Z20 65)⟩,⟨Z924,Z4540,Z924,Z924⟩,⟨(R u53 Z1883 53),Z5448,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2749 117),Z6034,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3808,(R Z7432 u116 116),(R u1 Z186 1)⟩,⟨(R u22 Z1185 22),Z4667,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2052,Z5554,Z2052,Z2052⟩,⟨(R u57 Z2929 57),Z6330,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z456,(R Z4245 u87 87),Z7605,Z456⟩,⟨Z1394,(R (R Z5225 u87 87) u106 106),Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z5703,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3180 u64 64),(R Z6562 u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4382 u106 106),(R (R Z7768 u64 64) u116 116),(R u78 Z684 78)⟩,⟨(R u32 Z1620 32),(R Z5332 u90 90),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5801,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z6941,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,(R Z7201 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R Z4570 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z1935 46),Z5481,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2782 117),Z6106,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3866,(R Z7459 u116 116),(R Z277 u86 86)⟩,⟨(R u57 Z1248 57),Z4690,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z5575,Z2078,Z2078⟩,⟨(R u57 Z2951 57),Z6406,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4276 u90 90) u106 106),Z7647,(R u79 Z532 79)⟩,⟨Z1471,(R Z5261 u87 87),Z1471,Z1471⟩,⟨(R u46 Z2351 46),Z5730,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u111 Z3247 111),(R Z6646 u116 116),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u79 Z736 79),Z4418,(R Z7826 u64 64),(R u79 Z736 79)⟩,⟨Z1726,(R (R Z5363 u90 90) u106 106),Z1726,Z1726⟩,⟨(R Z2609 u116 116),Z5824,(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3475,Z6992,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3727,(R Z7264 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1018 u116 116),Z4606,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1976 u110 110),Z5505,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2834 117),Z6182,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3914,Z7504,(R u4 Z346 4)⟩,⟨Z1310,Z4719,Z1310,Z1310⟩,⟨(R u46 Z2148 46),(R Z5664 u106 106),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6457,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4308 u90 90),Z7673,(R u68 Z577 68)⟩,⟨Z1507,(R Z5284 u87 87),Z1507,Z1507⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z5755 u106 106),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3318,Z6794,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),Z4485,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,(R Z5386 u90 90),Z1787,Z1787⟩,⟨Z2667,Z5849,Z2667,Z2667⟩,⟨Z3533,Z7056,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3782,(R (R Z7397 u64 64) u116 116),(R u68 Z163 68)⟩,⟨(R u22 Z1095 22),Z4643,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u111 Z2021 111),Z5536,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2901,Z6254,Z2901,Z2901⟩⟩,⟨⟨Z387,(R (R Z4214 u87 87) u106 106),(R Z7559 u116 116),Z387⟩,⟨Z1368,(R (R Z5204 u87 87) u90 90),Z1368,Z1368⟩,⟨Z2224,Z5682,Z2224,Z2224⟩,⟨(R u124 Z3097 124),Z6498,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4346,(R Z7721 u116 116),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1566,(R Z5306 u87 87),Z1566,Z1566⟩,⟨Z2472,(R Z5775 u106 106),Z2472,Z2472⟩,⟨Z3372,(R Z6855 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z849 65),Z4508,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z5408 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z5966,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3581,Z7107,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7144 u64 64),(R u65 Z24 65)⟩,⟨Z938,Z4552,Z938,Z938⟩,⟨(R u117 Z1903 117),Z5462,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),Z6054,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3828,Z7437,(R u65 Z206 65)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z4673,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2058,Z5559,Z2058,Z2058⟩,⟨(R u121 Z2933 121),Z6350,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4250 u87 87),(R Z7622 u64 64),(R Z466 u14 14)⟩,⟨(R u32 Z1400 32),(R Z5231 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u124 Z2287 124),(R Z5709 u106 106),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3206,(R Z6568 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z692 78),Z4396,(R Z7790 u64 64),(R u78 Z692 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5338 u90 90),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2560,Z5807,Z2560,Z2560⟩,⟨Z3427,Z6953,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3686,Z7228,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R Z4576 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1942 46),Z5488,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2806,Z6122,Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),Z3875,(R Z7473 u64 64),(R Z303 u15 15)⟩,⟨(R u121 Z1276 121),Z4701,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2082,Z5580,Z2082,Z2082⟩,⟨(R u57 Z2955 57),Z6418,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z546,(R Z4288 u90 90),Z7654,Z546⟩,⟨Z1476,(R Z5266 u87 87),Z1476,Z1476⟩,⟨(R u46 Z2359 46),Z5736,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3291 124),(R Z6670 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4473 u106 106),(R (R Z7842 u64 64) u116 116),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1736,(R Z5369 u90 90),Z1736,Z1736⟩,⟨Z2622,Z5830,Z2622,Z2622⟩,⟨Z3491,Z7009,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3733,Z7302,(R u4 Z150 4)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z4624,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1987,Z5523,Z1987,Z1987⟩,⟨Z2859,Z6194,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z353 4),Z3966,Z7515,(R u4 Z353 4)⟩,⟨Z1314,Z4731,Z1314,Z1314⟩,⟨Z2160,(R Z5668 u106 106),Z2160,Z2160⟩,⟨(R u121 Z3036 121),Z6466,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4312 u90 90),(R (R Z7687 u64 64) u116 116),(R u68 Z586 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z5288 u87 87),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z5760 u106 106),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4489,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1805,(R Z5393 u90 90),Z1805,Z1805⟩,⟨Z2673,Z5856,Z2673,Z2673⟩,⟨Z3540,Z7077,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R Z7410 u64 64),(R u68 Z167 68)⟩,⟨(R u22 Z1100 22),Z4648,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2032,Z5541,Z2032,Z2032⟩,⟨(R Z2908 u116 116),Z6274,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4221 u87 87),Z7572,(R u65 Z415 65)⟩,⟨Z1374,(R Z5210 u87 87),Z1374,Z1374⟩,⟨(R u111 Z2233 111),Z5687,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z6526 u116 116),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4354,Z7735,(R u78 Z631 78)⟩,⟨Z1592,(R Z5313 u90 90),Z1592,Z1592⟩,⟨(R u111 Z2487 111),(R Z5781 u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3378,(R Z6873 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u22 Z871 22),Z4512,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u4 Z1837 4),(R Z5414 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z5982,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3586,Z7112,Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38603 ok38603)
