import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 105014166282383) (lf 9371756733043346669614) (lf 105014166282383) (lf 105014166282383)) (node (lf 13356277955) (lf 1022413883576811558) (lf 13356277955) (lf 13356277955)) (node (lf 1958115) (lf 1153022670682914852) (lf 1958115) (lf 1958115))) (node (node (lf 7379454317793767374980) (lf 1144009971924451374) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046766629) (lf 1035930175722176566) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 1022435875957178438) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 7969930291925018607676) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252850316) (lf 1026940570734198874) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288702993) (lf 8412697195586731589710) (lf 3288702993) (lf 3288702993)) (node (lf 14094467220) (lf 1153018271159943182) (lf 14094467220) (lf 14094467220)) (lf 17249067261)) (node (node (lf 1269787) (lf 8043744273325080887326) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1022418280415428628) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241853473) (lf 1044917583902113814) (lf 6241853473) (lf 6241853473)) (lf 3457327))) (node (node (node (lf 1204363) (lf 810734803271188510) (lf 1204363) (lf 1204363)) (node (lf 10805829785) (lf 9371864819434403758126) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 1022420481317765168) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 8560118003799113007142) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 102263507337270) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 1026940568519524406) (lf 3154485291) (lf 3154485291)) (node (lf 1062962225558880396) (lf 17181728860) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798679) (lf 1153040264614051902) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836929063844724740) (lf 1135033558861054054) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 9298194960918998990938) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108003719927611542) (lf 7231970434992514236436) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260681)) (node (node (lf 14698373275) (lf 981880382318559276) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 1130517865746268182) (lf 8389107757) (lf 8389107757)) (node (lf 130307766132933) (lf 1153040262198132762) (lf 130307766132933) (lf 130307766132933)) (lf 3350935))) (node (node (node (lf 122887) (lf 95666437472300) (lf 122887) (lf 122887)) (node (lf 88255274414891845003001860) (lf 1035926877187260468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 1022435875017654328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958063) (lf 846773493143404592) (lf 1958063) (lf 1958063))) (node (node (lf 113810124972175) (lf 927843786880041018) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238057828838834188) (lf 8486466146488078221370) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 1153018271025725452) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140753999036632)) (node (node (lf 47832447049751) (lf 1144001175226777630) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996881045) (lf 1130506869958737932) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020317460381850) (lf 6493974572352735019030) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195157)) (node (node (lf 12684796045) (lf 981886979388424236) (lf 12684796045) (lf 12684796045)) (node (lf 8523341871) (lf 1022407286104293408) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394310) (lf 6936804522011184791584) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456428) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 96218610196643) (lf 9298086853637220974644) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399365) (lf 140752723607612) (lf 14027399365) (lf 14027399365)) (node (lf 17248886961) (lf 7674692312553558081592) (lf 17248886961) (lf 17248886961))) (node (node (lf 2214731789) (lf 1135019265344110668) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155279) (lf 8412679180088710447180) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 7305604285601620901902) (lf 6107619411) (lf 6107619411)) (lf 14020088513050675347516)) (node (node (lf 2214797333) (lf 1134993975837900830) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 1022413881966198798) (lf 12416622761) (lf 12416622761)) (node (lf 6107619407) (lf 1153018271696814102) (lf 6107619407) (lf 6107619407)) (lf 3227941)) (node (node (lf 2214846479) (lf 1035947767908483116) (lf 2214846479) (lf 2214846479)) (node (lf 4228358201) (lf 1044959918857977888) (lf 4228358201) (lf 4228358201)) (node (lf 15638257833) (lf 855771896305139744) (lf 15638257833) (lf 15638257833)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 105014031999119) (lf 1135002771930923054) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 1022421580158320678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859787) (lf 1153024869706203172) (lf 1859787) (lf 1859787))) (node (node (lf 1812062219) (lf 918833288956182580) (lf 1812062219) (lf 1812062219)) (node (lf 11342766245) (lf 963882476215304246) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 140754334302278) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 8560262131081817030716) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 1135026961791287386) (lf 1812127763) (lf 1812127763)) (node (lf 97318457376912) (lf 9372081009808703979598) (lf 97318457376912) (lf 97318457376912)) (node (lf 5973401623) (lf 1153025967741452302) (lf 5973401623) (lf 5973401623)) (lf 3195139)) (node (node (lf 10404224882845061103626) (lf 8486484145493424947230) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227824150619963546) (lf 1022431474555158548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827491) (lf 7010483408616565243930) (lf 827491) (lf 827491)) (lf 3473717))) (node (node (node (lf 1597587) (lf 837756401035460638) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 9371873826633658515502) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 1022431476434206768) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 1153024869840420902) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121270329483268) (lf 119855827861558) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550791339) (lf 1035953265466703926) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 639588119074684940) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023655) (lf 1153035866970128452) (lf 2023655) (lf 2023655))) (node (node (lf 1243022086067363844) (lf 1144040758250029158) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 93089501971846011145191444) (lf 9372081021903331885156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384969) (lf 855765299235373076) (lf 14564384969) (lf 14564384969)) (lf 3195149)) (node (node (lf 120407194820747) (lf 918833285130780716) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980091067) (lf 140754333909014) (lf 16980091067) (lf 16980091067)) (node (lf 1062977070778040484) (lf 1153011675298037792) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522881))) (node (node (node (lf 1171591) (lf 102263507337260) (lf 1171591) (lf 1171591)) (node (lf 125906229469349) (lf 8043618184630142189620) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 140754334187576) (lf 5973286983) (lf 5973286983)) (node (lf 17114718383) (lf 855780692398161968) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198697611) (lf 1035930177802911802) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994343) (lf 8486484160886587736122) (lf 34637904994343) (lf 34637904994343)) (node (lf 1712209) (lf 855760901188861964) (lf 1712209) (lf 1712209)) (lf 140753059381432)) (node (node (lf 84023517546408279848181766) (lf 9371729702649489375262) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 846776247694688404) (lf 1022431474018287628) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 68725718605901) (lf 720658409925640214) (lf 68725718605901) (lf 68725718605901)) (lf 3326229)) (node (node (lf 103364831690892) (lf 1144016568389681196) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216705583) (lf 1022418281220735008) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870067985174806694) (lf 828750298540867616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211609))) (node (node (node (lf 1384583) (lf 837765197128482862) (lf 1384583) (lf 1384583)) (node (lf 783718705347707014) (lf 9371909858729212428340) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638077641) (lf 1130517868430622782) (lf 15638077641) (lf 15638077641)) (node (lf 1153052362330144944) (lf 1044936275599786040) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 5436088337) (lf 1026933973664432206) (lf 5436088337) (lf 5436088337)) (node (lf 105015105904783) (lf 8412697194487219961932) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 6936696425724523053070) (lf 1728659) (lf 1728659)) (lf 140754468946156)) (node (node (lf 5972959257) (lf 8412553054010376405022) (lf 5972959257) (lf 5972959257)) (node (lf 34638710399003) (lf 1022421578547707918) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523571231) (lf 7010609507207108591638) (lf 8523571231) (lf 8523571231)) (lf 3162407)) (node (node (lf 34636696870927) (lf 1135032458745249836) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228325409) (lf 1022413883442593828) (lf 4228325409) (lf 4228325409)) (node (lf 1908937) (lf 936836689597956128) (lf 1908937) (lf 1908937)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 855771900802187406) (lf 7896044228741662457902) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11953832472922519257092) (lf 1022431475763118118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1663147) (lf 1044925280483508260) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 1026919680147488820) (lf 13624254603) (lf 13624254603)) (node (lf 11879653541) (lf 1144026463994478646) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1044959922079203408) (lf 51132458639373) (lf 51132458639373)) (node (lf 1126035161941164210) (lf 1153049060572987452) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14161191059) (lf 1144034161180262490) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 9371927891819419615318) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 7010483405318030360596) (lf 135804250415303) (lf 135804250415303)) (lf 3326211)) (node (node (lf 10671579283) (lf 9298185920734395400222) (lf 10671579283) (lf 10671579283)) (node (lf 4094124085) (lf 1022405086409916438) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 1153018271965249562) (lf 1859779) (lf 1859779)) (lf 3424567))) (node (node (node (lf 172037) (lf 981871589111578654) (lf 172037) (lf 172037)) (node (lf 11476983971) (lf 8412697177994545545262) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 140752723509296) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735143) (lf 1153029267886997542) (lf 8523735143) (lf 8523735143))) (node (node (lf 1171471) (lf 126452897726518) (lf 1171471) (lf 1171471)) (node (lf 837765199679471754) (lf 7600977394952135344186) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858300559) (lf 7010438364923710062604) (lf 114912858300559) (lf 114912858300559)) (node (lf 17249001689) (lf 1153040265822011472) (lf 17249001689) (lf 17249001689))) (node (node (lf 12147925139) (lf 86865042833438) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593222676) (lf 1022398488668962828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 1153035863748902932) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 10805797005) (lf 1135006070465789996) (lf 10805797005) (lf 10805797005)) (node (lf 4228341815) (lf 1022418280818081818) (lf 4228341815) (lf 4228341815)) (node (lf 57731273252903) (lf 1153012774809681952) (lf 57731273252903) (lf 57731273252903)) (lf 3293509))) (node (node (node (lf 139271) (lf 125353251864620) (lf 139271) (lf 139271)) (node (lf 1026919682161262724) (lf 7600977391653600460852) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1130511271226540092) (lf 7047028805) (lf 7047028805)) (node (lf 17248936113) (lf 7969930285327948841008) (lf 17248936113) (lf 17248936113))) (node (node (lf 7600842263877932630150) (lf 1144016568389681157) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 9371972912422530613306) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 1153035863212032012) (lf 14027448525) (lf 14027448525)) (lf 1007707)) (node (node (lf 7895918115861830975622) (lf 9297969747952281223198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 140752723214348) (lf 31339772698647) (lf 31339772698647)) (node (lf 1040475) (lf 7010501420816051503126) (lf 1040475) (lf 1040475)) (lf 3277079)) (node (node (lf 18144022454295) (lf 1026933971449659436) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551866543) (lf 1130507970812559392) (lf 140200551866543) (lf 140200551866543)) (node (lf 1621353597059530792) (lf 7969840204539308245024) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3318163))) (node (node (node (lf 1384581) (lf 981880385338818606) (lf 1384581) (lf 1384581)) (node (lf 1035923583015338118) (lf 9371927873127721943092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 140752723623998) (lf 6107537483) (lf 6107537483)) (node (lf 1153051262549885104) (lf 7969849227131725791292) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 11879456911) (lf 1135020364721520718) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 8486529206778466173004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 8560009904213916385294) (lf 14698569923) (lf 14698569923)) (lf 2089087)) (node (node (lf 12416393367) (lf 7600977379558972555294) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 1022435872199081998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523472927) (lf 7305766419586253045782) (lf 8523472927) (lf 8523472927)) (lf 3309863)) (node (node (lf 2080563215) (lf 1144052852273938476) (lf 2080563215) (lf 2080563215)) (node (lf 4094042145) (lf 1022421580024102948) (lf 4094042145) (lf 4094042145)) (node (lf 909355) (lf 140748226527264) (lf 909355) (lf 909355)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 2214846481) (lf 9371783754641110941742) (lf 2214846481) (lf 2214846481)) (node (lf 15369543875) (lf 1044959919260631078) (lf 15369543875) (lf 15369543875)) (node (lf 7315693645) (lf 1153018272770555942) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 1135006071070359604) (lf 11476885643) (lf 11476885643)) (node (lf 15637815465) (lf 981902372551442486) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697860) (lf 1044959922616074328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023543) (lf 7969930293024530235454) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1144039658604183652) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 9372081014206750490710) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 7010510426915794632724) (lf 972895731106496662) (lf 972895731106496662)) (lf 3383707)) (node (node (lf 12550627475) (lf 95661135872044) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 1022418280549646358) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731139018789) (lf 7969849208440028119066) (lf 57731139018789) (lf 57731139018789)) (lf 3391803))) (node (node (node (lf 1220741) (lf 1134993976442454046) (lf 1220741) (lf 1220741)) (node (lf 1351717) (lf 8486529190285791756334) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1022424879901212728) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523735087) (lf 1153022671488221232) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723245044590043142) (lf 139646903238710) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538124849165) (lf 8043708259921224646714) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 7010483400919983849484) (lf 113813078204559) (lf 113813078204559)) (lf 17248887001)) (node (node (lf 1482901) (lf 963857187447603230) (lf 1482901) (lf 1482901)) (node (lf 99517816152213) (lf 1022407284762116108) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 7010456384819777716246) (lf 120410684874907) (lf 120410684874907)) (lf 3260687)) (node (node (lf 12684845197) (lf 117653515976748) (lf 12684845197) (lf 12684845197)) (node (lf 4228309039) (lf 1022425977399590938) (lf 4228309039) (lf 4228309039)) (node (lf 131407277777095) (lf 7674638256163890004000) (lf 131407277777095) (lf 131407277777095)) (lf 3260743))) (node (node (node (lf 335889) (lf 138547391594540) (lf 335889) (lf 335889)) (node (lf 88858040197222780681601030) (lf 9298077846437966217268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 124807186972732) (lf 13490512069) (lf 13490512069)) (node (lf 17248919761) (lf 1153040263674527792) (lf 17248919761) (lf 17248919761))) (node (node (lf 1140973581) (lf 963882479503720524) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155307) (lf 7896134317226884448332) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 7305586271203111387150) (lf 14027432137) (lf 14027432137)) (lf 2056411)) (node (node (lf 1677910037) (lf 963857187447685150) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1022401787338113038) (lf 1515577) (lf 1515577)) (node (lf 712735) (lf 7305658333195195957270) (lf 712735) (lf 712735)) (lf 3195163)) (node (node (lf 18144022421519) (lf 1035945568885194796) (lf 18144022421519) (lf 18144022421519)) (node (lf 139650796044462) (lf 1130517866417356832) (lf 139650796044462) (lf 139650796044462)) (node (lf 1908967) (lf 7231979448788838760480) (lf 1908967) (lf 1908967)) (lf 3424613))) (node (node (node (lf 1646737) (lf 1035923580867362862) (lf 1646737) (lf 1646737)) (node (lf 3825541159) (lf 9298194940028278063156) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 124807723843652) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 882808887232200764) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1135024762768031830) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 8043744299713359953998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564237461) (lf 6936723447322287325198) (lf 14564237461) (lf 14564237461)) (lf 1153061709118619838)) (node (node (lf 14563877013) (lf 8043708244528061857822) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 140754333843470) (lf 103916399648939) (lf 103916399648939)) (node (lf 729169) (lf 1153025968278323222) (lf 729169) (lf 729169)) (lf 3457325)) (node (node (lf 88521357615247) (lf 7896017207143898185774) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441185969646010400) (lf 124805576359972) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1941731) (lf 792723700545093668) (lf 1941731) (lf 1941731)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 87421577519247) (lf 837765192095285294) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624713411) (lf 1022418281623388198) (lf 13624713411) (lf 13624713411)) (node (lf 2056431) (lf 7010609514903689986084) (lf 2056431) (lf 2056431))) (node (node (lf 1138699) (lf 98964972421172) (lf 1138699) (lf 1138699)) (node (lf 3825606697) (lf 1135009369000722486) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 124807858061382) (lf 14698504331) (lf 14698504331)) (node (lf 2023603) (lf 936852082760745020) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 1026940570868416602) (lf 1204243) (lf 1204243)) (node (lf 11215841098488869093392) (lf 9298140911126400680014) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14497120404) (lf 7010609502809062080526) (lf 14497120404) (lf 14497120404)) (lf 2105599)) (node (node (lf 50031738740763) (lf 9298122870339612098590) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1022420479438716948) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241787937) (lf 140747555438614) (lf 6241787937) (lf 6241787937)) (lf 3309873))) (node (node (node (lf 1335435) (lf 810734803405406238) (lf 1335435) (lf 1335435)) (node (lf 10805829777) (lf 7896134300734210031662) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 1022421580829409328) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 1153022670817132582) (lf 1941733) (lf 1941733))) (node (node (lf 9887797105876965343236) (lf 102263641554998) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959791659) (lf 1035947767908483126) (lf 3959791659) (lf 3959791659)) (node (lf 1062963875027648652) (lf 17181925468) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7986798647) (lf 1044939574134669374) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243006692703223812) (lf 1135033558995271782) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33538930286613) (lf 9372081016405773746266) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 7969840197942238478356) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 102815008776339) (lf 1135002771930857516) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570810925) (lf 1022435872735952918) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474179749) (lf 6493992592248802672672) (lf 128108474179749) (lf 128108474179749)) (lf 3375425))) (node (node (node (lf 188423) (lf 98964972404780) (lf 188423) (lf 188423)) (node (lf 88255274414894044227608580) (lf 1135006070465806388) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1646665) (lf 124806918537272) (lf 1646665) (lf 1646665)) (node (lf 16040911055) (lf 1153024870511509552) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198713999) (lf 963872583899070522) (lf 113811198713999) (lf 113811198713999)) (node (lf 90673421238059478307602444) (lf 9298122885732774887482) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1071971074416656526) (lf 7010609501709550452748) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 140753999036600)) (node (node (lf 84022336846697872777953286) (lf 783713200205316126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163571364) (lf 1022421578413490188) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1126020317460381850) (lf 6936696430122569564182) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227925)) (node (node (lf 846764701211852940) (lf 1026922976333217836) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341855) (lf 1022408385615937568) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394278) (lf 7010591498306157215776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490125))) (node (node (node (lf 1106053) (lf 810743599364210734) (lf 1106053) (lf 1106053)) (node (lf 127004935774371) (lf 9371873829932193398836) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270277) (lf 140754334220348) (lf 14564270277) (lf 14564270277)) (node (lf 15638077617) (lf 1153024871048380472) (lf 15638077617) (lf 15638077617))) (node (node (lf 3288473613) (lf 963883578881130574) (lf 3288473613) (lf 3288473613)) (node (lf 131404458762415) (lf 8486466156383682871372) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761491) (lf 1153006176531857422) (lf 1761491) (lf 1761491)) (lf 14020088513050675216444)) (node (node (lf 3825410069) (lf 1144001175226859550) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1022418280012775438) (lf 12416622745) (lf 12416622745)) (node (lf 8523571287) (lf 6936804516513626652694) (lf 8523571287) (lf 8523571287)) (lf 3260709)) (node (node (lf 4228128799) (lf 1135026961187029036) (lf 4228128799) (lf 4228128799)) (node (lf 4228358193) (lf 140752723378208) (lf 4228358193) (lf 4228358193)) (node (lf 1908965) (lf 8560145022098342395936) (lf 1908965) (lf 1908965)) (lf 3539303)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 7010483411371519295630) (lf 1144009971319881774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1613893) (lf 1130507971215212582) (lf 1613893) (lf 1613893)) (node (lf 1859755) (lf 7305766427282834440228) (lf 1859755) (lf 1859755))) (node (node (lf 9597722763) (lf 918833289090400308) (lf 9597722763) (lf 9597722763)) (node (lf 11879653543) (lf 981896874993221686) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 1022435876628267088) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859795) (lf 1153040264479834172) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1135026961925505114) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 8412697199984778100822) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 7010438369321756573716) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 10404368998033136959498) (lf 9298140884738121613342) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224218816401005428890) (lf 124804502618132) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 7305631313796454940698) (lf 843875) (lf 843875)) (lf 3522869))) (node (node (node (lf 1597603) (lf 927828393717252126) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 8043744282121173909550) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1022435874480783408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 7231979452087373643814) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 125353251864630) (lf 13758472331) (lf 13758472331)) (node (lf 11745452171) (lf 1144039658134208566) (lf 11745452171) (lf 11745452171)) (node (lf 5436465167) (lf 6051198665889813790732) (lf 5436465167) (lf 5436465167)) (node (lf 2023639) (lf 140750642446404) (lf 2023639) (lf 2023639))) (node (node (lf 10268876947) (lf 1144052852743716988) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 9372081023002843512934) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384921) (lf 8560145015501272629268) (lf 14564384921) (lf 14564384921)) (lf 3244301)) (node (node (lf 120409073901723) (lf 927840484519739436) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 1022405086678351898) (lf 16980091061) (lf 16980091061)) (node (lf 1044961022799544484) (lf 6494001599448057430048) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3547567))) (node (node (node (lf 1237127) (lf 102263641554988) (lf 1237127) (lf 1237127)) (node (lf 810740302977712260) (lf 8412553066105004310580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 1022421581634715708) (lf 7047028807) (lf 7047028807)) (node (lf 16040714415) (lf 1153025970023153712) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 1035930177937129530) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 9298140900131284402234) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523156041) (lf 1153025967607234572) (lf 44535523156041) (lf 44535523156041)) (lf 2056315)) (node (node (lf 118208171548823) (lf 6862999530218191224862) (lf 118208171548823) (lf 118208171548823)) (node (lf 846777897163456660) (lf 1022435872064864268) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8389369933) (lf 8560009908611962896406) (lf 8389369933) (lf 8389369933)) (lf 3162391)) (node (node (lf 103364428988556) (lf 963882476215304236) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216672815) (lf 1022420480244023328) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 1153022670414479392) (lf 1908841) (lf 1908841)) (lf 3277145))) (node (node (node (lf 1646727) (lf 837765197262700590) (lf 1646727) (lf 1646727)) (node (lf 8486285992611741450374) (lf 8412697181293080428596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 1022435875420307518) (lf 15638143177) (lf 15638143177)) (node (lf 1071986469257216176) (lf 7231979464182001549372) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 5436219409) (lf 1026933973798649934) (lf 5436219409) (lf 5436219409)) (node (lf 105015105872015) (lf 8486484170782192386124) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698602707) (lf 7010483402019495477262) (lf 14698602707) (lf 14698602707)) (lf 1153060609606910140)) (node (node (lf 5973155865) (lf 8486340030305348829214) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1022425976594284558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523538511) (lf 7305757412386998288406) (lf 8523538511) (lf 8523538511)) (lf 3211559)) (node (node (lf 2080595983) (lf 1144039658134208556) (lf 2080595983) (lf 2080595983)) (node (lf 4228259873) (lf 1022418281489170468) (lf 4228259873) (lf 4228259873)) (node (lf 1908905) (lf 1153035864554209312) (lf 1908905) (lf 1908905)) (lf 3342697)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 855771900802154638) (lf 8043618181331607306286) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11953940559313576148996) (lf 1130517866820010022) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023323630321834) (lf 140748494962724) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 1035926877187244037) (lf 10403045515) (lf 10403045515)) (node (lf 12416524453) (lf 981897974504865846) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 140752723771472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389566565) (lf 1153029269497610302) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 1035953265466703877) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 8486529212276024311894) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 1153009475469443092) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 10671579275) (lf 9371972897029367824414) (lf 10671579275) (lf 10671579275)) (node (lf 4094124077) (lf 1022407285433204758) (lf 4094124077) (lf 4094124077)) (node (lf 1859747) (lf 7010609509406131847194) (lf 1859747) (lf 1859747)) (lf 3473719))) (node (node (node (lf 303109) (lf 981871589245796382) (lf 303109) (lf 303109)) (node (lf 12013854883) (lf 8486484154289517969454) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 140754334122032) (lf 118211393151171) (lf 118211393151171)) (node (lf 7449927759) (lf 6936804530807277813808) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 138547391594550) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 7896125300132025040954) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967751) (lf 6493947545257412608012) (lf 131405666967751) (lf 131405666967751)) (node (lf 17249001657) (lf 140751447752784) (lf 17249001657) (lf 17249001657))) (node (node (lf 12147957909) (lf 837756396002181150) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447603) (lf 1022399588180606988) (lf 103916265447603) (lf 103916265447603)) (node (lf 6241869851) (lf 1153040261795479572) (lf 6241869851) (lf 6241869851)) (lf 3162383)) (node (node (lf 12684894363) (lf 1144013269854748716) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 1022420479841370138) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798918) (lf 6789194540624220913696) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342661))) (node (node (node (lf 598023) (lf 125353386082348) (lf 598023) (lf 598023)) (node (lf 1026919682362613892) (lf 7896125296833490157620) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 1022425979681292348) (lf 5973352521) (lf 5973352521)) (node (lf 16040730801) (lf 936845485690978352) (lf 16040730801) (lf 16040730801))) (node (node (lf 7600842271574581174406) (lf 1144016568860000314) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61026049777679) (lf 9298194943326812946490) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858316945) (lf 140746884349964) (lf 114912858316945) (lf 114912858316945)) (lf 1007675)) (node (node (lf 963853893275631750) (lf 9371756724247253647390) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 140754333827084) (lf 34638307581975) (lf 34638307581975)) (node (lf 745503) (lf 738672808435154966) (lf 745503) (lf 745503)) (lf 3293463)) (node (node (lf 18144022454287) (lf 1144027563506122796) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866527) (lf 1022424878290599968) (lf 140200551866527) (lf 140200551866527)) (node (lf 1621353596925313064) (lf 846764697050382368) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3490145))) (node (node (node (lf 1646725) (lf 1026916381478387758) (lf 1646725) (lf 1646725)) (node (lf 1384489) (lf 8486529193584326639668) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 140754334236734) (lf 13893214411) (lf 13893214411)) (node (lf 974965) (lf 855787289467928636) (lf 974965) (lf 974965))) (node (node (lf 14026940559) (lf 1144027564110495822) (lf 14026940559) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 9371972922318135263308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 1153009475066789902) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902529086)) (node (node (lf 14563877015) (lf 7896125284738862252062) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 124804099964942) (lf 105016045559987) (lf 105016045559987)) (node (lf 761945) (lf 7969849206241004863510) (lf 761945) (lf 761945)) (lf 3326247)) (node (node (lf 4228112407) (lf 810743594062610478) (lf 4228112407) (lf 4228112407)) (node (lf 3825606689) (lf 1022424878559035428) (lf 3825606689) (lf 3825606689)) (node (lf 614443) (lf 6789149506826970382372) (lf 614443) (lf 614443)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 126452897726469) (lf 1138823) (lf 1138823)) (node (lf 270367) (lf 7896125293534955274286) (lf 270367) (lf 270367)) (node (lf 13758963909) (lf 140752723427366) (lf 13758963909) (lf 13758963909)) (node (lf 7315693613) (lf 6936804525309719674918) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 1135006071204577332) (lf 13624369291) (lf 13624369291)) (node (lf 15637881001) (lf 1035945568885194806) (lf 15637881001) (lf 15637881001)) (node (lf 936861435992506508) (lf 140752723837016) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800679) (lf 936853182272372798) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 1144039658134208519) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 8486529214475047567450) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068054) (lf 7010555462912068419604) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178761)) (node (node (lf 14698111123) (lf 837765192095219756) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 1022420479572934678) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280644) (lf 855768597770256410) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955))) (node (node (node (lf 1351813) (lf 1134993976576671774) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 9371972905825460846638) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1022425979412856888) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958119) (lf 7010609521500759752752) (lf 1958119) (lf 1958119))) (node (node (lf 81605370723245044522893318) (lf 139646432886791) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 90671650296583557193433100) (lf 8486430117691059191866) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532684431) (lf 1153009474932572172) (lf 131405532684431) (lf 131405532684431)) (lf 17248886969)) (node (node (lf 1237015) (lf 981871586225520670) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 1022408384273760268) (lf 103916265447589) (lf 103916265447589)) (node (lf 137453652033738) (lf 7305604289999667413014) (lf 137453652033738) (lf 137453652033738)) (lf 3293455)) (node (node (lf 10805747853) (lf 119852807667756) (lf 10805747853) (lf 10805747853)) (node (lf 4228309023) (lf 1022431474957811738) (lf 4228309023) (lf 4228309023)) (node (lf 135805324288199) (lf 7969786161343779700768) (lf 135805324288199) (lf 135805324288199)) (lf 3293511))) (node (node (node (lf 598033) (lf 138546786959367) (lf 598033) (lf 598033)) (node (lf 88859811084653856798556166) (lf 9371864822732938641460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 138001326506044) (lf 14027399367) (lf 14027399367)) (node (lf 17248919729) (lf 140749300269104) (lf 17248919729) (lf 17248919729))) (node (node (lf 2214731791) (lf 981896878013235276) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510351) (lf 8043708269816829296716) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 675618015605342222) (lf 14027432081) (lf 14027432081)) (lf 2056379)) (node (node (lf 2214797335) (lf 981871586225602590) (lf 2214797335) (lf 2214797335)) (node (lf 3825655861) (lf 1022405085873045518) (lf 3825655861) (lf 3825655861)) (node (lf 1040463) (lf 747680007689912342) (lf 1040463) (lf 1040463)) (lf 3244315)) (node (node (lf 34636831121431) (lf 1135024762163740716) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650796044446) (lf 1022435873407041568) (lf 139650796044446) (lf 139650796044446)) (node (lf 15638257865) (lf 7305766425083811184672) (lf 15638257865) (lf 15638257865)) (lf 3457381))) (node (node (node (lf 1384601) (lf 1135002772535476270) (lf 1384601) (lf 1384601)) (node (lf 7046766631) (lf 9371981916323250487348) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 140752723673156) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 1153029269363392572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 1135024762902249558) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8412679181188222074958) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 1153012773601722382) (lf 14497235140) (lf 14497235140)) (lf 1153061709118554302)) (node (node (lf 12416458905) (lf 8412643126002923978782) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 1022405086275698708) (lf 103916399583387) (lf 103916399583387)) (node (lf 729121) (lf 882787996511272982) (lf 729121) (lf 729121)) (lf 3359023)) (node (node (lf 105014166282395) (lf 8043591159733843034158) (lf 105014166282395) (lf 105014166282395)) (node (lf 1441185969645944864) (lf 1044959919126413348) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 2056429) (lf 1153018272636338212) (lf 2056429) (lf 2056429)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 105014032031895) (lf 981880382318624814) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624729795) (lf 1022420480646676518) (lf 13624729795) (lf 13624729795)) (node (lf 1958091) (lf 7231970443788607258660) (lf 1958091) (lf 1958091))) (node (node (lf 1006739467) (lf 98965106638900) (lf 1006739467) (lf 1006739467)) (node (lf 7046832169) (lf 1144016568389681206) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 1044959921408114758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 1153035866433257532) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 1035947767908483077) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 9371927887421373104206) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 1153024868229808142) (lf 1761367) (lf 1761367)) (lf 2105597)) (node (node (lf 50031738707987) (lf 9371909846634584522782) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029098) (lf 1022424877485293588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973352481) (lf 6125039693076896153626) (lf 5973352481) (lf 5973352481)) (lf 3375413))) (node (node (node (lf 1597579) (lf 86870344515614) (lf 1597579) (lf 1597579)) (node (lf 88521290481808) (lf 8043708253324154880046) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 1022424879364341808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072813) (lf 7010609516003201613862) (lf 2072813) (lf 2072813))) (node (node (lf 81000834017446539126980612) (lf 112159246352438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959808043) (lf 1135026961187029046) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 140753059471464) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 140750239793214) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 1144040757645852677) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9298194966416557129828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854838808) (lf 1153024868632461332) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326217)) (node (node (lf 120407194820755) (lf 1144009971319816236) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107381) (lf 124804636835862) (lf 12685107381) (lf 12685107381)) (node (lf 130307497435301) (lf 6936714450018637217824) (lf 130307497435301) (lf 130307497435301)) (lf 3408193))) (node (node (node (lf 319495) (lf 8925921324) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 1144013269854765108) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528773) (lf 1044959920468590648) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 7305766433879904206896) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938911371) (lf 981886982408585274) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 9371909862027747311674) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 1153024868095590412) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 140753998905528)) (node (node (lf 84023517438318590189256710) (lf 6862972508620426952734) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 846777897163571348) (lf 1022424876948422668) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6241869901) (lf 7010483406417541988374) (lf 6241869901) (lf 6241869901)) (lf 3277077)) (node (node (lf 87971266199692) (lf 1035930175722176556) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576148527) (lf 1022413883174158368) (lf 34638576148527) (lf 34638576148527)) (node (lf 8781695141208057757862) (lf 7674674284960909033504) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178833))) (node (node (node (lf 1187975) (lf 95666437537838) (lf 1187975) (lf 1187975)) (node (lf 127005338443943) (lf 8043744285419708792884) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 1022425979815510078) (lf 15638012101) (lf 15638012101)) (node (lf 17248690353) (lf 855785090444673080) (lf 17248690353) (lf 17248690353))) (node (node (lf 5435957261) (lf 963883579015348302) (lf 5435957261) (lf 5435957261)) (node (lf 131403519221903) (lf 9298122895628379537484) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794259) (lf 6125039686479826386958) (lf 1794259) (lf 1794259)) (lf 14020088513050138345532)) (node (node (lf 5972893717) (lf 7600896314765679738910) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 1022420479036063758) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107619359) (lf 828744800982728726) (lf 6107619359) (lf 6107619359)) (lf 3309861)) (node (node (lf 17044242358287) (lf 1144034160575987756) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228358177) (lf 140754333990944) (lf 4228358177) (lf 4228358177)) (node (lf 15638241481) (lf 1153025968949411872) (lf 15638241481) (lf 15638241481)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 720663361889681550) (lf 7527109347266800336942) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 55530236715075) (lf 1022424878693253158) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056395) (lf 1153025969217847332) (lf 2056395) (lf 2056395))) (node (node (lf 10403029131) (lf 981883683873701940) (lf 10403029131) (lf 10403029131)) (node (lf 12416524455) (lf 1035940071326974006) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 124808529150032) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 1044938474623041596) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1144034161046044762) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8486484176279750525014) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 7010456383720266088468) (lf 5839052823) (lf 5839052823)) (lf 3260675)) (node (node (lf 10404369013426501148690) (lf 9371927861033094037534) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227823600260169882) (lf 1044959918052671508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876195) (lf 8560009910810986151962) (lf 1876195) (lf 1876195)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 963857190602063902) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 9298122879135705120814) (lf 11476967587) (lf 11476967587)) (node (lf 118211393167559) (lf 124806381666352) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484301) (lf 855775194840023078) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 126450682740741) (lf 13758505101) (lf 13758505101)) (node (lf 12550758563) (lf 1144040757645852726) (lf 12550758563) (lf 12550758563)) (node (lf 5302181903) (lf 7010429357724455305228) (lf 5302181903) (lf 5302181903)) (node (lf 17114783959) (lf 972886377337913414) (lf 17114783959) (lf 17114783959))) (node (node (lf 12147925139) (lf 1144052852877934716) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337364) (lf 124805710831654) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777865) (lf 1153025968144105492) (lf 1777865) (lf 1777865)) (lf 3260685)) (node (node (lf 8043618172539877081226) (lf 981883680853491756) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138551150198964) (lf 1022407285701640218) (lf 138551150198964) (lf 138551150198964)) (node (lf 1062975421309026468) (lf 6936723457217891975200) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195205))) (node (node (node (lf 1368199) (lf 112159246352428) (lf 1368199) (lf 1368199)) (node (lf 1026913085091496068) (lf 9297996781644673400884) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 1130507972691607612) (lf 5436416069) (lf 5436416069)) (node (lf 16040927441) (lf 1153029268558086192) (lf 16040927441) (lf 16040927441))) (node (node (lf 6420178585566483398790) (lf 1135009369605242938) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 9371927876426256826426) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465229) (lf 882782498953134092) (lf 5436465229) (lf 5436465229)) (lf 1024123)) (node (node (lf 118208171532435) (lf 8043591150937750011934) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 124803965747212) (lf 34638441930791) (lf 34638441930791)) (node (lf 745559) (lf 1153009475603660822) (lf 745559) (lf 745559)) (lf 3211543)) (node (node (lf 103364831641740) (lf 981896874993221676) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216672799) (lf 1130506871300915232) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273498697) (lf 7010609512704666730528) (lf 57731273498697) (lf 57731273498697)) (lf 3293529))) (node (node (node (lf 1187973) (lf 918829990555516974) (lf 1187973) (lf 1187973)) (node (lf 1035920284480454790) (lf 8486484157588052852788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 124807321190462) (lf 1663051) (lf 1663051)) (node (lf 1153052362329948336) (lf 7305766440476973973564) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 9731956877) (lf 1035941170838618117) (lf 9731956877) (lf 9731956877)) (node (lf 131404458745999) (lf 9298140910026889052236) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134467) (lf 7305631307199385174030) (lf 14430134467) (lf 14430134467)) (lf 140754468946108)) (node (node (lf 10268893333) (lf 9297996769550045495326) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 1022431474152505358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5839118367) (lf 7969840199041750106134) (lf 5839118367) (lf 5839118367)) (lf 3227943)) (node (node (lf 4228112411) (lf 1135033558256893996) (lf 4228112411) (lf 4228112411)) (node (lf 4094107697) (lf 1022420480512458788) (lf 4094107697) (lf 4094107697)) (node (lf 909421) (lf 972865486616985632) (lf 909421) (lf 909421)) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 855771350710796430) (lf 8486340039101441851438) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940561512800755716) (lf 1022435873809694758) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1941613) (lf 6936768496512700645414) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 1035926879268028468) (lf 11476787339) (lf 11476787339)) (node (lf 15637749925) (lf 1026933971449659446) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 140754334384208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389566517) (lf 891817185998585918) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1035953267547095140) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 9371972927815693402198) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 7010501419716539875348) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 12550660251) (lf 9298194927933650157598) (lf 12550660251) (lf 12550660251)) (node (lf 8389107771) (lf 1022408384944848918) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 1153024869035114522) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 565253) (lf 1026907585385365534) (lf 565253) (lf 565253)) (node (lf 12013887651) (lf 9298140893534214635566) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 1022420481854636088) (lf 127007486173379) (lf 127007486173379)) (node (lf 7449927727) (lf 7010591507102250238000) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370651179753903570950) (lf 138547525812278) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941055082509) (lf 8043699252721969889338) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858267791) (lf 6493974566855176880140) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577798361) (lf 140751984623704) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253525) (lf 918821190502809630) (lf 1253525) (lf 1253525)) (node (lf 101716973740197) (lf 1022401787203895308) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107521051) (lf 140747421220884) (lf 6107521051) (lf 6107521051)) (lf 3211535)) (node (node (lf 10403094669) (lf 102258474139692) (lf 10403094669) (lf 10403094669)) (node (lf 4228341791) (lf 1022421579353014298) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798886) (lf 6936768493214165762080) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211591))) (node (node (node (lf 598021) (lf 126450682658821) (lf 598021) (lf 598021)) (node (lf 1368103) (lf 8043699249423435006004) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1130512370738184252) (lf 7047094345) (lf 7047094345)) (node (lf 15906709713) (lf 1153035865627951152) (lf 15906709713) (lf 15906709713))) (node (node (lf 7600842271574514024582) (lf 1144016568389681159) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169894) (lf 9371981919621785370682) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448521) (lf 5682272792713718054926) (lf 14027448521) (lf 14027448521)) (lf 2072827)) (node (node (lf 963857191877664902) (lf 837756396002263070) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855654) (lf 1022398488803180558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 712783) (lf 6936723451720333836310) (lf 712783) (lf 712783)) (lf 3326231)) (node (node (lf 34636831121435) (lf 981902372551442476) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551768223) (lf 1022425977802244128) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257893) (lf 8560136014899087638560) (lf 15638257893) (lf 15638257893)) (lf 3514795))) (node (node (node (lf 1253521) (lf 1035923578652311557) (lf 1253521) (lf 1253521)) (node (lf 2751782949) (lf 9298185932829023305780) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 1022425980218163268) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 8560145037491505184828) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 981902375437156438) (lf 10805715085) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 9298194953222417596492) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564352197) (lf 6936714440123032567822) (lf 14564352197) (lf 14564352197)) (lf 1153061709118619886)) (node (node (lf 10805780629) (lf 9371864810638310735902) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 1044959917650018318) (lf 105016045559979) (lf 105016045559979)) (node (lf 761937) (lf 855766398747000854) (lf 761937) (lf 761937)) (lf 3375405)) (node (node (lf 4228112399) (lf 7527082325669036064814) (lf 4228112399) (lf 4228112399)) (node (lf 11806195463340117327904) (lf 1022425978070679588) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 109412288176133264657432618) (lf 7010510435711887654948) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 86870344433694) (lf 1204359) (lf 1204359)) (node (lf 270361) (lf 8043699246124900122670) (lf 270361) (lf 270361)) (node (lf 15369609413) (lf 140754334040102) (lf 15369609413) (lf 15369609413)) (node (lf 8389501005) (lf 7231952430489609371686) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 1144013270325116980) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118009301034123428) (lf 1135024762163740726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707800064226900869260) (lf 140754334449752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800663) (lf 1153035866567475262) (lf 8523800663) (lf 8523800663))) (node (node (lf 7748434236364146507923) (lf 1144039658738401380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837768498751226002) (lf 9298185953719744233562) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076770979996205891734) (lf 1153018271562596372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 12550627467) (lf 927837185984806956) (lf 12550627467) (lf 12550627467)) (node (lf 4094074925) (lf 1022425977131155478) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280612) (lf 1153025968546758682) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723))) (node (node (node (lf 1613957) (lf 1144001175697211422) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 9372080992216517935150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1022431476971077688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2089199) (lf 7674692308155511570480) (lf 2089199) (lf 2089199))) (node (node (lf 96216999387275) (lf 139647037456438) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651620) (lf 9371873833230728282170) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1071971074416656582) (lf 6936714439023520940044) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 17248755897)) (node (node (lf 47832447000599) (lf 1026907583170314270) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 1022413881831981068) (lf 103916265447573) (lf 103916265447573)) (node (lf 137453652033690) (lf 1153006177068728342) (lf 137453652033690) (lf 137453652033690)) (lf 3326223)) (node (node (lf 12684894357) (lf 125351036895276) (lf 12684894357) (lf 12684894357)) (node (lf 8523341879) (lf 1130517866014703642) (lf 8523341879) (lf 8523341879)) (node (lf 128108608413863) (lf 792721501521838112) (lf 128108608413863) (lf 128108608413863)) (lf 3342663))) (node (node (node (lf 598041) (lf 138547525812268) (lf 598041) (lf 598041)) (node (lf 88859811120682653817520134) (lf 8043708256622689763380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1044959920737026108) (lf 14564270279) (lf 14564270279)) (node (lf 15906513073) (lf 1153049059767681072) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288473615) (lf 1026932874152804428) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155303) (lf 9298086866831360507980) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 1153003977508569102) (lf 941365585509941392) (lf 941365585509941392)) (lf 2072701)) (node (node (lf 3825410071) (lf 1026907583170396190) (lf 3825410071) (lf 3825410071)) (node (lf 3825655833) (lf 1022407284896333838) (lf 3825655833) (lf 3825655833)) (node (lf 647199) (lf 1153012774138593302) (lf 647199) (lf 647199)) (lf 3277083)) (node (node (lf 2214846487) (lf 1144031961552699436) (lf 2214846487) (lf 2214846487)) (node (lf 1144019321196232862) (lf 124805307924512) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15638257833) (lf 7674701306558673305632) (lf 15638257833) (lf 15638257833)) (lf 3506533))) (node (node (node (lf 1646745) (lf 1135002772669693998) (lf 1646745) (lf 1646745)) (node (lf 3288670245) (lf 9372080995515052818484) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 140754334285892) (lf 14698537163) (lf 14698537163)) (node (lf 2056439) (lf 7969885255928744820796) (lf 2056439) (lf 2056439))) (node (node (lf 14027071633) (lf 1144031962022789206) (lf 14027071633) (lf 14027071633)) (node (lf 3288719405) (lf 9298122896727891165262) (lf 3288719405) (lf 3288719405)) (node (lf 14497235092) (lf 6936768483318561112078) (lf 14497235092) (lf 14497235092)) (lf 1148555360443678910)) (node (node (lf 14563942553) (lf 9298086841542593069086) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 1022407285298987028) (lf 105015911276715) (lf 105015911276715)) (node (lf 663585) (lf 891795195766030358) (lf 663585) (lf 663585)) (lf 3408175)) (node (node (lf 88521357582479) (lf 8412526041208705155118) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 140752723410980) (lf 1597507) (lf 1597507)) (node (lf 1941707) (lf 7305739405685070168100) (lf 1941707) (lf 1941707)) (lf 3187075))))) (node (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 105014032031887) (lf 1035923578652377134) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 1130506871703568422) (lf 14161600707) (lf 14161600707)) (node (lf 1958059) (lf 846766896073637924) (lf 1958059) (lf 1958059))) (node (node (lf 1812045835) (lf 837768495797583924) (lf 1812045835) (lf 1812045835)) (node (lf 7046897705) (lf 927853678659469366) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 140752723689542) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 972880879779774524) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 1035947770123173978) (lf 1812111379) (lf 1812111379)) (node (lf 11879702673) (lf 9371972923417646891086) (lf 11879702673) (lf 11879702673)) (node (lf 5973401671) (lf 855762000700489742) (lf 5973401671) (lf 5973401671)) (lf 3162371)) (node (node (lf 50031738707979) (lf 8412697169198452523038) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 1022425976996937748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585317652275527712) (lf 6493974574551758274586) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3424565))) (node (node (node (lf 1335443) (lf 86870478733342) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 8486430111093989425198) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1022425978875985968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941709) (lf 7969840207837843128358) (lf 1941709) (lf 1941709))) (node (node (lf 9887797121270128132100) (lf 113258757996598) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11745452195) (lf 1144034160575987766) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 140754334580840) (lf 5436465223) (lf 5436465223)) (node (lf 2089207) (lf 1153049060707205182) (lf 2089207) (lf 2089207))) (node (node (lf 1243022085866012676) (lf 1144040758115811430) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33538661720085) (lf 9371981942711529554020) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777879) (lf 7305766418486741418004) (lf 1777879) (lf 1777879)) (lf 3178765)) (node (node (lf 102815008776331) (lf 837768490630152236) (lf 102815008776331) (lf 102815008776331)) (node (lf 139100906021045) (lf 1044959918186889238) (lf 139100906021045) (lf 139100906021045)) (node (lf 1062977070778040516) (lf 7010501426313609642016) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440961))) (node (node (node (lf 581639) (lf 9060139052) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 7600896326860307644468) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 140752723574840) (lf 5436416071) (lf 5436416071)) (node (lf 17114718415) (lf 7969849220534656024624) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955787) (lf 1026922978548154426) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189349391) (lf 8412697184591615311930) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071970524325265550) (lf 7305766414088694906892) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 135255501242552)) (node (node (lf 84023517546404981246148614) (lf 9297942726354516951070) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 828761849185206420) (lf 1022425976460066828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389369947) (lf 7305631311597431685142) (lf 8389369947) (lf 8389369947)) (lf 3293461)) (node (node (lf 103364831690900) (lf 1135009369000722476) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216705591) (lf 1130500274231050272) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 7969822190140798730272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178841))) (node (node (node (lf 1253511) (lf 95666571755566) (lf 1253511) (lf 1253511)) (node (lf 127005338427555) (lf 9298122882434240004148) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564335817) (lf 1022431477373730878) (lf 14564335817) (lf 14564335817)) (node (lf 1153052362330144976) (lf 1153025970560024632) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 3288604689) (lf 981897977524863054) (lf 3288604689) (lf 3288604689)) (node (lf 105015105904807) (lf 9371909871923351961676) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728707) (lf 6493974567954688507918) (lf 1728707) (lf 1728707)) (lf 114852565098911132447113276)) (node (node (lf 3825475609) (lf 7896044219945569435678) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 1130506870092955662) (lf 1531963) (lf 1531963)) (node (lf 8523571279) (lf 1153022669743390742) (lf 8523571279) (lf 8523571279)) (lf 3326245)) (node (node (lf 2080595991) (lf 1035953265466703916) (lf 2080595991) (lf 2080595991)) (node (lf 4228325425) (lf 1022408385884373028) (lf 4228325425) (lf 4228325425)) (node (lf 15638241449) (lf 7969930276531855818784) (lf 15638241449) (lf 15638241449)) (lf 3260777)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 855771900802187414) (lf 7600896323561772761134) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505183301) (lf 1022425978204897318) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056363) (lf 891802892347424804) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 1026919680013271092) (lf 11476770955) (lf 11476770955)) (node (lf 15637749927) (lf 1135019264605519926) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 138002668683344) (lf 51132727140365) (lf 51132727140365)) (node (lf 1728691) (lf 140750105575484) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1144034160575987719) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9298140915524447191126) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 6936696429023057936404) (lf 119311441748167) (lf 119311441748167)) (lf 3293443)) (node (node (lf 10404369013426501148682) (lf 8486529181489698734110) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548349) (lf 1022401787874983958) (lf 1548349) (lf 1548349)) (node (lf 1892579) (lf 1153009475872096282) (lf 1892579) (lf 1892579)) (lf 3408183))) (node (node (node (lf 106501) (lf 963857190736281630) (lf 106501) (lf 106501)) (node (lf 12013838499) (lf 9371909855430677545006) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1044959919931719728) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 1153025969352065062) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 126452763508790) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550758539) (lf 1144052852273938486) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 666609716838957068) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781975) (lf 972891874896052304) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220755) (lf 810734797835304990) (lf 1220755) (lf 1220755)) (node (lf 93091568025196665124454420) (lf 1022395190134030348) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777817) (lf 882786896999645204) (lf 1777817) (lf 1777817)) (lf 3293453)) (node (node (lf 10805797013) (lf 1026919677798285356) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 1022408385213284378) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7010510433512864399392) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 1630343) (lf 119855827861548) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 9371783757939645825076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1022424880169648188) (lf 5973286981) (lf 5973286981)) (node (lf 17248936145) (lf 1153030368069730352) (lf 17248936145) (lf 17248936145))) (node (node (lf 7600770206283894702214) (lf 1135009369739460666) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026184060943) (lf 9298185936127558189114) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396576851988690042896) (lf 1153029266142167052) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1040507)) (node (node (lf 711652314142883974) (lf 8412526032412612132894) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638441930775) (lf 1044959917515800588) (lf 34638441930775) (lf 34638441930775)) (node (lf 745551) (lf 6789140491931134230550) (lf 745551) (lf 745551)) (lf 3227927)) (node (node (lf 1302559) (lf 1135019264605519916) (lf 1302559) (lf 1302559)) (node (lf 105015911243935) (lf 1022421579755667488) (lf 105015911243935) (lf 105015911243935)) (node (lf 13282128667113555558440) (lf 7674692299359418548256) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067))) (node (node (node (lf 1253509) (lf 963865986829303854) (lf 1253509) (lf 1253509)) (node (lf 1035923583082487942) (lf 9298140896832749518900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 1044959920871243838) (lf 5302231115) (lf 5302231115)) (node (lf 1153052362061512880) (lf 7674701321951836094524) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10805715087) (lf 1035941173053407310) (lf 10805715087) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 9371927886321861476428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 720654011879129102) (lf 14430134419) (lf 14430134419)) (lf 139105000063164)) (node (node (lf 10805780631) (lf 9371783745845017919518) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550600218) (lf 1130517865209397262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523538463) (lf 1153024868766679062) (lf 8523538463) (lf 8523538463)) (lf 3260711)) (node (node (lf 34636696838159) (lf 1144040757645852716) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094107681) (lf 1130506871569350692) (lf 4094107681) (lf 4094107681)) (node (lf 892971) (lf 1153040262600785952) (lf 892971) (lf 892971)) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 1318945) (lf 9297996778346138517550) (lf 1318945) (lf 1318945)) (node (lf 13758931139) (lf 124805710577702) (lf 13758931139) (lf 13758931139)) (node (lf 8389501029) (lf 792724800056721446) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 1035926879402246196) (lf 13624270987) (lf 13624270987)) (node (lf 12416589993) (lf 1144027563506122806) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 124809066020952) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 1153030369009254462) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 1035953267681312868) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 9371981935014948159574) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068102) (lf 738671708923527188) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3547567)) (node (node (lf 14698143899) (lf 9372080983420424912926) (lf 14698143899) (lf 14698143899)) (node (lf 33539064504365) (lf 1022413882503069718) (lf 33539064504365) (lf 33539064504365)) (node (lf 64328477483045) (lf 7305766421785276301338) (lf 64328477483045) (lf 64328477483045)) (lf 3359035))) (node (node (node (lf 1155205) (lf 1035914784774340638) (lf 1155205) (lf 1155205)) (node (lf 8338730055520019054755) (lf 9371927869829187059758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1022421581366280248) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523735119) (lf 7674674293757002055728) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370723237347941498886) (lf 139646432886789) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 9371864826031473524794) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 6936696424625011425292) (lf 131405666967695) (lf 131405666967695)) (lf 16577667257)) (node (node (lf 12147957909) (lf 927828389891768350) (lf 12147957909) (lf 12147957909)) (node (lf 103915996995749) (lf 1022405085738827788) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584816600607743361050) (lf 5903651740395191353366) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303)) (node (node (lf 12684845205) (lf 113254932594732) (lf 12684845205) (lf 12684845205)) (node (lf 8523341883) (lf 1022424877887946778) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 7010555469509138186272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227975))) (node (node (node (lf 204817) (lf 126452763508780) (lf 204817) (lf 204817)) (node (lf 56628540203047) (lf 8412634130898297126964) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047159881) (lf 1022431477239513148) (lf 7047159881) (lf 7047159881)) (node (lf 15906709681) (lf 972874282710007856) (lf 15906709681) (lf 15906709681))) (node (node (lf 1187857) (lf 1144016568994218042) (lf 1187857) (lf 1187857)) (node (lf 97318524510375) (lf 9372080998813587701818) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 7010438366023221690382) (lf 14027448465) (lf 14027448465)) (lf 2089211)) (node (node (lf 963857191810515078) (lf 927828389891850270) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 1022399588314824718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1040471) (lf 7010510428015306260502) (lf 1040471) (lf 1040471)) (lf 3162395)) (node (node (lf 2214846491) (lf 1026938369496236076) (lf 2214846491) (lf 2214846491)) (node (lf 105015844126878) (lf 1022431475360464928) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257893) (lf 1153024869437767712) (lf 15638257893) (lf 15638257893)) (lf 3375461))) (node (node (node (lf 1384593) (lf 1035923580733145134) (lf 1384593) (lf 1384593)) (node (lf 3288670247) (lf 9371972909123995729972) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 1022431477776384068) (lf 14698520779) (lf 14698520779)) (node (lf 974899) (lf 1153025970828460092) (lf 974899) (lf 974899))) (node (node (lf 11879456909) (lf 981902375571374166) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 9372081008709192351820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564352149) (lf 738668410388643854) (lf 14564352149) (lf 14564352149)) (lf 9445881521099734106302)) (node (node (lf 12416393365) (lf 7896134291938117009438) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 140752723230734) (lf 105016045559963) (lf 105016045559963)) (node (lf 761889) (lf 8560145016600784257046) (lf 761889) (lf 761889)) (lf 3440941)) (node (node (lf 88521357615255) (lf 7600869301964008489006) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969646010416) (lf 1022431475628900388) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1958125) (lf 1153012775078117412) (lf 1958125) (lf 1958125)) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 86870478651422) (lf 1335431) (lf 1335431)) (node (lf 270353) (lf 9298077843139431333934) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 1022418282294476848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389500973) (lf 828753597075750950) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 1144013270459334708) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1144031961552699446) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 127558583386204) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523800631) (lf 972881979291402302) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 1135033558256893957) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 9371972930014716657754) (lf 1482805) (lf 1482805)) (node (lf 1108004270018969750) (lf 7010609506107596963860) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3227913)) (node (node (lf 14698111115) (lf 963865983540641836) (lf 14698111115) (lf 14698111115)) (node (lf 8389107765) (lf 1022431474689376278) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076771388835266596) (lf 1153035864151556122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522875))) (node (node (node (lf 1105927) (lf 1144001175831429150) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 918833285130797108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1130517868027969592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958095) (lf 7969840213335401267248) (lf 1958095) (lf 1958095))) (node (node (lf 96217938927759) (lf 918836587625283642) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238059478307651596) (lf 8043744288718243676218) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 936862535504150670) (lf 1153011673955860492) (lf 936862535504150670) (lf 936862535504150670)) (lf 15638143161)) (node (node (lf 30238650327059) (lf 1134993975837818910) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973625493) (lf 1022418279878557708) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453651968154) (lf 6125039690877872898070) (lf 137453651968154) (lf 137453651968154)) (lf 3178773)) (node (node (lf 12684894349) (lf 139646432886828) (lf 12684894349) (lf 12684894349)) (node (lf 4228243487) (lf 124804905271322) (lf 4228243487) (lf 4228243487)) (node (lf 131407143297191) (lf 1153018272367902752) (lf 131407143297191) (lf 131407143297191)) (lf 3440973))) (node (node (node (lf 598057) (lf 139646903238700) (lf 598057) (lf 598057)) (node (lf 88859811120685952419553286) (lf 8486430114392524308532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012103) (lf 1130531062436134972) (lf 15638012103) (lf 15638012103)) (node (lf 17248886993) (lf 7010609525898806263864) (lf 17248886993) (lf 17248886993))) (node (node (lf 5435957263) (lf 1035940071326973957) (lf 5435957263) (lf 5435957263)) (node (lf 97318524477583) (lf 8043744298613848326220) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 7010456380421731205134) (lf 1728595) (lf 1728595)) (lf 14020088513050675347548)) (node (node (lf 5972893719) (lf 1035914782559354910) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 1022408384407977998) (lf 3825639449) (lf 3825639449)) (node (lf 1040415) (lf 7010555464011580047382) (lf 1040415) (lf 1040415)) (lf 3195173)) (node (node (lf 34636831121423) (lf 1026940568519524396) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650795946142) (lf 137999447457824) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257865) (lf 7969849211738563002400) (lf 15638257865) (lf 15638257865)) (lf 3424615))) (node (node (node (lf 1646761) (lf 1144009971790233646) (lf 1646761) (lf 1646761)) (node (lf 3825541157) (lf 981886979388424246) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 1022431477910601798) (lf 13893197963) (lf 13893197963)) (node (lf 2023651) (lf 1153030368875036732) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 1144031962157006934) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 9371909873022863589454) (lf 3288703017) (lf 3288703017)) (node (lf 118761350267028) (lf 792711605917188110) (lf 118761350267028) (lf 118761350267028)) (lf 17249067261)) (node (node (lf 14564139161) (lf 9371873817837565493278) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1022408384810631188) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241853521) (lf 972859989058846742) (lf 6241853521) (lf 6241853521)) (lf 3440943)) (node (node (lf 105014166282391) (lf 8486313017503677579310) (lf 105014166282391) (lf 105014166282391)) (node (lf 4765294659) (lf 140754334023716) (lf 4765294659) (lf 4765294659)) (node (lf 1941675) (lf 828752497564123172) (lf 1941675) (lf 1941675)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p26664 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x94c53e8bef84762fba295c8cb0cc617ac60386d70db22c8c30686030a9e15345848b19097a130c29580f11e011ca63ff872891f7302c2b1856711f62bf404080f10985302e4858b0f010215ac07884c31605301e46586630bd63e8c36c860d0c061544485855b0aae2c0c58784c30a5603c40404bff9f622f92567c17d11d703ec04048cb86763e8c342867d0c0619a433386c311d60a5c07f88cb17fe0204783804f0b862b3c49148cb91962ffe01d803d194e2ffc2cc8c7c919703fc33e86c3052e0bec47580811e0e180c342867d0b86013c34986170d860d6436b86cb0db62b3c4658929072a0edc1fb87d30dc12b3e6538c1d0b623222525c25718150cee7d186850cfa180c19d8a4b159e178c33486670b4e1b0c14b80ff007a02047838c070db6318c1d083951095301e30186850cfa170c02786db1246233c603839310b9301e62f8c070b6231527d1c67d0c0617a43338f9988ce1b025a9c0fd01012b3e19d86db159e318c1d0839513852b3e19d86db159e27a41c98c6294970cec33e86db11d6318c52586c5189205f41f78be49497178c1b18a4b159e0e4453a4a4b86c6178c480c39f072a292a475c67d0d8205fc361433b8cfa0cec3628faf11d605f45f248eb9f5e19f419d86c30bd217ac7cc8fa317ca23ac4808ca291d71834301866d192a2d4c07d80811e02012464484c116f212a44754faf8cfa0cec3618c491f5e3ec664a858319453ebe33183f318652ba62a88b0a92031b642a3890109b6152c57449038a5e1b12480c9031202020257dc5630ace2bea7d4c2570dae1b6c1ec826f18150cee19d86bf1f513eb678a84fc8e431c8409187f10e893ea634386db09fa0cf41d64b53992a183401e8037093a31f45a9848d11b90cee7cc8fa30cfa180c33486670d8203fc233817f194e1b5c14b8fa70db60eb4184831f06762ffc1408fa918e63eb41db88c69f5b183c3018f0701023eae02482f89f530b1436c86d70db60f6c17082dd039e2de460e82291f522d4c01b80811946151c4814fa9808200bc04280d90166090439b87618ff21d827d3c919123a02027ccc6db1f320eb27d2c0f301013e8e36b8b290db2154458e4fa19d820fda7cfc3b718e53e760bf80809f37159c57e4f998d0a19f42f186c3067616a27cbc4eb080e10ea7cac27d04793e4e18d831908e93d0636b86491e811ba636a86e89f2303ec1124f8f89ca14ea7c6c17f052e3e2e07f80809f131eac3cf4f878f263e163f987e09e531b4c1e38f289f0710e42e04f81901e1e5c7bfc6cf0de619dc1b54ec59de2200229bc6d307623ca20c1c6d3076a060c762836d0be614da762c3b51d89108e2c584229efb03c40674f7b8c121a2c2a04f79863213ec7bbc41700593dd640887a29ee713442604f7187423dbe17e83fa9edb11940404f3b8db63dac1c58eb906320c6c79d47578ffa1d5a78ecf1d00c13dae36d8611055a0abc75b4f698c4e199a7b3c63d0de93d9632082f09e731ab437a45438db61a3c18c831b1e72150a7b1c6db0a7a1a3c1c647138e26200a7b0c6930e331c6440086e09ebf0aa43094f5d8196130a7adc41d09313d6634784fc8f9f20443e74f578c7a1bea7aac6cd0c3e0e8417e86e507f61f4e40188050f491c5638a87d289cf139c274802c9ea71b6c1e986fc9ea303041844f4f85320c2228fc6db03563b1a28cc51f0d0214627a6c6390d9e1a7c1e586f29e9711fc23d802c9e931b3c36f8f478fbe3d16367869b0c621bca7a1c58f0c8610e435785c89e830f4437b4f3f851e0a242d447ed8b1e164c13545f58e321fb42fa4f3d8bea200440887ec9e77120c79cc481005911d623c847500593cde2db88149e6b16442c9802c8f831fcc3e04f338346069c0164f3189c61472797c6cf0de53cb636d8f269e57032c15483cf05e91f7e792880e8b6f1fec3ef4423884616da794c31106d53c9e0ca838c9e4b204440047818fe61e02791c7810fe6205a790c2690c8a09b278fc04d04d2191477b4f1d8fe21c8278dc4010879063e275853c831b063c003818c8223044408786909e330c4c1c24f178d061a3c28b4f15807205dc0404f138b7a117c78145bf8b1e16fc3094f1184560932787c04f080a11cc21d4f0d8b1a164420f4f0b9bb6112c6f14f03809a3c0a784c2850502368a000c00900020acc11e4f07809a0a340404f0588ee184a781c26d005610fa780c04f08be020277fc34906c93bf60d781b306913bee0dd81bf06911d7e3ff875e9def0a2477b4ef982f6089277bc04d045609b233cc04d051609ba29bc6790a6d3bd623480809de7192c26341a98d5614a428b41a5834a06a40164ef190221e5a777c43300593b2e2c486970c363b2a776c35b07f13bae18983488ddf1b543774ee98b1a169a773c74f0ff21cda772c23b1c0d3b8e17d82be9dc31b640cb84770a7d3b7e2728edd8db211dc2a04edb8272071a76cc6d91d93065c76447a98daa18b437747178e2e1ea276bc4630d813b5637285ef06d53b3636c8ecc9da71b647644ed18d2a187c1d186e09d9f204c3ccc8050f313b36275847d0a753b2e11d859e9d9311f4763c4eb0a851fbe367863905421bcc2fa8813100a1fba762c6d103060dba761c2fd0c720f041fb86f31d831e8c75fc811101d3af630f83a10dc93aee09c83449d731504347838a9d6f150427884f30059) (q (ReplayFast.packedGroup 6 0xec5c18bed064a30d21fac839007a2ffc19d8c7d07ea1f843788063002e01c47dd826907b23f0c717890910e621a443b86170d260e547a3490992120e5446482571141242631c86cd10421a7c12b86f3122a203c30b8f60915f18fc33447e187ea00f45ff8063002e01c41348fc30fc20ef41e088648fc3018c038801704d21f84439887710c6185c3498c49071e3d1a3f0c6cd007200ec3f08895115e0c4c624869f068e0e3c1ac8ec310ad1f8631c869b1e8a205c3f987e1121231241c78c0a9213223c44182571211312601c803b1dd5302e7a288170fe61f8434d86391042095c4848e29074a223a410c8ab0d263f221fac3f500c601c400b82691f8600f45ff8c490ef7018c038801704d200ec01e88b910fe246449383d911a60ee42c486350d46095c7158df5072a0a942cc8537181616d21fac06300e2005c1348fc300de01b4410821707ea1a9c37b83d304490fd601c803b117221fc44e892707720c4c31a825706920d1c1c7835910be0a8417e82d507ea3dd43bd48219fa21a9c37b8039007620847d488629043018c038801704d23f0c01c803b1fa63ea444a82571b620f4c10d88209fa700e401d8fa911053f4601c803b1f52227263ec839007a2ffc031801700e209a47e18fcb18f93f3e76083f89f9701bc18f807106ca018c038801704d21a541cf8fcb10e6219443b86171f9b0ef47a34fcb873e1a5436683c11f921a7c1ad8ec31c46095c42b4fc9915622bc30b8f4698fb018c038801704d23f0c01e8bff067631243f1c06f063e01c41b28063002e09a445c887f12321e5649383b9061a0d6c2c486350d46095c63e83550b961e542da87ab0fc53f1e01c803703893f1615285368dc71b343714fc38bb21aa462a4fc18c3e3d1a7dfc61f1e8e24527dec5d91f0318ec3344f258dc23c947c04fb99f7239d2749cea70b323a4a7ddc3c1076e21a27dcc5991cd51c6638c87969f6f203438b83f69e8f1b347a386e09f4708ec7d14e31847638c27dac6bf0a053ece40c8f449f0f3e1c70e4fb18d1e14027d7c03900763ea618983a506913e8e30d85890d2e0e74186835b0b3a3e7e1958f9b8fb61fcc3c44ec985460e4c29b4e318d2e162430d82fd05420e742ce82bd1c431f643fd877691e30bf44784e1d861a0d6c1aa4df78c0e19b2653c7810f39327611d8bec992b09d460c4c8985b60b841c64c5f80c2317c05446f78c7a1bda63ec03b007a37cc71085991c39315631d85c290730cec41c892b18931a9c7b34c1d9de21e8a484c589007600f46fb85b50b3238c2478c2a105a920e619d855b107223c247cc4e50a0120e62af85510aae20e44848ec911f12ffe2c685e30b4d232e036807106110cee465833a91cb149c28b48cb807200f434385008e3f1fcc3ed45b38c6216ca365c7f90e3e018219dc67d1f46232c2f58603067619b436588e517fd2f9634986170b120d1c1a28239071e16743708ba98fb21fec4034b7982e20202475c2dd04d5239656787410d891d2e3fe874a8e8305ec47546cb8c061834024804f09821b2c35f874116f223923fac8050fea19ea5bccc95191212a45bc48e58d0e012c027867d0a3a239464e850b19111d060258ba88d9718340248603009e130402586d90dae1b2c5d4874106a231223a0c04d18391b2e45488a70ace22f219dc8cb0bd63e8c3318c5506761b2c33e86c50d0e3eb2390c72100c11b2e64e8c330d0e19f4307860300960124026804f17522de460e82f319121474165850b10dd14ae3ff874086773e8c19d88cb0a56315433185cb01fa30cc3658be498e701840508c5f8e521c72365c6930c2e1624365868709f6102c2cd87d90ff6201c1f886e098ab198c35f8c5501fa312462f8c3298ab1afc33185eb189230cc62a808102fa317e1f98be498ab180c024860f009a0bcc0258c4918662ea45bc8c1d06a20b2c4334c07820a0512561c6d715862fbe2a6854f0aa22bfa561c6d90dae285e2b5867996221554582456b8aae156c57c452b919617ac7d186d90dae180c295866d0cf2285c33e86c50ad6135c29780808ad719f436285270ad5299e0b9814e949710fc2634a179216154449646798cf21b5c36d89db15ae0ec455748fb86ae20543c8c7fb0f2119e646586bf0c0614ac33685d90bd60cec7d18ac3142e019c0bb81710cf223ec136802b14ce165434384d11495299e33c88fb18e60bac5334ac38c0614ac33684d701e6019446586bf0bb217ac7d18a678d0e19f430786030cf20bcc136802b087a145c2b54a4b883e13fa50bc6d70c1e180c0408f07009224b41798a4a8e671ff439948fb8dae1a1c33e860f0c061b6c17982f107b6032c28d856b8db21b5c2b58b231612158458c456b8ad63e6c587456b8ac615ac58146798dae1b6c50b452b919617642f5833b1f4619f429586c5180e19e41b1817111f5285e1ec8c7291f7165412988fa93b70edc1de8a8291f71a1c33e851b0aae1b6c1d68ac314ce276c1c88bee8cf317ac2ec867d0d8a301c33186d90d0e18343018679060e0204780804b0a3a23ea33cc5eb0bb219f43628c070db619e45258c5515a6285c54183c11f51315636b86db07b23e7a525c6d70db60f64491887d116a0f045254c0b9f0a1e72603cc070dae1b6c56b8a3d07662cac4968fa9155d301e36b892d0db62b5c2ca8307010227c41b18393075a) (ReplayFast.packedGroup 6 0x1c24008436b8da60daa1b6c6d306d90dc636983708dbf1b3436f46e78d9a1b9a372c6cd0dc916762c4859c8b3f16242cf4405809e1012533c04b14cd3c960248f7c98ab163c62a47e389a21f8a3bdc6270ef50cee36a833a9e43013c7cb4f1f8dae3d5a78dc6d71ecd3c6636b8f389e270a2478f4f11809a3c82786c58d1e7d3b5e0278f1a9da3192c7954ec78db23b1a0c7c6d9031d3a4e36d8f189c570a247884e13851e3c4a134c04d04d109ae026826a84db01341364271809a09c221fc04f087d10f6027843c8877013c21d4441809e110237cc6d70df11bee36b86fa8deb1b5c37a46fd8dae1bf2137c04d04dd093601d824c8a7f1b6429f453d8db214f21c6c6db071914ee36c853a8a831b642a04e018db23e3a376c6d50dd908de2c982368813164420440d18092034206ac04901a917262c785c882a3012c0a841538096054a0abc04b02ad0556025815481a7012406940cd80920332067c049019d02be01b80ae829f012c0a745a98b1a16a22d5c58d0b55171e2c785c68b8b163c2e245c38b1e170a2e0c58f0b81092e01d824a84a700ec129424f8076093a128c03b04a1107e01e841e870b1b6c1c243878db60e1a1c4c6db07110e2e36d838a9bfb1b3476845ad8b1a16b2375c6d50dd52426024890891431b34450479780761e5a5ffc62317fd37d636c8f7a8fdb01343f64df3807a3c3265fc2b7056632fa383c707002136c60668095012e184a090c061024214ac38e4da9887e164420386909a9f1a4408e8c0a9977182c15782ad0d2231f627684ef0059302e3058609013a3cd2581cdd71cc60fcc7214afd86b63e8c11d8dfd0b6237ca484c0f309622422202c4050879292e33f86c09213025c06748e98092013417948dd8bc61b02464c61b04760af2463c55f0aa2262a450c6d10d9e2c8a441c6ab0c7e163c2ec8f82903b2074428c04f0a31212668482cb1c5d20e62ad855715f9169e76b85a6906b1aac36248298d56149c3624825804a11fc52548218a4e146240ec6ab0a32146c203843c901f156c2a88b02900b11fc063809c90071a0c3f9c6c10d8605fc1b247e38c7e11cc261479f89ca1a423cbc069003e093a3bdc63f09a219b238cc63f0bd2135433346f78f3e1eac7d945b58b1618d435182570b691bce3668f248dc31a4c30b85bf8d9a1b821fac58f1f85018e1fa864110721b3401e8bff0676018c3bd86f70e32231c42882a3076e22ac34f8f290f3e1eac40c8f450de6245431b858f0bb21aa42e18fbd11d2199c2e082d7095e16fa38cc8390dee0fd4031803d17fe185c34987e30e320ef41db88a08e331dec36686170d261b8440088110f2e00ec01e8f471c1a1c642ec8e928fc71dec36686e1100220443cb803d17fe0ebc7a387190b1e1aa46d447198ef6208442b8ec911911bde41c83f500c61dec01e8bff00de01b401b803b06761c6435386f7075e0f543f988c71156214441a8ec90f2e20443d182250fc51fce1fa883900c60cec38c86a70dee0f541d7877b0d9a01bc03680370076185c34982250dc220044018811100a1e5c3d287f3101e3b243f18828901f00e401b884906220db40c081c48fe700dc01d8845104a1f8e10d87e307f60ad465d477b87420e5442447198d9a00f45ff88d31232217c45c83950c2e1a4c38c8ec880c73ebc41c83f500c61dec7e88909007a2ffc44786170d261fcc35488951f9a220a3f9c83907ea018c3bd8fd112121b3401e8bff111e1a4c30b86e110022044407806f00e2220c1b283bd0d863d142ec88948ef71a9c7a04063863e20e41cf80630ef60eb4630477b80c619fc2c78839073e1a5418f83f5007a2ffc03780711e821dec1d783651b611dee1fa80630cfe3d04304860b0d1a163c41c839f0d2a00f45ff803706760e141c68f27034206cc250877b11ba246441a89150c3a0f0c7a3406390720e7c18f806f00e2018c1d6836518f91f6e3c487798fe61de2031c839073e1a5418f83f5007a2ffc037807106760aa41b280630fb61a0c35386a9070a0e3479381a103661dec48c88ab10a224541de8fc08fb701bc18f807106ca0fd401e8bff1e821f6c48c88ab06b60ef473347db87ea3d04037831f00e20d9441c803d17fe302c3618617073e1b3434a86e110121fcc3ed85890b9617642ce881d04760ef44224c0b80de0c7c03883651815018e1cf8695007a2ffc1d783cf07a2380435486ab1bea00540378063029e00ec40e88b910be20f447e835b047605046a74e01875e0e7c34a803d17fe36a46d8cdb11beb24647df88509b6320746054da98c8217642e182dd1f79207634a8617073e3d1c01d8857103a3f2263ec039007631267048d25064a398a605c03b1172217c40ec35b047638023bdc03b0ef6302c1e1881d106208ec2a38e12981700ec42f883d04761f8e10d8da88ef7185c1cf8695007600f43bd8f471c1a3a4c11d85d910ad1dee01d885f107a08ec10d8da687eb20e401e8bff06760fd43f1867f0b1e302c37b877b1f7631c2605c67f1ece0f62434c21b17c51f8e1fa88390fc624244348faf10c524261c783a11892210a434c06300e21fb42c78fd310d2306c12b83a5112921a62c78c051892095c44a47e387ea163c41c803d17fe0cec7e5867f00de0c7c0388365007a2ffc2c787e30dee0f4c434839f0fc20ddc7e3486980de01b411247e18072))) (q (q (ReplayFast.packedGroup 6 0x14c02f840d0e0e089c1148daf0b7a09ac1628302a0f70ad483d8007010a33ac0798ddd20ce377c02e805b09f234446f08123091e1d1439680a8a0f70ad48338ddf00ba016c27c8d1101421cac3a1907982520c9435f8dc2a0ef016c02f9073001a08fc83ac7610e560282839d0671bbe017402d84f91a2241c60508f1d024541be2d1824ca0db041c09140a580b6017c165808504b60294835c7290ed541a62978ddf20cf15cc6f050659a220c9482c506383e241863f3905f8e9a41762958122a0b714cc265505980ba017c12081290e8f1d943a3505786a208a412e504f810a413a82ac7290e69414e688805d00b6121c24b8cb9010a048c78e80a2a0a3021405b504f816a414439a45b98d723792265c109031605143a7875a81ab017402d8443094a2f3c5e884470996114c22a8ddb1bbe378c0278ed7080210ec2dd85050a1e144c6a284ab19d61a442dc80d520a6362206ac03d00ba016c06a80930232073c068802d01e203b41178db71972369c15a80a50e561d3c3f384f91a2116e65e88bcf088e376c2298ddf0886100421d850f08aa378c76b85bb0d22144c6a285050b7216f4027803d00ba017c16290551b12024c08c802d044e0a9c82782f10ed203c479282990ea6073c04087e702f2344282ac4471bb6114c6ef8443080210ec2898d450a0a017402d818120a704240f3820f028a412c3a68cb920a31ca4051504f8886111c22a8ddb1bc63b5c2d785bd04b636ba826c18b0eae1c9a825c08b01da033a7bfcebf1de23dfa824cf2f1d9f3b3c1b54f3788fa1502777cc7d1e6e145c0a68eeea08f0a4412750458272410e1a2834905260932820c30d06b60caa81fc0fb1df140f639b874f02893db601e8f6ca0771b6c4d386db0daa40ec526ca4d072626c281dc6db0daa40e61ce8391138d40de04580aea06b0f6406583daa067154451550319752166a817c089016940b617583dea057320460a85b1193140a638e87830ba5409e6de8e570b0a394a79bcc7d0a3516ce34d8f451e6e16ca812c6830d1e146a811c11d005923ae22c88eaa04308a411e501f8d2a29aa574cae916293d263498f48934f0e841ca839f134d3f561c58fd5070d407630f86e4a03709b41795019824a405e295874ca02b1e1c19650138552401278ec72d0e891f2e78e87cb0a49404630e86e4a01f044c0a8435786b60c341ab500d8c861abc21c85c0a01708ec34b859ca01308ec19550078c920f4437e4fd7874a0c4c7eb9002a00b0e947495003874a3fda800c31319763a4a776c39f1dd93fbe7a586128df71be437d86831fdd3fe634a861f1ff13ffe045802c9ffb1aa42e44ffb84ae0b527fcc3a30dcd3fde18983869feb0abc1c44ff38d2a1b8a1b6c31106d93fc60b981548cf71e2c33d426f851a09ba7f7c60707093fb60ba84fe9fd704e427e4fe985fa0fda7f3c4e309f93f9620b84fa9fc70c4c1a24f3b83423cea7f0c1a11db93f7e1c982a306dd3f7632586129fb70ddc1ed4fd986261a427ebc38b1fab0aa41ef4f67826a3d9a7e9c6170d261b7a7e8c2ad055e139a7e6c1390a053f2e0bd80809f9311dc7004fc38c3e0e842df4fc189ca13ea3efc7df0b7d3efe117824a9f67100421d4f7782720c547bb85009f2f16fc762836c9f2b138c27d40bd855602f417a4f8f89c61a427c1c28f04d13df60bb83649ef710443d080608b4f17942d34f7985520be27bac09301993d9e085814e9ec305c40a74f5b874a0e2a7abc29706c93d0617a82f7054e09b279fc2a90709035604980d49e73139420e84fa9e5718ac7ad4f278126033a78cc6a70de93b5631486e89d8711f47004ebd8a96187436f4eb981e6034a75bc6471e3118b631686e883b733cc0ed8cdc9b630a441294c898226053a62fc61d0a963d22603c4eb0a752f9635386470de912fe30284be91d7100421f482586363de2408c02f18bd1ffe3668be48ffb1b3476a47fb809236c23fcc01b10491fde36c8eb68fe31b3c76145a78b1a169a3f5c6db1d711e7e36c879e8fd31b6c64447e78086301a2d9c58b0b651f9602688ea8e830a5c3a047d980663e523eac6cd1d791b4e0b88364800309f4000436f8da60dba2cdc5890b3508fe019823e848300cc120423d806608f2208c0350821104e01a8412814b00bc05240a7805e029a050c02f0141028e01780a2815300bc05441478086051a0a2c0430289052602181488287010c0a1412580620492059c041016502de02080b6816b010405a40bb808202ea05cc0410171096e022825a84bb011412e4259808a0962094c0310251105601a8414848700cc121425f808a097a093c031024d048e0188122884f011c2134429808e10a2212c047084910ae023842a8f1b20443c6470d8fe21c323b7c7f10edd1d8e3f887628e5b1fc439647d18fe21f9a39cc7f10e711ee63f887b88e171fe438547b78ff21f923d7c7f90f5d1db63fc876c8e9f1fe43a747438ff21d0a3d5c7f90f6d1e2e3d5878a8f871f543e147878ff61e1a3d9c7fb0fb11e863d087b28f7b1e843f547ad8f421ef23c1c7d10fd11dc63e887828ed31f443b847658fa21d92384c7ff0e111d663ff87ac8e4b1ffc3ac47078ffa1c1a391c7fd0ed119ee3fb867a80c31c94030471d8e46018238dc71d00c11c4638d806080231c44008470d8e1a0042387c70f00211c2e38580108e13) (ReplayFast.packedGroup 6 0xdaa33dd041061a19ea3e1c7c30fb941a61db82a32091419e151836aa0cb10745ff5063845609a282cc4770902107a829c17d20a303f4112462b9d7e3cba2f2c62b0932128477480f90bce1794040503789ca3faa800c6810d8d3e6634a83990b7d3c2e0d08ede9bbb13ac76e4ddb8db640026ecc5eb00c602026d7c6b50d2133ae0f2904e8ee70c9411e477182a61d5608b81150d211d26212873d8f5a1cf2398c2a704ce191417847118b7a1c42251c1050249126e25185fd09351cbe18c82ad07151c2e2d8825a8e0f000c051464d8b62096c21587ad0ee516f63a58723028609640e782c5019916ee070802f0086041439045b982f603bc7b645a58caa1934309410188ca189c08044c58f5a1d5225fc4bf0989168e1e083b307722a122d0c4110f421cc2006c143001a0962288c4410245143e27281970a7913d634084fc88831e843a4440d82ca41b219cc4691f310cde0898a66860739540a8c5751cb5035622586ca814b36fc02fc5771cb5017627a869080a7016c02e906920ce377c0298db700be03fc07880f71bba33ac65c8447089a02146ed8dd901aa13e46888de1066e123c051872b0e4e1d0c3998123016a040c08281cf02a2351202fc0531b6e017c6ec8451089a378c3318ddc80bf014c6db9069007a017c6ee844708aa376c6f182991e01017e0298db70cc63c2c181848700a636dc221803d20d2013c04082911b4e0a2c6d78229052e370c0528cb91bc6419c6ef805d00b6017c27c8d11064a416409485cd0e7e1d14391872d04b6028c1628083010a33ac25a80d08607014c6db8443007a41a402780810522369c1458daf04520a5c6e1840120ce377c20f84f90b2a4192080c5a1083d02f6076903680a7014c65c80a520ce16e46ef40a5a0ce377c02e805b0886378c785845508a237746ec80f9092e13e468884dd094a12d467580af011a362408381eb205e048c3a1873680a70c0c0298da700760bec8348443014a009c00e80bd052a02040808ceb01e63774226906f1bb1040600e8443007641a414a8081020600a404f80b102020ce46ed84451bb2168c829841e867313a46888443179e2f4419b833886f704643484339852a009c014843f0b76175c3488317049d02f605281030042009c01483031a22014c6d3803b20ce377c834805d00b6110c5e78bd11bc63c2c22a84511bba3764091873f0e6602f46758085066e414c83988eb1f66107c15b8643094a12bc2d28dcd016e02d430982c503d60ac41bd8d88817b008400e80f3096a03440408fb31dae191413285110b85029618180531b4e0bec8338ddf088602946f18f0b08aa11446ee8dd9017a0a2419c8ceb096a3ecc76b851118a90ce66d78de308a2376478583031a2241a402e805b0886021419b82cb1f66129405b873702a61d0c6a28335820a048a05ecf0b1bc611446ec840108aa37740278d11007641a42218bcf17a202040798ceb066a107c2d2833711d63ecc32184af0c2608b4354802d0b8602f41344337a0ce377c02e85050a2635140829062866b03cc6758d1120ce377c22184d320a63ecc08285131a8902960298da7052a419c6ef8bcf17a20cd46ed84451bb213d42d186b50d2208bc052824e866b419c6ef86b500a6369c8338ddf08862f3c5e8840d0882376419b8339066a1a4219cc04f0d1e143c2eb8da8866f014c6d3829520d200ec780844d1bba03cc675833904990cd60298da7014b0cdc19a80a488830a548338ddf179e2f4427a85a30d2208bc126440d80a6369c14a90671bbe2f3c5e8840d1bb213d42d18691081f08bc127440d80a6369c14a906900763c042268ddd01e633ac1258339810a014c6d390671bbe016c02f8443179e2f440158227045608bc6d786910596143c6f0843f092216bc051906b04b50c0e0298da70076419c6ef906908862f3c5e884f909ee37642288445089a378c6ed8ddd052a013c04083030b761a441178339049502966e683ed1b850156293843e80a71cbc6ec84451bb616f415a80a5081e3444383828f1b5e08a414d8dc320ce377c834805b00aa014c02f8de1092202a439587610fb208fc190840d1b9a04bc0db8d89010e1c2c08484408e5f103c688906709f2377a383c03920ce377c8348f011bb6111427c8dd8881f16f405282b520d21c1c397840f1bb611146ec8f6d009601246a28ceb020a0214839472f80ba016c004800d20e1103e05285bd20d2013c15a87071eda37648338ddf00ba103c3a29078881f016c02f872d0ec602a4207823e8e0f017402f828f053636bc6e18229064a04a43a3823c8b7b0ad48338ddf00ba016c02f84431bc63c2c2288dd9080213e468885bd0e56028405480070012121c091841f0e8a16543b1823e8b7b419c6ef84511bb213e4688906900ba1d0c0918103020a11066a2826b8a26054a052c2b5014a378c785845508a237746ec80f319d6021420090671bbe110c27c907320ee344408285951a8a107c28984d31f65029683d8dd9089a37740798ceb010a0ad402d907500ee41ec6ec844d1bba03cc675826b001a11146ed82b520ce377c02f8443047e103c18185af0b7a02946d7430389ae1102135c085088a376c15a90671bbe016c02f844301421cac39787270ec21dc43998303047e089c1148daf0b7a09ac1629051094a11062938440860711146ed805b00aa)) (q (ReplayFast.packedGroup 6 0x11cc7ae51878bae170e35485c2a30b0f3c7cb4437809e10dc0165183809601241094f639ec6184429f51819e1a09b28bfc195071138fe71f83e51b7545f67b58543071942562d6909504953d763258f5ca2f70aa41e7838c8f270d5416a87810f25421e70682b919953e5e1548e928cef06ac84345f18d3e3afc7788f2f0be214da1b7c6e110023bc475f86930c2e3e5c1b786770be23cba2cec6170d2616728bcd177214214f429f84f3090600b28bbc4f1090214ea8bac72f049945ce1ce82fd054223228b8c35b0762397a8b7c395054a1b847628536a2db0e542df88011de20edc34f85370be21f7a8b0c8010be245823efc7df1e5d419e187839720cd37662f48dd8904b1a3c41247c982ca1f2287ac44521e9097613d825c8c9b112c3264cbb8db632ea6d4c04f1b5141d634f90748f5f115c3d7514b81b2452a7bfc3931efd42762a8909c99d703646755165862245925a9c04b16a50b0e0b182c2a1e3037c878442788a2109a285c15f0a1545ae0b08122a09f036482745b9853616e2385c27b0e151dce13f8772a04309d48105169852209323f3c1590fcd1f9614587e4a0c70a2483150c981da43227d9c4591f650cee2fd833a9e2708ac7894ed788b23b5a715c03b1c55459e32580cb05f141d61e390751e51459615183c706d5452618b914888eb11d47c9819907153c6e3538f1aa2c7088c1108080a2c33bc41b5515f8bda17bc8244f9d852e3e728aec41f004a02ba8adc29104954566021815f0d95455e13d8599045208fa8aac6a90b81454e31f866b22a317f4261514f8c9613023d7c287082305ac3654005806a1ebc3658005082145363038611098d452e248904e9deb1d0c836409b85323bd204cc09b0132184a8a4c3150059451e31f8473228b189c30951438c3a11c42a4849296a705bc5a94f1b8e063c6a7ecc6db1fb145060ce81991e6944fe17280f10ff544f62378492a2771a0436251398b22163c345867f0a2e0bde22d843c85df0bdc30382eea26f18a4377513590121c7c2cf513383161d5c39f505f820a417a19ac159066944c6394911aa25f188c2d4505d884a41743da437b819e033425282c50c99046e08d837aa25b123c895c08501b2028a894c22904b139062c08e40803b007400a817908ce0202893c45d010143c604490f0a23f119c89345a1891a168488f512782fa03f48805125898a10a2876c17d21d91f26292905d0f91448e18f8124a243125c26e511f81ca1234051511d83ee053a88dc0870145446614d8080a22f03bc11250d182fa089282fc15920be434288ac28d06c9444e2fe84c6a01f07dc8075111810a036405a510f82fa03f4886c1cf0449442e2f186230cd144263818f1ea20f117421d510587fe1434212510389ca14f241ec83f107a020206ac04701a9440600a801d010143fe009801b010143f624880a2a1f7119c07e84dca1f3100c20f50f78d561aa421f50f5808e0ffc7bd50f38c86170a048c16120d9023e04780910c25425e1449096a1e312a405a50ef83ca40ba390c0310e41109e1ff85b1084d3dd61038f74a1db00dc07a8080a1d712c425b8612a1d311141ff842508221d643da50e78c8e1bf27bfc3b705463dfa7d0c69f077a0d6c7d08f2e897312e425d861285cb0b6c17286128a17142c0a242c3820e0c9409242bb857617bc161425d808a112c2d8871d0ed20972120c27504520902872c29b052616a2871c4e30a4e13fa870c4dd21bf189c2504ef581fe3bd286ec0890165308686e8c2107e630d286ec3ef07e2307a86dc0931e69436602581131e6a064c0a74b7d96fa2fac61a83271701435e06d8b6ca1ab0c8c0b18124a1a304140a14c95a1a232545fd50d3810e0282823c58d0b26411a5c1c0eb01ba2db25bed0d317060c845be50d386460c945f650d1850209ec5f350cf806a00cc5f950cd81c203a45a450cb867e42b2864c08b01a1431e3a88144a18b14cc5d250ad8b1a164c85650c38b322f4a860c15b028942fe0238043173937ce33f868b0a35030606084c2992f37cc2c28583192d37ce64685811915093e2c68593052a093a316c62d1be542f63c1871c9f0f1a8c1dc85b504ae3e1a85dcc9b192616145f150b988c2107a852c03921491e865fd8b8d064a3112030c0610f42105285bc325171542d662283f3185d42ce5f58599187142c65ee8c4307e630b2857c0f909b942b6149824e8b77058413d85baa1572f245e0832516f542a65f18c4707e630c2853c29b06c94296086808d1e69428e3808f1aa143067c0cd802ca13f0ec47648c1d07f542762ab8abea13708cc18e426b82e609aa84cc28d04d9425e115824a9c2b0b4470a45c785160a642e349fd8d2a1a4c4fe438586320ab41c24f838b923e0c2e050958b5a0a54774509381ee03fc24e50918d661a42847c0f5093d42360778f74a11719743298612a113012c0248214a10706ac2a19082a10f3dac1c55085882e1262841c1ab1ed60e322a1c68f0a85094e1498252a0d70fd47de9081051641aa840c63b0bb2199a33dc7390eb919c611d867a8cdf19c42fb866ea0ff37d43094a678872403483c85210b92299c147802704d141f60b881548a8715042418542a0f713ac28b507988721abc28b50778e2616fa83acf8910323cba839c1ab1e6d41c61de8f2ea0df0a44184506b81fe0c223eecf2f0be2) (ReplayFast.packedGroup 6 0x3dca7a8cf5d1ea1497622e84670979496e2ec915484d711741358513005210ea92cc69f077a387292bc04b009e148292ac48f0956413a929c3f107d639da893c04f224d49462398497249f1004260433789d60cda926c3b720cd492610d9248994f18d4653524b8c721bca323c647098d1a8622d843e88471a8421151498db218242419148a3831b648e085409e7b162430b8f3d0dc145b62cf87b3100e1b828b2c8091f8b1c7c7cf4f718d2645b2767c2a307360edc379c6f31ee219d47674f719e5e19cc37946e78736459230cc6190d2615243734ca7878a3f1412b8ca705a91f4e14a824c8f470c64156838c8c5718e47b887d30f4619cc3154d51856a3542319c2b5166d108e3198422a4930eec7765247811a00b27a4c6171e91468636c91a0a4170a8c1c9836aa2c30edc8af920b22c216fa922c03b00720d1a921c1951eb519e65f78678a48315342aa8a9289df11cc2774c1d87263b2460e86489ed70e047b547d39f861f4c7b8523f88be10f291ece4d0b3237ea91bc55d160948d62ad8ab8a3f30ef48fc51f38c7e12f28e1c2c101c60af28ccc1a123e63d6a7b4cf6920321dec07b8f4ea2330ef47a288dc9f733ee4701436f876e0dba7c1c4351f0542f634f91e29f1b19047824a678c86299a76ec4c9238538063138f5e95ab178c3374ac98f0e0cba560c63d0d4e169a55dd0bd0ba1271622e843e92d71aac36348dd95822b244e2896b0aba380423e8aba8b4f188c2f1910b11ba169c3338f8d0d852b4e04c9198958327142a9896a950306f427e446988d244624e2ca81157627149008ac8938b27142a68ac0950327142aa8ac0942b065c76e49c5a46a27142b391fb1591271691a8a810d3e2b545698a15077a3cbc409871323f62b242a389c4a4671c14851c6250dd12b5655d8ad508fa2b24851923695ab428c56a8e012465428e35690a2a4770a9c8cf523982fa020422e8467097d41c634f9070a397138c293851a938b1f544e24a15a396285431c92359e362b528e5d2352396065c56451cba39648de2a88ad4a46b472c56a863715763b4c919c55115910b5e145823105ae09a23b6c6a70df900363a7876d001948c604280b282ab05540a786ab0ea948be231803d009203c47ce522d87d6399a338c39d0ce1474e23984d109311fae8e987eaa4571c343ae8188a36b0aa40ca91b49f27189c8bd868d1f263d7a914c1390691481e1ac92269ff33fe41d1823b240e201a913c3a5244b04e47f14f6989a218fc7b44fdd85523f72911c44f08a6450a771c09f1dc548860828720a36346c4764521d8756473e31286ee9ebf1b6c7af519f8db2467a782c6d91e09402e31191ce8df31ab437c4f9f8c36402a2dcc0490b711fae1d481a1243a1faa388c0450e210dee13d837a8807186c805823b1f3d025e04b8402a27b119c26e44ef89a212f216ec2dd09dd3bce0658ef2899b133489e52198112486290fc2a506d510e63578438a43b17f437747dd8f221f7236fcba90dbd486e200841ea433079426551cf8c76473a7f7c5470a962732387c63f1fdd0906019870f048104de27d84fd083604dc04052138c96484a90bc64105e5485628284caa427032c1794439887214828f1c311078e478a908c5fd0c0a19a22e2c63b0b8910c621885c0a41f02ac23c849ea41b1abc28d416d82da054a905d15f0fbd482630282f2a40f1e1c1955205852e3c5280ad015100d3d061519074817f01dc05f8f40a4071d540ab5201832e46f219bc1970d5e10e483c83370a41388671088c8a3ff3e6c1975049879218e41529048a3fb3bc43eb4ee98c463ba28fdc197031d47e631b91d6a3ef1c0476a4fc7844a3f1a7fdc2a105fa3fea8fac1a1231547ce3088540a3e3068476951ef807600e41a451ed8c3e45b28f5c7d31fd147a61e091dea3cf032c17751e58c7e134433551e3a2be45b28f0c0cb0fc5477e31c8f2e89e737d42798540a3bb18e43158800a3b70e743f847dd8f3620543ee51d989b63c1a7afc6411ebd475e30f83a10fbd469e22f851889df0a2c18444ed8a361464343868b09de13b402791a6a3ab0e9479d51d383423daa8e8cd0503e235ba8e7c5d50cd547363568f5289e713c427991a7a34e184a80cc62709a2466a1e8c313074a0f427f4c3a11fd139462c18e509e7f04140ac90188f1b1e343d14437886e3e0a1e8c3d11e7d472e35683d4a3930f4c8e2464984360eec1fc43d58c920f5437e507f8db20684154907e857f187c7e182fd05420afc404478b8f1620327f4c3b91fd1471e32083dea38b065480151c385f619aa8e0c6090d2146fe355831319763d6a8a4d1490d2146f623e853ea3770d6436351b9954e0ee451b4f5b86263d6a8dbc2a9236b0f3c1c451b38d061b1a8d8cec51f8546be1ad832c8b93013402785c8a35b09643b7c76f0ea146ae47584bca03340640a151a9820e04928d3c2ab054e00b28d2c47d1eb9468e205809f09350db61d8836ca34313ac348519f8c9611f430942bf8ef20afa8cec28d05dd45c61c891708e1f1d94387519b88e6127a8ccc11b0359465e1c989e2a32b25b41c9893ea3270fc41f18de0a0270f3c8094f058c4e3c128c8c07b00ea0c228c7c0f7015d352614b83088807100c2424cef99de07c46a4518d85520e228c5c53d0a7e1a3c308838a9c6b1aac28d4dc39cbe38d41f88dc2a313)))) (q (q (q (ReplayFast.packedGroup 6 0x1af43344ac98cf2292c4948679067218042c685f90b1e164456484591dae107c268866b1f5b0a5c304868b0bf2127c27e80f71e292b264948fad15920bec14b866520564a5a64cc44b08923262815c92922020d64345902b25be0d92815d02b0d1a0e3c9678348a52f163419c83590d1a164c2c89297083e01f41b2902b071e411294bc6090bf2127a815c58f0b1a2c9c556860b253e0ebc1d8900511b92b262c7858d164e1a4c55683390cf2180434585f90b2219ac230841f09fa136c08f8f1513de0d841d08fc314f6201c186823b15913eb649491010672426433c868b0b1a16448158fad08924a8492f866508c2107c27e8487092e136c78a8361252e40540b48047192a4b442d88b4f17f630bc07192cca5a32f9c6008b3b01ce4b3615a8810a52f440484c86790c161a340d781bd07164a5c96685b118094a8684c8679067218042fc84c90cd60a5c950807d06ca1a2c7f552a1807a1d042c29014a4bf32442d88c10a02b2f0c2d88be09f5b44045fa83390cf20d64300868b0b1a17e42c88fad00fe0a5c1b0841f0cd6309c24b84fd168e047c15a89eb136626fc349839f061a40549534fad8cf224a419c803d0d1616342c8925f2542107c96884db1f594b4630085f90cd631fc3a0858517a94a8619c841b2522320a92fd25f00fa40dc1b2525f8c121a2c2c685f90b22107c76f84fd214a3c5426d849e92530ce484c86790cfe1a2c2c6858f0b2201ac025804f1252107c89a86bd0a3a3dcc47f855511e544d69748ca4a2030a4c2c9858d049943fe30b8693226a3f4a19cd0ff22020ce40bb925ea20319e42fc8601052e4b6c33450998b1e164c84c43398d164a8419c4c7598ea16645fa43398cf217e4300866924ee199c07f82970cfe0ce42c692d102fe31ec7d350ffa5c619e430085f90d7a43fc2338666a1ff05fc97386790c0217e42c785930b221af433386690dd60a5c07f826d220243fc031802d224e24a4974cc1b0b62321a973c67925b63292972d2bb22f54b8e34584fa910322f4494825711014b6e34586bd09f531ee6528c7b0b322ff2969d0c317c14aee0d181a71e694a5e1c789a7252d4a76305868d25760e2a91fc60b0d1a4a7285dc6010c1617e418382f301e619b233cd2db0d761afc2c78593053609b4300860b25a60bc417c80f10cf23be433190ba8cf3180430582f905e219fc345868d22ce48fc33190bb03f2470428b8678a5a74b6c30586010b1e164c14d826d25a6198c17980f325ba1aec35f8c9b0af62f8a96ec2011df14b4e96d86bb0d7e19fc304868b0d1a42ec969817b1f223d740fd92dd238219e2970c2c918614b6e97186bf05364b841b292e725ca4b6c4a4ca0b07762522972d2e725c63ccc97285a29e67182c34685930b2221fc505888107622864799838ca5cf1aec63892e38d7e0a6c30583d925c60f7a972c60b05361afc971d2e124860d92970c68b25bf05dc27e52dd8cfe1a2c0ff851aa5b71aec30590050b4631c28fecf9f23fa419a96ccbf7167212345f952d78d1a16342c983ab20894a5630085f90cd630bc2c6859300ee03e41269294a5ab1c4c37052cf8c161a34852838b259d4b4e30085f90cd61aec33652d18d1613fa967c39507422722966c3ad252e269c62e52c5966e2f1415a8bc0a577218442f91408c67308401c81c1250618cc579d2bb13e118ce85890a90c1216342fc92c50c6630bc5f48b3d0cbe127c614848f15e608ec09c8a5a8c670fcc3198bc0a5970a2c3f652c98d1a0eb40de8346a52f16344f8929714f94b1e4f8839315ad4b1660f8beb056a2cfa961c27f05062fa294bcad725264a5a960cb5b16c60fbc5b252bf8cfe1b1c32f86c4a57b300c2d88c3aa57727942a390b0a5732fa42cc8c24a56f125c20f52b58d161402959cc830b0631fa958c58f0b22144c21f4c7781f64a2212ec287219e430c0b38c0d008a09745fb8bf501d216c455d425d8b3208a463b8c7501d20972606cbe70b323032957c61d0a961b92956c58d1326182434585530a762c7a955c3ad22820e32434c1cf1f2221a2954c3a319394a9e3498fc30dc20e7c4d952a5a5064a42951c49f01ee3e72950c6bd09fd4a7e7db86e0a53b45041c550c3a1862f0294dc1bb035e302a94cc54516454a5e1cb8beca52b2fec15a8b4ea5272ca411d89f0a523151c2a58aeea507164c2c892828dbf1b7c2cd528f861e0e64195528d8bf206fc377528b97fa30c415a8b50a51307fc1125287851e1fb2942c67f0d161a3434281ff03f6353a91fc58f0b2248fa941d0a11be94a0610d8992a16b42d45f0527f8a9a2c7a93ec1b7025e49ee0e08c0aa4f30ea446e52738d1a49ca610cc2117962f241f68bc4a4ef16342c99168a4eb318462383ef17c549ce09c8346a4e32fe42cc8c78a4df1a2c936c46309f9436e08990daa4d730dc61183f3179d10c62ed8430a3df17fc30386689bb747bc6ed526981f635227d2c4671f49499e6f8857d1d6549966f88eb50b0a3aca8a8c5f722a13ac62c185811d61498e29386c0a4c30e54372525f867a0d92889c5e90bd60202461c5f722252086027804b1041191e027804b24be231432384eb0d561482323d25f118a191c46b85571185191e02780490c8e230493085551185498635684eb24ad191e23e8646a4bf15342a888c311ae1ab427192569ee718fc027804908e6) (ReplayFast.packedGroup 6 0xd7412182cf0fc20b1c19c8869123a311a434c5f900c61ef448d806710d220fa48dc5f9113e42ec33f83390d86240c6ec489f8b1e164c145826c8f7b1ef4026892c86bb163416382cf0fc2090c48d892b06721a341d28af317020d6c44f926b0f7a0d725c0caf30b1a0b1c16787e10486246c495927705f60e3c19c8c3707ee2fac1e787a506ba4a0438986e125252bce16782431236163416387e1125619fc19c86610d8e0e9417d838f07f61e943898af306b630dc5e4817d079e3e42579ca7d0dc229da496c6010c160f3c7d587bc92570bec1c78a3b147a4a7c48ec35b074a280248dc2cf04861f8448d83ac91af247449688d710c21a4c8d8491ba4ee1d9e19c927284871f8416783390c021a2c305868d0b2616445d388e915e649ac1218c230ece0f6c48d82f3040e0314104802d025e047248dc3390b1e3bdc2cb92c921691d9e1678af3174e090c495860b0c0223a4346833924d61ef41ae838f0c1216342fc83a5136629dc30f8693254e2024406871f0e2e16742cd83fb056a102c3b3859705e6246c95f8499017a4a945a6491b8d7242a485d90d08ecf19fc5f086c7252a4342121c33915e624ac3008ba7059e0e3c33f86090b1a17e42e582430d8e148c33584c90ece0e9453b86e110161c542c3854720fe29c23dec68d25c91d9e1218af3174e0b3c92f83cf06bb0e9410d895284870b3c3f08ba715e61a3419c926b075a2ecc61c87670486182c30088e906ba30dc1ed8b81037a2f223b3c5cb067219fc18090ce84871a3419c926b075a30e45d985cb0cfe16341218bb1183e0a1c36384f925723094228891b043e40a2180c4f90d8d090e2e583390cfe1b1c27c81bd0b96163478492d3178a2f045e9891b08a21d9c121830120511d9e3b387bd0ba549ae922889c97630fcc0738285042e2ec41d68c3986721a345d98346976319fc2e583390d8e13e419c8c3908a207040db90b1167e2ec404390fd092200143954b818672056c0b08b991702042c1028209007249ea92fc217067249aa8b2cb9103ca2d6a5d9c60b0c0223a4345868d0b1e164c2c8916492571f845798a7d1256182c3008ba711d20b3c345868d0b1e164c2c883a51766459677b834105e60bc41ed80c50412081c8114bb3859e1f845798a7d074a24ac3058601174e23a419c868d068e4b240e081b7025a49ac6058f35018a0f6a579c7e1067216342c9831f15e62ca4128888113e12bce19c87e1174e2ecc30086950c1623a4167838f06b630dc8b286e1100e20343c3871720823bb411d821710be4a0c57951658b1a2b441e792aca2830ce433f86c2a0434594370410d8072164c2c88093021a00b2611c6010c160bc42cb8c6e97670d9c18f87e1075a0b3a5d3c2c7059e2e9c1d289a50b1a28ec19c859304a222045004ba7858e1f8451e858d14761a4c50c91b113492e6e2fc86e8924f1c14361405588ba01523f0c5f90e0a1ba22cbc58f0b2614d6147826c859f0b1c4938c4b059e0ce461a8ba70b2e14d43f0923e8a6b0ce429a8c35174e227491f45358d1a182c1c58c35174e163c9228343068a4aec77b85348b2f308c2cb8b9b067216342c7859307b6073c10281ff04122ecc6108bcb258202243f280db180a02cc39b8761228229dc53e8a4f208e1a4c5f691b120414506346902b8b1a164c8b483428b2f308c19c8c350d1a16342c7859306a230141368ef7051e0d0c5f68c5d136629dc53e8a4f0b2e46c2611c33906b630d25d3c04b009a40aa493c5f9124e2e9c44f86ef125a0e8c1cc929d11ad2e9e4938b2d965a22744d98393247e293a596c39d0722217c91f89c895932e545d385b11739249e19c868d1d7514d67b3902a859f17e437742c78b1e164c1628271058e0f64604825715920b3c625839313dd0b3e2c78593058a09c416383d91812095c19c8c3706b629ec16783ab16550b3e2c78593058a09c416383d91812163412b8b2722de2b22163c2c7059e49dc29a82570b1e1634593868d0c160e2c19c83a514f627bc440c35b0efb08ec5f545358d1a182c167838b071e0b1c17d858f0b260b1413883390b1a300c1ad83a9074a26cc53d8a7714fa0a8431a82d525aa1df2167c58f0b260b141388339059e300c60483df06ee07ec60283ef17850b3e162858f1102095c4939140858f0b1419c858f058e220412b8927059e4aec1ef926b184642341658b68859f163c12b82c50672182c346838d07be0b3c60f835b248629ea167c58f04ae0bf44f742c78b1e164c1628271181230041ef925f071e0ddc2c78593058a09c45d78b2d0672300c33f868b0d1a16341f982fd18362f0c1008b5f23820b1c16789eb13ca1c1429a8f3d13e1497e19c8c0307da3012815cb9b06a230127d1d277185d2b2646e8257143124a660d92e118e119e603e807f06c90ce633c89290cf20ce4382862c925301f403f92d706c919e619c86790d1624a44968ac91f4601f403f8feb06c9405692f8c7e9f5b40545ea4fa38b1a164419c841f0cf224a44968ac9155e163c5958b29220200f484c86010d1617e427e817714963eb433584d109b610f404089f106c229f411d8fa317ce16c45fa4fad8cca3eb2564c03d0b1a1644231841f0c0218242fc902b254619aa494c6790c0217e456489290d7a199a494c58d0b220ce45648463083e24a401e8679205718042fc84db1f3a)) (q (ReplayFast.packedGroup 6 0x28c827872b0e4e073c39980b7058a10ac9438bc30596198c5e2442b8e861eac0208be108961ebc5ed84f916f60cd45c8842b1792058c14386ca885742645f0844b08423eb4215850520f91ebe22580410d16148c3d784fd1792432c5e0828122b23d9c5c8492b925615d45ee492b8aea1c5430484210c0202c426484c1125624724a4c26d192924b6058891c9257182c346858d0b2606c494681bf03760e2c62c8b8b208616342c9825117f224a61938a4714c20e6c4d549278d1616342c8926d083d2476304858d0bf2164424f841f00d649bc12ec12f04b9246e30b86931e8d235e2c6859108c24ada45ecc830a1a2e9245dc3c900a915ae02a867f0d16163c76b852117de15aa36fc6930c2e1b7a45bc8b70a0e14245ce48b7990214345d1488182de403a434c68b09f9028682a80a090c33fbc4e7485f920e151c491480b86a6219a3ffc0491ffd1fb60858f348e2b31e438a8b850bf21ffc3f686ee8fff18242fc880b09422d1463c87ff176e14cc345853b0e2a2e142c68593027209445f9857717a606f462782b91fde278a3f6c1bd0fd9202e63c8715170a06ec3f647ff8e2a2e1463c81af0fdb15dc5e9410d80920432350c58f0b221a823f0c5930b2200dc92347a185160b7c3f6477d856a1d9e04380e301411c5608f92b48dd70b847ba4633864e04922e6c1fd04491676022827b0e35165e0b792888243041409045878c1217e424c80bc87f7064c79a43a7877a280a1aec6970d2a27a2163c0db01ce2d8212ec0392535096601c927c848745940e881d316ad015612c824300aa0ebc1ae82c712920e9c1dd82cf04ba254a1d3c6010c16163c77b904705e10b1e02a8243074e09641d88a4f06b60b1a1d3c055075e182c3468f2c86bb090c1dc805484b3090c02a83b904b201541d78f3312910ce629386c684b301541d786010c16163c19c8ef704b10ce619c868d068e49141218055075e180430583a7009a227c17a810d071a0d721d3c3390d1a0d1c922824300aa0ebc300860b05e20be4024810d0fd20d760968f35018a0b3e1dd83b112dd0b1e4e4858d15a20ce42c982510efa293a12ec60b0d1a01541d7838d04860ce41dd825d110221844a0885f257509762c689190f7a264a12cd27705e1090e163825d155e01541d786010c16096444f824314160be42c78aad117222f42c68aab067219fc4df927707421b1c16783a706ba0fa410d92bd2166258c8b38ed6874f163455583390d1a0d0c3f0435da4ee182c346835d068e4aaa1aed2770d1a043427c87e92592430a167c2c704ba2abc2c68aab0d2609644df8fc310121c7c1d092770c2e1e8462e891d0b350b1e12c866104ba2abc02a83af0c02182c12c889f0486282c17c88bd0b1a2aac19c868d137e49dc1d08c4717fa31841f4823b17c629149648347021a0e3212ec25904ba19845cd425d84ba096493b89bf00aa16345558339188a2fec1f0823b1256317212ec3390cfe172c493425984b209743828aae84bb18042fc82c70b1e1634555833900aa19ac26483af0c16090c50582f11dee19fc167838f0dc2202c38a86c70a460d7460f83e904b90d7619c8055058e19fc36385230b1a2aac2c78601075e182c1218a0b05e23bdc167838f0dc2202c38a85f90cd613241f5825d84ba161a163c055075e1804305859705e2090c505425980aa0ebc2c7859304b209c44948a0a84b30ce402a83af0cfe180430582f10b2e1b0a121c8b9117a01541d7860b0d1a168c1df838d2576258a02ac5f900aa1ba412182c704b201548a08339215222f433f86c502fa0d72163c055048622e445e85f9071e1bac46b8aae84b30154630824304b22abc02a90a284b3015419c867f0d86015433185cb0b1a090c55586930c2e49dc44f82fb116e22ec19c8c71188e2ff460d86e1192609fc1148809101a1c7c38b859b07f611340b380e90e3a1da412c82c5058e0f6202ac58d04862aac3828aaf00aa172c1d3838f0dc2202438f859d047222f419c868d137e19847cf8a45068e06f431943a780aa090c45e858d15560ce43468593137e1f4c1a18a45165a327202ac2430e0a2abc02a825d048622e445e923f04862abc542839518b10156121858d15561c14557867f06721b1c291838f0dc2202c40687150e2e09743ff8055042e49dc858425d917222f4434405584861d9c522858d15560e9c33f83390d8e148c3828aaf071e1b844058715101a1c5c3ff821700aa199485840558486163c556858d155619fc19c86c70a460e3c370880b0e2a203438b87ff042e173430085f90b2219ac17d889f253e246c02a825c9237102c27c90b721fd1ffe30085f90b0e3b741fd43a7848622e42c68aab18de1ffc55789bf12360e9c5fd823b12570eac52243a78b1a164c93b8251074e2ecc1ec491b8672311412188bd0d1a317459683ed1f460d0a3ffc2430b1a2aac30b869312360e3c37088090e3e16742cd8239123a1e862c68aab06721a343d087ff1489247620586090bf2070464f8b4f0942124454842c7874a0b1a48dc243117222f462e88d7872a48fc54248698a8e4a0c55342cf8b1a2aac19c868d059d1f8664e8a4486bb18042fc866d01fa3762167c343137e4aa452242c7937e08ec5224243974e0b3c3f082c704860d7493b83390d1a0eb41a381b7038204b4922858d18e2235c1708c0a858f) (ReplayFast.packedGroup 6 0x115401e858f0a4e14bc475808117aa0a240238fad15750d0633f85230d8d0c0688081378cfe0c02094c049007a1a2c2c6859108c203cc20f8129052642b4040817f026d04a62c78b8117aa112c46b8b37005e16342c98bc90ec649dc1288e2b178a0c7c5e180e3056e2f2c1a08b7b02c604a4295859c8ec72f24143858f17022f5422580470b1a1644230841f090e235c59b85b909f22dec93b8163178a038c40845b9923a2f72054c0b70b722f8a053c4f916f616342c8841f090e2cdc01e8b890e8a1cb43b180a9014e038c0048bc50ee648bc5e44b8996f6012419a8b9121b607125c2c29b1e292d161a0824e925324a420f4a4b900a3cd2494c6090bf203f4847462d8b261644024808b168916e638a803d0b1e16e4231862d1252292c29388eb17092e0625a8ed6949724a45254b45805a2986345868d03fa07e408e4a4b8c1218042c7852723562e02494c6010c12163c4948b450a4e46aa494c6bf09f2249c23180fd0c5a05f449485f909a237640258049009a2d5c5b18b5f06a2229a2dcc715149629842dc8b7694c319fc362492d88ca1046304868b0b1a17e42c8841f082213f2494ca6112522ddc23080fd094a16342c8841f0d1613f40ba867f0c02043476f822503fa24b2494ca6101fa05f41128a61007a163c2528ed708c218b427c80fd170a1afc0be81cf2226012c024804d16ae2d545b1892916bd2e1607e867f0c02182434585f90cd214ec42f8b839f3a1b0a42fc58f009201345b58b7516e62d7c2d8885e94c3129401e86090d161a342fc85930b22298427c8927093e2ddc024904b011607f40fc9022970317e427c89270c12127c33f86c316ee05f407a8463007a3c1c300860b245e412c864820105e12d162fc84f9124e182424f80f502fa00f433f860122261bd47e4804b0ad529865bb80ef00921a2c530817509f9298630084a5007a19fc11283fb03fa37d4496c6f50ad510460dd849e816f104405b492b878e0152494c35120bd1f161fd822488233c6c2ad8054816f1c542c68591016e10445ea8459083e121c3e288d717ba2cdc82781f117224ac448ec57317b51f162c78ed70162180430484c2885715fc5ee44118e2a16342c8841108c2235c20f848708562d1c82781cf01fa1f145ce816f04491f16895872b0e8633ac19a8bb9035e2e1a215c46111ae03f4058803d0856133e027867f0d161a343428c0b025e13f49588d4e8857013c53083fb83220fea208c0b10e2a1804304858f08221c5421580b10c121804260858d0c161a342c98aad123a2e1c3e981b1037e4a345fa8efb18a60e2c494442b81622ab421580b10f5632144968927090e06c45dc845501be133c3e2873303d640ba3d5c6010c12163c208442b81621804304858f18fe10462618ed6816f02c438a892b0856104405b87ab155b06ec48e47ab882202dc648844b0c12108430080b10982182c2c787ab18ce297c44f901518220be41688a2694bf18042fc866a8f572e24304860101621304346858f0b261eac3f29015155a30f493b8bf7068e0c9452f4aad8b1e23bc01e926f0e811eae6488041016230a45c18285155a1eac64581650e6a1c845cf8103165b07fc7b047ab82f618242c685f90b22118c3d54aad99220a14304858d0bf2164439d846302fa1eae20f849f0e6a03d49448b9e8e7719fc36340b78d1616342c8846101fa107c24380b7209e073c39d90d109f91cee05b858d0b22118420f8487209e073c07e8175044902de46b8041169e112c3d58b3d01ba0a1405b873b02de07dc828473b91ae2ccc0d78b310e6b056491040b781ba118446b803d166a02dc59981e521de1cdc3a1874f0e6902de59a8089050a037422580fd008202c40258b5302de302c081810b16621c840b18b3f1e0e0a4c59d8b39059608a405b870b0ed21cea3d5c8d708c202c401e87ab166a02244d58aad00ae02d439b87430e9e1cd4599804b18161d040858b3f02c62cc2556c8d7169a03f455682c525962cec1688b430b2e2cd44d5808916662bce299850d09951eae210867f0c02182434587ab0a7607dc0fd84c70dfa15aa556c8d7016200f459a89ab011202ec39b87430e9e1cd4599804b1816040c0858123166126ae07e81e903ca2d0c2cb8b328f5703f453044118842104406c80dd0f56235c3318b3c882316342c88465083e121c21084110e561cdc89587ab01fa235c3318b3d135602dc05c8089039e2cd4530c68b044a06bc523c17d09f926ae16282cb250e2cea3d5c0b1135510462c6859108ca107c2438421016218043048411039e413c3d588d70cbe2d4239ac33502122cc42858a4688231d0c2c6842101621a2c2c98411000e021404489ab11ae2cd40d781b309fa2cc435f81270fa62df2208c0b1084210442c6859108ca107c243867f016e1cd439480a3135603f432f8ef912060892523c4f9169526ae30086090f5713045a4860b0d1a16342c981b1251a06fc0dd87d307160d2462b8b8912522fda208c58d0b22119420f82c5250e104460882cb18520a6430485f9093e03d41844411858a4a1c46b8663082200bc59d82cb167910463d580fd058a4a1c0208c010f5e300c141841121a230523d7c0fd1df11eae07e80410596198c3d58ef9183d1eae13c841121a230aa208c449082110ae2c6859117ae118446b841f166e121c017808501b2))) (q (q (ReplayFast.packedGroup 6 0x1e84024805701ae43040a185050d420b1c1a9835118ca30dc285829702ee3e9463542c782063024607834f0a16300c60a82970039096e04982e1058a070402487a10b2616348b480590ea61da4163825b18120f94602425b8b2616348b4803700b2035c1a9835117e230dc11482970cc605dc12d808118de116c2d88c64858f1da416383e517e244a460442c7980a44a45f640e781261e8402b805901ae2fe460b8bbf0452074407380d1058a0b846368353049f46b40a140e78276015c02d8091094a12d445e8c83028a0ffc054c7510f721092049c0e7058e012401b808b1e6a0244205868b025e1402048c093012202a410b83fb026f42c435e8ca081ab09cc1428281026d02461278715015213e4493848701260d041fd8b4d01c2104464180d501222efa208c7150152093c5a685f909f2249c304849f090e118c2c78ed717024ac42528b73174a07c482740d581261c54054824f07f62d3407085f909f2249c304849f0cc6327c1a081610062121c225841116e644ac395872901aa16741438c172132310a208c715015217e427c89270c12093c24f866307f6327c5a68341012600f402487a121b6305c2dd8ba487f715dc049409181223c7488d437b913e2cea1a0c715015213e404985771715093e049857d01261c5446b8577191904de2c68593049a2fa2098d1310e3504ae083872081d3012c3f640a981261c5405488d7192d02a605485910e2a1634232841f012618242fc849f0cc603a46158581185903a6054871508ca17e42c68591083e182424f868b09fa04bc09a803d02561c5401e80a908ca16342c8841f0d1613f409a8feb049e17e4304849f068203a4049866301ce121c2c78df3026223ac09b837b07e631021bdc6bb19350d0633192c304fa09dc5f591d917cd04de09b82b50b022fe209bd0bf102211242c08c8281d30d0404940a98e2a00f434580e911ae13f409a812f015204ae2c88593009600b486c814f02a6302c0639138815303a43458feb0b1a164c09582510126163c38a8df311d604dc09890bf11ae0d0438a88d70152024c06d858d0b22118420f84870b1e164c895872b0d9609cc4a4412b81d21a2c27e812f026a024c38a88d70b1e37cc4758137068204ac04980e1005e163c38a84611be623ac85f858d0b22107c24388d7007a164c02480f3005a0204041827306f5039e07380e116790dee098871b0e52028c1a0cb4b0b022d3209bcc991902115c642413182d2056c5d1412b96e216045b94129808e011460740e9992e024a054c033005e2ce2053c0e921ad024e38a8093014e02a40958049026200f4941803d009206ec086817501de19fc300860b0b26164411292dd025e07f4094412b82561cea098c869025703bc0be8225009200f427c92830cfe180430585930b2208040fe81f90c5a2984094c6fd005a20142b540ed8896038c39a40b784e20a72054c0a7012602dc38a80a9026204a4076803d0256013c22c87ab0f8a235c26741318d16291a095c0ed16aa08940e7812b00d2012c026885f16ae2d7c96b905f06a20d945b1412b81da08945b9803d0cfe1804304868b0c161a3434287c516b204ac0df92851a9e302c5b4838d029a1bf4263853300aa42742ad83c724822be2095cb5916d62dcc493803d0c021824345860b0d1a2d941c581cb11ae02ac5b684c11e6a04740ff8b6906d214cc2538ab882531824345853a824b019c11240ed8b1a164403c8928815300f42fc8aad037a06bc6fa81bb08c21bbc12e84cf10bd029e04980a90e2a029c076865f155903b607680a8814f1c54232858d0b22107c049803d0c1217e407780a7024a04a40be849f0c5a0892094c7150126029c496412588ca13e420840a78cbe02a2049c715015202dc5ad80a7012603b634586b909f9029e2c685910126119420f8049007a18242fc859309f22f6c0538bd7093e114c076808b005a040c085812b02622e447b6824f02be09cc14d828f05322f045e48bc3178a00cc1a8822901d61c42053c65f01270124092846101e6029c0499205026d024e0948bc1024a029c3d08bc30452163c5c08fad17c22f5422580f311ae012401e86090d161a3427e922f21560d1c29d81c507f629b4049854d06f5029e23088d702522f0434592c50682029c27e434189f216e2092c12509f22f6c2158bd686030edc46e412597c22f5c22a8b7b024a2cdc0728a5f0602058c0b28bc9245e2f6a180c12917821e845e18229008a2f841408033007a1c6c295830120da2eaa180c7a1178603c402485930b22024c86d802d1722040c38883530dd62f3a092cb7b024a058c0b28bc90d7a2f6a092c0490b22164c01e808b005a040c5bd8bd717c204a45e082810d161a341a080eb178a1e845e182290ec60b1417085bd21b61fa431981250e7e1c8c385830117a918ce5bd8bc1063e0c9c5e58705075916f65e78bc10f422f0c1148103011603b45bd868b0d1a2e4408e8353037216f45e5873f0c651d8e02485910b2600f4045802d01da1a2c34690c9019a1d8c1fd811c8ec71804304858f029a46aa1a0cbe102522f041408bd708aa0d0402485910b2600f4045802d02061c845bd43418d16011c0218bd517220c0622c92b109f904a65f080490c1217e4094910117920a1c1808b7b24ee249c0188163093e03b41a08bdb08c62f5c5e280eb17c2) (ReplayFast.packedGroup 6 0x2fbc55140a7803a03940718c2901b22db43d08c11173e024420586090bf212742c6858f187a0d445548a8d0b3249dc96c40938f423044024817d173e02442c6858f0b2210f40498f9d010230f4148829906a22fdc64890150b322aa2049cc7f173e19fc345801301a2033c1ea852100aa14342ad88e28107035c048840b0c12119c87080910106007407180d916c2022c6138b97094a143487484911859020e00e80d901ae020c04980a6815302442058599181a42cc1a88b92814f198c33f86650d85024e233866516ee05f414b85f900923e741b292d700c5020e00e80e301b200445ad8bc50116004433187a11f5a2f845ea8b910122102c33f868b0b1a163c290850d162649dc861405b8122102c971401d80b600745a3867f0c021824345858f0b22024c28d808308ba10f40538b2f0986037459e866516a1029e0278011166e19fc300860b0d1a164c2c8820103f2298406380cb16860e3437e802d1f760152049c67f0d1a1a142c786a11b522d2422e85791695020e2c7801d168e164433f868b0a36117421e8011166e016c02780390c1606bc0978a4a80b700745a3804f1666004459b80570122102c345858f0b22016c01c81af169a2cd427d812f08ba3cd421f80830a66079c90a405b803a2d1c0088b3701ae19fc345805b21a2146a02dc091081619fc345868d0d0a163c6d4845d09fd007600e80218122102c95a401d9666143404883ff166600745a480df165e043459a8109094e079c054401d80222cdc04883ff1666015c02d801d165e037459e8663169e06bc59a8109135605143a887b9085216c41bd401d80222cdc04883ff1666035c0868b350212007405484a50122102c304868b0bf2128487d84fa803b05d4886401180b6024407080db012600748668b2f0cc61e845a78b3b01162d1c1ff85b100222ccc0108b35021207440538429098a4302053c08b0a1a2d1a010c09101162d1c1ff810d1662077428691250fcd0046070801d012643343318b4f01b62cbc3d08b3b01162d1c2d880210092436c0084021812216342c7803b122a166459c4011802200e4074801d01c2024c06d8b2f0f422cec8668663169e022c5a385b1012216342c792771672166401082090432263a010cb350cfe1804305868d0b1a163c5a1838d03aa23744c780c50dfa22ec51c401181c2007459a809301b62cbc3d08b3b219a198c5a7808b168e16c406b80910cfe1804305868d0b1a163c93b8b390b32004411e8b43071a237437e892b1551004600e80e10126036c59787a116762ce41148091219a198c5a78b31020e022c5a385b107fe014402d80350042020c0538b4303aa004438687ad0eba109c21485610315029e0488663169e2ce42cc8b310d1a16341048f61167e0d1c0eb8325129d007600e80a70122102c2c3401d803a024c331867f0cca1b0200ec0db003a039c5b580910126198c5ba85930b1a45a45ae8599006e035c2c78467023a2d5c44f8b5f0b62245c7ce8b6306a22aa208ec4670122036c00e80e716d60ffc049866316ea164c2c6916916ba166401b805b01ae012c0b9808105162d7c2d8811d0f62104a08ec05b00b21e0c2e740a980ae016c05440e78122024c33180db003a2dd42c9858d22d22d742cc80d70d42116c027809108161a2c07392b109f5039e01b82170cfe1a2c2c68b570a3607747ce8b63113e2d7c1a8895d041a06443f0408b896a097a00ec01d0122102c02490a525690076024803701163cd404987a10cc6164c2c6916900a2035c33f868d0b1e007408e8f2501a20b1417087e9030e097c073825b07aa2f9c5fa8bf100aa16c418040e782060244304868b0b1e2e3c5c98b95173a2b2411483ff0e1623742a080e70ed5097e2c7859105ed096e04881870b32022c06b811d01a2024c7928049006e3cd43d0867f0d161a342c6858f01d205348e083d50d42015412d8b7f170e2bec2d88b1a84b702442cc8049006e022c79a810300ae016c06b80af090e144420a8090830f024c3318186823b024c331811d030f1994652411d8b26024c2c691690116007425284b501ae061c0eb811c830f1e84048867f0c02182c346858f175e2eb45c78bb9084e08a411e85b10f761bf41c68bb511ba1da402a83c90e1504762c980930b1a45a4331808b003a129425a868d0cfe1a2c8e087a100b2035c048840b0c02182c2c78187047a1bf41c6811d00aa0334162825b181a166463a842717e216c43dd88dd0ed20f1c12f425b8b1a15444c3423d84120b840664187812216342c78b93159216648628b1a823b032c04984a5096a1a3433f868b2382180430586fd071a015408e8665190d0476024803701163cd408180930f42164c2c6916900a204743328c1a823b02441ff858f0b62109c46e87b501ce2fc41e483c7140d039e04880350b1a163c11485990e12061c58d401d83ba024c0458049006e3cd4345868d027604740e085930b1a45a408180e70f42015c02d80d70122096c06884a5096a007460783ff0a1a02a60548144803b1a2c346813b023a040c049805701ae08f48608143116e0d4400e82970a1a30ea11ec05b00b21d4c3a687510eca1c943dc834107f62fd46298533045206341c9839104790fee8828090868302448828bb8858f0ffc212425b8126022c02480371e6a1a2c346813b023a0b8412d81030126)) (q (ReplayFast.packedGroup 6 0x150e00985428c67004c777462d802631f22fac0131eed17c60098cba8bbb004c56745db80261d022e7c013104916f60098f4a89cf004c27345bb80263cd21c0c0130fed0c560098f06824b004c780402d802600b2040c013010101e60d781b3024a03ec07e80ef03f616b403c83df07b60e0477582f31c56402c77b407983f616b409280fb01fa03bc032807700f21c0c337866d0bb217fc2dd8eeb1dfa0f5c18a901a8b77004c2d687030cda189c3378ac10fa600ac18a841f1f6a0d12092c1fb036604942dd87030d4e3be436145bb83f606cc1ed8ef91fc5049600981fb024a444c1b1817d068a3f8c34183db0e061b12092c1fb024916e666282b51c1116b631e91c683bf004c2338f8a83b7076c0f781df1a9916ae0ae81428807100c83145a78626376a2cec6951ff1161e36d8fdc8ad7185c7b842cf877a0b3a290c0ef25b9128e0ac84a28a23041c86a430181e60c02163c445058d01b623f806c886318ec218450b81b248c2267c1f9211913163578a66893b0ef42f84489806a43d2234c393213d112613d864c802b004c2358299159d000e24680050e56028c001800b00290dc60f88159020a14341b890c6885746541ca83a1126510a63898799061e3e642f7836a884f1a748b044158092013c25f8414884b138c29384fc884717dc2fe84c0882b1054479855d107d10562ad855f1055104e033806504491046488854f11e5100e00986411dee1aa42d38e2a802f189c12183f50b1e0cec7de9081002e0b5c787908a819f17747c040959212034c06784dd012a19048a243fb8ab6153c4c64397802611a2098c02f02610dee0e8814486e31ce43dc80b5001610921a0c27d059244a2192c3ff088a104a180c4b5019d0b8627186ab11c90afe00986810d8244ec14d8fca8433032c32583cf1ef1060e070911a825b1aac931412b872e0a8c187823b0d2e186c404880710021c7c3bc87871de23b2c15e91c3251e0cbc1b884510506058c09540db8d2e0e5c15180db08060f9c8fe411d823a37941f38dca823b0fcc916409b81ba038c654407382e20552038c16f02264472037c15f028901b615580c90139018e3e78ef1030500f600980ff01362e0a01dc6230bc616a200cc01300962de200bc6270c7613642ed8666802b00d4246844d1ef5004e78d812d0026005448c4013802e006409688d3002621fc8b788b880333ebc00c403999ce0b446d54017803200e401d8fa92466233400b839310b1005e01e9233119a22cc0388013002e09a443d82e107ea248201ed233002621ec17e8858803301b4919801911321b340098863025a227401e8bff0e0617644478063112a1a4c31386570c6a222442182a105fa0e8415f8f3d09123932036c01900da004c431812d113a1c0c465884305fa3972036c12d003222740098863007600f42e5806d111e1c0c465884305fa48f2036c03b007a16aa00cc03d0072438c5ff812d002601bc0368017003201c4039826906ca0fd421f8301023a22e43ca8fa6823b01c438186a70fe6172c0388013002e09a401e8bff023a38c410c8f87115504760388013002e09a44228f8702390c060388013002e09a41fa803d17fe00ec439886510ee2bf442042f79c86330415c8dfa85c30a94653425f8d2e402212dc2570845039e30d80e684830e541e48240848718ec92d4241854a492a11ec39b0de5086601e8bff07ea2452104c69f072a478a0eac6a90bb21fca0d6d25904aa0fd20c3c6a90bb21b02096c03d0072438c47c85570aa223d2009c12d007a00e4871801311f223d2009c551002504b62ab8012823b0fd442b4015807600f431185ac802700e401e88f900262434009803d0072438c2a688fc80271a9c1ea8013007a00e4871882d002a1534418410d8d021402009c6a7200e004a00ac03d007223e2009c03d007223e400a8013039e06b4037806d1f8d03a665782b51a2d028604280d9014248c2073c5890bea1dd446440db9f3e0e5c71040d78dee419a053c04d0092184430282f88127024c2b4857111cd024e41585671065020e22c921a80ab068c18d917a80a30f0c1da8a18806f13dc348401d80220244205868b003a00dc5c881bb0a0100de00e8011004206ec01b8bd701be015201bc011003a00840dd85930b1a020c8b48bc1036a2eac084868d0c1607041c58bcb0bf21bbc5ee80510122102c2c7866325a600dc5ad82430112024c5ea83ff014e227c5e18fad045223741cc8240814f2eac121858d0b1e164c4c88b2504161f947d6409380ae1a84045c50520b500de2c9858d22d2024420581bb0cc64b4c34681b50c1607041c58bcb0bf21bbc2c787a1006e022c7d6812d11ba29cc1cc8b2481070074010801103762f1406e805596b604bc01bc0370b2616443ff401d8122102c34584fb003a038c06c80e50022035c304808317ae2db4614817d0126015414b8f510449015633f868d014e1a142c7845d1b52141400e80e50106024c0718c2901b22db43d08c11173e30f41a880e500222f5c0be80d916da015c06b867f044a073c10081f90292319c8738bbb0e9a015408480870e4a0edc0c440a78126020c30086090979024e041801d01ca038c61480d916da1e84608804900222f5c0be8b9f01ae19fc300868b0d1a163c049807308d611746489015014e4b743e28c6723820d4c35e85210dea) (ReplayFast.packedGroup 6 0x2e840be911709862dbc3e781f110ad21660b7814f02262ef488b86d90dae183430184c316de1f3c0f5885787f625fa0b6c10b02d91cf625490f10e7a0b1a42ac1ff1ecd168604285a08883110419242df85be0a2c13444a79fea00b21b8c4ad06e1001e1668353000d111e22384a706e1210e25688428b7316e442a8cd30916333a42ac48d091e3aaa2dccea919a212447594003889a000a17bc2f7197e16e238ac7030e2917ce35485f290a71a5462f439782f603f41cb423d854608f2422c2a3073641d2009c0490025210e06c837090831a3c27d47bd81f211848904427861e0e4434a8426878b0f143de426d846609b241fcda90fc210fa418c8310aa2155c4ea483193ca15344ee469d8d3e1a6c34e8a9a905b16146cf47bd8f7a2722412cac50a9a2b32078c0f10101206e6988d130b0a34ca117c22f04a120462fe85f70092013c26347ff8aa2155c53247fd94e2153453447f784be3e6c76547f58d56472a3f9c7f30abe15642a98b108fe71fcc4c6854d13091fce2ab855113011fb635591a70d811ef64cd83cb13690f163de83c486ab1a7c1aa455d8aba156457f47eb8fd225fc2aa89848fd3157c2ad855712ed1f965f78a168fc300a4015831c8fa7153c4e947cf8ab615442af89788f8b1664228902885d30ba44848612878b26fc1e289a48f7b0f241e38998849f1ef44ef824f13861f0e0d091028f7b3c6c2a889ea8f6b0c4c3da8f5a849f48cc4de8f1b13d627a4127893d0a1e277c2a387aa87331a541cc90bc849f0d9c1278f1b039e0f6a3ddc481090600b2127c9bd0f7626bc91989e906ba3c6c4f5820913861eec4d788530f7a093c4ef47bd873e0c341ad8f1b13d60ef434f87bd102a1e1c3c8832d208249641ab822904ea1efe11f874706691ef678d89eb1e8a159c2b189e713a2220c4eb47bb9e3627ac2ab859f13ad1ed61d282ad20891ece0cb853e86d70c3c1c8836a8da3152c3d5407580ea0d920a0c3bb061a1b4427081410fea1e3c1ab40db861e036a0d1c31b03460e1a3d8c23906b20d0a3d6c269051a0a3c36147ab877a1a7c1ca8311093a457c3d4c80124c1108e26b83070186108c336479b842208541108152865f18c41974795953215ac55f47758aae15445874741810e0622391c10521a91c3606c90d28e030e2c397868d06361c2a37fc1e9014110a61cc8428866f0cdc7694277821207940c5424f83421c8a006c04d04561bd2003c277001a1cdc05980070012093a37bc6eb23390dee084850906f518a61079035041917ce2ec8fbd2102172436186c108ce05fc01e459f82721092260c133068d030626b80c0829305247739110892b023c05743d185320a2c62a43ab88e6424c07888eb09810ea62f1866687470a4c1b2432f872a0edc79788130f321c4c37186750ff90ca68bb874085830e8c48f82c1243a224a160c329124a206c1d489050746247c38688dd07220b0442a43298746247c19486ff0dd90ca640d83a9120a0e8c48f870d11ba00cc01a8031071e0eac4498855061e0b04492832f06521e2438f8ecb23ee244a197c35b11590b06151830f005e00cc018924d076e1e743cd87790f0e0b04197867322bd0ea61e883a3123e0ea43d4854511bd0ea61d1891f07520eac44943a98746247c1d486970c510ea61c783a3123e00cc01883a9065e0c3c93c43a98746247c3c487850e3e3bc424a89131daa0ea442a88dd249a1c044924495806a3b2c42a43d18746247c0198035006217cc46e83d111260c3c24a88df0b3e244c34b87a910aa0e3c8ff8eca8b3f0e8c48f849511be44dc20e802f006a00c466681c11a5d12561e888930746247c017803508e21bdc24a87bf0f66167c314c9130c521ba437f85511249167e01980350d2e167a37bc62110a917ce1d1891f075221541e888930746247c01780350dde1ea489b861511be244c23884950f863b2a1e8c3a3243a247a1d1c8550c3e17cc476802f00661bdc4048779074624143ba82c10f2a0a8c150869511ba21d42b3889307a224923cac3a3120a1bdc404877910aa187c2f988ed005e00cc16082a30542237443a879507a2159c49247958dee00cc40387870062224c197830d11590e8e37b88070f0e20243bc88550c3e00bc01984e507460b0415188dd2332224c456869520811bde42a861f1bfa224c09c86f7120a13941d185010f561b94489841d0f291bde42a861f0f5a23741cd86f68f5b21546fe88930faa0e9409c8855006a00c42a488df07421eac690841d12251eae30b86e117521eaa2f9c7ad11be18743ba8035005e00cc2a587b110121f043bc84950be60b0442a47b18f5a237c2a5861d0eea1b923d6c7ad1d8624123d6c4d108e61dd442a861f1e56244c3d587b3100e1bda3d5c033006a1a4c2cf47958a96237a3bac3a110a91bde2a386e48747206c1d1839b11261bdc46e477382e207fc0aa401380263e923b5c0130f791d8e009923e8ea7004c88947418026452239dc01322c51cd600991268e47004c8be472180263daa38ac01315811c460098f928e1f004c91c470d80261faa385c0130e1d10de00984368e13004c84141a580260692279c01309e513b600984ec8dfb004c8df46f78026475237ac01322f119de00986768de7004c5a94475802611d2375c0131f391a860098f3a8d0b004c850464d80263f422f2c0130bc9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b2030c09100c212245fa449187823f3c8f4448b893e193c309427f812212442458b4880072fe4621827f01222f745a689770006323204ac0f30129226632c86128a8b151444c49e98c7e131a4f3c46b08ce19ba130c26105e511460488451088a3212197c69b065d277e18d83790e1518f631e91cc93af0c14183808093a30edc1e08944927b0ef47a68f4514650dde1098377041924a63bd86b9122f189c8f246178c2e093a431ca7b140216d4522412b901204ac7e24849a26a245a171c17d1f210b6616c82e30c2507860f08cee83b3212416482cd19f5074e399850a83a307446768d4703ca362a0e8c1d119c2076469d41d183a6074466c47cf940a1544505462b927a24a21fdc3fb0f9e25fa001c0e50005189630b88628abb157c2ae45f38c4a17ca1bdc16906f5108e320842288070134201427584ea415a2fac3c10c550dbe1ca836e828f05640a344ef8c7e13ba01ec467007904c634785f481c3038409844378d5e10da279c6d909e511d630884749387392c0f68d90937b35d40f38d9a936b33bc0f181dd1ae926be6a88cb083c307740f08cda915722ac72543cb8f9e0f2a4d5c3b907662552028c3bf00a1266e1099183022600b24ccd2670aea15dc6f545d78c06183426342059c9635841a78e38823b081408e85d6922b24541ec498f931e156c2a88a24931f28dc2a78a2884ef022413b4987869e0d346ad437188960dc2200c7751645043687b8401021926161e083b714192606574855724fd25de0b3815b1ac90dfe1bf83da8f771eec29f4233809e43cc21a8232924f249c6c781e71a99249e0eb8926929f070442c4949817a1fe4057493d83c2077466e492d81ea434206fc0df01d63402495c6bf10b102de12880b6925335340f88cf2924f077469e4925867e094a2a2c54b0a8a28d2199c33307592486239914e923f0d4c1a88e66923b35e46ae834d1acd242e6788d8d03ca352a470c8e10a8a242a48cc54513c5245684d831d046a0bca44cca1f0a8e287242cc85911310cf619e86c290ff21fc48a8ce303b234f248ac1d303a23372489c5e10101023604680ae921b3bdc1368346920b17e4304849891fb0f9c6da48f98bf2182425044a7870a068c25348f59cf23a342cc8e06853336f46e983ed1b9103c614c80f0917b0b241668ce48bf722f42fd48f388c6107a476d0590a0123961678955076e258a471ca590a8e295246fcd631cbe0d4c70d4409805a139c204487b892221ea002c4910009235e0188033005e32aa45dc8bb04fe0a1c70848d39af636042cc8d52919b0d3c1a98e1e917b233473083f11c6d08ce119802c8bf736e42fd8dc48e0f130c21fc4bf08f610fa005c043117900160028707006a1b2c395849121fa002c7bd47078e561c1a117c22f04a2164c34842b38566093a466c3ef07e638f2030c0330b32114403048cb8b62290245ec047008a356245dcdff050239a245cc04d0516020245bd111205e32ca0edc1db1a1237940ec8d7891671a0436048ad8d061b12455c2d1014103c602480f0913f0134040489d8d061b0a44ccdbf1c860fbc71c489583ce2bca449c757111f14cc0c5434b85220a5c1a54889a25a396a43fcd8f19e607946a6487b8a1a43a243bc5b1144d21d643a8e511cad21d62c285811ca5215e09c88571d7521ce044853304ed21a61a78f3e8baf38e46df83e91c95119623284010106175c21e48638dc21a4c818485f817a083242cc2fb10b1172632285c890b32c0c1f883ed1b951f6689d84fc801300243ec485785260d223ffc3610101051e08281468ffb0b34050443b9f6610ec203c4070a011b5615a824e8bf70fb46e745cd8d021b0a22cc68308731b1c297852702a510c60b780ef0b990f2631391d283531ffc3fe41258fce405c19a40c1818204945ec857517bd04962be8577191d0306343860d0c0606a41e480c109f6116425e8ac2818306a436a83c908621b6436b86870c1a180c2fd866b0bb217ac3f987e5097a03044758fed024910c633e860d0c06198436385db0092130c56143c982fa1b540d483c90db21b5c33e860d0c0615d43f284bd0986497402780ef010210c442f83d111d510c60be868710be21cc62d81bd0a0106a60d483c910ae06f421241a990b21b540d48431071e1a2430185fb0cd61aec4314431871e10e4343867d24ae1a24307860301f631dc7c8875310e607f403f852908621b1c77f8ef705f20c220d4c85908721a1c33e925710d221cc29481a908b213ea439c0fb071e1a242ed808105220d0c81d48699ece21a4343867d24ae180c2fd866b0bd61cea434c6030bf621a433546d58daa0f22434c6870cfa11ac22f851690c70d1481d485f8c0617ec35c866a90af15d462d46d58aea328a21cc6870cfa05bc0be851a8797154c91b43c990ae218c0fe885f10ae218c0fe820118d21b6436b860d0daa3d741e483cb07622abc4398aa687970f245d086d90dae1a1c36d8a85104a0d4c1a78439182609bc61f43c98db21b6c2a883c914fe0f2c50943c9878e0f24502486390ae1b6430686030db6130c43181ff18d221a443a855115260f1c55c48758db21b5c36a8b09160a21ce2a38c8e90d3215c43181ff18d21b6436b86db0a9e156c432cacd07622a9a431c60d0c06130c42fcac310b319f48e548578db21b5c343867d0c1a180c3f988590a36) (ReplayFast.packedGroup 6 0x3860db809117ba323462188bb169a2efc0b3848d01c104de002802100b605e433f81370cc6096209bc0050042016c0bc867f026e0966361833d1ead04de02d85f90dd2001401081c102f211ac0788ca104fe06dc12c8df511c2151c46d40d5812211142268c7e800b0244205802111f22ce402d85270042163c2c889c50d72114435e8137012207044d380d5188a2f845a78c2f02ce0a0c00240d5826e008459c87050382269c381805b0a4e293435e858f0b2227142c680d5036e04e46fa89771676012c01f879711c2056c2a58060967704bc0db860b0b7620143f9497788ce0244205860921c225dc0328258967318042fc86690122102c0108b3911f3070447c4b3980422d142fc86e9026e070459a928b10c104de09b805a966b06dc6fa4a4d8bf21804335805b0d7224766508be30b06324a3d0c21d050104a648e87a10251288661883f118c1269e0088bc501c62cda4c2c9a72072293248ec04700822daa3b4c45722b109d65e18b91003a024401a90bf0e3a1da47d6827482b7056c5e4815d1721056e0ad8167173123364c28a2107662ada1a7c2a7061108c648e834f119904063118627020242e433740cf8bfe08c40674a7b89ce13f248fc6232129237e36d8a7b0cb6184a416c82d1b411e4e717891f1af100663fa812d05c2117c00c41a7894e069c01646af8d5e1e4a0a5c29b0295001e06e8006919b0d4c711473d919a237c6b483511c4909a672a8e4f1a02393439e8d90819f033c13449ef8bfe37da4c3c63f22a219b2067c0cf04e1244e4d289bf04ae27ba2bfc57f0b06371a28ec51d010613ea466c8df069e0d346aa43398d560ce2245c8cd130e359223cc6270db611e4157848a8b0b16146e646af85922cd2165ce251c760b2c68143658a32146c357843c8297052c1b245c382d2170a47dc9b30aa226b22efc3bd0d3e23ec83841698bbe244a0b0c1611a1e05946e8416182d2058469146a1996e1a846da4b35859a33e2599c29504950e9e1db83a696630a347884b2f87a644223c9ce1519f901d603b80748d4705bc3b846358d4618d43c9472187820ef44f9448388fa41cc31f870916221a2c3908612835706ac2414ae987822ba476091de86d71e641b545f38e0a18ec2f943a98c460ea2592c03b163d2c4e283850d1ad92c46024804f13d12c167a78666960707f426148f18782477c79188f095ff0f041de8a048f27095c1dc830d06b61e4a57ecb1114563d3454c4afb877218d47fd4af98c3e2bce17e82a1057928c68328a3095d30f047b746778356150c33b442f8c8610bc2ef915484c71aa42f0826321e52b3e34084fe84cb09942f085c28d8b03343624ac182e21dc21d3c3c1074d2ae673e85091ad51dae28485071af91c4632185c2814f1dac1e78e01014e1c42556c5e30076299436444838ed601541e784831ebd2aa61ad91da89071e8c2418481014e00b2384c1ab21121c2254dce8b0a1235ba3eec3110fba0d5253fc6e10b7e187c12747ff88321ffa53dc2a9061117965338498883b10742f246d38da60832539c2ad063208da501c68f1405299e2fe86050ccd1836301860d09851b5636a8e3a880f27144758406935728946c481f31a6d250e4d589450762250a501c64d07190efe09a813906c9074e82f83350772074c39f43b5877e0ed41dd8a02813b0abc04e4a658526092a530c68d24ee0d22525d1931c920f946de482d905a363a36acfb91c061b546614a1792121974329913e887f10fc50b9152948f17f4302866a887f18fc26191530bb210fa520cfb31e1e437a51cc15f02ca342a513c5ff0c0e19aa512c1e703da351247ec107226646a242fc85f1b9a23f46e0467ba4a6390c1f28e4a84ef036413b867b21dd16ae1a785aa943b139c7f2802c938343e44e04a1788be12fa503cd3520be360a48cc69322d921867f7891910c1270604189e890eb21d48138db90afe36ea487c4e509f916ce2e585b28fff17fc84a47eb81f2023230bc61f0c2d098615382608f8b17fc179402780b6473c0134775832e15020abc7c502ad1bd61da8a848d430ad46d2457d8eea4992200c90f13810dbe318812b8c3e3b3a013c12b0d42009a066c3630ffd009e200812b06de033401389c082af3a1c6e985851d050336066857b0afa3aba066cded0af237a2013c6f5004e008c36c87eb08560f6c0ab89b501e6242406682a71131136e3a986c088031004095890f0fd63b0c2ae44d989b6136404047eb8db2065c0e48edf082f193c20b47c5940e16042c18e8085030a043e2455d8aba1faa506cea10b02379242fc85f07c60f846d9485f9b860fb46db47759d6237bc2bf8dea880315cc2bb85751bcd04ae200812b0fe606540e481c702da217a20bc65901f21252200c12b0fca189c36d84d10792451c9078417055a1934016812f09f904ae095877508022c62503cdd10afe373a200c54d0801243e2b985771bdd04ae095890f06dd27ae1de8a7e921f243c1d0909d139127066f8857b1d69243e095839506df3a1c2bd8dd28257151c0958abf0aae2b321b6c3a1138104ae2a5854706de2bbc1ca9065163e1b844008ef1025629c476d818106da2a9a095c90f025627921b7c36f072a151c2ab8a650d2a42f454c436f8fe63b6c09c8feb0302064c347836f09ce0d24123898092ef03cc89e48998c9e226224fc5fd0c0a)) (q (ReplayFast.packedGroup 6 0x62c3ad875d0e861ce4396840d116e44ac72c84a5090e44f21f0c8551c961a8c71c81bd07c2390a351cf6702162cb472581af1b2207f468086a30df2073c0dd81bd23f6396c6608e430a6603641b4818d0eba1ce486e82c50dbb2bfc8dc46a3821605bc0a94691835e3472247c1e7035e3642051c48f209a028a309cd610a12184a346cc891b211a2e61980f9092e11841fdc4510c4645721e5c3cb07f519fe07b906e8cdb06843dd422b9dee08ac78891548ccf04241a981428c8b012c42845f39ec246ca2f6c39d22e61f6c12f4249849200ea2eac6ab088916fe2ea8c55212e44ba1e6c4eb06523b1a11fc557001904fe1e6869f0d2a0c341cf835b073617cc7e186e10b7e17b479785df102a206409f87870f221c5c820832d24b23bb413e8229047e1d1c8b545f3879a1a7c403880d0f221c5c1ab81dd1dd90e6e1ad839f0d2a3e841fb85ed20ee1e92006cf1b001a2b9c2af8972801b3c6c57385f3001a4874572400d801a1b7450d839b1512272c34f83a1240e1fc2006c00d20262aca2f9c5f31e362b9a2f9c5f3001a2aca2f9d23315ca294c4e58dfd100e20043c88ebf0abe25cc54492591e9a156c12a8a1b04322b621cdcae515660e5450d82a511b22a2429b8f8910320e6c5708f4d0e2a2b9a1cdca89143645bc559400d95120f1c4e585f315ca0044373839b23da18c47c4869315c6203457083f5203a00ec2a3800d15bd17ce1c98f410c6217cc57142878d560a1a2fcc80d0e2e20243bc82bd0f620fda2d1c5a30bf107660ec8e4a8c5b187c2df45f9874e17e201cc8bd0071184e0af810520c1182e4f782f28c1311ac533925c8c0337940ee8d7882cf18fc38340e182ce03822fcca0b076228622ddc3b713d516961ad859c8b430e947f142e58d5618b4172459982b2132a2c9cb1315710bb675c82ed05d116460798f26803304b4414829b0031000e00185a48b1f000c46f4479800611e22c6c0030d45161e0018ac08b07000c50b453b8006480a269c003247512e60018f8c8943000c44c44958006424220bc003082d123600189de85b3000c16c448980061dc2174c00305d1120e001877288a3000c24a4073800601ca226c0030b0d02560018094806f000c01b4445800646820aac00302a90eae0018ad286bf000c385432580063d7a04cc00301310c86001919e862f000c78242f58006451a172c0031fb1023e001808e85af000c87542b380060b9208dc00302350a3e00184b8850f000c7c7428380061d52140c0031b5d0176001805c84ff000c3fd427580061e7a088c00302210996001861284bb000c34842598d561b12031c39500c508f62ff86070ccd08ce20c824c804b009401584810701075e3d59118834f0e140d341c18c4619aa0dac6950d26295a031c0630f5101860308e0281c303844d581dd1a7105e6147890c82cf078c4d5415b922a0bd200cc0191051050631c88f0826f406452041318fc6270201ec07f0079033e16b80ce82531b6c24140e183ae289206ac5290fd9031632282648153266c10840918d4a0502030c0330501016e26983aa807f1b6c380403d80d21bda010c3170261007634182328023187c11e400581fe119c37540038122102c304868b0b1a17e42c9801100d2016c01086b900060014377801d09421994126853b006a04da001c5f9000a1bbc001403591c2151c2a588da80431824008809108160084032806b003a2c4487040218bf21ba4001c011000602442058905003a00840d78df5006a23842a3827f11b500d6008804f01aa01240488c8316e632345a683ff0b41007600e80028023016c001801101fa119c048840b0c12182c01081af0376438482988050251004601a92770006016c0be8035002a00447c880910816241400285f90dde1d8c300868d0b2616441a1803d0042097409781bb040200b413f876d018a26144668c4a807b1a341a180910816163462c8c43193e2fe49388321120229d2008c05b0006004401ac05b02f21ae452f401d83760082008c52d0bb5001600181bd0041000e346800501c200f4815800501c200f402d81c10d7200440268259009e11440488035007e012c00e815b0e3614ac05485f9208e1bbc030866504ea059c0da827f0005059e305868d0716059c323427588a209640ad8bc904ea2f020b3c04f08a2024401a803f0096007438d875925660c940b3839504f30e4444d416781222fb42cc8c5c8153013c026804b0d1a16342c79277068e2df44428891112e02a45648c4518ba1c8c5c64011804204e40084129825e16ea008c00501c2016c2fc86ef0ec6024482381c10d7200f401a858f0b22149c4e28129130a2f2c61a8bed18ba00440b3828084b30964143827b1805096662282791831070601e800524e900f6070805b0cfe1af40bf86bf052e0704865825901fe426401e87350122102c2c6858f18f6212212cc05b0d7a24720e0c0e1000a2984070805b02fe3d5a030c01d0122163c2c885270912271464290bf00c105e630085f90cd904de048840b0b1a31646168c9f17f249c415940e180b6038400286bd184103860028a2117c50016048840b004223e40108b352466016c0028021026e49dc2c785910a4e271409481c10d7a1ae4332845101c209fc09c88e302f22f5c5e48be1166e0394143835f00c105e604880350022160c5fb87a11921) (ReplayFast.packedGroup 6 0x19404283b7009e01342af85470292004431786311ffa241c0cb88368293207c0cb884e810b0edc027885d1fbe3e2440c8f4503dd0196024804b00ca07840a4806580ce01940ed8217035e0b1c04281fb044902160278049009605746948d751d2a341c04280d9020a056428684ad207a02d2163c06b06f606541de83b71145076e03581db058e0dee1de8826858f076c03586f1058e20cc0d083db009e01240258d751d2a341c28684ad105e3b3441541db80d6065c0ca81db0aa223120edc1970302460c1d781db1f12206403585511e8a241c026855b0aae239c7a188f683b7460c1d7806b0aa2076a163c55100d5076e7ef884e80d7076c1638ec303d2076c032806b09ba3f2420842eb809e013432f85c483b71c0c0ed416982d20bac1c888ce860738a41a88e6285d70e7c0b442d183d201940358fc909b9076e78d81db058f2444410854d11fd076e76181e900ca01ac26e8ee11dbe0684033806900ca01ac41e8049009608941ed81da84ef074c4914269924621f412b88b4840b0134024864105f107a678d81e883df090c49141e99042012402784bf0fca440c0cb841483a71aa42e441d1809e012402581d0825718dc095418d9f921ab436c852704ea1fd417082830be611947e0418995d6273457d8a8a830711f40cb838082d7009c0d7890e82d3226c1ca888682bb37840d88cc880db023c03641358a4e3f9c09a812f0d56053c271851c82a300b420c891e800f07bc0034149839e104a0a3c441024504de1f6805e823b18fc85740bb873a0e7c49f408b94ce47ca02fc05f1b7e02ec045811d1ac2079c6c8411d80be36fc05d8d61011607c4680848f1a3a04140f98e4b0a4238e426782eb1c320d440ae81230e7e1d2c2ac81468117022c68e81371cb2017c6df80bb0c25022e02f8dbf011605d40a8811c826f396c02f8dbf02fa022c82885751ca904768288e5481bf1d2481740b182e24452052c1770745022e052808b023a39640be80b11a02004c18140b1823a396405d8d61011602c42868e4f009e117439d40b18162037c08e8e59039e04dc233846308ba09a209bc08b0e76037c05d8d611b22042404581cf009e393c25681370ea21f9c0a48d1d077e38e209bc7390f72444487882c7198239542188e4c81bf1a440fc8d01026e395425580df03f6392c08e8e5902fa02ec6b0808b039e056408284471c9e013c22e873521da330488887370e861d3c2d58e39224601d209bc1fb1c9607e4680811d1cb205f405d8d61011603f4233889f0102386417782d11015047609b8d91035e088408e413781763584284815f039e0424037874d0a5608146608087099614cc72d411d83f6392c0fc8d010176358428485230116347408285791caa03f40f48081113e191470c82ef05a221ba045c08b1b220ff408e8cc1036206e41ac8858823b128c6b0808b1b22073c05281f903f606bc6808e4b03a63472045c11d07fa01fc0e7818d02d6017c6df80bb1ac205740b481bb1982396c043808b026d05a61ac807b00ee01a403f8527021a101c0b486c282d739640b58d61017615ec6df416b87fa39640c6848706b205ac6df81890e5214ac0c18cc1081a253c68e418987fa0634243816b1b7e1d341bd416b821205ac0e781890e9a14240a241898e5214ac3928205198244ac6808201031108160dd840d1a39063605283fd039e02ec1f08d61031a34041008e4b0b561d342958725031233040df81bb1c86144468e418987c206040c48e5a831b0ff40e78089031a330405d8d611cb601dc03f92550a6639541ff8276831b02ec6b0815d039e06fc0dd8e5b1c863474191853311f904760e78e4f023a364402f8dbf07fa02ec6b08109029208146608e5b0e9a1c9429984830402392c0df818d06d2390a102c3fd1c9e017c6df811d1b2202ec6b0815d1cb6021c44a4149817635840ae81cf0a1a051208ec3fd06b2393c08e8d6102ba02946b081cf036207e40fd8cc11a020814256850d029104761fe835901760472251c0bb0149120e680808907fa35840ae889483133644043818888631ef431f868a87ff129426e43fd9c72029403b807f00f60c5470c8293039e0ff40fc81b103f606cc6808cc105ee22aa1fec3e10176358403b807f00f60c5470c81cf1b220ff40de81bf1a3a330472d8159010e1a8c2998d01031608043ad8e4b0e9e199a1fecd91017635841498dfb00ee01fc03d83151c32073c72183fd1a3a0c9c79f84a306a61cfc72d8e4b0eae08044398d0087fb390c6c883e1052637ec019807700fe01ec18a8e190452011403481cf0376330417b80870dda04e44c283670e8248ac3ae83fd0e5a129c38682011a010f8605d8d61021204143488d9083d33474221846708c2116c72c8e4d1c9e05941ff84ad0a0e41720c4cd911386223a05dc16f017607fc346816f086202ec0ff859720a2395468080f519820624395888883130f8468e8c330176120c71c81631de902ee2188d0107c234740b7804b1c9607a40e781f71b22041c04482230d46390c1b481890eb61d743a187390a2238e405d84ab095a3954727839708b60c5478f91ef05de0e242d140bb811240bc05d805705a246a470c831f222907a62188d011c9605bc644822520a2364407a8e55198207a492a8e5a8d4736440448107039e088c0df8cc11cb6036492a85331caa))) (q (q (ReplayFast.packedGroup 6 0xd2c45c804b0b8e398c7488e2918920d34465400f806234140448273008e02d406f8737001e1b2c0b18e6305360a5c1468e910d5e112471440d99d0a15d4747403d82de054c7f888811b2a00f4662810b1a4a318c0e781fd1a0a036408b902f0e6e040c73186b70b19045e25284ad04d639fa01ec117022a22046ca80f5125a07f40ff81a31cee3a3c29e85330b7615d4742911f1e3e215c2d18aa7104a29c401e917082071d0c081816302450f9e1f3805e80670a4c01943418aee3a3a164d12f217101ee0e7820103f239dc6ca83530cce1dbc1a040339c120a34714829b1d2201fc024805f006609cc03d81af0376365466282f701c61d9c395876122ae39ec1648d6f09f21da474542c982162cb473b82c9029e1bfc0fe8d0485170cfc7be404b8522012a119c02b0465047624b846101f204741fd41f18516012a06fc4ad01bd07ae0f881eb03ce335a0f8ccdf03e234e21fec23915f103967ca8ed71e61028e04380e50145069e0d181a687c3134431f8627160a1dea053c195014d0f5e4a9823b12810f3629d8ff11ece13d21cdc4e9063609721cbc69f15510e46239844c85632c2c580900d163507062f181c08507135c06640c383a2135c06184231c26182a0c6c2b100fa07ba028c051050628440c691fb142506360c6855114310a0e0c68557143101464a2818d143201442b88a0e80a3063450c894500a215bc5084051831a28644a280510db215a450940518d56063450c805109c6149c14382e10fea131421082830be616cc46e418d8722283c0c687031d6d06360c68a130a9a28421c8c18d0a9e284a0c6c50f1d8606344a28a110ada283a0c6c6a7031a283c8738ed907ad0636252850f0319014602889d087031544550437b8ab62a1a1afc6431f050d560c085292366117c78b432f8092070a088c1110236070a196c4af04c90ca670e878d1dd90c3e1d291f485d70c4c026924285cb27bc15291ee85ab19d4339839320d1060e30385ff01e609fa001c003030505ae001816a82a3000c0a842d1800619b2163c00307990afe00182e4804b000c01241a78006069a002c0030009096600182588563000c36242a580060e5a13cc00314f509de00185c284d3000c33b424180061072114c003140508660019204840b000c50e41ef8006136a066c0030199009e001802683d3000c26c41e5800612320f0c00313ad077e0018408807f000c01f41db80060afa0ecc00303bd0056001801483a7000c5c241d180061d4a0d2c00306510606001873a82d3000c38a415d80061c3a0a4c00306bd04fe00181a48253000c279409380061bf2042c00308e9020600186ea80d7000c34240698006169a033c0030c9901960018542809f000c319402180060082026c0030be1012e00185dc8093000c2ed40358006173a016c0030b79007e00184e68037000c01640118102000e919804f003601ac45a83bd0006226c00881e900ce248c3188f45102a20643c8871724b209a400f88cf006a0e3c8db9051010a20ea01ac35b009a01247d0864905f620ec1e782ee803f006c001806b04f23d0442e401b800601ac008804f00360d9c03281690d2a0e6418780351161006e027800300d201ac008801f0096225c442801b077a3d24448824b0075012e035804b009e1a5404988a3116204a42ad88a6825301ac0f4804d09a2086445288670782317a027c04f0485024e035869f077a0e6c0a4813f20e218bc31b8551012623bc48388dd102204a209fc35b061a0e7c34a881510261e1c3c8871320820cb41ab8e1d1bfa1b8409f4149877a0e6c1ad830d0d3e0e7c34a86311e8a246c8eb85df102a1e1c3c89041065a387409fc27d04521efa025c06703d24144035804f02921a5402588270d3e0ef412188370c62475c40f404b80d600440f48049009604fc43f808505d622c20a4c06703d2414400180110092012c411887f010a0bac44b4085802207a40268049009621fc0e8821b0cbe242c2d88d3f19ca07946c2406580360cbc44b40358d36458200dc5470a96223476f888a800700d400d800300d60ebc10283a68007006c01a81e900ca194c302860300d61bc40f4804f009a0124001863b0c82193c1ec8e971c5e3a9c0ec85b110f1019600d8035002201ac37881e9009e0134024806511d20be417d83db0cc61714042815d029222d20aec15d10ba1544368884f097221320aec049009611a410b820c810b00d43234065803600d4008806b010a233c451886b1e9a204c032884a810b057434f8311010a21f42a886d110e23b7c4364085854a41241ca808482bb22d44338551048222a430e83171149024e027804d1ff902161d3804f009a233c43e88b506221a7c7a69049102e20543c08791010a3ff413440858c720b541f68354803700d4035801b003e0ac404288cf10ba22d41c98f410c6209da042c03500d6021404988a30293211c1b788b08127184414f8035002201ac04988130f32019442583951e51024e1de81d71e8a151c29f8906810b006c00f803503a60ac2032c06b0f321b9c323403580223d6c308853f00223d6c0278049229a00447ad82a900d61bc4024804b101e024c4c7820d042e17d42a8884e802348cc0328011006a3dcc03586f1010a06840ca83ca810b004403588c10ace0b444624035806a0684467854b117d0046919806b0302) (ReplayFast.packedGroup 6 0x19e404787030db21acc35e86bb07b2168c7378e751ce2114c08a8e3b01d60a1408c831d092a111427885871ad2010c0af813f062e070420f8a6500c239aa09fc63f0c762cc47908e251cda16c41608aba823339d4737867900ea00ac01181190c7e18ec068826f087a340c71282891cda12a443b4119862e0704057841f04a61b5208ad2330e060f644c286bd0b4639c40478e6f0cf201242c2410f80ea023c35d8a27052e04541a7810e822b48cc04786bb144e3d5c0b886790092261438186d90d661af408d811907b2168c08a41198c2217fc16c82db04160b2c08ace6f0b0a39c2087c29700ea1b6418e849509e2006c1558308811f023c0cb84e50cf201d40478f37142a1372047c6bd011e1c0c3d78026811f01d432c86d90c9e0d8413286790e0614c435986bd0a0a175483d8235070204fc1b1808f0602043c1c18ddd082d043e165831d07b6340c738810f0232045451c8d93243235a209fcec70a3e1f8409f4381a46626141cd83b486c71ebc11a807507020d8c1dac4dd07063b4a1cdd23309d63f844c24381846a13ac7f08363863a043c08c81c286c319e423e847700ea13721afd23310722c621a8d233232d0d3678d89bf06be24c41a689b906a226ec7668571136d0d7e1a689b906a247ec4dd43518aa226fa1a6c557137d045e919811684c319040f08260869348cc2af85591631016e313863f00b5096e9198a3d155e096c5954341962e28bc12b8a9e86071aac293818c80b71dec02d83e085e7154c4a042ed8b121a9417441ef9c7e0fac0f742e98d2e19c213fcf9f0321011e02382ec849b217c126827f07d20fcc71d42cf876a250a165c2cf11ca0f0c37a42c78d061adc1a2417382e61222094c47d0c9604a2161c5bb10c90a6e414812d05360efa00ec01d0b81050e01d814322150a5611d8ecb23460aea0f9d24307bd035e1db80d683c707cc0f18d4c85231aac16342898d5e0b2a13fc359071e0fbc42f426b836e13d2126c85f1b860f941f58e328317021c0c54241836e009a118c5570ab6288a116cacd0a9e2af2036c64b00d9064678d8aab0322157c4ae419183220e020fed03709ca04e429f852d11d906462ad9201152900c60ac803081e7004c0c8866f125603ca0c8c13906260d240c8838b055219fc0e1419186260d14079817f0692004c0ce81cd0cfe463c0c881e081e7004c2be40d38db62424079832501a507be1f18dd083d31b6c0a482af0035004e009813386c604cc7f1401380260d8491240f98306155c819401386261b6c143801301f203fc332801103de118409c8ace81f33c6c00980f920a2009a07cc313245248940f4833f01f200440e8846109aa2ffc0fe91ef248503e607e80f9032a070a0fec6db04d209340158023045a12142504013862607f409c8345069205fc002829300261afc35e91ef08063a4c2d682f31e320f7a115c611055e0ab40ef41fd88ce0c4c0ca813903fa03e411181c283fb03341a2412181fe41ba018c043006204820facd2d064e38320f6c1d10cdd029619f80a483d707ac0f981f503da33520f2c5f70f8907760bd83a2834706540e4419384ba13dc36341918c4e118c23585e4831f4a4494c8af6830728dc2a68a2e82df16242c58af082c7058c0b785690ade27520b7c9e50aca27720b1c9411276158c49c4145807607040a1c22d22b5048e23b82410a5e3ce208bc3ad130a003a06ac0d50199034e069863f04fd042e30b91dd0dc9042634f91f8816b1a7c05a41038d12079204cc3d30df501b604c806c81bf00ac1af40dd851208aa06cc6db073503162939078816b0f1c3ee40b38db60552051c6db09110226296852f002101ee0c88193003501c6118879280df22b434180150d8500ce245803280af154491a4047896e0ba40c182d6807b19f4343851a806738b42458d7506a23992007c0b3000f036401e8033038e414c747803d1b2a003c6b780331a4a05640038e77040234140448533112a486473f850500ad001e0e7846701fa05f4008800f1ade00cc6928159008e001418a80cd0746017c7148e09000e01ec6824047801e35bc0198d251cc621a4624829107cd00f6023803d0a0a003c6b780331a4a443c0924047807a14140198d25001e35bc0928dd7001e07746b7403d801e35bc01e8e7f0a1a011a01ec033007a015e233817d01fa0044086843b080e12cc1318277018a1eb2023c0331a4a003c6b78125039e47442c88ec317ca1fca019c03d008e00f40388e8501fa05d4886800f1ade0424019806f00ae39ea037c00f1ade13e47458a9b00dd015e01e81bb198a021c7478033001e35bc084805711261c9a02bc00f1ade43f402b80e3028605147218a9b00e23a1401e800f1ade119c00281f1060500ce747874d0e4a00f4019800f1ade0424043888e80e33a3c0078d6f00e23654084803d03ce14cc0dd80a3198902ce74585731d1d01c60d7803c808f06bc6ca400f801e00f61a08dd6801f3a3c00785731d1500ce0dd8cc4801f00f406c800f029a414a007c0d908ce1bcc07e80711b2a00f428a85130a0a05bc0a781fd03fe341473b8117001e3494747818f0a6600cc73b8e7f1cc60f9c00a88b90b8e3a44714834d0b622a8a007cd050112073c07e84671cfe047c023805f059a0374059800f0e6e112c3a18e91054a0a5473182c31c11011e73f8297002a)) (q (ReplayFast.packedGroup 6 0x3ac1a640f183423f5a075c30f126615ac368824f024624d204cc29b084901be03780f1071e06948c2806f1e3603ac1d081f305e602620f9c06f062603ac36d83a10aa224ec2b7828713a9069603780f11e3603ac1d081f3055a0abc15f883081e33c6c075839f074223ea075c06f071e47d202bc057045902ae22d8e9c80df3c6c1ca83a1139201bc2a8836c80df0e541d0844d1e36272481b84e502720e3c2af842b0eea0b1c0d240358db60a1c2938425053600d40558478809f3fdc1c3831b029e0e248c68385055e181c21b82710d0617fc123806f1eae429c334866b0d7a013c0758387070a0c6c1c482af040901be0a7829908b217a433080f100de084214cc24d04460d540e8829c848f0e1c18d86831fee0e145328b33087109162ab895884670e3c2fd887507e20fb42bf8298845f3b143ea41f18aa2155c1f441ed93de3d3c11e41bb874a03ca0cecfc307420bf47db419985960f6c6e6419383263c6c55b8551156a3b3411f41939e362adc2ad8ab082df156400640f58d8e008c36040a38bce09142d4409d81322b34553832113ca187c8d88ec90d263e2458f880d20ca063c9304099813a1b7404c8a71074a004c04e8a370626279417e83210742187c0f98611053e17e437086e5163e3cac0c7409d813229c41d291b5013a2bbc31383910795027619089e50742187404c8a7105523d6c0cc819d074a0c4c00792270272215c35e8eeb1f9a08e4119840b0036091c48c8b1e8133279404e88070f0e02644f2409d9bfa0c8204ccaa706420e7c34a830d06b6410412f82391649024618691ae811302243b58d7e81131dac2868eac80971e8c8c68389070e181c157831b086d005600a80ef01f603f4025843f00ef3c6c3f2404b835e440a01fc01501fa03bc111804b027206f40d780f509f213dc07d8077093e19bc56a853f05021764207803e80971834561403f893616e417b800d02de24d41a689a9139a0d740484015807e1c0c09784f7035e434400a853d00961e6c06587e48097005486881bd035e06ec27b8139025e14b4044803f009613e45ff86b90d7a1ac404c809d189a08bc36a409d89ee06bc29e84f917fe04e404e822f0db6168a04ecbff0fca24a44c0883103520274772409981320a7422683850712069c1388611144e037c8704099a07608ba025c53d09f22ffc35c86bd0d6205d402581f103c2199424d80990146094439e81911f72027447a409989f205d42268098813b063c1e084468133054c04c403f8a5a05d40978139037606bc0de90d1002a13e401f8bff03a2054c3cd8193009607c404081e100de0e1c04e419383da48448f790e10712129406584b5089a168c7368e731ad239ac43d8cc2813b113404cc5a30e7a3ee40c8403fa1a2026408b4015837a04e478d803f037643440fd8201039e13e400a8bff22060274252819304a320c41ce81a88327260441881a9047633d47038cbd2296381204ed1030fc9005600a84f91dd236c201fcf1b21a2117c0dd81fb040213e4231815d0bd62ffc09c812f007e0f3c397802d04a227a404e801b086a09c414e86bd05ee20c201fc44d09f2073c2528193087e003c32c86b10d7a00fa0c9c6db089a2d0462d8c5122962d9a01fc5eb0c7e064c235803f122911ae1be891488c743443f2845f83f6440a22ec139022d096e1c5825b06c507ce0f9900486db0e541b6428389aa0a0a011c0230d7a40da05dd2330175114e9198860889b48cc4c24447a46615120c7d233031d0cce9198332885748cc2154445a4664b1a1aed23306b9110691988c6887b48cc407443ba4662282218d2331071108e91989da884348cc594441fa4662a0a20ed233154910569198a9c882748cc51a4411a466260a206d23314591026919897c880b48cc4a34403a46625821ffd23313150fce9198aca87d348cc58743e7a4662c821e3d233132d0efe9198a08876b48cc55743ada46625b21d1d23313290e6e9198a3c871748cc58c4381a4662b5a1b2d23316550d8e9198b0886c348cc57b434fa46627c2197d23310b50c869198b22863b48cc1d64309a466290a180d23314f90bc6919895085bb48cc53742d9a46626c2160d23314f10aae9198adc851348cc50f4275a4662bb2136d233151d08de9198a58846b48cc57a4219a466273a103d2331345056e91989e2827f48cc49f411ba466271a08cd23313d904569198b1c821f48cc4c840eb80ea19e426e408f81c631ca011d2330046023c1d640af8746445411b408f8d6609d406c831905a1018618d801a80471c0c35e802300c219e403a8f570ca20a5c2c7804902e2462c240847d0a720d9401340618046068435d808f144e008c1c5831b0e5e0b42011c08f0db21acc35d810f0046046c05780610db219e40248110815f01d436c80610ca2196c18b845080c3291c29f4023821e01d403084b901d6008c057811901d60184320810f0cf21c0c36c86bd022a3d5c32d8049027e05c413283210a72009c906881c822b190404781c10e620bc4129828d04da045209fc67900ea0864197411980c219e403a808f0e061b6435986bd07b6469408c865b00920b6416e83f5080a41ec01341198e060f6c075810f00c2190404786bb148e070412981150d1e056c1038540822b1c0c35986bd088a08dc88a817b004d03ae359831d04e90186919810f130a) (ReplayFast.packedGroup 6 0x76341801c8157181c0a140a780de4a7a052c06f1e8d028603f8260812f0c64081408f80de246a046c0eb027d02161d2813281031624174407d8f0e1e440b140758a4e40da02ac1970521002e005800e80970c4c1a1400b80aa04e402580751bca0fbc733838f1d4a073407b800b01022832005c04b00ea37941f78e67052e01f4005407580aa012c1c781b1035e3a946658d2d069601d40e781f903ee06046848d790886210c92a80ab1d2d01d61c7804b00aa06bc07d8ef905c63d641a2405580ea06bc02a4075809637941f78e67052e3df402ac44d1a5a012c1c7838500aa01d473383ef064637940d8804b00de456c84382d880eb0e3c0258055070a01bc14b824b036e0b6484380f7011a35243138085064901567f18f9724d203ca025c04b071e19ec6f280071d4215cc752404b826e399a022c05500960f3c88487e5236a149c0ca917b079e029c3d19013008a1a0c347851701062102039c421069e08ec1804055a02606548bd83cf0f460aa402a86db02923b4432b865b060a200a027d1b52026029c0ca917b079e1e8c02286170d9a012c341830b0c8201547a9809d014201cc04b87d3009e291403a8a76809f19040ca917b0d063d4c025809d079e1e8c80980a7061646d402280550d9a028403980970fa6013c40387870552023c1c7825f0a9e2c1a050c5050ac213843cd80cb152e274c53182ed160d013e8da9013014e06548bd83cf0f46011430b804b071e013c94886e4812f0aa402a86db02923b44065865d22a101d604e838f00ea296c53185490c3220243e08527099a102c420408f86b20ce441486610bb214d47b2407586b60c2c0c7859c80e7003453489dd153e2c542a485a4809f06548bd868307a9012e0ca83cf0f46015416840458d060f3c32082a9123e16fc311918103560c94081809705f1010e2ae8ec30fe500c66bc905f1a59004631f84d50c1215f2005c40103b22662003c35902fa001c01880fd08ce0a940028011062a09cc14980430d7a1adc066804b002a0cec884803b05ca0fd42c38f65009e01141c781b3063a101c7b18229071a1404185840b0016014c034c1a90fee2602029c1f30699002e00580531abe35dc6ab89af1ae216c4489855113c1014e46b80531a1a346468d8d15195a349c69585b1056a021c22589d9069a04f40474053839e049419a87450e5a14347228e0b198e1df46cb4045a2fe161c2d1844d107e39d468f8d69198638ec02280ed1cd9013e00a81bf0362047420383890b46113468f8d691cd63ee4736810502b2051a025c0310d7a0a940964043a0a600c201fcf910cdd00c635e86bf0cde03ec2968080805f033408b40098a4e01da003c0090d7a001c293802f0366440c03b402f805e05f435e86bf085e1c44024831501fa19ba017c6bd0d7e149c290802f02ba03f4120402f8c7e00fc29082970cd2101c46140098d7a0024290817d005e08940188f1b0086033403f815d00de10c42224043801200bc2cb80d480730d441f94031a026490c93482e4805f03ec07e86bf0cdd002603a817d044a149c226838f07a609a41284001839a00e40278001049a05dc052800900de0f8c0258cb51b46445415c834d077a0ec41dd834f023647240204009814a32dc6da8d430d4236941a6827d001e0d4c35d86bd1b5a37540f7815f08ae010c071802f0e361d7c0bb828d222a0a2c18f80311b4a0024047404b87c632d46a08da31b560ae41a9834c80630c7c07182b505fe3694018833f1a1d010678d83c68073012c089804f000201041f18cb500be01bc12681710d66014c0a78153039e080c0348ce7084600e403980a107720ecc20f4073857211146d18f130ed900e667382ef007201440508469077d014e1268041009611340b881950165012e027800100820f8c5e38cb500be01bc1268d8706d21acc0588da30572046c7fb83890b0e463402582d9053e081c08c8635069901061268001009e36d4029800f196e1aec35e8dd503de115c039804119d2080c0e440b1814a070a020c28501c600bc02087fd059a142c15a87371b4a1edc36585d302c216544924073809e09345e6807280a72f340b881cf02a9013e00083e507d6003c12686bd1c8207ba000c001009e0fc4007824d00a61af473840538af60002022c045008638940588d68809f000471d805f049a1af47238581149500061268bd100a632e46db8dcd005e0adc071806f1bca1acc35d86bd1bc6377c142832f0222013c0008d450b0e14143e5816502723442000c31f01c60adc017805302be09c4047871d1b4e1d94000427180a60c7c19f80311a21013e6f286bb1bc60a1435e8ddf00461acc07182b700a62f44037832f089a0b640ad838514ca369c1938d1102ee09c46a28587050e17cc0ca804e84e300bc0af854d0f95090607d80ef130d07d63089208836f07d4007416b89fa14f40db816a845b06bc120416982d21b6c116828706321aac06c82d1048f3c6c1e5422d9e361fa44bf4169845a25fc4b28957081205a44bd8693236224da116c40912ca15444bc8fc912e21b444ab41e383c61802108cf1b106107ce1dc83bd1349069622b844f0c4903ae0758f1b1281058e1ab8125012103ae0b180eb126e3b342a8893a81d71bc407585671275058e0d286f102c5069637880eb92820d34075892f07321f0c49940eb9282)))) (q (q (q (ReplayFast.packedGroup 6 0x16a01bc0c30bd20782013c12f04f100968c781c4800b1fd40024023863a072a002cf1b011a001402082150046440c3f280cb042e009c01285470aa20e2a013c027006e34e2013c2210fca142402384b5004e15d474c40478a1a365c01bc5330aae0272013c015018e03bc39a84b50976101c131827705be007c49485010382020a011c08d000a010410a80ef042e35d401187e50442032c01385090a1a3a7c74a80150e6a12d469482731d360cd420387450b5e17843e88ea308aa1742013c02501f215441c58f551061009604e8a2b07d217d441840239b3614c401291bd004614242868e9f220e3a52011c35f00de39cc0df81bd199234a40438598800b073c04681eb01de26f486880050ae63662002c1cf011a07ac07790d1137a079c2b98d728007001401e8027008200141e784d7004613546a4863f2216000c003852103b604c427d400389a2009c0208005032a083405e8023004e010400284d7032a0834063863f079e35248858253096a090c1378a730006029436d8f1b06b2068c0e2838f06e60dd408f82d70c2a00dc28c88310352260434b823b06621e243bc8af2806f1adc01b4005804e010478d8005054a18a426b84d503a613443f58283063a0732002c023004e010478d83d9058a40d426a80050506011c024817b05ca44549094047808222cc71a831d089a3c6c26a84d1094a18a4116816109fe061c098841911d60b242ca8aad0b2603741138047009a15ec6ea404d88ae14943e687c70f061ccc2e9805904f602e467c40479c4e39f42248e88800b135c26a817f000a0c548f79212804f0a0c0e780230f5e18ac0e7802317ca1ebc02386ab0d6e249c7ed8026808f073c0118be507b640b431f833b0b06442c1ef84b104a629cc06484d1017a011c25a87af009a036436081df09f20712026c33b017a011c3d78fdb06fe1b0401b81cc807b0e9400940238d7a008c36d860f0dae00f41ed903507b2175c22d86650506484c1468f0303021b4c21a826700f5008e35e86bb0e06134432786650cb2135426b804d00460f6481a826503ea11ec257831501ba05dc16485028047013426a82830cb2193c38186b30d7a1aec308802307b60f641738ef309da1c4441f40238112008c046c0e1041e0102011c0890506013432c864f0e061acc35e80230756084c25a85190119013626b866509a21acc026841700ce0df41c183790112083c06a404d8d7a1acc3278659009a0a0c381802305ae099423f847b00c20974057817b0fe60ddc01340af88f611fc03080af003d01368128519009a0cb2044c4d709aa05ec18a87af0cca479c35d87110506134438186b30d7a008c05885a30fea20fc044821706b2063c223869d089a1242044ce2d01123a5475185b10682154458640b18f5e1aec14181dd0cb21c0c35986bd00460d640ca8215096a0b5c28c8195225e0364114822b04ba102c185883104a201a2046c31d004d011e32a8046810b154c190407d82e6082a03cc27f0699010678d8041016a02cc2a8807d00f20c341ad808504aa0fd402187f50f8604ec4c486310bbd02161de869f00de4964194878f0e2615dc7f94079816a02cc03e855100f202c203ec3bd0d3e010403c808d00de252c04285570d2a01f440340b3811a255405a8551016502d64b1804100f2254c34a806f016a264c37088070f0e0f5c82040b580f2254c1ad830d00821a54037803b20ca08e44ba832b0f163af203cc08d00f23c6c4b785570b3e259a042c041011a01bc37092af12d241940c94079808201bc1d2800f0e060e94009804100de003c03c81570d7a489a03cc085074a0c4c7c88fd5074a004c03c81af200a168435d8a26811b0234020806f05463c6c05a8963236214dc3498f89132620343ea85470a9626340918974816b010409581690aa23c6c05a869500863b0c2cf894c816b0104095816906de15448d8895b12be0cdc122408189ca05aa020c0bb021e02d42018f1b0082034c07880410d3e1b3c040808c81e30bc4078855107fd034e05a804101a61aac20885630f860ffa069c4df0db6010406c825d06320b4422040bb816a100c05d82f1016a3c6c02080f1088102ee09f80410d3e0c7c1ad91db0176101406990970075034e32082a90c4601041fa83a30c623e8417d921701a6070205ac04108060eb421580b5074618c47a0808c816b01042ec83f50d52095405a83590d8e155c293841081d709b41ad8236814b029418780a501d62cbc0c180fd0aa203ea07ec30f014903ee0328b2f140a268407d88011d7e24f407c8883131d03ee03787d50dc228c422340f789a2245c771919a814b01940378b2f014a280450580f701f9029603281030c3e029403281030c3e37f4403879101f60ebc1de8b2f0e121f3a081c1030aa22682081c55b0aae26748f8899e81fb2cbc4d240f78d2a37f44038787208208e401d80f2814b1c844f980a513fe0fd4831803b13fa04242a889f713f647c407b40a580de3d14052881313fa1c4c83292af13e903ee0328695014a154407d920123f608c207dca05035a28ca07bc55713f103ce51d823b140103b692181bb044607b2032c065165e0e6a032c0650aae1032032c6db050e18f41cd81950aa2019420940eb8d560baa030c31900c1038e0ca82291501035677c800080cf019c12e40b38f86256a058c7c31299) (ReplayFast.packedGroup 6 0x3a2011c0a101d10016881801d0c7e04c43118f0d0492461c4a48022800713540c0822109ae1fd40e880050006080436490010d8e13f432c84fb0d5204bc475802c800b08840e887f52206085400280cb023208a407191c500a613ec1c380af08160c2c8d98359026601a2016c63f0262131c051802c804b3c6c01240899e360222042cf1b010904f678d886280b33c6c02c40f39e3603ca040cf1b0101010e78d804280d33c6c03440739e3601ca09dcf1b04b504de78d8198813b3c6c04e41339e360942095cf1b0681049678d834882473c6c16141219e360b2a02bcf1b00ad014e78d8052823b3c6c57e411b9e36063a08ccf1b0b45044e78d83c482233c6c222410f9e3640d2084cf1b1301041678d8bee82073c6c4e440ff9e36108207ecf1b148903ee78d8ac481f33c6c58b40f19e3629a2077cf1b152d03b678d8a2881d73c6c55e40e99e360f62073cf1b07b9038678d8a9e81bf3c6c54240d99e36235206acf1b11a1034e78d83b481a33c6c1cd40cf9e360e2a064cf1b0701031678d836481873c6c1b140bf9e360d3a05dcf1b064102e678d8300816f3c6c52740b39e3626ca058cf1b134902a678d89d281373c6c4ee40979e362b4204acf1b147501fe78d8a7680333c6c59340098012010419d801913321004233809500fe3fc4315407f80fe0066004809700321ebc829883480333c6c04b80090032127c60383ca812f3c6c004855c80ff149c200401981323c6c004804106760f3400c84011332078c2978467015100667c8903f05c605d43ec40099e3601fc770800900321002004c07f1dc2002203fcf1b0a1e01fc4cc8019844600643f2407f80fe17a42968461116613ea03fc50f09ba088c0048400800f173400388b2801706cc005407d9e360f6a033c641030e063418380be80bb02c4059404d91d61262023c03b0bc629944b5403da4461f2a019c52f0a5a078401b866f05061b0a015c5d907ea075414686c2804b0d3c17e839a803b00ac88487f30056442436d8195003a009434181730a5e083c11180070065007601581950db61ac40b9801d002a083a00ec077005606543d186b101b2011c00e803c808f00b431384d1210a07a200ec52d0db61ac40ca802b0452097406c86bd0d721e8c8e280770302088c0ca80450c7e1b6c7d883fb0396025c1bc865b100a007405b403d8d62065436d81c5017a01f2015c07701560654015803d0d62013400680470c462ffc27c86db00ba025c0e3404d8db60bd41be8066808f00f435e922701560114026403d8156011403b8047001a00a401e804d965e0134052407b8c422bca026c21104a206a44c0823b0d2e45cc3bb87790f0e202482092af00f500ae055804500ee08841118007002a08040e8815d00fe00ac01485cd02621402015c0ab044601dc100815d00fe1f8c00380150b4208840e881ff008a029459783af0c7e1b6c358804d01b2114405c866501761fe405b802b055a028c4e288f304ca11b40629097001a08440d489810c4208ec2c480c3031e37e467b80e911a63844707809b06e1031603b80ab0402013431f86db008a001c111822103a200542d0815d0d62036405c8665017601fc3fc80b7055a099423681950e5e0e3c05187e3001a2cbc21d80a5075e08440d489810c421624061818f05fa0a8467f8e1705a6039a061c69d0fdd02de0a880b68177098c06f81e8817301fc0b383d1087d02ae78d87f2815307841ef403383a22272014c5e30076188c31f88af02420ea2012c045007a065436d838d070e033c055838f017208a4140825d0d32009410b81bd008a06541148501007a46447ab80a5039e00a400680470fc900a624388f30052054c019845315d2063a019c033140d009605c823d01fe01148c882af032a083c0b68153005202a41f08024815306543d1804501a202a205cc1950db647bc4f385eb0d6a06040b9820e804f009c10240b181620e9a05ac0a500a102261db83b1152d01563248040801b003402a8f1b06c1003678d8055001a02242a68aee811302242878040801b003402a8f1b011201048fd818f00de149c27184251fd6047c52d86951fe6201c3c38091152102260b78f1b00aa154c57786ab0a4e3f0407a8ecd08ca41ea043cec52415015602a808c807b00f40764055847e154402a88170f02021c02280a50f86138c04480c5031101560438055075e01140528f4d1e8a155c546800d11060dea02ac055010e01140528639032a41c47b185511515015602a8087032a400c0378045014a205c40987790e2602d434a81b513520ff401d40b5810e3d8c02a806f0c5a114c37140b387860102058c3c1014902be0ca87a3238a069c3ff8388811315442ad8ada810f021c0c9805501120e642a88a551d86021c0c9805501120e645288637108a26a2044c087032628fc02a8427001a156c2a88a871d9a2a2a043c139084a08fa02ac055010e0c74043826d0d3e0e9411b80eb0432476c14480450119021e043821880ab157c2a88557008209d402a800c810f09b4044819307263d043188086811302242a8830f04e90226136823704320e5c1448089032646d4046c55f008102261ce826d1e82035c043c6370aae08d41558883001902160378301073a0d3a03dc3b50aae105202dcebf093a3d34028405980821104042404d8cb24542023c62720d6)) (q (ReplayFast.packedGroup 6 0x2b404f862709a2483c0038103012e03dc15d8295054208e405b80510042033426081e0800f0014037800320ca185c29880130a8e1b944048779000e018c02088011de213441a6831123120052003c627054603da001c0090016000c003800f08fa46f43d981a1059e039c752400b800e002c00b84e5034211742804017a37a001a005c007237a001c0058019002e006c31186570106022a00dc47d0c7e1b6426982b3249e01aa00bc019000e065c0d086d90b06005a00cc0070336067c00c810109a6006a00cd177000d005e26b8041000e3b34001800f01023fc4868807d1369002e31f800a801f18fc2a5800d0017189c18b877b079240647b482db054e49440358128800f00240058551001600642dd800300de003c01c802f0c7e0cec0e78007001a40444008ebf1e8a005c35485d91106061c0158033067a05cc02d8a06802f075c55140078676189c3bd84d108e6026400b8f690566001a017c54b013200347b4862709a2005c06580068017002c0044029845e482a005c63f0072006400585270052032c297852d022e00dc0f08033115e1a0c35b81e50272043406e83468053000c04e8547003204640748ea48017000c04e85471d6a000c00c8029013a00e4005802f022e01bc0d2800f02723f3420586250b961b2445986c105062a04135882d103615340c287c8805f000c2a3819107620c440378617049e021c372400b8052002c04b40298c7e188c2f183a90e321b2426b802e8017037c06a80d90006151c03786931fa606944038787007a087410f803b001602dc1ad90410a9a029c13e87ca8017000c2a38fd3007a00ec10f821d101a1c5c40487810f82037c06a80d9030e040c46e8afb00a2002c17d82ff0ef600a4006400b800601bc0e7805f07ee0c1c1ac830300161b2201dc11907d6017c1838117060600ea01ec5471fa600f41d78119022e019c355803a807b203438b806f07f20d64414803b8a9a03ea01cc019000601042af809d0a8e048403e8ea480330064020855f003200b60208553013900a62a6803c8033000c037800f074a0d9c02280b5003202742a380090052185c37288090ef200b402983b905fa0a840c888c901f900b604e806f0a8e011401486170dca201c3c888090f020d9c05a800f074a1b6c2a6802d005600c42938829050e04b40a590248063038404d8afb01f100b634c86a90d560384078812b1c3900661b38045016a000c1e086390012154400c88011d7e41c47a28011003f220c551401980de4abc7b4800c8023155c08e4003803e0164001801f000a154416e841d022e0014022801900c9000e001802d000a007c21e85270022096426b857c805b007c0f880048017176409c817900161a0435a8fea801718fc19d8903006e122407480710061000e0168003001605ec0be86c88017414401f4003803e073c10b831f000a154401d8139000647140058d2d007236740838127001e1cfc0df87570316332a001c1fb000500ee00283af076e47141f9402d803e0164111822103a1007e0028009240246f402087c304360f0c03e800b8016379200cc39702b5004e00f8013000a172c04e854700321ae401d86de8033004c04e80050a8e17642f1801900aa001403786170dca200477888090f02093c00281911d922bec04b804f0129007e0098005013a151c03785e3003e1b8c406871710023bc4403878710123e1438f85d90b9600b400c807f049e01e492485b51d92410402080f3008a025a016c0050a8e01bc2f1801f0dc6201c3c388090e3e17642f485eb0d72197c2e586df0816140c08f804b009a00b4059404d800a151c037801f0dc6202438f8f851f3e013402ac55300810136022813c80970014037831d0aa601040c08156805b024403c401380261aec2ec85eb0bc61ae4330865f0b961544016815b009a0fcc2d083a5009645d40d7823302ad01362ec83e70c62178c08a861b0b960b547bf87d70b3600ee2058fcc805b01bc9138fcd0816189458d824f06de2b1a009c5d90bc6172c2a88012804b009402e4013805a004a011c03b00463d1404785ef102629ac1b58ac6807729b446e869504122a8a016c06f0c2e00b40118a6d163640844f0402d878601742dd8025808a0102011c69b0c6201bc3ef808f203d004e16e811502b6036c71883f3082601142204005804602fc0698013019200140208c1d06b200942f18338804b00140928040800b02fc069801301923b243ce87790f820a8c002802317fe102c01d82390bc6188c02a8025001a188403d82bd01a20bec320866b0992143c016811b0925009683280228027008c5ff803b017e034c0268045032a0344012906305420fd40628afb0c6a1dfc05c85b70126490c1d28013027623ac30386110979013636d80230bc600ec311804d06720a1c87283131f7d01363e180aa805b11bc23880c31d9a02ea011c02d019e0134011806900ea01042ac80ce80d3008c0cb81fc80ab143c067804d8a9a02ea016c59f004702fc07f80d3017201cc1868697010a0d6c82085ed0f0a1e1c0688ef10f4e3b24064804500a9007e349869500fd00560588113243d001e239804d1241000e110822303a208040ff80090c7e000c53384c2800b01bc088400380061fd400a9103003a135c11084d50302134410080050a02135c0e88687000e1964011801f00da) (ReplayFast.packedGroup 4 0x16ec00788130e261b84084400f8aae3d142ad87950561002e2a8800080131eac54c40078002143c04640058a1e010a000c001000e1aac293800523f6109407a8f670bb20392002c001048e001404e854700020024027800b01de03ac0448311005202a2005c54f01390026001800700260ce41ac8005013a151c000854f015203bc07691eb0fa9001e0038001000a01bc0078fc9001a152c80888011de200242aa800a801f000403b400b81c2026c76480fa801303ac0548ec901dd001e00081050f860272000c003000a01bc003800d0a964044404880d0f021c5c7618013013a15340048001001603ec00e8045014a026c01880e10d5246ec7f4400b800a15342a5806f2022200477880e11d92026a000c005000e00342a5806f20223b0c04e88090f82149c00084c92286102c7ca40018006002400587f505c210b42938005000e01bc7618013067218fc0608287000219ac024833302ad000631f85fd0cb645445818333017a043c000400b8fea053417084330db60a1c0308319055e031c23f81e909424542004cec30059001e002806f2032001c04e8ee11e163b7c02081b10372086c09b40078c4e13449078531000e1b6c01a82f5003a0ab40134007800a01bc00190650c2e151c37288090ef21c7c2988013122e0bec1e4841b2032))) (q (q (ReplayFast.packedGroup 3 0x15441f94015802a010400291fb002e00042a880190036156c52e401b80021544002888314da0dbc4d640198002005c2a883b7000a10a41cc855b10263d1400f85511525005e0038057000e00042a88a49002a0104002863f1106237400b800d0c4e478426884ef0fc60174060828f028a008a00bc0010aa2048c42940158abe0002004c2dd02b6035c1f340058002001400481f08023095412b83f50581002600280090016000403780150086065400888130e264abc370800d20ca1ed480f8a7e802b00240228042801f0f0c0124009801e00342a5800b000a00042ab8009157d003e037800320ca002c00280130002) (ReplayFast.packedGroup 2 0x1b6c2938035050e0c6402381348023001400486ab00020bac02280a5002a0c2416c869f0022050200ac001000e00542a8815a802b00040048007008a02941cb85510839003e004800f00010026004800b8b3e0012004c017000e005400280010032220c00580088033000400380150879005e00380150002)) (q (ReplayFast.packedGroup 1 0x1b6c0038013001e0044037800b002a01140528527067200d41438359001a0c642a58047021619cc34f819d0699005604680008023002c00880050012) (ReplayFast.packedGroup 0 0xc00080050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26664 : (runProg 6 (evenMask 217) (s26664,get4 s26664 0) p26664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z739,Z5207,Z739,Z739⟩,⟨(R u65 Z1689 65),Z6402,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2742 117),(R Z7521 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4252,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z986 4),(R Z5426 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z6634,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2937 121),Z7754,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z384,Z4626,Z384,Z384⟩,⟨(R u32 Z1196 32),Z5726,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6981 u64 64),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,(R u120 Z3292 120)⟩,⟨⟨Z599,Z5021,Z599,Z599⟩,⟨Z1487,Z6126,Z1487,Z1487⟩,⟨(R u48 Z2467 48),(R Z7288 u110 110),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z785 78),Z5257,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1765,Z6454,Z1765,Z1765⟩,⟨(R u53 Z2763 53),Z7586,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4314 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u53 Z1027 53),(R Z5482 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1975 u110 110),(R (R Z6698 u64 64) u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3013 57),(R Z7790 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4702,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1299,Z5830,Z1299,Z1299⟩,⟨(R Z2241 u111 111),Z7129,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3355⟩,⟨⟨(R u78 Z635 78),(R Z5065 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1515 32),Z6212,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2598,(R Z7391 u64 64),Z2598,Z2598⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4122 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,(R Z5322 u91 91),Z888,Z888⟩,⟨Z1816,Z6514,Z1816,Z1816⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7648 u110 110),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z316,Z4380,Z316,Z316⟩,⟨Z1101,Z5554,Z1101,Z1101⟩,⟨Z2026,(R Z6828 u64 64),Z2026,Z2026⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨Z512,(R Z4920 u86 86),Z512,Z512⟩,⟨Z1331,Z5992,Z1331,Z1331⟩,⟨(R Z2346 u110 110),Z7190,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3413⟩,⟨⟨(R u78 Z695 78),(R Z5107 u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1562 32),Z6294,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2660,Z7434,Z2660,Z2660⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4188 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z944,Z5371,Z944,Z944⟩,⟨(R u68 Z1857 68),(R Z6566 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2903 120),Z7691,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z345 4),Z4508,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1163,Z5674,Z1163,Z1163⟩,⟨(R u57 Z2095 57),Z6925,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z4964 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1435 124),Z6054,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u47 Z2412 47),(R Z7237 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3491⟩,⟨⟨(R u47 Z714 47),(R Z5167 u86 86),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u32 Z1607 32),Z6342,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u124 Z2701 124),(R Z7457 u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z748,(R Z5220 u91 91),Z748,Z748⟩,⟨Z1706,Z6414,Z1706,Z1706⟩,⟨(R u117 Z2747 117),(R Z7530 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4266,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z999 68),(R Z5445 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1931,(R Z6652 u64 64),Z1931,Z1931⟩,⟨(R u121 Z2941 121),Z7761,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4642,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5752,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u47 Z2196 47),(R Z7008 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3319⟩,⟨⟨(R Z620 u14 14),Z5031,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1497,Z6146,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7298,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5267,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,Z6470,Z1789,Z1789⟩,⟨(R u117 Z2784 117),(R Z7596 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4340 u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1064 117),(R Z5494 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,(R Z6727 u110 110),Z1984,Z1984⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7807 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4708,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1309,Z5862,Z1309,Z1309⟩,⟨(R u124 Z2276 124),(R Z7141 u110 110),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3373⟩,⟨⟨Z640,(R Z5076 u86 86),Z640,Z640⟩,⟨(R u78 Z1536 78),(R Z6232 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2608 u122 122),(R Z7410 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z905,Z5332,Z905,Z905⟩,⟨(R u4 Z1827 4),(R Z6532 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2847 117),(R Z7656 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z323,Z4402,Z323,Z323⟩,⟨Z1134,Z5561,Z1134,Z1134⟩,⟨Z2030,(R Z6852 u110 110),Z2030,Z2030⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z518,Z4936,Z518,Z518⟩,⟨(R Z1339 u122 122),Z6006,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2356,(R Z7198 u110 110),Z2356,Z2356⟩,Z3420⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5114 u86 86),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1568,Z6306,Z1568,Z1568⟩,⟨Z2665,(R Z7440 u110 110),Z2665,Z2665⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4198,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z964 u91 91),Z5389,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1863 68),Z6580,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2907 120),(R Z7728 u110 110),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4530,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1169,Z5681,Z1169,Z1169⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6936,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u4 Z564 4),Z4973,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1450,Z6066,Z1450,Z1450⟩,⟨(R u47 Z2417 47),Z7248,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3498⟩,⟨⟨Z719,(R Z5181 u86 86),Z719,Z719⟩,⟨(R u32 Z1612 32),Z6354,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7475 u110 110),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z755 u111 111),Z5226,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1734 u42 42),Z6426,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2751 117),(R Z7562 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4292,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1008 68),(R Z5453 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z6666,Z1942,Z1942⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7768 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4648,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5795,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z7073,Z2223,Z2223⟩,Z3327⟩,⟨⟨(R u78 Z626 78),Z5045,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 Z1501 32),Z6174,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4090,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z849 65),Z5286,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,(R Z6490 u64 64),Z1799,Z1799⟩,⟨(R u53 Z2817 53),(R Z7611 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z281,(R Z4352 u91 91),Z281,Z281⟩,⟨(R Z1070 u86 86),Z5521,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2007,Z6755,Z2007,Z2007⟩,⟨(R u124 Z3084 124),(R Z7836 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4906 u86 86) u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1314,Z5958,Z1314,Z1314⟩,⟨Z2295,(R Z7162 u64 64),Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u78 Z680 78),(R Z5086 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1554 32),Z6250,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2623,(R Z7422 u64 64),Z2623,Z2623⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4166 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z915 u86 86),Z5352,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1834 4),Z6540,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2894 120),Z7673,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z330,Z4417,Z330,Z330⟩,⟨Z1146,Z5576,Z1146,Z1146⟩,⟨(R u120 Z2059 120),(R Z6873 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z541,Z4950,Z541,Z541⟩,⟨Z1349,(R Z6026 u64 64),Z1349,Z1349⟩,⟨(R u48 (R u47 Z2404 47) 48),Z7206,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3427⟩,⟨⟨Z706,(R Z5142 u86 86),Z706,Z706⟩,⟨Z1594,Z6316,Z1594,Z1594⟩,⟨(R (R Z2691 u56 56) u60 60),Z7448,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4224,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z969 u91 91),Z5396,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R Z6598 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2911 120),Z7736,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4546,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1177,Z5693,Z1177,Z1177⟩,⟨(R u121 Z2126 121),Z6944,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211⟩,⟨⟨(R u68 Z580 68),Z4991,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,Z6082,Z1472,Z1472⟩,⟨(R u47 Z2421 47),Z7258,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3505⟩,⟨⟨(R u47 Z723 47),(R Z5192 u86 86),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u32 Z1620 32),Z6366,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2729 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z766 32),Z5234,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u106 Z1746 106),Z6442,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2759 53),(R Z7577 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4306,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1015 68),(R Z5473 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u110 110),Z6682,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2999,Z7782,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z430 65),Z4690,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5816,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u111 111),Z7098,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3341⟩,⟨⟨(R u78 Z631 78),(R (R Z5058 u86 86) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,Z6190,Z1507,Z1507⟩,⟨Z2576,Z7365,Z2576,Z2576⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4114,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z864,Z5298,Z864,Z864⟩,⟨Z1808,Z6502,Z1808,Z1808⟩,⟨(R u53 Z2821 53),(R Z7642 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z306,(R Z4366 u91 91),Z306,Z306⟩,⟨Z1093,Z5534,Z1093,Z1093⟩,⟨Z2016,Z6784,Z2016,Z2016⟩,(R u124 Z3095 124)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4912 u86 86),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1322,Z5974,Z1322,Z1322⟩,⟨Z2339,Z7179,Z2339,Z2339⟩,Z3386⟩,⟨⟨(R u78 Z686 78),(R (R Z5093 u86 86) u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1558 32),Z6266,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2645,Z7428,Z2645,Z2645⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4182 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z938,Z5361,Z938,Z938⟩,⟨(R u68 Z1848 68),(R Z6554 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2899 120),(R Z7681 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4480,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1157,Z5654,Z1157,Z1157⟩,⟨(R u120 Z2068 120),Z6910,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z548 4),(R Z4957 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z6038,Z1394,Z1394⟩,⟨(R u48 (R u47 Z2408 47) 48),Z7220,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,Z3443⟩,⟨⟨Z710,(R Z5160 u86 86),Z710,Z710⟩,⟨(R (R Z1601 u91 91) u96 96),Z6328,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7453,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4236,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z978 4),Z5410,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R Z6614 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R Z7744 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4614,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1181,Z5717,Z1181,Z1181⟩,⟨(R u106 Z2177 106),Z6961,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u68 Z587 68),Z5004,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,(R Z6100 u64 64),Z1478,Z1478⟩,⟨(R u48 (R u47 Z2459 47) 48),(R Z7264 u64 64),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3531⟩,⟨⟨Z733,Z5199,Z733,Z733⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6386 u110 110),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u117 Z2738 117),(R Z7508 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z742,(R Z5208 u91 91),Z742,Z742⟩,⟨(R u65 Z1692 65),Z6406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2743 117),Z7522,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z175,(R Z4254 u91 91),Z175,Z175⟩,⟨(R u4 Z987 4),(R Z5429 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),(R Z6638 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2938 121),(R Z7755 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z387,Z4628,Z387,Z387⟩,⟨(R Z1205 u56 56),Z5730,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6992,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z615,Z5027,Z615,Z615⟩,⟨Z1490,Z6130,Z1490,Z1490⟩,⟨(R u48 Z2469 48),(R (R Z7289 u64 64) u110 110),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4060,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z786 78),Z5259,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1782,Z6458,Z1782,Z1782⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7587 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4316 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1032 53),(R Z5483 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1976 u110 110),(R (R Z6700 u64 64) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3014 57),(R Z7792 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4704,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1300,Z5837,Z1300,Z1300⟩,⟨Z2242,Z7132,Z2242,Z2242⟩,Z3357⟩,⟨⟨Z637,(R Z5071 u86 86),Z637,Z637⟩,⟨Z1518,Z6214,Z1518,Z1518⟩,⟨Z2602,Z7399,Z2602,Z2602⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4126 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z890,(R Z5325 u91 91),Z890,Z890⟩,⟨Z1818,(R Z6518 u110 110),Z1818,Z1818⟩,⟨(R u117 Z2844 117),(R Z7651 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z317,Z4388,Z317,Z317⟩,⟨Z1102,Z5557,Z1102,Z1102⟩,⟨(R Z2027 u111 111),Z6839,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨Z514,(R Z4922 u91 91),Z514,Z514⟩,⟨(R Z1336 u122 122),Z5994,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2347 u111 111),Z7192,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3415⟩,⟨⟨(R u78 Z699 78),(R Z5109 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1563 32),Z6298,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2661,Z7435,Z2661,Z2661⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4190,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z947,Z5372,Z947,Z947⟩,⟨(R u68 Z1859 68),(R Z6568 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2904 120),(R Z7696 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4518,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1164,Z5675,Z1164,Z1164⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6931 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z560 4),(R Z4965 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 Z1436 124),Z6058,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u47 Z2413 47),Z7238,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3493⟩,⟨⟨(R u47 Z715 47),(R Z5170 u86 86),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u32 Z1608 32),(R Z6346 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7459,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z752,(R Z5221 u91 91),Z752,Z752⟩,⟨Z1712,Z6416,Z1712,Z1712⟩,⟨(R u117 Z2748 117),Z7532,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4268,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1002 68),(R Z5446 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,Z6654,Z1935,Z1935⟩,⟨(R u121 Z2942 121),(R Z7762 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4644,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5790,Z1235,Z1235⟩,⟨Z2198,Z7044,Z2198,Z2198⟩,Z3321⟩,⟨⟨(R Z621 u14 14),Z5034,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1498,(R Z6154 u110 110),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7300,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4080,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z5277,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6474,Z1790,Z1790⟩,⟨(R u117 Z2785 117),Z7597,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4346 u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1065 117),(R Z5498 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u47 Z1986 47),Z6734,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7814 u64 64) u110 110),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u106 Z470 106),Z4730,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1310,Z5868,Z1310,Z1310⟩,⟨(R u124 Z2278 124),Z7143,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3375⟩,⟨⟨Z641,(R Z5077 u86 86),Z641,Z641⟩,⟨(R u78 Z1545 78),Z6234,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2610 u122 122),Z7411,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4136 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z911 u86 86),Z5334,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1828 4),Z6534,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2848 117),(R Z7659 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,Z4404,Z327,Z327⟩,⟨Z1135,Z5564,Z1135,Z1135⟩,⟨Z2031,(R Z6855 u64 64),Z2031,Z2031⟩,Z3105⟩,⟨⟨Z526,Z4938,Z526,Z526⟩,⟨(R Z1340 u122 122),Z6010,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u48 Z2362 48),Z7200,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3422⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5129 u86 86),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1571,Z6310,Z1571,Z1571⟩,⟨Z2666,(R Z7443 u64 64),Z2666,Z2666⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4200,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z966,Z5391,Z966,Z966⟩,⟨(R u68 Z1864 68),Z6582,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2908 120),Z7733,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4532,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1172,Z5682,Z1172,Z1172⟩,⟨(R u121 Z2121 121),Z6937,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u4 Z566 4),Z4974,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,Z6074,Z1469,Z1469⟩,⟨(R u47 Z2418 47),Z7250,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3500⟩,⟨⟨(R u47 Z720 47),(R Z5182 u86 86),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u32 Z1614 32),Z6358,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7478 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z756 u111 111),Z5227,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1736 u42 42),Z6428,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2752 117),(R (R Z7563 u64 64) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4293,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1010 68),(R Z5456 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,(R Z6670 u64 64),Z1945,Z1945⟩,⟨(R u57 Z2951 57),(R Z7775 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4673,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5802,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z7081 u64 64),Z2224,Z2224⟩,Z3331⟩,⟨⟨(R u78 Z627 78),Z5046,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1502 32),Z6178,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7353,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4092,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z851 65),Z5287,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,(R Z6492 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2818 53),Z7633,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z302,(R Z4362 u91 91),Z302,Z302⟩,⟨Z1087,Z5523,Z1087,Z1087⟩,⟨Z2009,Z6767,Z2009,Z2009⟩,⟨(R u124 Z3085 124),(R (R Z7839 u64 64) u110 110),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4907 u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1315,Z5962,Z1315,Z1315⟩,⟨(R u47 Z2299 47),(R Z7166 u64 64),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3382⟩,⟨⟨(R u78 Z681 78),(R Z5087 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1555 32),Z6254,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2634,Z7423,Z2634,Z2634⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4168 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z916 u86 86),Z5354,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),Z6542,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2895 120),(R Z7674 u110 110),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z332,Z4418,Z332,Z332⟩,⟨Z1148,Z5579,Z1148,Z1148⟩,⟨Z2060,(R (R Z6880 u64 64) u110 110),Z2060,Z2060⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z543 u91 91),Z4951,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,(R Z6028 u64 64),Z1358,Z1358⟩,⟨(R u48 (R u47 Z2405 47) 48),(R Z7211 u110 110),(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3428⟩,⟨⟨Z707,(R Z5147 u86 86),Z707,Z707⟩,⟨Z1595,Z6318,Z1595,Z1595⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z7449 u110 110),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4230,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z970,Z5403,Z970,Z970⟩,⟨(R u117 Z1900 117),(R Z6600 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2914 57),(R Z7737 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4552,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1178,Z5697,Z1178,Z1178⟩,⟨(R u121 Z2128 121),(R Z6945 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z581 68),Z4993,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,(R Z6086 u110 110),Z1474,Z1474⟩,⟨(R u48 (R u47 Z2455 47) 48),Z7260,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,Z3506⟩,⟨⟨(R u47 Z724 47),(R Z5193 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u32 Z1623 32),Z6370,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2735 53),Z7490,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3954,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z5249,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u106 Z1749 106),(R Z6446 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2760 53),Z7578,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4308,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1016 68),(R Z5476 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1972 u110 110),(R Z6686 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3010 57),(R Z7783 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4691,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5823,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u111 111),Z7109,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3351⟩,⟨⟨(R u78 Z632 78),(R Z5059 u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1509,Z6194,Z1509,Z1509⟩,⟨Z2581,(R Z7366 u110 110),Z2581,Z2581⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4116,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,Z5302,Z882,Z882⟩,⟨Z1813,Z6506,Z1813,Z1813⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7643,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z307,(R Z4367 u91 91),Z307,Z307⟩,⟨Z1097,Z5537,Z1097,Z1097⟩,⟨Z2022,(R Z6792 u64 64),Z2022,Z2022⟩,(R u124 Z3096 124)⟩,⟨⟨Z493,(R Z4913 u86 86),Z493,Z493⟩,⟨Z1325,Z5978,Z1325,Z1325⟩,⟨(R (R Z2342 u110 110) u111 111),Z7181,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3388⟩,⟨⟨(R u78 Z689 78),(R (R Z5094 u86 86) u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1559 32),Z6270,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2647,Z7429,Z2647,Z2647⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4183 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z940,Z5362,Z940,Z940⟩,⟨(R u68 Z1851 68),(R Z6556 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2900 120),(R (R Z7684 u64 64) u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4484,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1158,Z5655,Z1158,Z1158⟩,⟨(R u120 Z2072 120),(R Z6913 u110 110),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z551 4),(R Z4958 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1395 32),Z6042,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z7223 u110 110),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3445⟩,⟨⟨Z711,(R Z5163 u86 86),Z711,Z711⟩,⟨(R (R Z1602 u91 91) u96 96),Z6330,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u120 Z2698 120),Z7454,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4246,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z980 4),Z5411,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R Z6626 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),(R Z7747 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4616,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1182,Z5719,Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6970 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u68 Z589 68),Z5006,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,Z6110,Z1481,Z1481⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z7268 u110 110),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3536⟩,⟨⟨Z734,Z5200,Z734,Z734⟩,⟨(R (R u32 Z1630 32) u64 64),Z6394,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u117 Z2739 117),(R Z7511 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z743,(R Z5214 u91 91),Z743,Z743⟩,⟨(R u65 Z1698 65),Z6410,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2744 117),Z7523,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4256 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z989 4),(R Z5430 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,Z6646,Z1919,Z1919⟩,⟨(R u121 Z2939 121),(R Z7758 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4629,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1215 120),Z5731,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2189,(R Z7000 u64 64),Z2189,Z2189⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z618,Z5028,Z618,Z618⟩,⟨Z1495,Z6138,Z1495,Z1495⟩,⟨(R u48 Z2472 48),Z7294,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4062 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5260,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7588,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z251,(R Z4324 u91 91),Z251,Z251⟩,⟨(R u53 Z1038 53),(R Z5486 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,(R Z6710 u64 64),Z1977,Z1977⟩,⟨(R u57 Z3015 57),(R (R Z7793 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4705,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,Z5855,Z1302,Z1302⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7136 u64 64),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3359⟩,⟨⟨Z638,(R Z5072 u86 86),Z638,Z638⟩,⟨(R u78 Z1532 78),(R Z6218 u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2605,Z7401,Z2605,Z2605⟩,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4130 u86 86) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z894,(R Z5326 u91 91),Z894,Z894⟩,⟨(R u4 Z1822 4),Z6526,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2845 117),Z7653,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z321,Z4392,Z321,Z321⟩,⟨Z1129,Z5558,Z1129,Z1129⟩,⟨(R Z2028 u111 111),(R Z6847 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨Z515,Z4923,Z515,Z515⟩,⟨(R Z1337 u122 122),Z5998,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u48 Z2350 48),Z7193,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3417⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5110 u86 86),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1564,Z6302,Z1564,Z1564⟩,⟨Z2662,Z7438,Z2662,Z2662⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4194 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z950,Z5382,Z950,Z950⟩,⟨(R u68 Z1860 68),Z6574,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2905 120),(R Z7701 u110 110),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4520,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1165,Z5678,Z1165,Z1165⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6933,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z561 4),Z4968,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6062,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2414 47),(R Z7244 u110 110),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3495⟩,⟨⟨Z716,(R Z5171 u86 86),Z716,Z716⟩,⟨(R u32 Z1609 32),(R Z6348 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u124 Z2706 124),(R Z7460 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z753 u111 111),Z5223,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1715,Z6418,Z1715,Z1715⟩,⟨(R u117 Z2749 117),(R Z7538 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4284,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1004 68),(R Z5449 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z6658 u110 110),Z1937,Z1937⟩,⟨(R u121 Z2943 121),(R Z7764 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4646,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5791,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2207 47),Z7059,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3323⟩,⟨⟨(R Z622 u14 14),Z5035,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1499,Z6162,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7305,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4086,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1796,(R Z6478 u110 110),Z1796,Z1796⟩,⟨(R u117 Z2787 117),(R Z7601 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4349 u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u117 Z1067 117),(R Z5502 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 Z1995 47),Z6739,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z3037 121),(R Z7823 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4732,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1311,Z5903,Z1311,Z1311⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z7144 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3376⟩,⟨⟨Z651,(R Z5080 u86 86),Z651,Z651⟩,⟨(R (R Z1548 u86 86) u96 96),Z6238,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2611 u122 122),Z7413,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4144 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z913 u86 86),Z5338,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),Z6536,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2891 120),(R Z7666 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z328,Z4414,Z328,Z328⟩,⟨Z1137,Z5565,Z1137,Z1137⟩,⟨(R u48 Z2032 48),(R Z6859 u110 110),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z532,Z4944,Z532,Z532⟩,⟨Z1346,(R Z6014 u110 110),Z1346,Z1346⟩,⟨(R u48 (R u47 Z2402 47) 48),(R Z7201 u64 64),(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,Z3424⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5130 u86 86),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1572,Z6312,Z1572,Z1572⟩,⟨Z2669,Z7444,Z2669,Z2669⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4208,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z967 u91 91),Z5392,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z6586 u110 110),Z1871,Z1871⟩,⟨(R u120 Z2909 120),Z7734,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z361 68),Z4533,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1175,Z5685,Z1175,Z1175⟩,⟨(R u121 Z2123 121),Z6939,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u68 Z574 68),Z4977,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1470,Z6078,Z1470,Z1470⟩,⟨(R u47 Z2419 47),Z7252,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3501⟩,⟨⟨(R u47 Z721 47),(R Z5185 u86 86),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u32 Z1617 32),Z6362,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2721 53),(R Z7479 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z757 u111 111),Z5230,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1738 u42 42),Z6430,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2753,Z7568,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),Z4294,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1012 68),(R Z5458 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,(R Z6672 u64 64),Z1949,Z1949⟩,⟨(R u57 Z2953 57),(R Z7778 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4674,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5806,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,Z7086,Z2225,Z2225⟩,Z3337⟩,⟨⟨(R u78 Z628 78),Z5049,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1504 32),Z6182,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2560,(R Z7361 u64 64),Z2560,Z2560⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4098,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z854 65),Z5290,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z6494,Z1803,Z1803⟩,⟨(R u53 Z2819 53),Z7634,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z303,(R Z4364 u91 91),Z303,Z303⟩,⟨Z1088,Z5524,Z1088,Z1088⟩,⟨Z2010,Z6781,Z2010,Z2010⟩,⟨(R u124 Z3086 124),(R (R Z7845 u64 64) u110 110),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4909 u86 86),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1316,Z5966,Z1316,Z1316⟩,⟨(R u47 Z2310 47),(R (R Z7169 u64 64) u110 110),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3384⟩,⟨⟨(R u78 Z683 78),(R (R Z5088 u86 86) u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1556 32),Z6258,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2635,Z7424,Z2635,Z2635⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4169 u86 86),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z917,Z5355,Z917,Z917⟩,⟨(R u4 Z1837 4),Z6544,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2897 120),(R Z7677 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z333,Z4419,Z333,Z333⟩,⟨Z1151,Z5580,Z1151,Z1151⟩,⟨(R u120 Z2062 120),Z6901,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z544 u91 91),(R Z4952 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1363,Z6030,Z1363,Z1363⟩,⟨(R u48 (R u47 Z2406 47) 48),Z7217,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,Z3430⟩,⟨⟨Z708,(R Z5157 u86 86),Z708,Z708⟩,⟨Z1599,Z6322,Z1599,Z1599⟩,⟨(R u120 Z2693 120),Z7451,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4233,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z973 4),Z5406,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z6602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2918 57),Z7739,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4590,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1179,Z5700,Z1179,Z1179⟩,⟨(R u106 Z2164 106),Z6949,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u68 Z583 68),Z5001,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1475,Z6094,Z1475,Z1475⟩,⟨(R u48 (R u47 Z2456 47) 48),(R Z7261 u110 110),(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,Z3527⟩,⟨⟨(R u47 Z725 47),Z5196,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u32 Z1627 32),Z6374,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u53 Z2736 53),Z7492,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4050 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5250,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u106 Z1755 106),(R Z6448 u64 64),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2761 53),Z7580,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z4310,Z225,Z225⟩,⟨Z1018,(R Z5479 u91 91),Z1018,Z1018⟩,⟨Z1973,(R Z6688 u64 64),Z1973,Z1973⟩,⟨(R u57 Z3011 57),(R Z7786 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z436,Z4692,Z436,Z436⟩,⟨(R Z1282 u91 91),Z5826,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2239,(R Z7117 u64 64),Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u78 Z633 78),(R Z5062 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1511 32),Z6206,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2582,(R Z7369 u64 64),Z2582,Z2582⟩,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4118,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z885,Z5312,Z885,Z885⟩,⟨Z1814,Z6510,Z1814,Z1814⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7646,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z310,(R Z4368 u91 91),Z310,Z310⟩,⟨Z1098,Z5541,Z1098,Z1098⟩,⟨(R Z2024 u111 111),Z6796,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 Z3097 124)⟩,⟨⟨Z503,(R Z4915 u86 86),Z503,Z503⟩,⟨Z1326,Z5982,Z1326,Z1326⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7187 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3390⟩,⟨⟨(R u78 Z690 78),(R (R Z5096 u86 86) u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1560 32),Z6272,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2649,(R Z7430 u110 110),Z2649,Z2649⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4184 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z941,Z5365,Z941,Z941⟩,⟨(R u68 Z1853 68),Z6562,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2901 120),(R Z7687 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4490,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1160,Z5661,Z1160,Z1160⟩,⟨(R Z2078 u112 112),(R Z6916 u64 64),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3158⟩,⟨⟨(R u4 Z554 4),(R Z4960 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),Z6046,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u48 (R u47 Z2410 47) 48),(R Z7226 u64 64),(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,Z3446⟩,⟨⟨(R u47 Z712 47),(R Z5164 u86 86),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1603 u96 96),(R Z6334 u110 110),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u120 Z2699 120),Z7455,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4248,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z982 4),Z5417,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),(R Z6628 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2935 121),Z7749,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4618,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1184 32),Z5723,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6972,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z590 68),Z5010,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,Z6114,Z1484,Z1484⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z7274 u110 110),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3538⟩,⟨⟨Z736,Z5202,Z736,Z736⟩,⟨Z1659,(R Z6398 u64 64),Z1659,Z1659⟩,⟨(R u117 Z2740 117),Z7515,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z745,(R Z5217 u91 91),Z745,Z745⟩,⟨(R u65 Z1700 65),Z6412,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2745 117),(R Z7527 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4260,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z990 4),(R Z5443 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z6650 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2940 121),(R Z7759 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4632,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1218 120),Z5742,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u47 Z2194 47),(R Z7005 u110 110),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3317⟩,⟨⟨Z619,Z5030,Z619,Z619⟩,⟨Z1496,Z6142,Z1496,Z1496⟩,⟨(R (R u48 Z2480 48) u64 64),Z7295,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5263,Z811,Z811⟩,⟨Z1788,Z6466,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7592,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4328 u91 91),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u117 Z1062 117),(R Z5487 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1982 47),(R Z6712 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7796 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4706,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1305,Z5856,Z1305,Z1305⟩,⟨(R u124 (R u106 Z2271 106) 124),Z7138,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3372⟩,⟨⟨Z639,(R Z5074 u86 86),Z639,Z639⟩,⟨Z1533,Z6226,Z1533,Z1533⟩,⟨(R Z2607 u122 122),Z7402,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3616⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4132 u86 86) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z899,Z5329,Z899,Z899⟩,⟨(R u4 Z1825 4),(R Z6530 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2846 117),Z7655,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z322,Z4398,Z322,Z322⟩,⟨Z1132,Z5560,Z1132,Z1132⟩,⟨(R Z2029 u111 111),Z6849,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z517,Z4935,Z517,Z517⟩,⟨(R Z1338 u122 122),Z6002,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u48 Z2351 48),Z7195,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3418⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5113 u86 86),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1566,Z6304,Z1566,Z1566⟩,⟨Z2663,Z7439,Z2663,Z2663⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4196 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z956,Z5388,Z956,Z956⟩,⟨(R u68 Z1862 68),Z6578,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2906 120),(R Z7704 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4524,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1166,Z5679,Z1166,Z1166⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6934,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3183⟩,⟨⟨(R u4 Z563 4),Z4970,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z6064,Z1447,Z1447⟩,⟨(R u47 Z2415 47),(R Z7247 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3496⟩,⟨⟨(R u47 Z718 47),(R Z5178 u86 86),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u32 Z1611 32),Z6350,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u124 Z2707 124),Z7474,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z754 u111 111),Z5224,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1724,Z6422,Z1724,Z1724⟩,⟨(R u117 Z2750 117),(R Z7548 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4290,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1006 68),(R Z5452 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,(R Z6660 u110 110),Z1939,Z1939⟩,⟨(R u121 Z2944 121),(R (R Z7765 u64 64) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5794,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z7072,Z2217,Z2217⟩,Z3325⟩,⟨⟨(R Z623 u14 14),Z5042,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1500,Z6170,Z1500,Z1500⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4088,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),Z5284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6486,Z1797,Z1797⟩,⟨Z2806,(R Z7604 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z277 u86 86),(R Z4350 u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u117 Z1069 117),(R Z5508 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,(R Z6744 u110 110),Z2004,Z2004⟩,⟨(R u121 Z3039 121),(R Z7833 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4905 u86 86),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1313,Z5954,Z1313,Z1313⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z7148 u110 110),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3378⟩,⟨⟨(R u78 Z679 78),(R Z5082 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,Z6242,Z1553,Z1553⟩,⟨Z2613,Z7414,Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4160 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,Z5339,Z914,Z914⟩,⟨(R u4 Z1833 4),Z6538,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2893 120),(R Z7672 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z329,Z4416,Z329,Z329⟩,⟨Z1139,Z5575,Z1139,Z1139⟩,⟨(R Z2053 u56 56),(R Z6862 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z540 u91 91),Z4946,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1347,Z6022,Z1347,Z1347⟩,⟨(R u48 (R u47 Z2403 47) 48),Z7204,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3425⟩,⟨⟨Z705,(R Z5136 u86 86),Z705,Z705⟩,⟨Z1593,Z6314,Z1593,Z1593⟩,⟨(R Z2690 u60 60),Z7447,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4220,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z968 u91 91),Z5395,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),Z6594,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2910 120),Z7735,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4536,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1176,Z5686,Z1176,Z1176⟩,⟨(R u121 Z2125 121),(R Z6942 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u68 Z577 68),Z4978,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1471,Z6080,Z1471,Z1471⟩,⟨(R u47 Z2420 47),(R Z7256 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3503⟩,⟨⟨Z722,(R Z5186 u86 86),Z722,Z722⟩,⟨(R u32 Z1618 32),Z6364,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2725 53),(R Z7482 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z758,Z5233,Z758,Z758⟩,⟨(R u106 Z1743 106),(R Z6434 u110 110),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2758 53),(R Z7574 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4296,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1013 68),(R Z5463 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R Z6674 u110 110),Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R Z7781 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4676,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5810,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u111 111),(R Z7091 u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3339⟩,⟨⟨(R u78 Z629 78),Z5056,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1505,Z6186,Z1505,Z1505⟩,⟨Z2575,Z7363,Z2575,Z2575⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4104,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z859,Z5291,Z859,Z859⟩,⟨Z1805,Z6498,Z1805,Z1805⟩,⟨(R u53 Z2820 53),Z7637,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z304,(R Z4365 u91 91),Z304,Z304⟩,⟨Z1090,Z5531,Z1090,Z1090⟩,⟨Z2013,Z6783,Z2013,Z2013⟩,(R u124 Z3088 124)⟩,⟨⟨(R u106 Z482 106),(R Z4910 u86 86),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1319,Z5970,Z1319,Z1319⟩,⟨Z2320,Z7173,Z2320,Z2320⟩,Z3385⟩,⟨⟨(R u78 Z684 78),(R (R Z5091 u86 86) u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1557 32),Z6262,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2639,Z7425,Z2639,Z2639⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4170 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z935,Z5357,Z935,Z935⟩,⟨(R u4 Z1838 4),Z6546,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2898 120),(R Z7678 u110 110),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z334,Z4420,Z334,Z334⟩,⟨Z1156,Z5586,Z1156,Z1156⟩,⟨(R u120 Z2066 120),Z6908,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z545 u91 91),(R Z4955 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1364,Z6034,Z1364,Z1364⟩,⟨(R u48 (R u47 Z2407 47) 48),Z7218,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,Z3441⟩,⟨⟨(R u47 Z709 47),(R Z5159 u86 86),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6326,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u124 Z2694 124),(R Z7452 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4234,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z976 4),Z5407,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z6606,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2922 57),(R Z7740 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4592,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1180,Z5707,Z1180,Z1180⟩,⟨(R u106 Z2166 106),(R Z6955 u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3259⟩,⟨⟨(R u68 Z586 68),Z5003,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R Z6098 u64 64),Z1476,Z1476⟩,⟨(R u48 (R u47 Z2458 47) 48),Z7263,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,Z3530⟩,⟨⟨Z732,Z5197,Z732,Z732⟩,⟨(R (R u32 Z1628 32) u64 64),Z6378,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2737 117),(R Z7500 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4052 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z5256,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1761,Z6450,Z1761,Z1761⟩,⟨(R u53 Z2762 53),(R Z7584 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z4312,Z228,Z228⟩,⟨Z1023,(R Z5480 u91 91),Z1023,Z1023⟩,⟨(R Z1974 u110 110),(R Z6694 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3012 57),(R Z7787 u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,Z4701,Z440,Z440⟩,⟨Z1288,Z5827,Z1288,Z1288⟩,⟨(R Z2240 u111 111),Z7128,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3353⟩,⟨⟨(R u78 Z634 78),(R Z5064 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1513 32),Z6210,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2585,(R Z7387 u64 64),Z2585,Z2585⟩,Z3596⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,⟨Z887,(R Z5315 u91 91),Z887,Z887⟩,⟨Z1815,Z6512,Z1815,Z1815⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7647,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z315,Z4376,Z315,Z315⟩,⟨Z1100,Z5551,Z1100,Z1100⟩,⟨(R Z2025 u111 111),(R Z6805 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 Z3098 124)⟩,⟨⟨Z505,(R Z4919 u86 86),Z505,Z505⟩,⟨Z1328,Z5986,Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u111 111),Z7189,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3412⟩,⟨⟨(R u78 Z692 78),(R (R Z5101 u86 86) u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1561 32),(R Z6278 u110 110),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2658,(R Z7433 u64 64),Z2658,Z2658⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4186 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z942,Z5368,Z942,Z942⟩,⟨(R u68 Z1854 68),Z6564,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2902 120),Z7688,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4493,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1161,Z5672,Z1161,Z1161⟩,⟨Z2083,Z6923,Z2083,Z2083⟩,(R Z3179 u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z4961 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),Z6050,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z7229,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3489⟩,⟨⟨Z713,(R Z5166 u86 86),Z713,Z713⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6336 u110 110),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u124 Z2700 124),Z7456,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4250,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z984 4),(R Z5423 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6630,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2936 121),(R Z7753 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4620,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1193 32),Z5724,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6978 u110 110),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u68 Z592 68),Z5011,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z6118,Z1485,Z1485⟩,⟨(R u48 Z2465 48),(R Z7283 u110 110),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3539⟩,⟨⟨Z737,Z5203,Z737,Z737⟩,⟨(R u1 Z1663 1),(R Z6400 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2741 117),(R Z7518 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26664 ok26664)
