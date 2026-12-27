import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30947 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3547567) (lf 1153025970560024632) (lf 90119)) (node (lf 8486285992611741450374) (lf 119855827910746) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 124809469083662) (lf 13624713411) (lf 13624713411)) (node (lf 7315497005) (lf 891790797719519246) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646761) (lf 3506547) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 124805576359972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056403) (lf 7674566193072293806102) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 1035922481221517356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 33538930286643) (lf 9150503893848021368884) (lf 33538930286643) (lf 33538930286643)) (node (lf 122609976631495) (lf 122055186087948) (lf 122609976631495) (lf 122609976631495)) (node (lf 1024123) (lf 999903581216161818) (lf 1024123) (lf 1024123))) (node (node (lf 18144022421519) (lf 1135009369739460666) (lf 18144022421519) (lf 18144022421519)) (node (lf 1116994424628740264) (lf 14362083414) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 9003074083391570215076) (lf 5903651735997144842254) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 7010609514903689986084) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204363) (lf 3539279) (lf 1153030368875036732) (lf 1204363)) (node (lf 11879653543) (lf 1135043454599921784) (lf 11879653543) (lf 11879653543)) (node (lf 56630687899719) (lf 15234465812) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735087) (lf 738678302235164692) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 3473789) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510375) (lf 918828888426643500) (lf 97318524510375) (lf 97318524510375)) (node (lf 12322920481182758551622) (lf 1022425979412856888) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16712114357) (lf 7674638250666331865110) (lf 16712114357) (lf 16712114357))) (node (node (lf 30238650343447) (lf 95666572099630) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098981675520925874) (lf 125356540198966) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 50033349713947) (lf 6493992581253686394892) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304224653501) (lf 7674638256163890004000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1297089471455674384) (lf 1089632) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105015911276715) (lf 17046683744) (lf 105015911276715) (lf 105015911276715)) (node (lf 1908841) (lf 999887087736193038) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 1153018272770555942) (lf 3408159) (lf 3408159)))) (node (node (node (lf 188423) (lf 3490139) (lf 122058944774212) (lf 188423)) (node (lf 11745468587) (lf 12482723870) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 140752723296278) (lf 7047028805) (lf 7047028805)) (node (lf 17248919761) (lf 846773490995822612) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603766799) (lf 245765) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 11677728814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1022431477910601798) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 999903580947726358) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410069) (lf 1026919680013271092) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 918836585008037946) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605901) (lf 1153022669072302092) (lf 68725718605901) (lf 68725718605901)) (node (lf 140204310257855) (lf 7674701306558673305632) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88253503491431971867082756) (lf 17046741118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107381) (lf 1144039658134208590) (lf 12685107381) (lf 12685107381)) (node (lf 16712016041) (lf 7674593210272011567118) (lf 16712016041) (lf 16712016041)) (node (lf 3457325) (lf 140748629180454) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598057) (lf 3539301) (lf 140753058463836) (lf 598057)) (node (lf 90673421238059478307651596) (lf 119853210615838) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1022418281220735008) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 122059749982228) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 810742499986800684) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 837768491972378676) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 17181925598) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 6051252716781923729434) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 1035927978913873974) (lf 12550627467) (lf 12550627467)) (node (lf 1515577) (lf 119860458373196) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 936826793187508238) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 140752387833888) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199971) (lf 9060483150) (lf 30239724199971) (lf 30239724199971)) (node (lf 69823216672815) (lf 1022431474018287628) (lf 69823216672815) (lf 69823216672815)) (node (lf 1941707) (lf 1153022669206519822) (lf 1941707) (lf 1941707)) (node (lf 3424567) (lf 1153029268558086192) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286731) (lf 3293509) (lf 891813887463702584) (lf 286731)) (node (lf 1384489) (lf 1117012563281772634) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 140747018821646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941677) (lf 999913476015652878) (lf 1941677) (lf 1941677))) (node (node (lf 1812045835) (lf 3408249) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 9150422824656682041388) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1022425978204897318) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1153009475603660822) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1135001673023848492) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1135006070466002996) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 999881590043754508) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072827) (lf 140752387784730) (lf 2072827) (lf 2072827))) (node (node (lf 34636696870935) (lf 638981) (lf 34636696870935) (lf 34636696870935)) (node (lf 1116994424494424216) (lf 138552827412566) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 108203214782563847118798918) (lf 7674539167076483022862) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195157) (lf 855774095328395300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3260753) (lf 140752388063292) (lf 1597587)) (node (lf 12416524453) (lf 1116987273641295902) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 1022401787874983958) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958063) (lf 891800691847462932) (lf 1958063) (lf 1958063))) (node (node (lf 9887652990688889487364) (lf 3383707) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 1035922479140945964) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412365) (lf 138003608961080) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 7010591492808599076886) (lf 2007269) (lf 2007269))) (node (node (lf 84023517438318590189256710) (lf 12080685108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1135007169977630774) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 6789149493632830849036) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606910140) (lf 7010591498306157215776) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1335331) (lf 15301927012) (lf 1335331) (lf 1335331)) (node (lf 9224227824150620029082) (lf 139653278580836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282128667113555558440) (lf 6493992582353198022670) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3211553) (lf 828753597075750950) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3277149) (lf 122059078991942) (lf 1237127)) (node (lf 11745452195) (lf 14630469662) (lf 11745452195) (lf 11745452195)) (node (lf 1646791) (lf 1022408385213284378) (lf 1646791) (lf 1646791)) (node (lf 17248886961) (lf 101161244229652) (lf 17248886961) (lf 17248886961))) (node (node (lf 81604190059559036492267526) (lf 112159246352414) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1450033) (lf 138550143057966) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 124808529150032) (lf 1794259) (lf 1794259)) (node (lf 16712130775) (lf 999906879482658838) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253527) (lf 1135006071070359604) (lf 1253527) (lf 1253527)) (node (lf 105015642841239) (lf 1026922976333381690) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612375) (lf 855760901188861964) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099197104318) (lf 1153025968949411872) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413499043) (lf 112159246368844) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685058221) (lf 9150621008329054142554) (lf 12685058221) (lf 12685058221)) (node (lf 893003) (lf 6789194530728616263694) (lf 893003) (lf 893003)) (node (lf 3457327) (lf 828759094633889840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3457383) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 1144039658134208542) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1022431475360464928) (lf 14698504331) (lf 14698504331)) (node (lf 811091) (lf 6493947550754970746902) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 11543085063) (lf 5436088337) (lf 5436088337)) (node (lf 3959840787) (lf 117659824472116) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 6051171644292049518604) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905775456441) (lf 999887088541499418) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805797005) (lf 12483338298) (lf 10805797005) (lf 10805797005)) (node (lf 11511025036863824265240) (lf 136353133035596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 5682272792713718054926) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 1153012775078117412) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 126452897726542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551866551) (lf 124804099375118) (lf 140200551866551) (lf 140200551866551)) (node (lf 1958091) (lf 999902480899211278) (lf 1958091) (lf 1958091)) (node (lf 3227961) (lf 1153030368069730352) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1153035866164822072) (lf 1138821)) (node (lf 7046766631) (lf 126452897726560) (lf 7046766631) (lf 7046766631)) (node (lf 11953940559313576148996) (lf 124805307432980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484301) (lf 1044957168870948878) (lf 16980484301) (lf 16980484301))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 61027123601455) (lf 117659287601196) (lf 61027123601455) (lf 61027123601455)) (node (lf 1062963875027697860) (lf 1022418282294476848) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121131109) (lf 999889287296352278) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 11678031918) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 102266795671606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761433) (lf 6789122472035066576908) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 7674584212968361459744) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850933027127310) (lf 14362001413) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 94905178124558541550665754) (lf 126458467762266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108608413863) (lf 6125039686479826386958) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326229) (lf 122056797290532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 172037) (lf 3408215) (lf 122058542121022) (lf 172037)) (node (lf 15637881001) (lf 819754091852234782) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 1022420479572934678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248936169) (lf 140748226035732) (lf 17248936169) (lf 17248936169))) (node (node (lf 11610988683) (lf 3506559) (lf 11610988683) (lf 11610988683)) (node (lf 105015105904807) (lf 98967723868206) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553310987325458780586000) (lf 124807186972732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 8560117995003019984918) (lf 8523817079) (lf 8523817079))) (node (node (lf 963853893275631750) (lf 918833289090400308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 117660227125306) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1153018271025725452) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529086) (lf 828750298540867616) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476967587) (lf 16643981317) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 15638257865) (lf 7674584203072756809742) (lf 15638257865) (lf 15638257865)) (node (lf 3260709) (lf 1153024869840420902) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335879) (lf 3408225) (lf 1153049061244076102) (lf 335879)) (node (lf 12550758539) (lf 16643981342) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 1022431474957811738) (lf 15638012101) (lf 15638012101)) (node (lf 1153052362330144944) (lf 103360267517972) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 79174434898054) (lf 119855827861534) (lf 79174434898054) (lf 79174434898054)) (node (lf 1369121227708629008) (lf 1135002771931119662) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14430134467) (lf 140752723771472) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 1153030366324899862) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 12214919222) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 9298122885732774887482) (lf 135802505322647) (lf 135802505322647)) (node (lf 17047478490) (lf 999907978323214348) (lf 17047478490) (lf 17047478490)) (node (lf 17249067257) (lf 999907979665391648) (lf 17249067257) (lf 17249067257))) (node (node (lf 125906229502117) (lf 1035940073407561804) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 1022401787203895308) (lf 1564735) (lf 1564735)) (node (lf 909355) (lf 999895883829346318) (lf 909355) (lf 909355)) (node (lf 3260721) (lf 846773493143404592) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3457387) (lf 1253509) (lf 1253509)) (node (lf 130304007577765) (lf 1144052852273938462) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 1044959918857977888) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 693636812161368086) (lf 2023669) (lf 2023669))) (node (node (lf 11879456911) (lf 94566926106668) (lf 11879456911) (lf 11879456911)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 7010402336126691033100) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 7010555466210603302938) (lf 16712114409) (lf 16712114409))) (node (node (lf 103364831690892) (lf 918836587625283642) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107974313) (lf 14630469710) (lf 101717107974313) (lf 101717107974313)) (node (lf 107598678076773038304280612) (lf 6936651389728249266190) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326217) (lf 792723700545093668) (lf 3326217) (lf 3326217))) (node (node (lf 100617059377319) (lf 138547525812302) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 1022407284896333838) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1663147) (lf 999903580410855438) (lf 1663147) (lf 1663147)) (node (lf 3391803) (lf 140749300269104) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 140752388030520) (lf 1138823)) (node (lf 3825606697) (lf 1135032459349426276) (lf 3825606697) (lf 3825606697)) (node (lf 15369576645) (lf 124806918242324) (lf 15369576645) (lf 15369576645)) (node (lf 8523735143) (lf 828744798566531092) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 136350985551916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 1044959919931719728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852564533) (lf 999890386807996438) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 963865986829303854) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996995749) (lf 12214452278) (lf 103915996995749) (lf 103915996995749)) (node (lf 2039961) (lf 7674566187574735667212) (lf 2039961) (lf 2039961)) (node (lf 14020088513050675347516) (lf 7305658338692754096160) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 53328528793617) (lf 14630821978) (lf 53328528793617) (lf 53328528793617)) (node (lf 105016045559987) (lf 15301640288) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076870068535266394278) (lf 7010483402019495477262) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277079) (lf 6789194543922755797030) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3359067) (lf 140752388079678) (lf 1351813)) (node (lf 3959791659) (lf 837769590141796382) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 124804636835862) (lf 4899528773) (lf 4899528773)) (node (lf 16040730801) (lf 140748494503956) (lf 16040730801) (lf 16040730801))) (node (node (lf 13758505101) (lf 1105925) (lf 13758505101) (lf 13758505101)) (node (lf 131403384938639) (lf 112161863598126) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432137) (lf 140750239850558) (lf 14027432137) (lf 14027432137)) (node (lf 8523800679) (lf 999902481436082198) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 981883683739484212) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 126456320278586) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020317460381850) (lf 7674674273965792755724) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141304358953183) (lf 7010609512704666730528) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12013887651) (lf 16912523388) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810925) (lf 9298140910026889052236) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241449) (lf 1153011674090078222) (lf 15638241449) (lf 15638241449)) (node (lf 3260711) (lf 999903582021468198) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335889) (lf 3375461) (lf 140752388227152) (lf 335889)) (node (lf 26941055082509) (lf 112156629106718) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 140752723329050) (lf 1663051) (lf 1663051)) (node (lf 1153051262549885104) (lf 104459779162132) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 1140973581) (lf 126452897726494) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 1026916379263762478) (lf 11879702673) (lf 11879702673)) (node (lf 1728709) (lf 17181728860) (lf 1728709) (lf 1728709)) (node (lf 2039929) (lf 122055857766422) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845061103626) (lf 100064618463286) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651925142) (lf 1026922976333529146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556802080) (lf 140752387670028) (lf 193520556802080) (lf 193520556802080)) (node (lf 3227907) (lf 999913477223612448) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 117656804573262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 1022413881831981068) (lf 34638576082975) (lf 34638576082975)) (node (lf 109412288176133264657432618) (lf 7674674275065304383502) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391797) (lf 999903582692556848) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1384593) (lf 3359091) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 98967589650476) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 1022418281489170468) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056439) (lf 6789122477532624715798) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 94566926254124) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 8043699249423435006004) (lf 12550824099) (lf 12550824099)) (node (lf 14967038103) (lf 720652908340871180) (lf 14967038103) (lf 14967038103)) (node (lf 141303956185273) (lf 1153022670011826202) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12617777292) (lf 981886982274367546) (lf 12617777292) (lf 12617777292)) (node (lf 136901614297241) (lf 16643981390) (lf 136901614297241) (lf 136901614297241)) (node (lf 128108474179749) (lf 675618015605342222) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260685) (lf 7674674287159932289060) (lf 3260685) (lf 3260685))) (node (node (lf 127005338427555) (lf 1026938371845161046) (lf 127005338427555) (lf 127005338427555)) (node (lf 1144019321196298414) (lf 936826794463068174) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 7315693645) (lf 7674728318260832927758) (lf 7315693645) (lf 7315693645)) (node (lf 3522875) (lf 999902483717783608) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 7674728341350577111096) (lf 155655)) (node (lf 8486322021408760414342) (lf 1026940570734198874) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624729795) (lf 1044959917650018318) (lf 13624729795) (lf 13624729795)) (node (lf 1941733) (lf 8560181040999756775438) (lf 1941733) (lf 1941733))) (node (node (lf 7379454317793767374980) (lf 3539315) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 102266124582956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 1044959919126413348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056371) (lf 720658409925640214) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 1035922481355735084) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 9298077846437966217268) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631447) (lf 7010438364923710062604) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 1153025968546758682) (lf 1040507) (lf 1040507))) (node (node (lf 34636831121431) (lf 13690830853) (lf 34636831121431) (lf 34636831121431)) (node (lf 1116994424628740248) (lf 125358687682646) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892455) (lf 6493947546356924235790) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 846766896073637924) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3178833) (lf 1153035866433257532) (lf 1335435)) (node (lf 12416524455) (lf 819749693805658142) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 127558583386132) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449731119) (lf 792721498568917012) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155307) (lf 9298077842039919706156) (lf 105015240155307) (lf 105015240155307)) (node (lf 12322920481182758551566) (lf 1022431476971077688) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980549861) (lf 999895884366217238) (lf 16980549861) (lf 16980549861))) (node (node (lf 30238650327059) (lf 1026916381478387758) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296319140) (lf 136351656640566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388745191374922) (lf 6789140486433576091660) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606975724) (lf 999895885037305888) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756950164884619280) (lf 1106016) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (node (lf 66527500755045) (lf 8560009904213916385294) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490079) (lf 7010591501604692099110) (lf 3490079) (lf 3490079)))) (node (node (node (lf 319495) (lf 3539291) (lf 140752388128836) (lf 319495)) (node (lf 11611234467) (lf 13690830878) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 140754333909014) (lf 7047094345) (lf 7047094345)) (node (lf 17248919729) (lf 96763197653012) (lf 17248919729) (lf 17248919729))) (node (node (lf 43432789811215) (lf 1089566) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 125356003328046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 124807858061382) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 8560145016600784257046) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 1026919677798285319) (lf 3825475609) (lf 3825475609)) (node (lf 135802505339063) (lf 9298077849736501100602) (lf 135802505339063) (lf 135802505339063)) (node (lf 68725987057741) (lf 999902480764993548) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445881521099734106334) (lf 855771896305139744) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274378863047984037892) (lf 17046683655) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 1135033558256894030) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150634525732254580904) (lf 747675609643401230) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522861) (lf 140752387883046) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605869320014184452) (lf 3359079) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238057828838834188) (lf 1035947767908483102) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1022420480244023328) (lf 14698520779) (lf 14698520779)) (node (lf 974947) (lf 14898921492) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 837764097751072812) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 9297996781644673400884) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 140753059471464) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018103) (lf 6789122479731647971354) (lf 17249018103) (lf 17249018103))) (node (node (lf 14698111115) (lf 1135007170581987382) (lf 14698111115) (lf 14698111115)) (node (lf 66524279136309) (lf 13690994764) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876195) (lf 78071499751438) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 6789149506826970382372) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 125353251864654) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216672799) (lf 124809469067276) (lf 69823216672799) (lf 69823216672799)) (node (lf 1941675) (lf 7010609502809062080526) (lf 1941675) (lf 1941675)) (node (lf 3473719) (lf 891809489417191472) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548875) (lf 3342661) (lf 8560181064089500958776) (lf 548875)) (node (lf 2751782949) (lf 1117012563415990362) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 140754333843470) (lf 1613893) (lf 1613893)) (node (lf 16980484325) (lf 1153035863346249742) (lf 16980484325) (lf 16980484325))) (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 9371783753541599313964) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323589) (lf 1022431475763118118) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224480056518695862450) (lf 6125057705276382412822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 1135001673158066220) (lf 10403111059) (lf 10403111059)) (node (lf 64325255864341) (lf 981883681256456244) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1153003977374351372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 6493992592248802672672) (lf 2089211) (lf 2089211))) (node (node (lf 34636696870927) (lf 1089614) (lf 34636696870927) (lf 34636696870927)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 693632414114856974) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227925) (lf 999903581887250468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597603) (lf 3293521) (lf 1153049060572987452) (lf 1597603)) (node (lf 15637749925) (lf 1144008871808172062) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 1022405086409916438) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114718439) (lf 936836688792256532) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 3408255) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 1144008871808450604) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 1044959920468590648) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547829) (lf 7674674279463350894614) (lf 16443547829) (lf 16443547829))) (node (node (lf 84023517546404981246148614) (lf 12080021511) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 9150566945342316298294) (lf 34638441930791) (lf 34638441930791)) (node (lf 12765696388194831515674) (lf 6789194529629104635916) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548161054703804) (lf 7231952427191074488352) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2617548835) (lf 15435874309) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150619963546) (lf 136354877866086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257893) (lf 6789140487533087719438) (lf 15638257893) (lf 15638257893)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3342685) (lf 140750776664134) (lf 1368199)) (node (lf 12550791339) (lf 786462) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 1022418280818081818) (lf 15638012103) (lf 15638012103)) (node (lf 15638077617) (lf 122058139172884) (lf 15638077617) (lf 15638077617))) (node (node (lf 81605370651179753903570950) (lf 8926117918) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189365777) (lf 139649654702126) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728707) (lf 124809469624400) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 7674737329858134196246) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458905) (lf 1135006071204577332) (lf 12416458905) (lf 12416458905)) (node (lf 100617327796375) (lf 1116994970222968890) (lf 100617327796375) (lf 100617327796375)) (node (lf 139652943790294) (lf 999903580276637708) (lf 139652943790294) (lf 139652943790294)) (node (lf 9408965512754617893054) (lf 7305793446681575456800) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692565667) (lf 981896877879017548) (lf 125905692565667) (lf 125905692565667)) (node (lf 16980091061) (lf 1022395190134030348) (lf 16980091061) (lf 16980091061)) (node (lf 892971) (lf 6936768483318561112078) (lf 892971) (lf 892971)) (node (lf 3522863) (lf 999900284157624368) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384583) (lf 3260777) (lf 1384583) (lf 1384583)) (node (lf 95119232770189) (lf 1135033558256893982) (lf 95119232770189) (lf 95119232770189)) (node (lf 981896882577490058) (lf 124805307924512) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 6789095455934860443670) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (node (lf 1540295949585793046) (lf 6493893502061884063756) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16712130745) (lf 1153009475872096282) (lf 16712130745) (lf 16712130745))) (node (node (lf 12684894363) (lf 12482723847) (lf 12684894363) (lf 12684894363)) (node (lf 94300641405253634983526424) (lf 138552156323916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1876069) (lf 5903633721598635327502) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 6789194542823244169252) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553286) (lf 136348368306254) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551866543) (lf 1022399588314824718) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958059) (lf 1153024868229808142) (lf 1958059) (lf 1958059)) (node (lf 3277113) (lf 999913478297354288) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 122058139467832) (lf 1204357)) (node (lf 3288670245) (lf 138547391594592) (lf 3288670245) (lf 3288670245)) (node (lf 13490495683) (lf 124805575901204) (lf 13490495683) (lf 13490495683)) (node (lf 16980484269) (lf 140752387686414) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 119858310889516) (lf 25841409253391) (lf 25841409253391)) (node (lf 936861435992506508) (lf 1022431476434206768) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121131061) (lf 6789149499130388987926) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 11678048302) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025196665124454420) (lf 837769591484006454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16711868617) (lf 7010483400919983849484) (lf 16711868617) (lf 16711868617)) (node (lf 68727329366109) (lf 999889287967440928) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551816850382935736334) (lf 14362386518) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558541550600218) (lf 136354072559706) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 131407143297191) (lf 6493974567954688507918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162391) (lf 140748494962724) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3424599) (lf 1044939574134669374) (lf 303109)) (node (lf 1400875) (lf 837768490630152222) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789254) (lf 1022421579084578838) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040927441) (lf 792723697592205332) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758472331) (lf 3539327) (lf 13758472331) (lf 13758472331)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 140754334220348) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 1153022669743390742) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026202252887867526) (lf 98964972617780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 119859250413626) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868874) (lf 7010591487311040937996) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1720444884832141374) (lf 999900283083882528) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 12013838499) (lf 16644087928) (lf 12013838499) (lf 12013838499)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257833) (lf 738668410388643854) (lf 15638257833) (lf 15638257833)) (node (lf 3309861) (lf 7231979452087373643814) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3440993) (lf 122059750080592) (lf 598023)) (node (lf 6862972516324592599178) (lf 16912449566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712329) (lf 124804905271322) (lf 1712329) (lf 1712329)) (node (lf 1071986469257216176) (lf 140750105313300) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 95667176464518) (lf 9060483102) (lf 95667176464518) (lf 95667176464518)) (node (lf 97318524526737) (lf 9298122879135705120814) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134419) (lf 15235530844) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 936831192039817238) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029859659795) (lf 918834388467810358) (lf 50029859659795) (lf 50029859659795)) (node (lf 135801968320663) (lf 981886979791339578) (lf 135801968320663) (lf 135801968320663)) (node (lf 17047478486) (lf 999913475881435148) (lf 17047478486) (lf 17047478486)) (node (lf 17249050873) (lf 8560181050895361425440) (lf 17249050873) (lf 17249050873))) (node (node (lf 6641602578041397330052) (lf 1117004866700378188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148527) (lf 1022405085738827788) (lf 34638576148527) (lf 34638576148527)) (node (lf 811083) (lf 1153018271159943182) (lf 811083) (lf 811083)) (node (lf 3309873) (lf 999902483180912688) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3506539) (lf 1384581) (lf 1384581)) (node (lf 103915728511117) (lf 95669054717996) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688525) (lf 140752723378208) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007267) (lf 999883789738131478) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 94567060324396) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 138550545711156) (lf 12550856883) (lf 12550856883)) (node (lf 14430134423) (lf 7674485122781442850828) (lf 14430134423) (lf 14430134423)) (node (lf 136905641238713) (lf 1153018271965249562) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10738679948) (lf 102263507501114) (lf 10738679948) (lf 10738679948)) (node (lf 101717107974297) (lf 786510) (lf 101717107974297) (lf 101717107974297)) (node (lf 107598678076771388835266596) (lf 7010438366023221690382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178765) (lf 999895885305741348) (lf 3178765) (lf 3178765))) (node (node (lf 127005338443943) (lf 981902375571374166) (lf 127005338443943) (lf 127005338443943)) (node (lf 139650796044470) (lf 1022408384407977998) (lf 139650796044470) (lf 139650796044470)) (node (lf 9224444023323630321834) (lf 8560145012202737745934) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3440955) (lf 140752387964976) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 999903583497863228) (lf 1204359)) (node (lf 7046832169) (lf 1135032459483644004) (lf 7046832169) (lf 7046832169)) (node (lf 15369609413) (lf 124807186710548) (lf 15369609413) (lf 15369609413)) (node (lf 7449927759) (lf 855766396733407252) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062963875027648652) (lf 140752723509296) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980582645) (lf 1153012774138593302) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243022085866012676) (lf 981880385204600878) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103916265447589) (lf 117659958689846) (lf 103916265447589) (lf 103916265447589)) (node (lf 136353804779672) (lf 999887087601975308) (lf 136353804779672) (lf 136353804779672)) (node (lf 14020088513050675216444) (lf 1153012774809681952) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1297054836638023696) (lf 14630469639) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105016045559979) (lf 15435874400) (lf 105016045559979) (lf 105016045559979)) (node (lf 8781695141208057757862) (lf 7305631307199385174030) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162395) (lf 792724800056721446) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1613957) (lf 3391835) (lf 7674737355146901635140) (lf 1613957)) (node (lf 3154468899) (lf 12214255646) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 124809469149206) (lf 5436416071) (lf 5436416071)) (node (lf 17248919785) (lf 855775192826560532) (lf 17248919785) (lf 17248919785))) (node (node (lf 13758734477) (lf 98965106622494) (lf 13758734477) (lf 13758734477)) (node (lf 131404458745999) (lf 11677581358) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432081) (lf 140752723623998) (lf 14027432081) (lf 14027432081)) (node (lf 8523800663) (lf 1153024868766679062) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 981883683873701940) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 136351925076026) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224371956382669815962) (lf 828739303424589836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358953151) (lf 846764697050382368) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1423171021246464044) (lf 1026940568519524430) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 136904835899593) (lf 6789149494732342476814) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 1153025969352065062) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598033) (lf 3391845) (lf 1153049061915164752) (lf 598033)) (node (lf 33538393350157) (lf 1135019264605519902) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 1022407286104293408) (lf 5302231115) (lf 5302231115)) (node (lf 974965) (lf 140750239547412) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 136348502523934) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 1035923578652721198) (lf 11879686313) (lf 11879686313)) (node (lf 2007237) (lf 127558584352872) (lf 2007237) (lf 2007237)) (node (lf 1693419988264583272) (lf 140747555438614) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10404368998033136959498) (lf 963870384741597238) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076626847213796245654) (lf 9372080998813587701818) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401323032608) (lf 675618010907705358) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260675) (lf 1153035864554209312) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113757855876) (lf 119855693643854) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 1022418279878557708) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958125) (lf 828740402936217614) (lf 1958125) (lf 1958125)) (node (lf 3424565) (lf 1153025970023153712) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646737) (lf 3391859) (lf 1646737) (lf 1646737)) (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 59929625468997) (lf 1022420480512458788) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023651) (lf 6936696430122569564182) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1026915281966759980) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 918833286473154612) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 738667307118788620) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 999902481704517658) (lf 17249018041) (lf 17249018041))) (node (node (lf 18144022454295) (lf 102263507648570) (lf 18144022454295) (lf 18144022454295)) (node (lf 136901614280873) (lf 16912449614) (lf 136901614280873) (lf 136901614280873)) (node (lf 9003074085041039229124) (lf 999881590177972238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 828752497564123172) (lf 3293453) (lf 3293453))) (node (node (lf 127005875298467) (lf 1035945570965700694) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 1022431474152505358) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 8560172033800502018062) (lf 7315693613) (lf 7315693613)) (node (lf 3244349) (lf 1153024871048380472) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 882806688208945208) (lf 548871)) (node (lf 8486322024707362447494) (lf 1026940570868416602) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14161600707) (lf 140747018625038) (lf 14161600707) (lf 14161600707)) (node (lf 2072813) (lf 1153030365788028942) (lf 2072813) (lf 2072813))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 837764093925867564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 140752723410980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 999887088273063958) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1116987274514333740) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 981883680853704756) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068487) (lf 7305586270103599759372) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007707) (lf 999913476820959258) (lf 1007707) (lf 1007707))) (node (node (lf 34636831121423) (lf 13691297868) (lf 34636831121423) (lf 34636831121423)) (node (lf 9150418326558640242840) (lf 126458199326806) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 57731273252903) (lf 6789095451536813932558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326223) (lf 999902482375606308) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597579) (lf 3211601) (lf 122058407903292) (lf 1597579)) (node (lf 15637749927) (lf 837764092583575582) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 17181728788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958119) (lf 828750296124751892) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 981879282807193644) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920480632667160590) (lf 124806918537272) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2072821) (lf 1153018271696814102) (lf 2072821) (lf 2072821))) (node (node (lf 47832447049751) (lf 1035923580867362862) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574692) (lf 138550679928886) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765696388745191374874) (lf 999889286625263628) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445872513900345131196) (lf 1153018272367902752) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297089471455625232) (lf 15301640197) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498665) (lf 1153009475066789902) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522847) (lf 7231952430489609371686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 581639) (lf 3195229) (lf 999913479773749318) (lf 581639)) (node (lf 12550774955) (lf 639006) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1022405086678351898) (lf 13490512069) (lf 13490512069)) (node (lf 15906513073) (lf 140749299908628) (lf 15906513073) (lf 15906513073))) (node (node (lf 25840603750411) (lf 245767) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715618958) (lf 126455514972206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 124809469542470) (lf 6107586579) (lf 6107586579)) (node (lf 17114800375) (lf 1153025968278323222) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780631) (lf 1035926879402246196) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 981886979388588090) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567305453124927564) (lf 1153024868095590412) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 9445881521099734106302) (lf 999903581618815008) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414891845003001860) (lf 17046757502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 1135043453861691470) (lf 12685107373) (lf 12685107373)) (node (lf 909421) (lf 999890386271125518) (lf 909421) (lf 909421)) (node (lf 3408175) (lf 6936804530807277813808) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 1135026961187029022) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1022421579755667488) (lf 13758980235) (lf 13758980235)) (node (lf 974931) (lf 17181687828) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 11543085061) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 112162266251316) (lf 3959857203) (lf 3959857203)) (node (lf 1540295949585891398) (lf 5534662810227242549260) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141303956299961) (lf 7010483408616565243930) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14698373275) (lf 1135007170716205110) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119913) (lf 125358016593996) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892579) (lf 122055320305678) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 7010510435711887654948) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 125353386082382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216607263) (lf 1044959917515800588) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958115) (lf 7674692289463813898254) (lf 1958115) (lf 1958115)) (node (lf 3522871) (lf 999907980739133488) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 936849883737489464) (lf 286739)) (node (lf 3288670247) (lf 1135026961791287386) (lf 3288670247) (lf 3288670247)) (node (lf 11953832472922519257092) (lf 124804636262420) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676941) (lf 122055320895502) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 112161729380396) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 124805710577702) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 6789140491931134230550) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 810743599498428462) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9298140896832749518900) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761481) (lf 6125039685380314759180) (lf 1761481) (lf 1761481)) (node (lf 2056411) (lf 6789140497428692369440) (lf 2056411) (lf 2056411))) (node (node (lf 34636696838159) (lf 638983) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638710399003) (lf 14630518874) (lf 34638710399003) (lf 34638710399003)) (node (lf 108203214782563297027211302) (lf 999883789201260558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277077) (lf 1153025969217847332) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 999913479236878398) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 819750793317302302) (lf 12416589993) (lf 12416589993)) (node (lf 963880284776317062) (lf 1022407285433204758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911023) (lf 87967104499732) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458762415) (lf 981879283209945132) (lf 131404458762415) (lf 131404458762415)) (node (lf 53331750412305) (lf 1022425979681292348) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007221) (lf 828744800982728726) (lf 2007221) (lf 2007221))) (node (node (lf 118209782145171) (lf 12080701492) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 112162668904506) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610245066955) (lf 7674638245168773726220) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 7305739403486046912544) (lf 2089087) (lf 2089087))) (node (node (lf 2886000675) (lf 15436128358) (lf 2886000675) (lf 2886000675)) (node (lf 9224218816401005428890) (lf 138553901154406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904835916005) (lf 6936714440123032567822) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277089) (lf 1153022670817132582) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3318163) (lf 1044957172629045318) (lf 1630343)) (node (lf 11745452171) (lf 15301640222) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 1022420479841370138) (lf 14027399365) (lf 14027399365)) (node (lf 17248690353) (lf 140749836845076) (lf 17248690353) (lf 17248690353))) (node (node (lf 81605370723237347941498886) (lf 9060335646) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 8486421103894734667822) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 138003609157712) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 891795195766030358) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319065) (lf 837769595174993974) (lf 1319065) (lf 1319065)) (node (lf 105015642742935) (lf 1135009369000886330) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967062742) (lf 1153025967607234572) (lf 14967062742) (lf 14967062742)) (node (lf 141304359002361) (lf 8560172043696106668064) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 125906229436579) (lf 112159112298572) (lf 125906229436579) (lf 125906229436579)) (node (lf 16980091053) (lf 124803965157388) (lf 16980091053) (lf 16980091053)) (node (lf 909411) (lf 7010555459613533536270) (lf 909411) (lf 909411)) (node (lf 3211569) (lf 8560118009296671146032) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3359083) (lf 1646727) (lf 1646727)) (node (lf 103915728511141) (lf 1144040757645852702) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 124809469231136) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 7010456384819777716246) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 12550840499) (lf 12080382004) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419007622332438) (lf 6789041407241773760524) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018101) (lf 6789140494130157486106) (lf 17249018101) (lf 17249018101))) (node (node (lf 12684845197) (lf 12483354682) (lf 12684845197) (lf 12684845197)) (node (lf 11511308765289750265880) (lf 139651667968076) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 57731139018789) (lf 6493929531958414721038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 6936768495413189017636) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 136348502523982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551833775) (lf 1022401787338113038) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859787) (lf 7674701296663068655630) (lf 1859787) (lf 1859787)) (node (lf 3309881) (lf 1153035865627951152) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1044936275599786040) (lf 1335429)) (node (lf 3825541157) (lf 1035953267681312868) (lf 3825541157) (lf 3825541157)) (node (lf 13758931139) (lf 124805710135316) (lf 13758931139) (lf 13758931139)) (node (lf 15906480301) (lf 1153049057485979662) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 34637770743823) (lf 11543511084) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 124806381666352) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566565) (lf 7010510428015306260502) (lf 8389566565) (lf 8389566565))) (node (node (lf 945853788618670227) (lf 95666437734446) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916265447603) (lf 8043618185729653817398) (lf 103916265447603) (lf 103916265447603)) (node (lf 16711868569) (lf 7231844329804901122060) (lf 16711868569) (lf 16711868569)) (node (lf 68727329235005) (lf 1153011675298037792) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1318945) (lf 14362402902) (lf 1318945) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 138553095848026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135805189808295) (lf 6789122473134578204686) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211543) (lf 1044957170347343908) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3473751) (lf 140750239793214) (lf 565253)) (node (lf 3154485291) (lf 12080021534) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 1022425977131155478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927409) (lf 855774093314916372) (lf 16040927409) (lf 16040927409))) (node (node (lf 112711552835723) (lf 98965106622469) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 819750794927980590) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396644407632502259728) (lf 1022431477373730878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 7010609507207108591638) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870386017198214) (lf 98965106835508) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730989123407855638) (lf 12483035194) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 7231952416195958210572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1720444884832075838) (lf 8560118000500578123808) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860085) (lf 139654889193596) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712016101) (lf 999889286759481358) (lf 16712016101) (lf 16712016101)) (node (lf 3162407) (lf 7674701309857208188966) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598021) (lf 3490145) (lf 140751447752784) (lf 598021)) (node (lf 1417261) (lf 17046683678) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 138003608715290) (lf 15638077641) (lf 15638077641)) (node (lf 1153052362329948336) (lf 891817184522125332) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 95667109314694) (lf 125353251864606) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702701) (lf 9150566940944269787182) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 16846143580) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 999913476552523798) (lf 16577781943) (lf 16577781943))) (node (node (lf 50029859659787) (lf 918834388602028086) (lf 50029859659787) (lf 50029859659787)) (node (lf 7010591510958326464662) (lf 9150566947541339553850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555735073) (lf 1153035863212032012) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304291885304) (lf 1153030366995988512) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 8412490009117514285188) (lf 1117004866834595916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 1022407284762116108) (lf 34638576148511) (lf 34638576148511)) (node (lf 811051) (lf 6936804512115580141582) (lf 811051) (lf 811051)) (node (lf 3326257) (lf 1153024870511509552) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1646725) (lf 3285391) (lf 1646725) (lf 1646725)) (node (lf 130304812916909) (lf 8043564137036567134252) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 1022408385884373028) (lf 51132727140421) (lf 51132727140421)) (node (lf 2007251) (lf 1153006177068728342) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 963864887317676076) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 139650057355316) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 639588119074684940) (lf 14967038151) (lf 14967038151)) (node (lf 16712114361) (lf 7010591495007622332442) (lf 16712114361) (lf 16712114361))) (node (node (lf 12617777306) (lf 102263641718842) (lf 12617777306) (lf 12617777306)) (node (lf 136901614297269) (lf 15301640270) (lf 136901614297269) (lf 136901614297269)) (node (lf 130307766132901) (lf 7305586271203111387150) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 1153018272636338212) (lf 3195149) (lf 3195149))) (node (node (lf 127005875314855) (lf 117656804655190) (lf 127005875314855) (lf 127005875314855)) (node (lf 139650796044462) (lf 1022418280012775438) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941613) (lf 1153025967741452302) (lf 1941613) (lf 1941613)) (node (lf 3473723) (lf 7010609525898806263864) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1153025970828460092) (lf 1335431)) (node (lf 7046897705) (lf 1135033558861054054) (lf 7046897705) (lf 7046897705)) (node (lf 8412634141899923931268) (lf 124807857881108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927727) (lf 122055857192980) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 139649520484396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523106831) (lf 140754334122032) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712114405) (lf 6789194535126662774806) (lf 16712114405) (lf 16712114405))) (node (node (lf 1243022086067363844) (lf 981880385338818606) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 846777897163571364) (lf 119858981978166) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1794139) (lf 8560009903114404757516) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 6789194540624220913696) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10625756950164884619280) (lf 14630838362) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105016045559963) (lf 16643981408) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076843046387410583718) (lf 7674566188674247294990) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 999895885439959078) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3440987) (lf 891820484533469252) (lf 1105927)) (node (lf 3959808043) (lf 1116992771199516702) (lf 3959808043) (lf 3959808043)) (node (lf 7047028807) (lf 138003608682518) (lf 7047028807) (lf 7047028807)) (node (lf 15906709713) (lf 91265639432212) (lf 15906709713) (lf 15906709713))) (node (node (lf 7527046280383705464964) (lf 100064618266654) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 117659421818926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912656949392) (lf 140754334236734) (lf 114912656949392) (lf 114912656949392)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 98964972765236) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957911) (lf 138550948364346) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817037) (lf 999900281741705228) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304358756543) (lf 999902482107170848) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (node (lf 1423205656064065580) (lf 1135026961187029070) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 136904835899561) (lf 7010510423617259749390) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326247) (lf 891803991859052582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 335897) (lf 3424613) (lf 127558247841884) (lf 335897)) (node (lf 33538124849165) (lf 1144026463994478622) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1022408385615937568) (lf 6107537483) (lf 6107537483)) (node (lf 958563) (lf 107758314094612) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 138547391594526) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 100067638165556) (lf 11879686289) (lf 11879686289)) (node (lf 16376283332) (lf 17181687907) (lf 16376283332) (lf 16376283332)) (node (lf 13872496543863466164280) (lf 1044957169407819798) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 100064618610742) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 13690847308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556703776) (lf 720654007852498958) (lf 193520556703776) (lf 193520556703776)) (node (lf 3416479) (lf 122056528855072) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 119855827861582) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 1022421578413490188) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941731) (lf 999900281875922958) (lf 1941731) (lf 1941731)) (node (lf 3522869) (lf 7305793455477668479024) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384601) (lf 3424627) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 810742496161595436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 1022425978070679588) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023635) (lf 7010483406417541988374) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1026915279751708679) (lf 14027071633) (lf 14027071633)) (node (lf 6863008549520194945170) (lf 8412634130898297126964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430036119) (lf 792710503452540940) (lf 14430036119) (lf 14430036119)) (node (lf 16712016057) (lf 1153024869035114522) (lf 16712016057) (lf 16712016057))) (node (node (lf 18144022454287) (lf 1026922978548154426) (lf 18144022454287) (lf 18144022454287)) (node (lf 136901614280857) (lf 17046683726) (lf 136901614280857) (lf 136901614280857)) (node (lf 9003074085041039229092) (lf 8559964868217642598414) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 999900283352317988) (lf 3162383) (lf 3162383))) (node (node (lf 127005875364007) (lf 1035945571099918422) (lf 127005875364007) (lf 127005875364007)) (node (lf 5570617411) (lf 78071970103310) (lf 5570617411) (lf 5570617411)) (node (lf 8389501005) (lf 1153029266276384782) (lf 8389501005) (lf 8389501005)) (node (lf 3309885) (lf 7674701319752812838968) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155659) (lf 3260741) (lf 999906881764360248) (lf 155659)) (node (lf 8486322024707295297670) (lf 1035947770123173978) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161633475) (lf 140752723230734) (lf 14161633475) (lf 14161633475)) (node (lf 1941709) (lf 936826793993306126) (lf 1941709) (lf 1941709))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 8043618180232095678508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 1022413883576811558) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 8560009908611962896406) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1116987274648551468) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1035926877187457076) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 7674521151578461880332) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007675) (lf 122056126201882) (lf 1007675) (lf 1007675))) (node (node (lf 17044242358287) (lf 13691314252) (lf 17044242358287) (lf 17044242358287)) (node (lf 1116994424628641944) (lf 136353804124246) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 65427854647335) (lf 7010456380421731205134) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178773) (lf 1153024869706203172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335443) (lf 3244369) (lf 140750105575484) (lf 1335443)) (node (lf 11879653541) (lf 11543085086) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821735768226848774) (lf 17181925396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2089199) (lf 855771894291628052) (lf 2089199) (lf 2089199))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015240155303) (lf 1026915279751987244) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 122058139525176) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 6936804516513626652694) (lf 16980549813) (lf 16980549813))) (node (node (lf 84022336846697872777953286) (lf 12080021509) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098981675520925860) (lf 139650191573046) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12765696388745191309338) (lf 1153011673955860492) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606975676) (lf 6936804522011184791584) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10805772432) (lf 15301910628) (lf 10805772432) (lf 10805772432)) (node (lf 9224227824150620029098) (lf 138553766936676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500738601) (lf 6125057700878335901710) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178785) (lf 7674674288259443916838) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1171591) (lf 3244381) (lf 1153035867104346182) (lf 1171591)) (node (lf 11611234443) (lf 14362001438) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1022407285701640218) (lf 14027399367) (lf 14027399367)) (node (lf 17248886993) (lf 855785088431357972) (lf 17248886993) (lf 17248886993))) (node (node (lf 43433863667727) (lf 1105950) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959233624260750) (lf 136351119769646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 1044959921408114758) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 7674728322658879438870) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 1116991672560844852) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 102261024473146) (lf 135802102669463) (lf 135802102669463)) (node (lf 1567320846287716428) (lf 7231979437793722482700) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 9445881521099733975230) (lf 8560145022098342395936) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 95119098552483) (lf 112159112151116) (lf 95119098552483) (lf 95119098552483)) (node (lf 16980091067) (lf 9298185951520720978006) (lf 16980091067) (lf 16980091067)) (node (lf 893027) (lf 1153012773601722382) (lf 893027) (lf 893027)) (node (lf 3440943) (lf 7010591507102250238000) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187975) (lf 3424615) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 138546787385374) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1022425977802244128) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 11543814188) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 12080234548) (lf 3959873587) (lf 3959873587)) (node (lf 1540295949585891350) (lf 5903597691702104670220) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16712130793) (lf 720660608948895770) (lf 16712130793) (lf 16712130793))) (node (node (lf 981886983751221386) (lf 12482723845) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 66524279119897) (lf 126457528238156) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859779) (lf 140747017977870) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 126452763508814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309487) (lf 140752723214348) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056431) (lf 846754801445732366) (lf 2056431) (lf 2056431)) (node (lf 3211577) (lf 8560181059691454447664) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 999913478834225208) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 126452763508832) (lf 3825541159) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 124804904730644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 140747018567694) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812062219) (lf 3473785) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 11543363628) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1044959919260631078) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389599349) (lf 7305649325995941199894) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161207443) (lf 837765197128482862) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 1135006070466150452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2040023) (lf 6493974566855176880140) (lf 2040023) (lf 2040023)) (node (lf 2056379) (lf 7305649331493499338784) (lf 2056379) (lf 2056379))) (node (node (lf 10551816850933027127318) (lf 1105998) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 94905178124558541550665770) (lf 125358956118106) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 131407277777063) (lf 1153006176531857422) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293461) (lf 999913477492047908) (lf 3293461) (lf 3293461)))) (node (node (node (lf 106501) (lf 3359063) (lf 1153035866567475262) (lf 106501)) (node (lf 15637815465) (lf 11677319198) (lf 15637815465) (lf 15637815465)) (node (lf 1035937878814244998) (lf 1022408384944848918) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114718383) (lf 122056528363540) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 1135001672419639340) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395977) (lf 1022431477239513148) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 999900282412793878) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 918833288956182580) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772698647) (lf 12482887738) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245066907) (lf 999895883695128588) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884832141422) (lf 7674674284960909033504) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (node (lf 9224227823600260169882) (lf 139653412798566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016103) (lf 7305649321597894688782) (lf 16712016103) (lf 16712016103)) (node (lf 3326241) (lf 846767995585265702) (lf 3326241) (lf 3326241)))) (node (node (node (lf 139271) (lf 3375457) (lf 140752388145222) (lf 139271)) (node (lf 12550758563) (lf 15435874334) (lf 12550758563) (lf 12550758563)) (node (lf 1646789) (lf 1022425977399590938) (lf 1646789) (lf 1646789)) (node (lf 1153052362330144976) (lf 855787287454646292) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 783705509597364358) (lf 117656804573214) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1369121227842846736) (lf 1035923578652573742) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14698602707) (lf 1044959922079203408) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 999907978994302998) (lf 17114783959) (lf 17114783959))) (node (node (lf 1515673) (lf 12214902838) (lf 1515673) (lf 1515673)) (node (lf 135802505322663) (lf 1144016568389845050) (lf 135802505322663) (lf 135802505322663)) (node (lf 139652943790294) (lf 999906878811570188) (lf 139652943790294) (lf 139652943790294)) (node (lf 17249067261) (lf 891800693324169248) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517413531813) (lf 1026932871938015239) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135011022429913260) (lf 1022399588180606988) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387)) (node (lf 3244337) (lf 1153022671488221232) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 97318390243469) (lf 1144050653250650142) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 138003608764448) (lf 51132458688581) (lf 51132458688581)) (node (lf 111830139851395718072385586) (lf 7674539171474529533974) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 918828887084204039) (lf 10805715087) (lf 10805715087)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (node (lf 14967038163) (lf 6936615359831718608908) (lf 14967038163) (lf 14967038163)) (node (lf 141303956283577) (lf 6789194537325686030362) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684894349) (lf 918836587491065914) (lf 12684894349) (lf 12684894349)) (node (lf 11511308765289616048152) (lf 14362001486) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280644) (lf 6789077437138304417806) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293449) (lf 7231916400593078714404) (lf 3293449) (lf 3293449))) (node (node (lf 100616656707747) (lf 138547391594574) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015844192430) (lf 1022405085873045518) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859755) (lf 855762000700489742) (lf 1859755) (lf 1859755)) (node (lf 3359035) (lf 122057602596912) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 140749837140024) (lf 1597573)) (node (lf 7046766629) (lf 1117018060839911524) (lf 7046766629) (lf 7046766629)) (node (lf 15369543875) (lf 124806381305876) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 720658405899026452) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 34637770711055) (lf 125355869110316) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697804) (lf 138003608895536) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389566517) (lf 7674593214670058078230) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243006692703223812) (lf 95666571952174) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101716973740197) (lf 112162400469046) (lf 101716973740197) (lf 101716973740197)) (node (lf 2040009) (lf 7305631306099873546252) (lf 2040009) (lf 2040009)) (node (lf 14020088513050675347548) (lf 6789149504627947126816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 53328528793625) (lf 14630469637) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124557991190806554) (lf 139652607492186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870068535266394310) (lf 6936696425724523053070) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227927) (lf 140752387866660) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3490135) (lf 1044957172092174398) (lf 1155205)) (node (lf 3020251171) (lf 1144013269854748702) (lf 3020251171) (lf 3020251171)) (node (lf 1646665) (lf 1022431474689376278) (lf 1646665) (lf 1646665)) (node (lf 17248936145) (lf 90166127788052) (lf 17248936145) (lf 17248936145))) (node (node (lf 11611021453) (lf 100064618266629) (lf 11611021453) (lf 11611021453)) (node (lf 105015105872015) (lf 102266258800686) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396644407632368042000) (lf 138003609010238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147447) (lf 846759199492243478) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870385950048390) (lf 963869285364187188) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104703966975552176150) (lf 125356808634426) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126021967331803290) (lf 7305739392490930634764) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093884496544902529086) (lf 1153022670414479392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013854883) (lf 16912449541) (lf 12013854883) (lf 12013854883)) (node (lf 68723570860077) (lf 981896874993238092) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241481) (lf 8560027918612425900046) (lf 15638241481) (lf 15638241481)) (node (lf 3227943) (lf 855775194840023078) (lf 3227943) (lf 3227943)))) (node (node (node (lf 204817) (lf 3514795) (lf 1044957173300133968) (lf 204817)) (node (lf 33538393350181) (lf 981896874993221662) (lf 33538393350181) (lf 33538393350181)) (node (lf 1908937) (lf 1044959918455324698) (lf 1908937) (lf 1908937)) (node (lf 1153052362061512880) (lf 936853181466918932) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1187857) (lf 125353386082334) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 9298140893534214635566) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 127558583386204) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 1153035863883120662) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 100064484245558) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 9298140900131284402234) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556802128) (lf 122055186677772) (lf 193520556802128) (lf 193520556802128)) (node (lf 3162371) (lf 936836689597956128) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 1022408384273760268) (lf 69823216705591) (lf 69823216705591)) (node (lf 614443) (lf 7010591488410552565774) (lf 614443) (lf 614443)) (node (lf 3375413) (lf 855780692398161968) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1253521) (lf 3482023) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 9297942734051098345516) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 6493974572352735019030) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 918833285265195060) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 1152999579327774732) (lf 16577716439) (lf 16577716439)) (node (lf 17249018089) (lf 999900282681229338) (lf 17249018089) (lf 17249018089))) (node (node (lf 12617728140) (lf 963872583899070522) (lf 12617728140) (lf 12617728140)) (node (lf 136901614297257) (lf 15435874382) (lf 136901614297257) (lf 136901614297257)) (node (lf 134705812644005) (lf 7674521152677973508110) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 7010591500505180471332) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360931) (lf 1026938371710943318) (lf 100617059360931) (lf 100617059360931)) (node (lf 139650796011694) (lf 1022425976594284558) (lf 139650796011694) (lf 139650796011694)) (node (lf 8389501029) (lf 7305793436785970806798) (lf 8389501029) (lf 8389501029)) (node (lf 3506491) (lf 846777891189915704) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3490127) (lf 1153029269363392572) (lf 1597575)) (node (lf 11342766245) (lf 1135043454465704056) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 124808529051668) (lf 1630279) (lf 1630279)) (node (lf 8523735119) (lf 140747554865172) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 8043699245025388494892) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 1022420481854636088) (lf 43435743043599) (lf 43435743043599)) (node (lf 2040053) (lf 7010555464011580047382) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 95666437881902) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 12214599734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133398278171) (lf 1153009474932572172) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852565098911132447113276) (lf 7010555469509138186272) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1297089471455674392) (lf 786437) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 103916399648923) (lf 16912449632) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870067985174806694) (lf 720654011879129102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 8560081975002093977638) (lf 3277083) (lf 3277083)))) (node (node (node (lf 122887) (lf 3473755) (lf 999913479639531588) (lf 122887)) (node (lf 3154468875) (lf 1144014369366392862) (lf 3154468875) (lf 3154468875)) (node (lf 5436416069) (lf 1044959918186889238) (lf 5436416069) (lf 5436416069)) (node (lf 15906709681) (lf 828759092217905172) (lf 15906709681) (lf 15906709681))) (node (node (lf 1171471) (lf 102263641554974) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 119858445107246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 140752723673156) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 855766398747000854) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 98965106982964) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 139650460008506) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725987057755) (lf 8560117989505461846028) (lf 68725987057755) (lf 68725987057755)) (node (lf 140204310388959) (lf 1153024869437767712) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399665325) (lf 1135032458745249870) (lf 103916399665325) (lf 103916399665325)) (node (lf 16712016073) (lf 7305658328797149446158) (lf 16712016073) (lf 16712016073)) (node (lf 3375405) (lf 936839988132839462) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3457381) (lf 17181687900) (lf 598041)) (node (lf 90673421238059478307651620) (lf 138546787237918) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 1022413883174158368) (lf 6107553867) (lf 6107553867)) (node (lf 958547) (lf 122058944577556) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 138547525812254) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 102266661453876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761367) (lf 17181728990) (lf 1761367) (lf 1761367)) (node (lf 1693419988264583224) (lf 140752387751958) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14698111123) (lf 1035927978779656246) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827491) (lf 855761998686879758) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 1044957170078908448) (lf 3482023) (lf 3482023))) (node (node (lf 30239724216359) (lf 8926265422) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638307647519) (lf 1022425976460066828) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056429) (lf 8560117990604973473806) (lf 2056429) (lf 2056429)) (node (lf 3408183) (lf 8560172052492199690288) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646745) (lf 3473779) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 9297969755648862617644) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1022431475628900388) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023603) (lf 7305631311597431685142) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1026915282100977708) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 8486421107193269551156) (lf 1482805) (lf 1482805)) (node (lf 16577650839) (lf 882782497342128140) (lf 16577650839) (lf 16577650839)) (node (lf 9445854497302812360888) (lf 7674701303260138422298) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 34636831121435) (lf 1026922978682372154) (lf 34636831121435) (lf 34636831121435)) (node (lf 833265998702641304) (lf 119861129461846) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9003056068993060733092) (lf 1153003977508569102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 1153022670682914852) (lf 3211535) (lf 3211535))) (node (node (lf 6715398561535624495238) (lf 1135024762768031830) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277955) (lf 124804099964942) (lf 13356277955) (lf 13356277955)) (node (lf 8389500973) (lf 7674737325460087685134) (lf 8389500973) (lf 8389500973)) (node (lf 3350935) (lf 855785090444673080) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p30947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27922a5c70d0e16143c2a58ce09407281450180828edb1db408b88750f19474e3b58885104d4746385870f07e5473e0798082a39b053c04151cb84720edc1c951c985aa471e31482c2a0e31c2483851c5872646f4295519d8e1a14dc29a85e92339470e8c785390be6135c26a8247048600b2840c3c5210147060b58f42a37f0bec17c912ea2871c2c3179142a37b1fe44008842a3771c2c366862b0e8946e638383d722b54636361918ca2271c3488951b78e12444a8dac0fb034d20ce4468832a367132429951b190ae207a8d7c14f045a46b607f8082a35720043fc51a98fc6469e43b8868a237176488d87f4a22f1c1c1eb9116a34b1c1c17383d5071d468e45387ef0e631c0c3988667071d46864288558a33f42cc44c519d8cfa1d2a8cdc4c10a45466638381570a4d205640a9197913a21428cac899103322a440c51938d721864397519181e203428c7c5ed0d0a14e28c6c1250671462e2118588a25b21548965189882a00b28c3c22d07114616283835ea307118c2648538a2631c3c83583ad20da0be417d9130a14f0f1c387860520e11ca638787270e5219dc853479b912a1e6a8c0c7ad22034404031506b8e1e17c4127825120d545fe3d587e9910a1fa2437c86f113a206a3f6c84d0fd945f626084e6a2f71c3c1f58748a2f321c42ec51778c4e1d0a8bac1251dbd45ce3678742a2df1c3c8b78534a2e31c3c0b285370a6a17c48b7c689075d1d763ae889aa24f1c1422e85fd224d1d963b288990e3145b612585f2a2d744bc2f951698836124241cc70510aa20e489651658c2a45928b3c245078a459605d8282907320e439787650cb6226438b5163915220e2896c7050a4e14942e7912c8e6b1c0c39a51618d4a1c9a8afc61f0e69428638790a0a2bb189c3a4515b8d7a1cca42ac701114e22ac3b2875d113220ec8ad47618ec221528adc5270a4a172432f8716a2b3031c7065157821604da8aac75520bd451e2ff91470e5d454e26584cd0059454609283df03c63a528a7c6d706bd453631087030d7a0f84398514b8e061c5c3e591498e061ae430c87308b1b15842c651478f961c728a2c74f0e89450e1f58744a2830fb43a2513f844a087c2be513d8aca15a4100486d8eca21b42ec513b8bb22264454886c90831d8442051398bfa150489bc703226a1c5c84dc8990eca20e4453909aa26b117c30f87030cb6197c39790ad0a4544ce44e883aa26311a4233802ca25f1194230802ca15b42b441d44078142101c089802ca25b1994397512b8ace15a401651298d761cba40bc877102d449e455875d1076229c3b288990a821c5c32f8522a24b1c0c39851238ac61a8c305857ca243092c161486781760a023e5d10b114d1d7e2b087f10fea1d743af87c510ca21c414f858d093e17623b1c7630f951f1e2c587c7111a219a88fc23d053144761e283a687070e0c2ec511b90ee21c288cc0bb0509445e173838ea22b08f417383968e5f1c0c39751138d4a1c8a888c8391152204a887c14f0711443641c910b915222623e4c8770f9144263e48877115d441e06a80d3004201dc098510583fe18b4101510386da018c3f5910190ea1db287fc2f70d16043c1ac50fd87fe10ba87dc03b012e122405e50f98072087c0d781d6864f0d041bf431d863a19dc19350f786861b941c350f58f12225c3d450f3899e14d2878c0e1033543be17683a6a1db0bac1ac50698daa41a2277c4ef09ee1a2a875c5650b2617ca874c1af03a9439e11585c2a1cb1ab419050dd809a4372871c3b72109438686c85f30e1a059a86fc221043e09fa7a6cc67087631a27a5cf4b1ea610e47a64f4b887a11047a550dd880610b286dc1b504a5419e8338433088a111c24850d98e1e09142f950d78096088c04150d587de18bc1f950d38a6217ca868c2410c2a433e23185f28a0b225c3e645018a0a140434550cd82d60c92865c16f0649431602590c4a18f087c86350c98296069a863c04b035e080a862c203002a020a861c04b04420812860c7f1113a1e8285fc701217a149c1c888390cc21d9444c871ea17b1c043f787f70eca1d8444c88410a4a149c32f85c90e3d42ee1ec80c7032142e6384860b0d461c9285bc7030d7a0f8c39b50b590fa22343f950b391521fba858c70305ce1af41cb90910e6142be84b8556a15b1d7445550ab8952116c24050a98e060f6c310823d0e6a42441c950898abe1a642fd9088a14f178c1d350a585da0c92851c5630af542861d483ab0cee178c395509f8dae1a2a84ec70d08c614e284dc7030c3e117c39786650a4542660ab8396a12f41cc427418f824a063a84ac56308361602849c6970bfe0ee438c508d8e06424a842c703211a1d9444c90850fe21d7445590938e661cd432d85c50e3142161c8866121094246455908f913a1fc2846c7030fde229c1c886670e65422e172838ea11306fc2b950878952155a842c3930b961c62841c703107220ec3b2875d113222ac38b85c50e5d420612283aaa0fb055c11e907d0a4941fe1b186dea0fb19b41cb507b85e60fda83cc7030c4208d439885d911560e0e44e886e87030e0c03e8380a0ef1a3c2fe8718a0eb1c140ab8392a0e722a445350718d4a1caa837c761116141b629c8689075941ae29c84d509ae00b2834c5650c5a07f42cf5067880610d2832c6d10e95418e22d84230941) (ReplayFast.packedGroup 6 0x166e2b2859a8b3315942cc45978aca165a0e9c03903a5076e01c81da83af00e40eb41d98072076220ec03b08390e9e38783a687531c3c1d443ab8e1e0eaa1d6c70f0759424e38090928b03158c2c0472b8e121caa392c7090e491c8e3848722a46b011c91a522b8e0248aa8c1c70d2305395e01c8e56a3f3180c8fc520d8c1248328c7c70d231d44f6025913c90df21bc2ec4d2784b6095c69347578eae003a91fc827096d48f6067809b247702742f952398862159c202868aa46f17bc128824f0d1641be26884d30059207e0bc8175012602f239bc7030c3e128c39b906f103d48d6079922ea467090407980f90582431c1405231880610ba917c09d01a148b6023804b0581351e2b281fd1a8d48ae382870716ad48a631080c7216e442414f52278bf606fc12f522588b612a4251521586f24852911d05d1f2215b4820457b8d3a113c2bd521f8892113c204521d8dfe053c1bf521b8d3e1324345521586ee020a907cbad08462e228cbc6cb0b820ddc37f511d9c56357424e8e289caf01ac00e81d69cab357c72b849d1ca9442e024804b06bd3b9e7738e83030e367a7d9c23907ae445c7c6c7f910024852747c70124351b062b0861d0d823a3a7b4c5f71ecb1a5411e8e8b87b63a2a44dd19711353a3e0f1858a9d17188471dc7012215229e2af88590fae15c418785a106c21bfa434c6950bee1c6638087188ecb15946a3446f848a0a02032c9b90e0200ec8fc854b08de483403289a71252239c2fb86952412253c7b4896904720edc3b288651382486c88b48658d8a480a3b2c2e7241a239c1db8239007647e44d386950bee1c041e8921c80cb11bc90689b9007647e401c82ff134e239c1dc81bf241e11bc03289c1054f1b148a1406580ca152c4dc846f007647e44d3920d11ce06fc432894f00723e341f188c280cb01c417f80730a9626e4237803b23f2269c90688e7037e21941bf894f0bee1a5c037801300ca00e403a812f0eca0a9c2b28c79185a43141978c748ecb230c009807100ca04bc4a7855f00de005c01c807300ea1b1c36489ad218a10c44c98619024a3a2c74790b70b0a22bc42f8570854f11bc461854b137200ec8fc89a7241a239c0df8865129e0ee42fb86970e020a9c4d68619216e1d944534865849600e417983e7075e05944cc89a10a7e3e4a3e0c8770f810a9e31485af0b320a9c43847f19f0e394c1848ffa88df11bc342867323fd1d7e2118cc488df00ec8fc8065002a00e4039854b08de1d7c3968e3b134e24444b489290abe188411e83db241207fc4a783f11a8e1af417389ad03c63ecc7b2856d0b162194434889d10ee1fc43f1911706660ec47d1c36106393da61e080390d4242923afc75f1c76270436283ef240538ee01c89290d4248423afd209125111be01d91f900ca0054039846f03fe351c3af8f690e5a01c417f807306fe019400a81ff00720fc44888969129e26b41ed81e31c753da67b489a69c773e8c71d83091ec93da64a78911135a078c0328073002a07fc01c91f711ce06fc7b4475f80e201bc0d3806500e6005423781ff1a8e26e401d91f90a9644743af89c0a347078c7d1475f8e021b1490183d1134e24444b4894f135a262c2fb83b5047a422c30e86c103c61d7a38dc7010e35422e11e908aa23b152c4e086c5240600dc910839d02e5351e2d786c72401099e13385f288df00ec8fc846f134d0a6643881dd05920a62237c6cb13720bfc03780730a9611bc16f88711a8e0f3c01c88e7077206fc7c34d478d2e1fbc4e088e7037e24446a38da787ca230a6a3c5f70e0226b435c89110c4201cc03280150402157c0378011019e230c6a385a10ae2216445488a70e6d351e4d68065002e00e403a898b085e031c6d348718b5e189432847ef87d2480a237c9b90bee157c36586970e0200dc01d854b243e480c4e089110c4244744b483b5047a0b941ed838f0fde1fd44548877113221c438f85d908b212644c2847308de351a885c7192216468a40ec8771039447617982452239488601b8178a43f26e41e885f70d2e1c0448891f712d20ed411e82e5243b0e3c90dc7650fdd486624c898489e313c434552098d42482290bc707047a0f4c1c75215916645228fbc037007247da909c03924230bb41e08324a41f0f3c7c3520d806e00e416a82410501482e2f58654a16b42d4337520980721f1e1759208853b187436081e30f8e0a72904c3750645481e0df8c7a9b6f082c6474daf854a0aac1d74da79b4e36dc2c28daea3d3018c8f480aea3ef09148fb520580de01cc16f52038c4e1d127d2c03900763d8c7d5856d1f4948063128598a3ff00ec26e4a0d941a47f626484dca3f3158c8fc51fb85e60d5a8fcc69d0b6a15ea8fbc3c50509217e43b885ea28f14fc8a351f5948247ce1f18b108ed722143b58062a3e320b40ce87ff0f5d12d625a91d3a3a6018a8f7ca2f07b629028f6c85d111a227a8f5c2a704011e4e44a8792a3af052c8eb487b913a21ec33751378a7e44da3c4c78915060ed453c4789876e0ee456f476d8eda018a3bac8970f1114163ba850505a147a68ed8768a3cf1eac0d251e5820a04a28f1c149025d47863f487cea3bf47745da47e1911a1f8243ec88d10fa19ba3ecc89d0fb11df644a877ca3bb2cf41eb8b24a3b7225c3ba51d9829a475e07d8082a3ab02dc1414a058846)) (q (ReplayFast.packedGroup 6 0x52409a52f982ca0fca97bc07b034d4bd68868526a5e7052c1c352f18d5a0bbc0e48324a5df02ec0bc52eda3c20b42975c2ed06414a061e29280a5d3051409752d38c3e457c25492d324494b9e0e8860f0b014b960b29130a5c7118c95d52e182ca427296fc23905ca0e5296ec61325b70f3439552d9873a0fca96bc4dd029a113c28d52d5848a0e9a969c1850ab54b46176868aa59f0eb412583f6a3a7474c25952cd8d621a3c95c52cb8bee1a5438b50a1878e4282964c09b01a94b1e12290eea58b093c961c25122a54b062318532a57f46cc2f09112a57b1b343158742a577185405d8496a573420c29185c90b9e1c5c3e5872ea56f2144427875d20e64ad638b85c50e5d4ace83985230b9e1cba958c5a10db54abe3e58718a55b06cc0e952ab82ca14e2954c0f305854a7e17283b5253d4a9e1ff842ca54b1324951c41b09b94a862a1925d095248f691e88a2a3130bbc8c484dca53f1c648cf8390a53b18ac366844908ae165a94dc17b1d894a66097802101a93d567ad8f55093a369294bc803081d4a5611281fea527228c38b5291a266148a947c40d1016018a946c6910add215e42b88868af716ec2bd528b90f622aa944c099019d4a1e3ae8888a50b051c09752838d22168c36e5281848a0eb293fc3c1075949f63b487bb03c949ee419883ca4f31f4c3b4527784960e9a937d26f0a4d49d61728390a4e7026406a52578c1a495a938c7690fa60b3a937d10d0e3d49b63508320a4d704ac3c9875aa2d318348b4526981324642933c09901a149963628742a4c714f422e8880a4c318bc8b9525f8a7a486a92ec54324b717f438b52598c1a1aa492bc41b214549568cc9253a21a1c6a6d7c4a91b5d494630591b6a49f1a3c914c5fd0a8248a4926d10d0e2d492e07980d2a493207441f523d8ec2155a919c6110e4548a626085412437117429151eb9b4a060c6bf51e98432440a8f2c45f0a45475e085812ea397117429351c58ed21f4c168514b8bfa150c8a551c3847a0e5a8cdc83309c9462e07880d2a2f308d442e515b87fe10c28a3c5a30db5229e34c88a6a28b00bc8f451418e1a470a88cc707238941f61ec907ca22b011c91e42d385a648ca883c701228d42c61ef92288af7158c2bd429d8ac20a7284cc6bf2315419e0269066a0db1c3c836508b8e0e4262831c3d7216136be30d906291531c3490d47ef8e161fba44ec70b2281225e3878dae912b1c1c845488d80824792445c04b23d5221611691d691071c1c8e548818e0a466a193c147064d21fe024910690f3185488c48778e16451243ac3d3222921ae381915a90c7114c25e43938e0e0e4a2b7c55f0add16262b08588838700cc0e141c5806607120e0c0330381103e01a840e881b00d42064411806a1042056c02f015902a601780a8815700bc05540af805e02ba095c041025504a60208128824f0104093411980620462064c03f0191033601f80cc819700fc06541e78086079a0f4c04303d1079602181e483db010c0f6411d806204720f5c04303d5046e018811a822f00c408b4425808a1092213c045084d1cce38187328b1715842c5485b913a216a3b7c8a90edd215e4548862905f22a4417400f90ea003a403c875100d1ee643a87b88f6321d43d8477990ea1de2414c87510d51f4643a87d08f0721d43c1480f90ea20a23acc8850eb1201644288048f6f22143db4797910a1e5a3c5c8850f152006442880e8fcb20043f247dd90021f723e1c8010f851e9640087a4906f215c41b47a390ae1e8a42ec87722f12136446888a8fb722343ed484b911a21723ffc7ff1095202e3ff880a905b1ffc41648118ffe20423fec84d0ff91f4e42687d28f7721343dd47b3909a1eca422c8971089200e44b88028eaf22543ab47b5912a1ed2337c8830cdd21ce440866e8ee321fc337476f90f219ba2ecc8730bb1018e3b880628ed31dbc03147678ed2018a3adc76700c5003e3ad800e8eb31d6400747f98ff22004923c8b3224949161ee8157072219b438183930bae199c2e89125248722ac41dc89d107614aa8afc70322bd0e3e383838e872f1c1c1cb43918e0e0e421cac70707291c5e38087168e3f1c0438f471d8e021c7283bc70120ed149e38285268a571c1429545238e0a148a292c7050a4914a638285288ae3157c2b845738abe15ca918c04d246148be023922ea43f159c90f51e38092478a432c70b10c9480e3859202a323011c8c852018aca48028b3c61522cd42063879080a39309048e4515d8e1645728bbc70b22ed45ee317917aa2e71c2c8b95105809644128b0c70922c144fe2b1913ea1fb013487e51578092455a920c61f225143ce38690f2a1df1c3c87750e9843e43a20ffc04b03fd080602582008407012c10142078096081a218c04d086110d60268434885f0134217442d809a10b2219c04d08651d1e38587468e8b1c2c3a247498e161d223a1c70b0e851d2e385874aa0cb1c2c8324205809608120eac03903a914de38685368a6b1c3429a43af8e1e0eba29dc70d0a7514ce38685328a731c3429c51b38e1a46ca393c7090e4d06ee2b481ba8813159c20440d5808e03522cfc5650b3d04c60248130826701240994137809204da09ac0490269034e02380d2819f011c06740d1808e034205ec037017904be024812e8afb158c2be457f8ac615fa2cec5650b39) (ReplayFast.packedGroup 6 0xe9a7e9c59f252a165a7c2c5810456428a6a1c61505091bbe6a18f8504b23f4a372c6e50dde1a2aa51c607097603d424b54a181de4a22a4fc4630a6d5276260852aa9370fa483254998452076aa4bc6250b5e193a3c1c7830f3d4db6263936c8cb31aec2608658a9234abc39752b98982524232cc53f2571195e32c85db0cad42662b090989b2f06346cb5495828a04c2a49c6890a5e41ac1d754918a7e443638b910d23c9523e35a853f291b1c5ca45d2870db51dbe17186c30edd52263689370a90f15243a5474d8d361d3491954858a5e44c28f3c76b23cd520e3659370a903116c25053718e1e4dc2a3fc8ad109a1b6a9efc243048e4f7a84ac6a9212951f611382dea8f7038c3e6c2cd0152476c3e6485790b61b6a2c4c6db10ae1622a3cd1250ba20e3aa3bc6d30b2d51d617983a6a8e7189c8b9477190ba1dc2a38c22b03b551be228841ca8db108c92088af103a1282a35c53f23ca51a642088a30e39519e38586d128cb0bac345546384720e3aa30c41b23f1517e2d09258a8bb06bc0ff52c38d1250dc96183aca8b7118c233841c831f0f8c0c7545983a2183c13f52578836495c26e845728af131c28d485b90b62222a2ac14d28a703f40d35451a0e64492a27c2f1064116f630684910932428c07c85bd0b76020aa26c28705060724123802ca1db1b2c1ba90eca8971a5c1da8718a89305948c150618b0a4182a23c165288b133c84e532d8c1e4cb299fc70f267d510e1a491e2a883043408786f10dce1a2aa1fc29703c9070618481c0a87b051c37e86f50dd616641a281332877043c086868aa87318b415f475ba7c21d6a9f9c14927e5126e08281188927126c2f08492a3e303a48f884b0a86f0be412783aca86b0464a19c36928631fb43c7542f88720fec08b880b081950b62c281e6a857072ca14c60f0af9509e24684bca84b00040555423828e088c1a283848f7b20443de53e18f6a4f840f25421805e03943ad541f81c200bc02081050ed950762f185f1092d18ce31e86330be5506e30185c2a8331aac2c05417889616442175415808a0104767541380fa146aa08c0770a350036093800d03c9503e2258432a81b118c8d9540b8bb617a424b53538c2a4d4a405c80b0f2150260a6851aa80f10f43b553c785d64f1aa02c6d50c5a07f42cc54038bc217c413f54018d4e1caa1aec487091e17ca1aac35d0cfe0d529ffc1ab00ae01643dd87ed0f6607a41b585a303894ff628d869f0d8e1a2a26dc4d909b61a2a9fdc0ed277d4fe6088868aa7ef041408b53f58dce170c369851a8ef706cc0eb406180be016c03081c10f661e3c3bd8119000e02a29f9c4fd02610cf61a3833d0d154fc63bb80a8a7df4e2408b53ed820e045a9f5c7950eea045a9eec08727b94fa68ed877ea7cf4e2405553e597422db42a18bb4a7c704649cb8128a7c30a2406753df85e200b29eec0cb27ba1dfa3cec10902b604a43cb879ca7bb476c05553db82b61e6c3b953d9812203b40684731a0e642cc39853d78d0e19ec1ad53d38e0e4f4c9eac85d0fea22bc39853d38cc619ac9e8d125279f42441c753cd844e075a9e5c6ad27930c84192822903a94f1e3658356a64b14fc99253c581f643229e1c70f0e124f063c48af315360ecc59e53bf812202f29deca99076e2cea9ddc6b509c94ee62e29124a76f47b42b746678cce0e3a9dac0dd01b63c829d9c0e901be364a9d8c34102694ebe1a08147070d456e222915aa75b06ac0e053ab84de07529d4c03b006e1252860c3d9047a42ec8608392a74f1af499c53a590021f3a9d1c5ff0e394e8638782f3213d4e1e1799386a73f080c160539d828a04d29cdc0ef01a54e6608c93978eea1e529cac621224936660c38d98a7270bcc1ac48199032204a9a1c24b26854e461f5824b228619fc1d7538f8d1e1c6a9c6c12509cd4e2e17983e907514e263bc878ca70f0f9c9c2c24b075d4e0e3588732a70317f438e537f821604c29bec6650b9e148a9bdc2e3066949b61ba926ca6f309141e283a6a6ef22c445193758e6a1ccc2e2865b0e2d4dce36883e90e8941d611e9074a6e30bcc345536f8d624ce29b6c6ad0d154d8e4218841235622c49b1536b837e1a642b8536987c621aa9b3c5d7072d4d961f28732a6c70f7439a87330ba2199c1cb536187ca4d729afc3b511294d763108734a4db0bac936489d8da218bc44e535b85ea08029acc3d9047a422a9abc24105054d5612082c2a6a709042f9535181c202ba9a7c193053e03a421d820d05a204ec93c534d82ae0e529a5c1bf061d4d2631783eb0e954d1e0e88324a68b0f0417692cf26814d0e1e090eea6830f04993533f85da48dc877533d88be188c252533b88ba466299cc7170f961cca99bd23707594cd62e98522a6531a5c2ff9328a66717fc38b429d818e0a72998c6c70b3d4cbe30f90b6a65b07442be532b8da616628d4d1a906654ca61dc871ea64f0bb41d4532590aa1cca8bcc62322f14c869909262a64705ec19a5321a4f6139a98fc157072e175c8cc531d85924c5a98dc6970e354c6611c83b723494c5e063862305354c562e38716a62704dc8ab810d07514c460749181a302066a987c2e723194c360f18fbaa617031c3119224a6130cbc36f53078d1e4972982c12522f94c0e2f88282a6030494361917ca5ff117c063862309454bf61738390a5f7))) (q (q (ReplayFast.packedGroup 6 0x5172099c03f02654b9e35592e6ab6f184483850fd888a43f2874c03921d156d61eb87f9222d56ce11c83d7071d56c63668fd2ab5f06046ee547587d251d2ac1c2f12b0556b689791bf02ba0eb2884d109262d56ae16a9356ab5346ac452871aaaf71b14abd55a7a1660e3aad2c5c50b964f42ad1c6d50b3d461683481fd2309568611691ccab3f107401280bcab3b089c0e9457f8d5215faacdc6110e5554d62289534ab331a742be5597849a0ae491d559581e6499aac9c57903ad56463048652800b00d4402876b000a1032ac7c309023956363bc8848ab1700ec07c848d0106007c20e55898fa21eb2aa8c0f92aa1561e050809f0be556163549552ab070bbc016406184b20182ac0c0f902f155fe07984bcaafb181c2f9557b8ea245da968c70f25a155e694090d92aef05840ae912aaaeb0a94ab9c0f1222955c622d847ea82318148db42c580f6504215ec2c50bd60af22cac60b0b2955be4598734aadb14dc29c84cf0aa542de0c787a5116642daab5c8a110be15caab4c2f324ed558eab18190aacf03bc9335565899e152429955638f4622c2ab0c67706b1557e3479490aabb02d412380a2a0c708f4831555b8c4a165a641c10519054fde09c93f6aab3141c0985557828e0d040975555a3b654baaa9c6030af9554624680bca7f3044c9fc554f88f2552e043954aa12b183484a41eb852e07aaaa6c07d00f2069aaa5c0d9015509ae13585f2aa9306ac0f25547806a10fc8805545811e032aaa1c18b0195550615b9288aa7f1cf42a841eb8b0a07aaa9ec6ed0dc650ea9fec449029a13d49fe8430aa7703cc06855398f1e1fb41b7428788ae200a13ec27d0bc60a1aa9bc19502e9200e0a688028b1f163c3148200aa6b15e42e15105840644142cb5533829e0e1aa98c14f2a055316a62819aaa37546c08c552f811202aaa96c231010554ae2648538a7d7053407781a6990704e49f58c82aa5303d40d3552784460dfaa92c0ef01a1548e2da86030ca15486a1d8130aa3f0414a8ec1172a371dd43d4819aaa33053c86b551781220342a8ac34906a21a2aa89c149026121963a88864aa2314742a6550f889210b2a86c7a90349542e08294daaa1311d4206550786860cec3455505899214d2a81c2310711501e0229406aa03004c00d8082a9ff004400c8082a86350c408e54fd88fa02aaa7dc07700f6515aa7cc45301fa12f2a7bc401083953d611885c2a9e704fc9f64095812a025c2f954f189f24efaa77c1050f161e5c08c812b05fe0ca417e54ed806206943d487ab0eea1dac0018116a9d715e420e54a7843e529a065c49d01951db6018876ca9771824a5d53bf82924dfa406c4c70a15200e01b80f50105123e24793be855f1034401880c854b0a9415785f2a9d303e42438097017948c622585912461539e0a484f902611da63b494e58fda0da20f4c043087a16143b487bb03d1140e281810f0261538e08591e2a5ef053497b9408a9c3082c0d581c4a9bf12f4a6ec6070931536e0ce90f5022d4a9e22292a6a9b3023c06451f5813244aa64fcc9f167e2c9c1ea8a54993f47d41eb83dd147531e61ee8a349837306c63c8c9f061a3062a6bc0db17f54b6e309867325b5535623b80e5015d534e2c28b06a9a30c1c0a081189b6f04e4641c105024d31d663a8db719051fee18693ac877b1fec1de4c8f81da323aa67c039006e0a12a66c5630ad24f3263dc0eb01ba2fea60dcc7b18360c146094c7b860e0c2463d4c75842e084463a4c998ece1dd408e4c8f8122033a643cc87193208346474c878436084464354b9889252e2a65c85d0fea0e52a64c07900ee0e22a63c07f01020e22a62c7a70f26049aa1ec5630ad250f23ebd0b30fad312e6258c470612303a094c13b0251530e02280411869530607391c4a97f158c2b4822b03ad52f62608524a9770b7432a54b98aca159c27a8430a96f113420e4cab9906308c1848caa83471dac0d154b1829e020c11694b0a96b43e415f54b184520a02a55c0f909791d7e33d86850aca01240268a110a1627d43af89e0a87b08a40eb54238d3215b4187532d98c2316c1848c10a4730b543284943879a1656351872a86a7058c0af802c86971aac9964133808235fc6058c07008a010c7028dc706a616442c98595247204cc37f84fd287904ce6038c0b0086371c0228e0506a6165491c943b0b2252ac4a18133069607d426d90a30afe183ca534943a956010c6e3942312863782a57c1b705f9250e0218dc7295643e46dc8c071816011470283530b2a48e4a1d85911c2a04cc1a58942a473011470280431b8e0d4c2c88e150b2a52ac6058c070cee1a7c354942321f237846dc894389b6250c6fe4353a956010c6e380451c0a0124a57835306960d1427e8de10086371c0228e0522b637f491c869f0d5243e46dc94b11c2a250e2b694ad128552c611294b0a47301147028c0b089248e2a59c60f214552be0228e050086371ca578203004e04caa58c44b0b8504ce0a484fd026552be0228e05010201f427e8431005204caa56c3091acd52ae0228e052956141c70954ab829252bc35680431b8e01147028c0b180e52b41a9834b29561a2aa57c04508923812a56c133005250ec2ca8430a957101421641a38f56068aa54c2230405529e0d781d2a4671a9491953bb89824eeaa52c2f30daa0d6294ac2f9049e) (ReplayFast.packedGroup 6 0x189436985ab0b2d5ade3048650a8a351441c75319876e4c64a28d19f0e3d4ee631296b68b9b4ee42e385cd28a21c5ab68c15110e95b3e2f482c0abcf1f6c18753358c0e4ea285ac3d705ce14e40a890b50e6521de3388876834308e4ada419f913e226443e91632669015e0cf8057034120d6af38834ad9b4f64aca8496ad6f180cb5b56cb88aa12f2b64c24128b15b1e38382392c03116cb0050b5a1220e5a2e9c5d70ba642d484556c586c640029dcc70110f621f4455889f27715b0e1ea82e702ae1752b60c2e506255afe1ee9462a7a30f6c310823d27a15af68598858ad77055c38393590baa1fccb0c852aad73521c2f49564ad6f16ac32856b58c46116c43644d58c521c3430384d4ac73117cb1c519ba33622b28c0c0e9043a4602b59c5eb05055ac630190a2ad5f182414056ad83ee0d5a9dcd3b90e2d576eaeb95db0a6514ee0b184690a755aae0fb9190ad53182414156218ac25882b53c5a326d53a2e1db82390bfe3a2a44ac3b5112941d60ab90bd20e95a960ba81790126059ab51c3d92b7941d61ec9074ad430bcc0b29280ad3f1524b06561f85ea587ab4ed3d905815a6e30782410c520b5432a8651050616dca555699aaca17a48b956978be2119c23494cf00595a56351857ca1ab1b3c34547478e8e43548b956938c0a1d3c3915691837a0c3ab47c3190d155a360d39640ad17189c3a556898be214e2b43c03906495a1630f845b27a5521e36794869e3f3c7c74f81811b995a0e302872aad03055c9b185248b1b078c2c6567f8daa4802b3ec165270d5146a288898a1a31c3431490d0acf71fcc4569478ab530f04ab44895ab522252b3cc62922d9571e31495c6acef1c2c317916ca68305949a047478d9e15243a356758e1618bc868567382ca41aa8b9c54922e559c63688744acdf16ac3295627879259a226ac463213a463c26a84d72c4e17ca9d4c075007600dc03794df275159b617683c124ed3d0e6f78ebf03023d0ab35c64d092959a616a95ad84824592abcc3c905da0914abc8879039256b2b14c105027258a2b33d5ef1fa559960ca8172acc705340d35661848a51d293bc3eb24ed597e1758373064159763158596acb700ec01c8580acb3538cad7565784824d548c893d92cab06bc14056538c0e59462318496ac9f0594125927eac9b158430d845f10b9592e09684d3022959262d59404ac8f18a41fb56458f16209a3e3d5830d151a8635087c6ac871d5c3b95641806e05ca93fc2ed24fd58fe221876aac7b1b1c2cb563b830e3832b1cc62310b958de2d094048f73012c026859e83cb07943dc8798ac6b02041005633878a4b92b18c1af06b558be0d78200ac5b0f04972562b87d24b1ab14d399024d589e1268249005942668d39098ac4b158430d885cac47133c34556218c3621b2b0fc2f70059167636a859cac3b175c1c9561b8c22500269cc33f058534d669c84751a6958662e9887cac2f07741b08356ac2b18ac36685988bab1c1c41e884310fa46ac2ea8396ac2717842f88284a233055c22f9118ac2309240fc81baac1f00e401b827cac1b18bc1f69064ac1700a40b35609a7f2059a9a3c6ab268d34ee80684771a75433e30390ceac0f031c6ee560580fa01dc16f560381ee02f2b00c60110b957fe0e48284aaaf042caab4401880211aaafeceb9030237a2ad7cf332b5e3aba963c3bf258d57ee0bd8ea8abf301e403b8386abef0facafac24b07554e161f59384abe708b41c34f3b82f203dc40f4eb79bce3cec0c08eb6aad30f9cab452cfa59e0ea2af8c5a1037a15f2af7c04d085600b2a1cc22304010af693382bca2df07f4a1c4537a2de17c429b5191857e464416355eda3c6142aaf5c1f7058157a61c383229f0b16047c281d2abcf469c2c65291a252130494888aaabcb182432a55e38f921f8aaf0c1470261577e31482d50c12194413f85a1037a15c62fb86950ae15776aeb83530a6a14dc26b95db88d200b2aecc1fb0375575e26a84670a65575623180bb0c2a126297ac45d0a824bd496555d385da4a02ae8c719233e4692ae7d08f072d573630288770ce21c92a65c707299546a60f191a92b97168c36055c98c52090416a8609057e43e413f55a791321744ad3429985321d92ae3c2410c1217caae2c1570e6a1ccc2e885cf0cca4462ae1c7190f964da2ae0d0930f964d82adfc2f307594f3630a8d43279a0a0a937c45d0a8249ba957d2af224956f6a25919f26bd518e17283b328c556ee1b186b70db953be09c94eea9db04fca7645bd8d3a16f299bc70f266d539610a94e4aa1704eca8553fda9724ff20f4c21103d1536e09f94daa86b0504a1a52578d52495a9fac44f27e948de3879236a0fb1c1c83e55b58d7a56d20f5c21103d5550e06f9542aabf1ac4aaf541f8276507aa36c61f28d94a9635492a4ab670b9cad955b18c5656c2ac7c1412b1d562e226958aaa8b037caa240cb81be032a2c7c2250b1d1fee10587faab7304fc08b53dd81b24f72a16c2112859070610a81c0a5071acc9415535845654d2ac9c22b2b2550061e59400891f03b4247555d88ca5572a75c45129d54eb610593ac9287182c4a153c786ea4f1a84cc61b2131510e0869442a757089c9d553b581be4ed29d9c0eb27654ec60a393b0911b04e4446488b8442222a43bc62710ed21d638388748fdf1b443f7545d843e)) (q (ReplayFast.packedGroup 6 0x5c1616a82410c1218a41f996e126aa43e49ec8280ae030f2c3d95695aba22952337c6930cde21ec3ee88892d295a463ed9690ad4f0f2c2ca5695861e57c436e5679876a2bd2ae2c3dd2b8959be2fd96a6abb31c3cb3c50cf8e1a433aaa1c08f2a855736301966eab931aecb6e540185ea57629b5c5fb26d546963a795cca0db0f1c0b283ad0cee5724836475b80861d6a8c4c6772311224e0e1889317690a1630783c925ce07441429347082e02c4ac148938d4a070c35b86052d0650041d896ed2e0a08e4b8088930dba222484791a514a9224e0e1860528025bb4352968307621adc17385a115ea2ea4b4a81bd11255c060e196ed0d6e0b9cb808af4ae0b070c3098a9cae07181c3284613879a184c8385701837e224e18787dd11261b7ab7fc5ab24b1216e2fd85a326d6216c94156fd827e1db2b7dc81d26155be61e98a2eacaf0b54b2b43bd87620ed41db8af5077a2a72b7bc5e90a655bce8d887f6addb0d8c57a565d8d9a597298cc5ff26315ba60da82068d4f0f2c35356e5a2662202274c045008213a2b2dc3d5072d182e305965aacf701cc01c8071070e0c72b00c077097955c62549570ab93178439548158aae2054ab855bb90a2155aad9d19f242d52ce22d886e8f3b023c3ce53e383ba0ce29b3c3631561485e1739216a56304149f150b5847a0e3a83fd1b320c71784838502fa3da1c5a7d1c2d52b210ef616a96c8838746e41de81c30f67181483843bd83861adc173838b077a1eccad9902f0f121c1c7d18a970d1e22ac3ae88ad109a5b9c546925d152940be1de868f03860f5c35b82e70e0e40bc831967b20fe3e8c5b280bb02ee05449928b98a0ff1adc1eb868f205e1ecc1da8aef0bee5b945765063877a40bc34788ad109a070c35b82e70e0e418c3568fa3171e269c4d4870d0992137422786df28b60d8429c90b5289e058c11e912b2b8e2b0a7d1c68f0bee3e8a831c3bd205e1ecc1da86b7115e070c396838b06522bbc575855f0bee1324add8ab107e65722817c6b70f660ed434788ab0eba22b442692b106964964572925d15d913561ff841c877b0ef426a88ab07ae0b9c5c484c11976055c5294cbba11e44cc9b34cb98d5252ca53fc84d10931adc1b186ab8d261b7a1dec6ab09aa22ac35682ff0db21cb43aa908f03860f5c173838b06520fcc5298cbd2072407472d908b04720ef2355c6d90e5a1d541eb8a7f06521cb41c583f289ab2e7c26a86ab172a0f5c36c872d0eaa0ca41c583f114fe070c26486ad09ba113ca04817502a2418c56446ab89aa2e541eb86d90e5a1d54194838b07e229fc355869103860f5c35b82e70e0e0e2c65d85fb1f451aae194872d07160fc41eb86d90e5a1d5453f81c319721aac5d344d589aa2e54424870705ce22b434886b70abe21f425f856b109a070c81796f32dee118cb76502f8d6e41fc579484990924a945d3484987ae1cb41c58848a023405c80885551e6d212626486d90eaa0ca41f98ba7206a1aa497b82c509ba3d242278555097a40ba26ac84909aa2e5291cc6090c5248e226ac55f1156423c45783d705ce1c1cb748239072e26e44de815109aa5802b74c1c307ae0e2c65d56c58c52194265dc70d0db21cb43aa832907e6407481c8a7f05fe1ab465d4a7f8db20ca41c096c515e521265ca86d90e5a1d54456884d03860f5c35b838b0652133c65c846d08c6427485a83f304722e9c81a860d0a8e5b344248df50ef2552c6a680bb14fd32e636c872d0eaa22b442688af03860f5c383838b06520fcc80e8cb920722e9cb7482392c032dacb008b7aadd31c3435496e90d262bcc65dce5b077b32ec26f84f909de3b1417782f129de0ef2b74c6b70dbe2a6c1b196e915e51e760c3879cadef1a447d156f58cbe497a53fc6d924b21aac2d090fb14fd580630f9600ade7070c35b82e70e0e132435684dd089e53dc85a85cb1f4646e2a40c4a929015bc642686deacdf1894b3756ef8a7e150c54f56ed8b9642d2355c6ab0836495c26e814f0d120c827d1c6ad0abe22bc456885f109a21f425f84dd08163e8ab75c41b2ba95ba6958834aadcf4ac492c4fa38ae61b7c0de8fa2adcb14fc99c56e38086010419c5367a6ce14aa393c55f0bf21c9ab6fc41d09b959ee2fe8541267156ee11e872708b242d2ad9c3b70f651c9e3838621047a2172353c6a70e4d43ee34995baa0f3117483c4335889e13720f3c40b09b9070e1d881e70f665b7c0e195b315e50c4616290fa83870ec41eb82e70d6e59ec42687e10fb64f441b186932b760c441878335066608440e1878f27ed070e0d581c2ab8b491484895c4adbf0ec43d981e72dbd5b86120862905aa0afa2e7d1ab11661fdc42084c1224a173c29555b387922a6a3ddc62905811ece35b868f222d079e3d9869303cd1ece1d883d705ce1adcb3d884d20fe079e0f383cb079a29e20f3c3b12b6646ac45991b883871eec3d981e72506070ab6fc2392b6a187c5bd56dd8c3e4492568c62115a1445e17383d72b4a1c6488b92aeadb7090416045998bc217a432842718da618b42cc426584ca09c42f94ad18c3e2b422cdc6250b3510a62d886d30c4a10a42cb50638c42418ab6cc0b308ca125ab6bc0c71be14cf6063933ca6f70d8c9bd5421848a0b7a3abc75728414abead292aea22f22642e890b3222d5b56450885f2bbd51de3169476ada7) (ReplayFast.packedGroup 6 0x178c2f58650a67f1ab4b43933eaed704fc0cd576988ba117c5ae5767898e1aa49d051cf88a6473a78acf151a3e0964792575b805607ec217509fac3e427a2dfc5bf0b82020a33ac6710cea5d6a824d0531c1a1274824504fa0b2413c24e8e12aecb133c96057638d9e133cbad576180d201b4abd851b0d9e131cbad55bb895214fcba695baaebf464c59c574da2661d7492f96738cbe5d32a36c45b28d9451e35991469eaf187cb39462b8c561b343dc4f4f83023d3c24e8f56aebb12746bc563d8b5e58f2ac6c0ab2b1a1512badc049009a142abacc6d705ea1a2ababc6cb11514ea62f885e3275158760b29080abc74634af1829ea0ab12a42a19054a17f587485f51e78286479abaac3b704725d4e1ed86211c75173e35d85ceaea3458cba7c66923c95d362a0925aa61f0f54987574b82fa37c2ba4c4c10b9e32ec1cb88ab0ba24492ba3c6bb22495d1633087188f8f1ab438685ed08d21f1a3a1c67d0a5e1d0a8c7d18f0e1a14d429c846708d2154cb0f86d10d150c461888172ae1f17fcb8757438c56568e0fd95a2a277157c2fb913b10d13a3e7478394ae8315cc425889f10d13ebe11e8faea79f15942b185c29c7738ecba08661279d5d06892865b1c7551e645887f705ce1af4a3c45d98abe17e422d85d8ae7f08c41c24f398456075275ac2f9049e0eba230c4612e11378e6f18f3903023ad2b9ec6ad064a0c8411492f29d4f3aec0c08dea9bab37540c08ea6ae77105c26e48398c3220e2b9cc45f0a4d468e1ef91a2ae6f024c01656238e1a588ab9ac66d0cca0f6c3fc91c2ab4f0f7489255a5ab4a4abcad38718ae671ab401c832282b3056459355e98d5a01cc01c80712bd15cc62a68742ae5f107c9dd50dfa1be0812b96cde11d66060479b57298e0e5ca22c5c5a30c36162a292c157269a19b4292572b8982055c29548678c2a219aa8dc85d2a35220e1db8883233e21a2b94c15708be5c443fa883f2e564d62a59c55f0bf252cc912572787b2055c22f90bb2e521fd441f9726ae5719b42955729832e031c311845f07b208f438387c9103a5c5c98b829f25fe083425594c0a177055c22f90bb0f4244cc84797278a5619b48e145898d6a108c30d8588ae4b1ad436d5723876e2a727e9c6251fa55c5e2af9716ab571824ad54769832e06643b457218362094ab8fc64f0ca203fc25e571d87b60f84588571b87b62af22c4c5a30b115c6613180e304bd4ace8b192b2ae2f17ec8bc568982ca5a2493f517f828606948bf8368ae2b449c9b44fd18f961cd27d7c3d90725379e7e88de7051a3ebab89c23907ba0e4a333c7350e6617443335711847a58e22eac5d50a5557b64579360a733041409c9398a7ab1c0c30f845b27a920d633a86712bd913b641a84ecae1f08e41db95d0ac2f0ec41d6551b91424b2a88bc13f2a3541f635e91168d1b458c859907c8b17227c42688a1234e1acc34686770ce2162cb0b86dcae1b18a4867570b8c7e17cab84c6072bb15c1e52683dd166d5c16b0291b4ade303bc06756eb8d3a5baab76c5b50cad5bae31386c50af55b5635284dca6ef1054aea524d8bfa14f4332865b249a497a8d7c53d224e4ddc39988410cca497a2bdc6030b6a548c2bd864f235e1bfa8eac60923a95826ac39608a5274e249fb512d90aa44b499287351082196c2e29292ad2b042c04c8166aa5b1154a9656919c26060476f47238c0a1d4c39156738d621cbaaf3c5a126d515f6354857cabbf14fc96541b983720bf23cbc65f0e2d0a8611081b5054207fa252c81d094900363cb87b700194f9604380c8a5d704d409786c928751c8e34d8722a353113c01d804701e25682836c463266905660ac8bb5077a429c59f479face641b20acc3bd167e4bac5cb81650db20ca49a283812dda46a438886d90eaa4f9480b400f801e1e7c0ac55b38aa240628d4c3bd167e46a4975c3bd167e4bac36c87110eaa14749efc55120bd4d1e3568324a5d71c445d093e50a7e46a6a248b96a0ef4ca41dc81bf2bce227a449c3c110af1ab4975466f898247922b8c57123da4b2a1dec1c3077a224c3478acb10ae19bc54e85ff076e56cc38c485787a6070c34786b72cf22bd490b95bd0fe617dc2fe884d17525b9c5b6466f877a070c4e289c111261a3c38883290d6e0f241428ba920ee0d8418e81bd0cde215c2b8466f938227141428ba90b4619bc5d750779126070c4e089c5050a2ea42fb855f0d5a0ef456583d30d1e1c4419482e70e0e1adc8d48baf0cde1b74447888910be21ec2b784bf03cd19be31283c90d5a1b642d0866f20ee053caf95077863a0c84a2e867f240119be30487550ca10a161e492e7050a4d1c20b93de8b8f04143b643bd8386224c34783bd2cf2577c0e183bd15ea224cb3c96ed0d1e0b9c38386b70c125a545c596d50d52171c33784c1172e5bac5b6902f20ed171e2b085c7175e1c642d5889f2d2215f2b6ac3bd07160ca4b82569585aa18240e18893138a270438886290db20ca4b4a8ba90eaa195432893b90b7216dc169851101055a560e183bd112659e4b76868f0d6e21a4817d6f1113d0ef60e188930d1e1c4436c8755077a40bcaefca9d0bfe08e4b4a502f84820f24b13970716da2ea4b6a9076877b1c441d883b7077a2a745d482412c4e17dcaef93e5205d5c1e12082d507925162449c1c3176a5c0457a86931125)))) (q (q (q (ReplayFast.packedGroup 6 0x38c2b18567083a11b4bb78c1118c2050405787770f16047417f94bf2659208e2b1856904aa3ce4bc44427aefe51542f685dd0f06125c9ec8c0680fb5dfc03e842710035dfca2a85dd0ac6159c227841d0bda125c2e3c0f52cc5169609c92b0884f159487e8c67093a31a463685630ace113420e846d091a2f4caa587770f1630440b993f729e230aa03ed77f0aca01f421390fd18cd109ebbf85630ace109c226848d083a11b4be38bdf01fa1694bc18c348b4b552c3bb878b27ee3072213d77f0aca43f4bbf84270bda158c2b38451083a17bc34385690ce64aecbc88c1d1e7205a40b7977918fa432c65683ad1045109e21385ed0d0a17bc34385630aca5f1c6638c1d2f221e0c2368169017605bcbbc8539195a0eb42e385a517862ce41db8aa88b8f2efc55383b716911696018844301be00fc2d291d3027230d45a38cc4884f159487e8cc081971e343bc954a80fb5dfc065842700fa515420f85e5017e17bc2b28c1f0b8e32d4400811b104a5e6c64582c7052e2b3a412d79f06520d1461b818d1905200665a8c1f0062333c21e80bf007e328c10e81411002324c63d828f24e120066518c1f00761a1c2b286732eea31fc1918309160e24d4bcc8221089e47622e3cc1f0d0e15942b486730236222cbcd85c719465dd463f832306122c1a2e3c56513d200ec2278884823717942ee8652819b04e42e3407d80fa036406e8825091a192c5ec407d8ac6159c228841d08da01f43bb954b28aa209203ec78b0ac617bc2ee8569104e01f40038087011e20942468bd102d62f34141976f02363ce460d407d9002158c2b38451083a11b42b280cd0efe476c055882501fa069c03e85190b8520962b1856708a210745f085ed0bde1a1c2b185690ce64aec0b4977902de3ce441248278ac6159c228841d0bda17bc34385690ce6192cbc892bb02d25de40b793ab104b0eb41928caf183e208c63f48018ac6159c228841d05125ddca2a8c8b051a324c11785ed0bba125c07a92bb05bd109e2b1856718d21134246841d17a611b4017808701b202ac3bb87730efa033414484272eee3174146864b18bd109e3c58801007e31c421e8c1127ee30ac2138c61028208743b54427884e1cae1a294a8884f31c421e841f2f2e3174213829709be4ec463240cb819631ac065872b2efd1c7e1db871e8e57129cbc885ed0bde1a1c2b185690ce605a4bbc816f075a32c4610878325764f242b1856903b2208c64040cb8bda107c253843b2efe17bc34385630ad2032c395979102d25de40b783ad189a303c3c192bb279607646238823861a2b8458483b714f91e0e2b1856710891cae622872b094e5e42395c03b0bba15a42b3867327d205b4615872b0f0627c41a98a5f031a31b4632953f18e51e0e9f48c2b1822037c2b4856718e61e0c1a98b710a8214fc9fb964509611e0e2b1856500da01ac02589e92f2e1bdc2e140cb8bda02fc253803b0d0a17742b4856702a2023c29c88271046150c29f8bb713ba125cb6c92bb005a040c412816f2f3a1e0c0654825954a158c5dd85ef0d0e15a41d693cb168a2c140ec83b7240d208e34285ed02a214e425385630bba15a4339882317762ef496d978f0e562a9458281d9037e316c0b797909047209c34285ed02a214e421d80df0a7a12cc0478151017e037c41188250efa476caa295430156055cbce97c917ba2f8ca9f8be6af9317bc343816f2ef20eb45a6579daf3a31b45a3c4f90a99209e2b18567104e11b4422c44f0839209e21d80df0962208c3be95452a86037c2588825108a209c3c580bf094e05442f685630bba159c227841d092e15140a98157168e05bcbce8c6518da304427c811727625f225a3c5ef0d0e0eb45a357c982823182be3c56521f912362b18567089a1232b9bc14526fd4fa6024810b2e6d2ee69f480a88f071e0c0ad4b4397722d0c0ab8a5a95472a8cb778aa0af8b114c28d57c384f20762b9bc5690ace00dcb9b513d84420aa489e57c18436501abdfc08701515ef61559288af7711b4a7c57b988f202babdbc30d02315dbe11886fd2edd5ed606b80d0af670aac8c557b1808608443b357af829a46d2bd6c00901515dd634386732eea0c84a6653ad84ba4eb2bd5cb8f037e2a4abd4c9a726d6239abd3c18117d95e76bce97a582f605f45f557a3808e012c16357a181ca1db2bcfc5650ad20884101579d9856061c5f7545184725142bcdd79919815e5ebcb8c66af33333c2c28c8aaf2f31742c28c70aad717dc34a956b25955e560a786fb070d52a62b28569295132fe37d8380990b338c65f856d19095e4e0ac8bb2a7af17bc34393d687a72cfc1e98b26ad7b4dacb5e9462af23113cbc857738ac615a4bb957918bda158c2ee8567092e1072bc7c56325b61a1c2b483cb27955e365da9679acf22cfabc5c5630aca08c422885c2af132f4c62f825918b55e1e0ea831b05055e16425889f21255e0e0a281a6af03086407382d0891b123420e577f8d0a19cc26e55779986155466044318aca159c27e8430a7af55dc1d6467b8cf61a1c2b2856906b2222c9eb577d81da020abbdc2e5076a0c3abbcc5dd0ce605bc3954c9b990a326c12c8be6aeef089489e57758ac615a41369773844e0752adcc0072b7147d608591f49f070c1c1848f82aee30b8c19957678ac65d9abb7c455279d5b1616c96c4aedb) (ReplayFast.packedGroup 6 0x16424b864b01fe01f401d94b929e202445e58c0317ee2fac21e941f043a08445fa951917e5024602f977f0bba1e0c2f68059092e192c236807d01b602440ce954b0eee1e2c9fb864d18810676a618be517be2f3c21e8c83019a0ca4108979f17ad024603e80db027e00c4bbf85dd0f0617b402c84970c9611b42b28569030206145e78119187e30ccaa5888b23b65ec4617405f8bba5dfc3c185ed00b2125c3268c2480b35dfc03e848d00be01646108555183d016602f81d902da5dfc246807d00b202442aa8bff18a6334ca7994b90f0e55dc3be8826812301f4bbf848d00b21ed409f805f03b205b42b48563275631fc5fd8c51007e332c66894b90c9255dc6678217087a297a02cc07d027e017c0ec816d01ee5dfc246844f00761a143438047012244f48958103022a05242188083104655dc104822f00b21db421d843d199d016603e813f2efe011c01d80912256040c08b878f0fda46a42b4856327561234074805918fe0c24651405f83b205b407b85690ac64eacbbf848d089e01f401d86850d0e017c07487b5183e31fc6288047012244f48d494f32256322c651878f022a0c240a48083045e332c66784f927fe0ca409a405f83b205b4bbf848d0f0611b403e8325183e303c9ec8be902fa11443c2877d105a1e9c0ce805f09625f1c24e8c1c88a301f4bbf8565104e43f460e432581ee545c0ec816d01ee15a42b193ab2efe1234227807d00760c94ad084510cf61be461485690ac64eacbbf80f70076113cad081d902da312c2468c510d0e19cc1918565029210c4041822f044231246278c57093a534a37cc10702fa536a33dc07d027e5dfc2278bf517da2fec5f88beb042a10c45fb80450876297a228c07d023e1142192c07d027e01240268aa9064a114608294db2f4a5e9a192d77f0f0611b403e8c3517d630a421d845083b303dc2b4856327565dfc246844f00fa00ec3438673064a19ec0ec91a92b421ed4024804d128a2aa437c8c3517d630b4618849d061a24d237cc07d027e1be49fb4aa980fa1ed45fd8c370302542a4a2c04d009600f4024807d0f6a04fc3398687064a1594abb8aa918fe32bc5fd8c37061a06049588945084624d2554c07d0aaa10ec6408c39191a082c06641d980fa19ec09f85690ac64eac0ec8c1b023a1e343c787ed1552016456785551902329466982152972330c0228ae188764402567c07d0cf604fc2b4856327565dfc60d811d0f1e1fb402c878d03b212346518c7f042a0da46658cd1065252e4324979f10463304667875b887a440202cd77f091a01f402c80e90f6a328c89e836919160cac3ad8cb495535dfc33d807d027e15a42b193ab183604743c787ed01ee1234554805901d21ed46518091227a0da4645832b019e0aac65a4aa98cf601f409f85690ac64eac60d811d0df31dd4a86467baefe15a42b193ab03b203dc246844f00fa00ec6108c1f0aaa03a433d8049029210c4ad08083183a306410480450876479a33dc07d2efe123460f80e9184215542b485632756304c60686f90cf6306c60c979f042a3054197917e8df301f409d977f091a307c610855501ee1e0c236844f007646a4ad08be9009a060460e843b0df12a9e2f785630bba15a463b978728792a9607897bc94fb55543b34a5f820e1db2442c5e50bde15942b482230402080c86b833f01fe4aa2228c17d08a1209e0be9544904b039c0708bd8904701140218c889003055c97a47b581d2535a37ccbe9183a307c228c49d23e1076601880331825070623c9144823330fc21e8c34815b024404c817680fb20040e0807d2efe2fbc05686490236208c08c411b8df25e2a08cd77f038201f45f780ad08a2046437b93ce8233318462f821918d203ac60881410062159c2b18451083a011c01d85ed0bba15a4112822b18ba316c9968043092e0244016810302321e343c7910129ca3d341978431185502b608d864d089a12340ec8c5b2f1202b23adc2ab191d046e6388c69088630443da8bd301ca046c3ad8141104d1d6e0ec8c5b227a31740d5804318e2085c019803b0ece1dd43ad93ed18891d6e89e8c5d01e2011c04c91f518561d6c19897bd18c91ed660885e50bba1ed40a08c612352194a3dac0470ace15a401d8091005a040c6088c6918e2076462d82170d0e22140758c5f227a31740d58c8f05120aac52f91f5112e29f408c87870f6a50b44128c6694fb304462d82ff061a4cb4631822d028e09cc1c48753079d297e6328c5b227a31740d58103012203b460886850d0e30ac08a833102da4f8463187872f6d221663881d918b6085c6348443110a011c2b385690076024401681030eda3042442c0450082319c6158825888a10c20eccc710bca17740ec88252eea194a412cc7103b2158c2b4822903aa17b495d8782884f011c01d85ed0ac617742b3844f029e1074bbe849683b3011c01d844d01e6076411491cc83b3159487e8c67087a12345e9802f0ac615a4630842704aa5dcc0ec90e918be0bfc62e80e31822050408e87752f61109e630821d0aca43f4633843d008a158c2b3844d083a11b42468bd318225dd40a08c5f01c645120e0c07d084e31ca056cc110ac6159c20e846d17a600ec412878d0ef21ec405780ad01c6002462f81c1104f46a463048259822011c9fb8c2b23ea05ca411c48d089a192c4118bd318be)) (q (ReplayFast.packedGroup 6 0xf7417283b5255d013e35682eb2d0d000e02580470be217a41634001824e181c09394150c0606740278ed500863a6400181270c0643a474880011a1211dc47789cf04b215b4751863f1db9013e0218e990006049c30190e91d2200046849415088e191431e84d51d463b7476482590ada23f2001c609024d0006000803f191e35ea000c001009e3422000c00104aa07940ec8329007e35ec0218e9905523a8c001805104b23a44a5382ff06363abca1a8e1c809f000412a81e5007e35ec093804f00a60144247816f1daa3b647428e1d0aaa53b20f2ceb900863a6401f8d7b05523a8c0008127007e35ec0218e9904aa095c12d8e911a1243a430693fa800300fc6bd80431d320aa4751828900020144a3d93d91a1107660218e9903b2431c748803f1af60aa47518289024e1784000804f00a230f461d95c70c0e4fec68482590f9907660218e99007e35ec1548ea3024e1784a0a8c3d1876164476e95c70c0e180c87493fb1d22342412c88fd0ada06767648129888a1352093c03f1af6010c74c9415187a30ec09380f101e604a415982b90be648c43294129807e35ec09380f301e201e40218e99282a06740948204833b00fc6bd812701e603c403c807b00863a64a0a975b040204a62c985910ca5049e01f8d7b00863a64a0a8c3d024e033c0128023013602748759635085d049e01f8d7b00863a6461e8c3b2b2e034208dc28d05990466221927081db2b2c048c3dd156d01f60bd813b2989017e35e82e72e9101660f2812680af5dfc03e805900ae2094246832480af01f4bbf805f0bba1e0c2f6849700ae04fc02c846d0ac615a40948119041203b40ec819d01221ddc3c5811d27ee0bfc08d81d70c8e31d4655872b187d0676104821b043a085c5538c9081db1774bbf87830bda125c02c8bd9043603b2094c05f00ae5dfc3c1846d00fa04a40ec8be329722f7a094c07d2efe017c22887950bba1e0c2f6849700ae11b42b2819d084e04149fb81810f1a04a43bc84df2a96456c5ef4427aefe113c2138cc5086230ea213d4b9186a53c4627411980fa5dfc02f84510bba1e0c2f6849700ae04fc018846d008a107c3b3843d01da076404887770f164fdc08d864718ae336ca7881188237337c62094f118b1024603e977f0f0611b402b85dd0bda125c07681d900b2158c2b4954b26a2095404886471e72326a076cbe70c8e2f9202fc05f00fa015c09f80592efe113c24680ed029210c49f495770962011422894f30fce1e3408d85551926332c66884f9084e146c65186d9043219ec1b7411baefe015c03e848d01da4fa425894f30f1a11443bf805f089e10c4abb80450292012409f80310076332421d882722022ffc104977c81db5dfc246805f00fa015c09f803100b217bc3c680ed1992325461c804119a63364a5c95770876440410d821919ae046c65240edaefe12342f7878f0fda1e342f2805f00fa015c09f80590aaa324c61b8ccb19a20104a5c9577084e328c10c867b03360da40c0818302f60cbc5fd8cb50962322c0769540884f01f402b813f00625dfc08d8ccf084e1d6a33dc2ff0ac615a41838309195e5f0c63f45ef80be015c03e85ef0aaa4fdc61b45ef80ae4fdc61c45e58f521146bbf805700fa1dd4a79805f0f0611b42f293f708a2123425893e9186e155461c44b180be01f4628855518a511465e88bcf29e22f8a02fc07d00ae04fc01880592efe1e0c23684b1091a20942f7805f08a21ea43d585e517b25f045ef445180fa5dfc258848d00b2209422845ef80fa5dfc258848d00b2209402b813f0cf617bca86807d2efe01644128057027e1e0c23687750bca04745ed82ff061252fc5ea45ef80fa5dfc258848d00b2209402b813f0f0611b42f7467b80fa5dfc258848d00b2209402b813f0f0611b4bb785ef97ca54342f2d1db0eea56e4055442780b25dfc2f285ef0aca15a41048c87084e080c69c8200896317742f280590ca65dfc25886fd2f1512c6192807d00ae04fc01880592efe113c2f285630bba159432a86f72a6a170c104822521fa208c258878b0ed619ec21d8ca32b1e31fa33dc05718fa563c65044b18f560c9403e845180ae04fc0d2432580b201f407480e71925017607381a480af5dfc2b290fd2efe1e0c236807d00b2305c0738c1d064a307c21d8c210aaa12dc41687af10561f4c2ee85ed092e015c0d2805d02760b3c606828927d2303c0be8c8f17d10c961928c230c8e3092192d77f091a2f34017807d008a016460b80e70f0611b4227803b0bca17bc2b2821b087a114460c814f110a0c9460a80f30b0a0b045f4954b051a1ddc3b98adb0ed61df40cb93e488a30164bbf8c17043612345e6802f00fa039c3c1846d0286501c3bb954b2a5e2fa4aca8c0e864b10f402c977f182e086c2468bcd00fa0114073878308da065401d814f064a2fa402391cf0452304c12c914502e604ec8fa8c0c864b5dfc227814f0076435c60a8585179a016460b878308da17942f78565017e552c14682c10eee24943db8083285a08a40d58c12833b5dfc2b2819d21fa5654627419d97ee52e4600409198ae5654601405faf8e5dfa02cd77f0bba1e0c2f68059092e017caca819c80bf024402f819c83b30384a7993892a5d067602c966500f902462ee977f0f0617b402c84970c9a337a02fc05f2efe113c2ee87830bda) (ReplayFast.packedGroup 6 0xedc3d7404f80ea005c2c988e70d2a157c35685fd1d160b341d8804f129a0e7c35e83e120f225e2166c6951d1608d431086ad0e0644ec22e839f12f101d601c80750d5a0b341df90a4859b01d430482cd12d200ec97380170bfa067c4d38f6512210b36388803907620c7424786fb00c901d600b85fd00ea1a1416695bd125110c6a67824512d10b363c1896880eb067c03a83db122101d6304819f1b4e47dc487401788621ed44c2801711e217b483682cd0df1005e00b85ed134e17dc8368da7033e1f2a00bc5ef002e17142fb8795033e17b449187351156423c3bf91f712f9005e00b8933127a44dc8368938802f00dc01c8697002e1e14455875d0e320ec4b099334802f1ac435d86b90cf6143c00b8075085a27ec3e6c6252c791ed62188985007200ec2f794190d5a1c4401b87b50792123cb0796132cd601923e5c915123e44dc48d47b5859a0e7c47886f991ee44dc47c443188621ab401c92110bfe1ed41cf86f88f6b17fc1db82392ea61a123d7c3db1c751eae1db8e3a8df325ec4b9913712f110c64949093113241cc37c850f086119ee33d89d28df3424c44c90730f561be44e947aba1262264839867b1eae1ac4849889920e6067c48a936511951e562f689408f0b067c9ca91250c3e24523c1c60923ed1dfe1ed935e8d0b067c48845ef8c0e182447645938d5a484a2b2d0b320e60f7433342178c0e01920cfc5930d0a26e40cf85ef0ac9067e2f782172412067c43483b12ad248343c4419f833e226483991930efe483448045ef842e143c0cf877f0bde464c4fd924113cd17be10b920911561d742f7477f9a8e085a342c723042d164e2c989a7042e00ec8fc4565842e00ec8fc85648ce7010406645938ce6085c01d850f0d3e164c26e84bf033e256c35d82170c521a14b1e895f232622b441984e50846255a342c01700ea10b22c9c9a1033e1af401d82170d3e1c0c34288ad115620cc899877f0f06164c2ee84dd133212fc92f89848f07085c34f803b141a085c28789ff033e1af498288dc8eff157c01d8695259621a429f83b109ba12fc34484c910f65a1c17189388ee71a5492e46738ce6226483986858d0a067c35e872f2326187c4f346858c52085c287801700ea10b4b1e4673842e143c44c9073033e256c92089568bdf424c4944565a41a23ea218c98b2482264a10bc19f086217bc33986b1042e15942d086850df33d5c4e345658862085c2f78673033e1ac42b2940513a2168c3b945658862085c4e686730bde067c038806f12a6070c4b7877f125e182c4eb85650a7e272c0b2968c8acb0b8c1b1869120ee483447642178c16085a187c36305c60c3a154c04124d5085e2f786730aca2684218806f00ea12f431e920d0b4616840cf8071007201cc3c182a9121228744f781bf280a12a41c282171ef10aa62d185a1033e4c1c450889f1132217c3ed90731eae1be44f383b9211250144ab82a905c6508a3c1c933129217967ab87cb260d15964d08565033e19cc35885ef0d0a3d5c4ed85dd0bca27ba3bfc2ed2bd115c60df85708ee7464c342c69128fd15962f785f90ce61a440cf86b10abe10c43818011002e147422e868508d6277c30f8f57227222bc4568a130c52181442e884d0e1208cc36d85f30b4615945074685833e19cc342853d0e56182c4f7472ba10e425c7ab46f9a41a23c2342c5ef033e4bd40a886730d621a4429e9127210644e422e88cb033e46649b48973270e255a339c19f0e5a182c3aa8431173a182c50f89d30a8600e47c985ef241a24140df863d128d17be4d386a90bdd1796358868f29164c1a218c19f0e5a182c3aa860b1372268433985a10072425421889a7007200ec64286290bca2662218c19f086217dc89b898a8863067c4f18431226d19ee3058a1f0072425450b85f7173a01bc01b803b00ea27ac89b8a0908c6537c2494673833e182c01c909500e601d4314920d0ce62e7450b8a1f13d617dc89b8a090bca4f3c67146738c1600e484a867b059a19cc4ef88f90c3e17bc356893d0772557a339c039212a182c33d82cd0d1e1ac436d868f1112221c3ae90730e2e14fc2f793a90ce6433c7ab89da8cf71ac450c89ef0d2218fea3f8f568c7b1ab42f7460b80e200ec03a86a528ae13722f7c07100ea515c8ff45ed807200ec35485818c0616022f2d3a9219d1776264803b2da9164e3a992328adb096c7b9419f833e2702222c6b50dbd10c690682cc873f00ec8fe419f80e201bc01b8013002200ec0cf89b9034e1a940b9817909ba0f1c2648166833f2684388803b00e201bc01b80130022069c0b98179033e059c26484dd0d5a48341e7419f806e01c403781a702f205cc38084310076004c1f5966d22864d242228165078a0e7c49486ed29ce143c37d899911ce1a5c26e8359132614fc99484bf129e1b0c171819e8a4b46642eb852489ab17f493744b1830e3a12247c04f2cf5123634484dc88a3059cb2044458c5e01c40378013002200ec039807504960fac21891432692539c28d84c709ea03448c884dd058619dc356918706b219242cb90c4886300ec213c6710cfa1372192cee51b3239f2166c5f70bfe23ea15cc68f291d0aa64ab89eb06c624ca10bc96312920d8c50f41e58bfe51420ecc08701b22ee49f2419d8abe21b43df9226824f1b5c35682eb2c45014e351860a80a3))) (q (q (ReplayFast.packedGroup 6 0x1444578971103a0594bb3956d070a255422c836309463aac3d7c181031a457c45887610ab91e163af87830d3618fc2f685dd0f0a154a392ced30e4a381a3c2c7850f2b1a644984785930e133c02380490c1a594484e92e302ca05b40b48eb707720ed4471475f8f061d7c2f6478393461a6c31f80470092150c2548ed31c0e1c9445d869725411c960348067009a1e0a34dc9a30c7e158c2f6804b00921a6c39285430f0a233445f9055095217747698fbf0aa6049c45e81c3065e236c37d900c8f0b18fc39289a30a8601a4033804d008e01244c784a91da6381c3c1c1a71e9d1d7e34c88c88e4b17b434c89868d37268c2f687250f0627243af88c900d2019c34d4783931e18fc4d185430bda17743afc553099e5a22392c5ed0df3118c0b2956c8c7f18fcb5389bc8c7f18fc37c88df11b61d4c92846f98df216544de46f98c7e263c4de83c712da24b492886a307ba457c455908f28c64b743a989068c7f263c31f89bc8d37177431e85ef834e17ba31fc63f12591a6623191688c7f007403586930c7e1684891894303a519d60a186de8c7f1ac431f45ed8aa227142f688d3140227843af845f0cf617bc34c915f115a22ac42691330cea013402481811d9e127476a46759402234c025801b0032011c0248dc51af605ec6c6852b02ce12fc32f8665098227d433a850f27422e74984895c8d33011c0248685830a060c6bd467b80d2019c0d345ed80d2019c2f681a7131e17742f7860b0c7b011c02485551c12060476a460b91a214fc46f45ed80d2019c0d3899d131e011c02485dd0a7a17bc2aa8e091daa06042f688c88bdf01340238f591b4212747a845ed8c2241c41d883c7118e57144b645dd809a011c8244593a4c649246d74583877a29422bfc2a5231515ee0088629218e1b1c2d79239294e43a4356857a86471ab4191452989f24bea247d4c9034d11ce07790c888df051c281833d025e04d4284943a88a3004487f916a87c30bac1f04431a46a034c06884bd013618a4abe4411802254b21f0c6d726d90f0e0178a7c864f0504190c30906d1097e1fd84390821085e1fd9508833f108c9dd407386aa4d6c1ac4071a83a502c24982810af25642037c3b304720b940df86990bf6228444f889910be1f043ed90b32112097cb8c977b06260e5422082190282297a032c0110d0646fc8b6404f85c60d8c0d0403b86820c9c9d786ad25d500e63fb91ab1082229429485c90e3900de6ca8f17051a3c7200bc6030b6a566200ac0110d5a0c84a2786892311004600a863d002100560089209002a005c0cf89c107de219200ac5930021004e0c2818d1ced00464948017138201cc038804f0712004400985ed134d004e4d980130b4215ac0378969002a192431d803711ce5e14bd44037806e00e42374015802616843f783c3129e21a494390fa8027004c10b8968802700ec4d384310c4e067c0388013002a01cc03289ad2402165c0ff83e929360bccaac835880cb067c488801500e6160c100806507c110c60cf8911002a01cc36686d1040226b41f0c94f06c60f8210bc03b134e01be2fb819f122256f40cf891107b2230a01dc039007615fa032c6d107d247ea008c0111371013e00889b9009e004400b89c1130a1d4410b404f8d3e005c0378685138201cc0cf801503fe1d94380803b23f200443a886c500ca487430485a1134e26b447397a90abe06fc30e8235009d0676a3181bf2166229a037c01100e201bc0ce875100ca1fbc30483cf034e488219fc7650b5e1b2c3a88865067e1bfa1f0c1e31f49004600884730c150f0e33d85ee873f3f54698825d1ee90b3631180c7296500461e3801085330bcc1af40118bba01c403781a70026004422841a18d324d2a0cec0171381014e35690a4802f005c4dc819d073e01c401b803900e6014c1d8825704b60b342398cfb12520e241838d2280a7181434280530ea626cc3588431125211c44b483c720e1014e1cf8053134e17ec3028709033a0b24342823504aa18840cf80370022005401c8c9b053224a416683c304a625a41ed81a10e624f4c4a7888708b2482417585f313665ccc3128361250626b214cc053134e0e7c01c81bf1f0e0a641e3896885331814342839f046a18841ed946308e21fd435886b90f9226cc14c89ac833b0e7c0ce83b107c2014c1668473091e09540cf8071007201cc90289a7071206fc7b583071c6519ee01c8305060e38e22f7c0391efe0c34726448f833a0ec41f082cd1251067600b819d137111c617293d0833b123c342839f046a1884381860500a609540cf8037007200ec9028929134e17ec0df819d1a423dbc22c84712431123e1f0843187960b321cfc017073e26e4302848f0862239a247c685047a0f6c1cf8017091e26e41668037125226cc17286b1272a22ac847839702a205da247c39f002e26e4239c60500eb1a6c03a439f802e0e7c4dc43e1802e26e21cfc3cd11cd0b3630286ad091e01d63a98724809f0ee42fe885910c2212c43687c3113e098c2399328802f17b4342807511ce013c00b87952126226483982cd0d621aec50b850f13ed0b369b288d4802f005c1dc8928802f08d431080170e0621a489d88a108b6217c1668471211224ca166c86911421f0400b82350bfa098c0df8928809f067c4888075002e17b42c985fd0c42013c47d897d046a) (ReplayFast.packedGroup 6 0x269449e88188b7b16f440cc723136d16f64cf8939132e22e440c898308c6106c28c85bc903300d42fe8543131255c440c8dae9273267c4a389831272444493149478a7e00d4018841b1cb924e62fe8938928b00cc01a85738bee15ca4a1c5b506952506114837e927b00cc01a956a927300bc01a845d0a82120a499c03300620ed4b6049318bee21a48f68033006a15ce34a8572925f2cb41da8ae4828f0cbcb14403b828e00ea3fdc7fb061a1ec43c6849a802300448e745bf802216fa3e3c0110f8d24a6008909e924b00448c7492380225baa3cfc0110f3d0a160088284923f0044b33491b8022587a48bc0112bb52456008963292230044b16490f802255e2485c0112bdd24260088f3a920f0044aee49058022560a481c0112b41240600892e486a700441a948ff802252c247ec011292523ee008944c91f3004496248f780224b0a2dec0110b7923ce008948491e3004499b48ef802241ba476c0112311239e0089236903f004440f44078022101a471c0112429237e00891d891bb00448df48d7802241aa46ac0112281234e008913091a3004489748cd8022454a42bc01121ad00b6008802c8107004404147ef82d6215c07a80fb01fa03bc93688bf0fde0fdc1f995ab074a014c16090e92b9a431a3f7d26d117e215c07d80fd01de019c03c87510cae52ec32a85af0bc6233402987ef07de0bbc9cf48cd80221d4432b96eb1e720bbc465c6fd21c9215e35688cb10ae1d4436290c90dfd215e0b5926d07e6432442b48cb8022232c0a685be919701a40d348c984b6095c67448c39a8a09647c348bf8c4e591a050c0a108d5225e38590d48aff092c3879191058e0afc04c809d0c86225c343857e917b0a249258784899b0f0418f43bf80220efc9eb92c705da1c3c35684cd1126014c34586eb04520d0ca9948bb8b9617447e88716914f004422991ac8f2b47ac0c681851d1117b630487948af701142f6448f8af651720a5c14b091d01f6084807c912b0bb499f488b8e0244ea442c6bb2e9120ae1ec90ba8b131a442c448278e0a5c42048c3e501211c7e2ff871e904b0f5ca3c45698ad25d62411c6212e691ffe30f95a68fdf1ab4866449b8272126a2b3c20b2a9111862b384608fa703649f247cb85ee592a3e1c6ad2cbd1ef635692d08f6b1ab4a33431f8d5a0c7a000c04100011ebe2a497628f2b18a4b2b479187b25aea3c2c3e52dad1e0e34b88948ebf1784b4b47478e0a58e2392d69f0e8d1a6e1e4831c8c7f1b548c2463d8022115c11791d88bdf0d1494245ed81d22b822eecf6120720614709459b8eba423c172944b0b960e3a2b7c3ed0c5e4d52266c0112ba60efc3568161214a07248a9447b8c1e1aa420d909503961374008841b099a454c89780b50931043e1af8357021e57820cbc17d1af103360ab93632331030e4e285ef134617b431e80c3019a232426481970bba154c287872b11b5065e464806d003e10742a196d511bd046e2a9940c819b17bc06188d70c7e237c2fb86950bda118c31e804d0096181c248840b281a154c28788db1eae22bc42f856f0b42168c2cd88d88187268c31e85ef0bda0134025801d00d6030c25684ab0236118cab6872508f6065c34d849d1e324b8c0ea8f0f0416013401e8047019a447234dc15102ca25b41ee956322bd065e4d1863d018617b42f7811b08c655b4392847b095612b42aa81970302012c0238dc3007a007403592e303aa36cc019820b22021e349fb8d6288f711ec2aa869a8e4b05a4b29469b809a011c0248d6b093a39fa23dc04d008e0124bae8ecc8187046c2f7863d018617b4231956d02ca4b8c0a8863f009250340f685530c0e594424881690816151c23d8a1b11fe438c4bf447ba2be22bc42f80570e1a11ec4858981144242240e1894b07c225922a3c185031a3a0223dc5f70d2a0134025915f115e217c2b785a10b3611ec48385a3120507b626492c10a1e154a061c63d0d36030c2f785ed003e011c0368e090aa6133c0f68df9083a427430396511ac2054402380491aee012c6e0851d003a01ac97092e302da05a49fb81d51bca36743c687911b62060c3d887ff061a1fec2a394e108f7220c4b641ed808e01246bb804d1bfe030c6b081ad820a04e4a17411b930e030e4d1863d0c3e17bc381804d0096007c023806d08da12a422d841d0d36030c9128e091bfe37045fc8df9103620742a9847b07f610e41c188af09be06b49979361232610943de81ec818712a434d854308da019c026804b007a006402480c30e4a3a5c7658ec7006a11f421c8d07017a095433d8e81032e05f4737816d02363a8413b90711379046e106927902351c9625487ae8d37011c02487248c7b17bc4d185ed003e01b446689e50c7a27c431f841d0d331324b6a463f8bda118c308956d2ca205b4adb463d8c7a22ac3ae8773139213248c1815125c24b8c4ba88f307ba220a2f7c9a30bda18fc34d85ef119a24d434b863d11561d7492e909313924b8c479463d809a4da49b0919313d2256483489168bdf1a6c4d1863f0bda187c3c1875f0f0a1e5434b863d0aaa17bc34c850f13aa1ac47ab8051115a25c442697670dbe0d8c4aa45ef80d2019c2a985ee8c7b1e143af89a300d2019c3da85530c7a069c7ac47b58c7e17b434d878313461e5434b875f0c3e01a4024806b0d32143c4ea86b11eae)) (q (ReplayFast.packedGroup 6 0x32e487c45479aee151c75e4acf84e605d24efc0e7159d0c9619289df1b0206347334c1980d6246a5dbcbb7159d305e0bd81831e0130568d9816697b3084c10c8f0c976f03ac5db400b827e2f62002c005182a00d43b5877708fa53f4005928e979f2f3c5cf4c158eee5092609cc131fbe10e47f34c13888210f47ee4c1188763d4a607d58700592eee10c830717750bf617e816697f301045fc4c0d9bae060c6b74c0781de5e0a600cc011de206347344c039ba63bcc0c38ea49803062c0c38e9e97ff3c946e981811d492fee792817b1d491e563ca8df51e9206047624bf9807e35aa5fbc0e501b2382a5fac03119312d260748b4897e7050409f81391cf12fc66aa97bf1c152fbea6a80a9010e37f25e6cda51a3e021c5e64beda9fe02f24f1c9df13c606140c18d6886d70cbc1b54beb97d6416c21e904697d7110c21d9050845b089c116831c97d3553c7f84be797ce03840748d2c97cf343c0728f2097af2f5c6c980d91a1d2f965f28be917cd2f865f08d9c97d3039406f8ce697cf346406c8d9c97cb038407480db19e52f8e7758da5030e3a224bac6cb12e92f862a38f4097bf06046e84bdd843a2eea5edce0b03023b5a5ecc143027638625a4c0db1c152b3e9da93b31b9d287e5678a1f1ab529f65a490e4889b113453e4bd781c2036c6754bd587ea4f1a5e9c4570a352f462aa8fec979f2d8c2a08b8c979b347c71889d51d1129f607c8a7c979714fc44d4bc590d21a549db4bc38fba025403389048f7318b43dc4bbf9d663be40c38de097770504a18836e9773093491d82c0976f03746ce4b4984524d1a594c03f1ae92c2606e80e319cd04ae082812a960f10f4339406183560182202d2a7085a101426e4b05a9fe059a570c1811db92b6e0c08e1c959f06040c28e1a9553060c6be4aa7830206147614a7da9fe55423adc0450eb5297e09f811d21ea0172510c2b728b904c6a9e8130943f060c6af4a1d81ce01f250dc507026d28661ea96f8942f056c5654a13828250cc08e469d8c1e1a74851488d911a4e5c9fb44fd889213f4507c1490a3528365068c6f199a155466a4a0d99c205348da870b0bce177c38487550dee194a504c73d0ea92806137960293ff27fc7e482131ef527fe10a82191ee127ee8e8803a93ef27dc4fd821b041a3eaa4fdc9f71f3208447e649f7841e087410c8f9e93e33eb41068fce93df0c1c1868f7693d70d7405e480b9016097a4f3c21d2c7d2796223859693c739b477281811b0d277e4ef818b02fe06246b549df864a05f40bd8d7280130a3400444b193b612c40bd8d7a93b73ba42588da093af341424e8ce49327264c6e58ceb04ba36a24ead2930151274e0a0876c93a3374c24e8fe8918710fc339439f873e349c46149cf8952155c4298851109a44ccb7a86de939b14f499d49cb882a00b2252c1e3084612924e4c5ff046a1c0422f86231392217441f88a123ca197c99949c98cd21974886438f876e08e42ff9745071d033629e845d0199248e3a889228d0f2cf443a8b2480bf055c02f45638482158c30785f280cb1a1c03247ab84721eaa037c8a110be01bc9b549c78d5a5a3a4e0c5ff2ea91f8e11c83b72b69175e35d8732894b031c311918d2bc61f8c2eb84a48023011c00849bf8132027c16149b981f21134a1349b3a8765252258c17d09610bf601182fc936306dc10149ad823e3b9c0bd81811b1526ae7c78309201d269e88985e12a5526862bc9470933f267c4d089a70612398423c8e62934f404c23c900e93433e3c23c8f90933f340469e83091a492666024804b06a90bf601082fc833b0b941d9819c932f08e41cb46ef8dde15b62b6825704ba34ba2b6c56d1a491cde0638736932723246d6825919dd26462f185db2f45262e86181ba86671af41994989820e041473649859ce606046c642b5856a48d42f9472788ba14f4293471388ba1c9a291c5c90cbe1c4c29149838d2e0ed483e49819f023fd41848e4e92ff0f740ab912c92fb119c234802c92f70bbc0ea497982a254124bac6ad06ea1bfa4b9d4ad1b7125c611e83db07251f1e23387c69137156c44d871c92df015c345496980ee0dfa2c6c61d0b19259689f81fe92c718b412583e703fa4e1c8c88099058d257e8748953218d256e11582310645255e2fe946924c525569658b8e92a716acb58494f84ae0c1453c431b8636074a4a6c6d70daa456a4a5c0e100f9252630286270e9e193a4a3c10529a124f601780e3220124e60c581d88b370ed42cd4933898e13720add71d15660f5c55b41098212061c0ad4119809606bc483405990c21ccc39a884126f9003610d81188013083400687810192001c00480588b5b1b1c2d6869d0dfd218643088b1114614fc9ba4861927a24cc49c88b110c124f649c88b122922eb2430d15f0e6a21ac4304933927222c49c189330e6a187c5e2493391624e0c451853f126524e645893830e46457c5bc4933a2be1ccc39a865b0b8a1c5c5e2486195a2351c594422f8d8e16bc4388d47045e487240cc45f0c46222a10fc21f2c5d1f7604a80bc83eb07d42d9967e845f08bc11092008b7b26ac4d885bd0a1e26422dec99f0b7a269449c87dd128a20623eec93d130622e402b885910c241cc3ee8723136e1a5429f899723061324a24815f02c6259c8c98933137e249c36288ed115124f62a188189273) (q (ReplayFast.packedGroup 6 0x5e4c5998b1d03862e4a1aec35d0ca9124e9ec84310925367624b86370be5364e1ee8d929b3322bc42f81e783ce42226c9d46321224e0a14cc2f305320d62218c0f30861338e31395e490af338c22084391c050a660a783812992531c42b82989b173b64b1d8f069b1353a46c3c6410be527ae07c89ea989b313429f854316c1361609495cd21f9303e6118c250216303a6c1c43d088240f26c0c6072db223b26bece6b1b0a06047714d778bfe35da6bcc45708a6194a2cbc6250b66165a6bbc2391d1d35d66b98c85238135ce6b98183030237ba6b9cebf030a35e2616ced5030640b2104c20900e630b26b8c0e701c234ba6b6c4532afd35ae22b84530cad35a62278ca29ac30f643c14d5f96320d8c5734d5ba35655ba6aad04b20c23f026a9c2d705b2020a69cc2db05ba020a44dc5fd0a8612a444d4d3587ba2cf2291c71d0a461c6a692c53f1a4934b638186b92516464a693c37b0105349689a909b0e35348630c86b9220d34662fb8a96833b17ec0ce4a378c3e180411c946327aa46ac3319246854b14fc2ab40f181e248bc1524a33946e31e451942218c5e31241258221058d343e286851129fd34260bf9038855b417c82c85551ec10a8e15182ad0be5341e7ae8ed903023832675cceb1a0e06240c58d7e9a0f363c0c68e7499d737d476281871e0530066008cea942f056c1e9c3d3142d276e1fd8439084926161158279063112c6258898513b5341687483c921f12aa65548c6e9a035a447b04cff898e335a087c689021d17b601185ec99f757f479e4c1985d63062679c0e52f7112c60a884b080bf0f5c02f4cef8e0a59325e2c5f7178927ee1a089fa92ff14fc4bf448f8096123a193c215064d334e04d8cd2987f110c61f412b827204aa62ec4cb18b931263688c4893331bf4a98431b84520c6a48fc145236911464cc845091db1a2447640718c1e01c21e1c0e107850036075800c80a31a5c02846d38da6247a487c615121d30462218c1099d737346b681891b052aa665b817f18a9004e78f80131ada060c6c940ed899e152429a409181da02441ec8b3e94cf299c5538aa899d33c740a08e22879b0f349fd4cdb9cca336c80c4ce59fb63a941968fce8213023c0844ce39bf610f46fb4cdf8876440a66dc3091f2d3366026802d119a0ffc26e4cd78d524a8a666cccd20a6355c23b904097b32f6478582151e39334e15990da983330649564cd1828604ec7574ccf9a6a11e423e9002999b33346a784751aa5333623c847d207d0afe2ed85e3057d0d5ea5392ad06ad332eadf83f6999303a406d8e08998f0e8c1f94cc59ca239241828e36998704fc724497d92fa54aa660c97b03b532266448f5c996b3d84784817b1dbd32c634f86fe995f037c0758dd295c32b847af4cad856a44525efc0e301ca3fb25ebcbdf1e452c265848bd699570c1c5734bdf97be3a8a652c13f0276387a651c453092532867538f3e98f75bbc54d4c4f98f6313a64dc905268d32666ef81811d61325606d80e119ed31366268b6a894b0f7c2524bdb97b63d6a649cf371d120cbc78d4c7b98f638fc1828e329613039c5844bb7976e05d2141c61505052ede0b980bb079d277e4ef8bb699230cc4197900086573b1474d832b1d65322e6458e6f1b12063477f4c8b9922322c6bb4c918316061c75e4c8d952a0ee4576479189821e420d1c55503452fee5fd8f03030639d25fdc17f25352f8e03680690a3529969ec817294b705f46fa49e397c6278c6c781811ce90c5634586ff062a48724f1c17d02f635fa4d6c9e314ca296c29f8a5684eb2fec779419784ea26b40cb8ee6991706246f64c899e0e05ec76c4c87830606146b8431986324ab24abc53f12ad3216741818d1b3d2b865708e10801304f40044093812602f2640c465014531fe19a827692f725ec8724c7d91a2272c620497b92f60c7263dcc4f061a0c1c7b54c778e7a0c92004c32f00112ca60208b2898e758446394275935a39c2133c27504cd0e160a7838498eb0204a094c73a8020fba622c14f1889088611089b084ef1324aeb940d2dbd09a613482770be531c6863940298db0d341014c6ba9921ed4afc4c698bc24c0a62dc5db2d652fce4668c5a8017002c5f944498d2e2bc2219c4490865319e12092c898cb027406a4c6385ea1142630c2392995317e1ee91f298bb1aa4b9d4c5b8d525cec0164c598a7e2722582d5011609315e354942898a70ee45464c518c5e0b02627cf6d1f8a0c247204c4d8a7a2e52625cb0315f214fc57d4c4987d24e4a13dcadd07722a02135c27b04d5311e6d78b2e988b531c28d4c41805a23342044c3f888210f481d4c3ba41e2dea61cd76b21ea53ca567cacf02e530de57380c7156100fe0228043007e36fa61ad4cd044e09b4956868a9847008c6114c29806200d40178cfe97cf2f9c6144c33830606046f64c3188862fd2594c04516512fce5f98e17027a3892617c54902cd30b6104820513ed001623e80049857026415b80d497cf039c5f34c2997ce03ac0718d18984b0094b054a679b463a1c0c68f4694c3385c713818d1ab9296652c8ffd1d7a0cbc7da4a5994b23aac1958e9694b30cb41988fa693c729645338a60864b278c192448d8cee1232611c02702cd299e2a08a6694cb14f42a18a6498431b440394c1f8432083478b4c1d9e0a05ec76a4c1ba94e) (ReplayFast.packedGroup 6 0x3dae02b90ce9ecf015cae34f6580ae565a7b1c0572ae51ef602b87bc812b015c04a4f5f80ae4fe27aec0572a0d3d6e02b936c9ea7015ca1d4f5180ae4dc27a7c05726a51ed602b87b49e9b015ca414f4780ae510226dc05709b522a602b88a89e87015c87f450180ae14027a0c05721b13cee02b90e08be7015c2f94f278d5a07342c04f2180ae522278fc6291f453c6e20b81d49e330e7467d44ed8cda13b2786c1851d510ef65d88b25077a2cf2785c6030ca53c1e175835a9e0b2db497a8ba895b72b6c71740f1a316015c0784ee9a80a2ce2748c34d2db60fd2379ce910de63ba40c58da09d231bcc7a24e8380ae54541f94dd587a23752719c3b51c65356e3108d5a9d03092c7484d7b82a235ea29bce810a6d372e29f8dca939f029474148ed85ce596a1b5c13d06d5043e33e810e8803025c20046bf8a7a273a2bfc6290afd13b635f84ec85fb0bc4476411182220bf23d5c5ff0f550dae107836a9dff0514a29490381fe114c48141e5876e0792626d3ab02f12f3e6268bce8a6714cc0b34ef1966a2a541db8b9e9dd701b403384bc9dcf141c09a4ee592da24b41da89bc863709e418d4dff84d637fa771c26f28f9257e356804b12be241418f4edd935226d42d189ae9daf132496b46358c4e55d432a4331963212a458b432d8c6a5c2a195c32b065a0cc2769c32d1db53a1630190e8842b087410782151ecd0da610c82cf23c20da2735c7eb1cc31f441674a1994762864520434f87ea0fcc1a796da9be71c3486949f19d0a27c26eace61030a05fc6c74d7d8aa251142a94d6f9c3e06046b34c6598ca17ca64cc6031f0929be51a8a5106c628ea51fca3f0312060c7714a3f9cf205fc7354a3d947a1adc35e8a6e947b28f43588a3e90ef35f443b8d95030e39e243bc17d02f635ba1afc35f06b10d5643b969284030d54a5282009923326479a4aa79f7632447624a399baa3c9a518cdf3154e3d1a516c65728361952515c6550cae18942e14a298d4a13ba512ca2d147228c42388a3e870b31d41c24a23944a28ac51181c314513b3e108875a9c8f391cbc9433186623eb2766cec315c93b2e5d88af306c62c9268fcc951d06347a14dc621053535267c48fd704b23522716c5e3241512260da96548803122420042af87f610e41578424998738b40a18cc29c5b3cc40a08e2c9d9316dc92c4497a83a125c46e83ae9d7f2e747648aec9c8f1ac435e8b229c6b3b1c56f4213842608641068f62892b181c73b849489f72acc9b38ac680133f5c6f78fff1d7e00247db44ef80ae13ba278c4fb09e1388601880331c41262e5978b79077a2c6228ac98b0501144e28a8513010527be4f78e35060a391a477c24311dd3b261b18b1e9d8f2cec1b18b109d872da41b18b169abf357c5bc496980f225a2131c1bf0bf6098a760c2390e0e588215cd725057222242e496e49d7b2cb4a308b369d6f168420f965d1671356e1ed8d5b21691a767e190191c26002476f45bb8b76113c34e4eb195d62c741b18b929d4f17fc8bc4ea18c0e125a74dc5fd151934b62b08d2c9d330bac1914e978d1e1b6a316c62d03f2167a201c40301413a3e35496b08c1b1834747437b87b60dea26ac69709a93a3e20d8e8e9aaf3fbc6ab82591f213a46314922d00c93a3e3548f8486bf50e41af488585ca2212223c6250daa16c4ac884472ab53a2e2d081bd2aa525d6125942089233a2424846c38d860b9c43e49718c520b54af2437ba72a42444b8431592ea1bfc1bd8314801303740044e898bc217a43274e878d5a43946dac67f0dfd1ba66da86e91e893a1610782191f413a0e64a80d91b493a0647e85389cff08a40e94e7d97122cc41da8ae89af739f473781891af5158e2b18241296916e61158cc08b6f16e42db80829a1334247b043a1a86e0e8412881150059191691a86450c7255d273ec18b1cdd39de2f085e90ca539d607e90c89ce309346404db58dd236d2737cdf11e02061c7604e6da54e4374a6e4e518d96385a60bc2eb21c91bce379817f2e951bce78081851b191ba67288c171ce51a2e37986e90d1539a62f185eb0ca5399e500826f00465672730ceeb1b4a062c7a44e5d821a0d2409b4e5182fe05ec7604e4f81ee09a43ee4e49838e06ea720ca3514a60ed45204d65a072060c76f4adb95b635926b9cdf11d8206047a24c859ae632147a14e398d1e570a0ebc07903ad38de2fb86952e8138ce34b82e51d1d380e10e94069b6b3ba40c48e8480fb03a403e4d1d9b6a3a440c08f129a1b34347018d1c9c470414b7e4e1d8f16045a4e5c3db2385126630a8c6922ca1264123824313953866831952a80e71b2c039408b811a022c42e4e178d5a5192708c2f506b5380e2c28d16812703e40494d198bfe34626ffc5f3012a5c82080c0b7020137ee347936e9bf3178c1604df7a8de52dc3294b019602168c57f4de584925c321c7d08f0eba0e3a693c3f507e618a416a82412b56241c9ec95ea86fb0df469344b9897612e40414ddf80fe5802320c6370c813746121802c9b9f13242a985349b9b2d8c97a8b988c83190407c87dc9b9744d432c4dc588be490cb6e4dc395d60ee45494dc1a4c621044304dbf963a464c6a38b909b672e7c59a83b515d936c66d0818d1d09361e31b8d869b5b17842f486549b532c7c1de8b348b0728ec2c18a409b4f43e4b6990c69b3f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x371c0248d7f0836359c9fb878f0fda0dac17f83091cae36e20d2d3990255051e26f86fd2f8902262b5825e80870c3424d403b80863c9401d814701124fac60140899fe202240218f2500763a940b48e451a6204e408b878d0ef20e346e980ab2a965eec7f640898086022479241479fe2010c792814d28a6051c0218f25034a3fb47f9847904fa13d41c68dd313a24f721c6c04327d63c9213ecfed00863c940a390c908f2010c792807b01de0b146e9869f27ba10144e841479f9e09f47ea80431e4a053401d8ea51c8a0c1c4a39629028e1e341948ce51f421de41c68fed073e171c698439f814a33ccaa7839f1442374a1c6c04328a63c9213ec0431e4a00ec7528fcf027a010c792814d02de514c9f58e451a6202247f680ab1ba509d61839539128d069669880f52191010e13a8d3101c206947798bf100863fcca788ea52a3e391213ad3d91fe606947798e4529e23a946e980db17e2010ca8f41a58786010c61c8e44820f0bfc3c9837f065236da044c03b1d4a0414722403b9c8a00c40a28c9d180e04cc6e980892f065534a2980d701ea00ec7f68d311f9e05040838ef323ae3fc41a683492a9e27c43bb894d0ed5041e0a28c072f06514c7f68dd301ea34c4083877717d1041e7228c9d0112553401d8fcf02821e2c9f64089980e374c04485291fe502267ed814500923274044810b2e6e514c0b4816b1fe23f5408381a52d32049c8b08e412782024413e8c5b18d2158a0d2cfd51fe232748b08bcf07c212649e0410785e61ca41d38901283a2f3a044cfdb1de6062c0448a4105e60ea41d785e3028a0124a29816f2142125c7f888d7135902267ed8ef3031639140838145071a3f54a29816f1fda34c47f880891fe614745a340aba7de553a044cbdf011211e49ed80aa80870654021827517fe3fccaca8fed087e0264bda8bf11fe22f447f081a51a621eb423c880f096d3f86021819527b22ffa21fc43b087e3fa47f084f5254d0f0e07080db1a624f646e9404397e241848318ff31fb653c4a7384f90a523bcc0148021069a05f47d089f11ba6010c9ec80d12a1e34c40798fe91fda10ec1e184791fe1418e8308fdb276213e47f9506182fe3bcca788ff297e304fc72242179c1e37f4705843f042d2fbe5fb8bf117ee2fba82dc3c52cd121e61e2824510f2459c11380bb1ad2237c0bc505580fe46d2829c2fb02ba4a02400c28915ea2bb44008add229a22bc455881d211e28d41fb930b15ca58743b896d115bd20065768af50c420a2451a936107ca031c45788ab11621f2440e908f0f464c2c57296a115be0fd411e829f0ee24b8c0ee8151117a064c1cb8553023e0b848a742a788be24b42a0913915ea2bb451a82a702a24bd42938aef1082248c451930715e10a9e576974d103644e457a892d26162ac48298af112461d441538aef10022b7a829caed2e9a206c9858ab10a8212a4428855b0fbe493489c8af50bfa1a3c983910d113219b48b189cd2e722b7c0bf817b27224e1c1f58add27c615fa771c3f7117e0b0207bc0f71dc541466e3832f1afd3a4e2aa8bda9b7704947d3483b9ea6478a3e2d31708be20ec3e244899e2e36ec0c08e9288d70b54120870b1ece1d4443286270caa0ad462882030056008c24480bb08d541260a48f929d4f1c04753504787720682820cf53026d40fe26386a5112d3b06313949a9afb4a0483d908098c3128c40e95ec843f597410f47719afa527a28fc61b0ac2117c38385ff0472318476087711132147c38f503d8b564804a539552a0771c8c5b486a50c262a34b4183cb078e2b945968d931485332e66583aaa01b0f8c884932ea0070f741da85650b362264455908c8a4b14fc2925001a5923192364c6c90d3e3ff6263896e80fb21043b08837297a15642ab807d22f93fd62648e169fcf17fc38c4fdf92da26f41db88ea9fbb1aec89484c123353f5e7ae8380929b10ec21f8fe91fc2253426d4fd1a306057c9bb8dd1848e3742245c48b090a17ca7e6c6e925321bca7e2c68f29193efe59983b715253a6e2ff8e9a98ab5c8c59f4c3d987a31bc0bd8c549a1334247844f9f9f3e32d27ddd2cd16d132b61da8aea98e30a8c32a478987de0ec43c4860905aa3d9c6568c712db53ede4b88fb59ece48d48e44a37876628da7d5c3db157d3e9e35b937a9f4b0f9455c4fa3824a2c927cfd2891a011cde1f287369be70864976836c8577492c15d82b480af015c6f9463580ae18d2319c0570c650cb602b832c98cb015c63244f180ae13c218ac0570629393e02b8e4e8d17015c345464580ae1912728c0571ca1379602b8de49f33015cb86426980ae09a26c3c0571b0d385e02b8e168dcb015c3724dff80ae37fa320c0570c81124e02b8492981f015c60742a380ae0a8a6c4c0571b1127ae02b89ea9b3b015c6ce435d80ae0d727c9c0572a4132b602b8cac84cf015c1334c6b80ae31aa135c05704d5318e02b8c629787015c5e149c780ae271a098c057026127ee02b89fa9773015c5dc42b580ae0ad24d9c057136500ee02b803a8fbb015c3ee446f80ae11ba1f0c05707c1114602b84509f23015cb84426580ae0992218c05708610cf602b833c912f015c44b412780ae049a7c4c0572ead24a602b89289f03015cb114f7980ae58227bac0572bb13dce02b90d09ee3015cac34f6f80ae59da7b6c0572ce9) (ReplayFast.packedGroup 6 0x28940048a590aaa3ca20a3ceeb018504ce65f94af07e6464450b8c65064a29bc7948ef51d52375c09d879c82573ae40bd8f3c820f2cd4ae28ba0815f4ba49ce86cf1ea5022641d84ff25f5016e3a7911280871aa40168417193100d608592e88067359c33d805b006637ac024803513c61e541ce896c806b19ec6d280350086325201ac0491afe04ec01a8329190500d601880351bc20134702804b1b8e01246bf806900d60dfc1c382ff09361e3476786fd1c29016e1c580331bd600d46f080491afe01a4033806b00da302c0218cf700b605ac6b38da5139e02246808795160a14bc057895106860cec70b8f89071102be194812507de0fcc3928994811304e408290f1222e041c3d3405b8cf6363c0218cf7006a37840248d7f00d201ac6d289cf13c604ec4a5819b06521ea41bf877505fe0c12021c0331bd600d46f0804d1c0a012c6e380491afe01a4033801d00d601b4099816d063605bc6b38d8f13c636e46d28e0f006204e4105804317da11b40d68dfd089a382c5a4812a80870f24139837f00760ca450e4033809a38140258dc7009235fc00f806d006636940578d6700860bfc24d878d100e02240a383b70ff636e447581d10176107402d8dfc828f00cc6d280af1ace01246bf804305fe126c3c787fd02d20134702806900ce01ac03683bb04aa2fb423681ad1bfa11344b6927f12ea38b2044c0430d4e26f202dc1ab042d010e0578d670096371c0248d7f028e1fec6dc8e5700d600740e9826f007608342b58139020a0134702811701121e346fe88292b26010c70a805b0b0a16a20a3cd67006a378400e82551cfe36e4186892c815f33dc01a8de1009a38140258dc7009235fc034801d1ace068c6dc8147015e564c70a8585128216744d740af809235fc0258dc71ace068c6dc801d003e01ac0368c0b05fe126c3c68779038a075420e825508da02bc5fb80e3090a00ec31c8264838b359c0248d7f05fe126c3c688290096371c0d18db9009a38142b585791c2a08442c2843d0b51051e0248d7f0096371c67b81a31b7200cc6d2804d1c0a00740358dfd08720fec0a382ff0d5a126c0e2878d04aa096c40381d5007615ac20784772d62192c7054147809235fc0258dc7034636e40a38e56838b37f40248d7f19ee126c3c6877917de06ae0268e05009235fc09c81052f7650ba0d1c25d0ff5051e6fe80491afe04e4082804d1c0a15ac044c80b022d00ce1d8819502f202240198db91cae01ac00e81d30096371c137803b041a039c6b380491afe013470280431bfa10e43394043809a38140248d7f0af22c1c70a4033809235fc09d804d1c0a012c6e3806900d600cc10581471bfa068c6b387fb008609543c6844d0af6382a0d1c04b1b8e01246bf8cf704ba1fec6b341478096371c10580491afe04ec0268e05026610e40a38cf7192a09748a2847d1c1d051e6b3804b1b8e01246bf804d1c0a01a4033806b00da1fec12a8bed08da06b2044c04d1c0a012c6e380491afe01a4033806b00da359c0448c9501ce2d2401d81a31b721fec12a844d028e2fb20d1c04d1c0a01246bf8069003201ac1378a01089a051e23681ad1bf9022617f80491afe359c24d878d100e1de43ba8031027606541d880351bc20134702804b1b8e00740998ecf1c2a051c6dc831703461d9c106803b035637f4044804b1b8e083401d801d00d607549d5825519ee192c5f741ab8af231320d1c04d1c0a01a40358c0b087237f42bc93f509b5051e17f80491afe359c24d878d0f6200c409d804d1c0a012c6e3806900d604cc10581ab275a07142bd910119ee15ac70584392b1637f2095c43b034500d602580491afe414401a812b034a359a095c03500960124828801d00d60bfca568db91cae074c09582791bd642e40a3412b80d60bfc00e94ad1b72074c01a804b009241446e3820f1afe04f40268e05026633dc0178d6702560c1c3cc8deb04da00ec071893d0eb610e470a95931bf9051e77289512ece265201acd6700d2137c0a380491afe013470297c50db2012c828803512ba129c45b827d05fe1384271813d06c200740358c05181204cc184830706160c0c6dc8deb10fa395c0e988530b5a09b413c855d12c200ec64a842123d1051e01a836d0f1a01246bf93f71acd00d60a3827d05fe137c1b0801d17c61b643658cb1006a37f4ac98972828f137c034814684fb09f40248d7f06d60db43c6830486db01347028e0b0876012c0249051116e35fc6e3820f027a04cc880895d095a25621b5c04b009235fc26f8dc700d25f1436c836b0fce1dd4182c49b1acd09f626f806904fa051e0a397c484fb137c034806d1c16146c0268e050092012c1b08d7f1b8e083c09e86d90d960dac1ad87eb05d622d418240359c1601240258d7f009a38146e3820f027a00d413e836b0fd60c162bd867b1b4909f601a804d1c0a382c21d80491afe0d84025835b05d641446e3820f027a006400f813304fa0c146dc910318322fdc657826f19ed09f60268e0507f600d421d86890cee012c6e3820f009235fc09e806b181604cc6f594ad1b721dec61a89850ad632bc67b876708ee4a5a0a3c04906c2012c365835b0cee1bfc0338863009a38140248d7f00d2137cbe286d90096371c23681471bc204f4107905104fa37f421c83fb081a20243f6836c84fb01a4be286d90096)) (q (ReplayFast.packedGroup 6 0x149c32f8665030e236446d85850db50dae034806700d601b45038a0b1406161c34796e685271c44023803300d2019c024806b00da14fc30589dd018e24748a19455045f2c144f140cb80d201b428d80c300ce01b425e80cb008e00cc061862710ca51841e889d913f217dc117853f13e651248c18f6b119e25dc0a88233018e38cc4418919126e589c47a422fa8c227e42fb862b13fa276430d85610e02011c019804d00963f048258d55045e127c32588a110ba08cc1498c511231032e06180cb094e155c428875d09be01a4be2862b00ce01b425e822fa8c20daa065c4df008e00cc061806900ce01b429f85432f8a12f4bb080cb0a9a21941e886270d8a030c25394491ed6460c454896d0466054417083970fee1d842ae8181118d032e43283d128c2189c34f86c50e2218ac06184a7009a0124768836d289213247b59183115225b4119815105c20e5c3fb91ab0ec222942ae80cb045e21a44d440cb808e00cc0618069009201ac17f84dd1c3e3294ac5811d0196342a1b6ca070846277219dc6d107d20cea001c00313223dba185c04b00920c2a061c0c3131e01a403388c7034e011c0268f55006601245ed8181093a3b421b5c04d2596412c4fc8a051429085e33284c10e66449c5af40c3842e030a19dc2f32215085e19d821700d2152403687510a35085e19d82170e7a231c4ce89a300d2019c0d38047009214fc6424217842e26f2163c04b008e18a41634343808e0124648433baec2030a18cc3dd22bd085e10b831886371b1c3dc43198e9e271210bc72d0185007e309801d003e01b41e596a7042e12349e543178d960c2e1ba8f068613011c024832513c612c43a88a08860b1a2cb9f4303a47a1c72174c1652a090b362d59614856b1ab4482896e848f18542f9824711dd0a9e5748b1b06c62e1a14acc752a6503b60768db284fb189c7b541af8c425d1a076c0ed052a08bc4de93c1076206bc5b580bb059903b614a822f137a4f0430483b10e1a09f407682411f6a18a4ad582d504fe0ad405b89b92db65b2c60d40ed852a0ec49e0822f137a0a9c13e8ddf28a62dac7208b7b0e0e2b24925823d07b2188c063930b296620745d388af05d2248c07682f99bbe5f12174cac90c463904bc683f52e8e452445e83251cfa2eb428396d2835f3904153822f15e60b949e083b1035e2dea14ac22f27820a9c9718b6b16f612a414a86270c120ec43868e4105d22b24800823d018e4c2c1ec8e091bda208439e8763263a338a174c6270c1209044b895ab05aa1d449ec827f2db64d545048118835f26f4386815102be0ba45648f67035e1d7a174d30b07b2206c84791c2852b3904117978d27824b8c5bd830307620be422d8d35052a030c1748ac90aa625c42878754860712a417cc22f16d50ba6693902c854f08bc59e427d88c6185405d92e304fa2352117c2a7125e17f41749679045e0ed431393c10c121c045978db30952150c17c86272782182477283b11c820c0cad582d5035e4f648e3827f120e314439e969b21f10c0e597870d156e40040638e071c1a377c02b81a285f32cbc22d8ee5278208cc2f8824111aa2adc93986231b66390498580c710362ff41c142a785d259e431393c11dca0a9a174c22f076a1a5c9e08255165e0ba449781d91b650a5630f80c718c107662fe861f0e02150c92e88a11132228c40b881d20e61d84855922522be4b4c39781d9052a198cb5a42e99dca4f041d880bb25c60b3613e82a68553090416a95ab27b2471a0d7c2432b5618a49ec860905aa5b6c0d7827e84fb18e462d422f9b6609f457a86272782039c575892d045e2b94153cfd11ed508be5738af327820ec42fe845b0952150c1178af1260e228440b881d09020294ad58ab126163902117cae704fa2bd40738aeb0e1a2bcc3808adf125a4f044918aef1c821a7c1178ab1047a0b32117c75110ca189c30483b12b5622744b8822f016e1e2213ecae701ce2bac3868af327820ec4396861f1b6620045588f731ece56ac4978459014a17f425485430902204c40b907311421cbc32d925c84f31b34316974307dd039e5738e4115be2bcc9e083b108be09e41538ae51b6659a429f9199156220fc42187c9103a1e948d580e684f3390422f84c115be249c49593c104aa0ec40ab949d107e210c3e4881d0f4a0a9c5729669156208f41ec8623018e1f1441592ff269e4cf209dc54d2af5039e0ab823d07b220ac31192ff018e4c5c99e935910ea039c21d829f03260ba4106813b124e0aa2139c15110a909965f08c330a8d09761ba889284b30ec43d940b588ca00846e880b51b39085eadb85950839083e5d28aef06c62c82105cf4914b63c0a0e2d1bd139906b65998d93152506ae00481470aa1068e0ba952902ed051e3529692826740045dc80d08013131c35287092306541429c854908d2051c5148933066a53dc00482fb05f22fca004c9a7098e14e4233870908d21a948c195050a92051c4948e191452241465f8933066a53dc28884f509f217a428785f10a3a137c30983f32da600240b793eb28aa069c8da954d16520b0c06b83191362285c0998c8b1802084c0cd8ebf1abe3954255898913a5066e77a8ea9030e375a099c3f314de288c6998f7704b23f1a004c3f3197e1c841d8870902e604cc1e686412c06009c19282c312ca292c5378a3d1432) (ReplayFast.packedGroup 6 0x148c3a781108a47148c59e44cf899e14ec00145238a4604443a88b3a8a47148c59a4537ad4a3d7c0ba41118a6e044431792650357143c2a641118222504459e41118e2214dc08881ab16ae2d142978b5282232cf4088924f03572d2c5aa811109be2e742c98b390a9a4af2088c1110a72458459e4111966249843928539113a2cf41e581ab022240fa29ccb310e4a2cd459995bb165d14de29b8147167914de59a8b2f0a46150c2fe8b3b0d3e12a426484dd08162052297c68f2541148e34792a1165d144e04f91828a0f31d414a87b5221d140629f852283df07bc72444f594a20f7459d44e38ce2558210dc2432bfd02c601280210162086a270c09123de295225cc6d71c2d12de81d8b6c893f5a0433683dd263d11ae432860907de48e42e085af08d507ce31285b303e64caa071cd711e46038c68d449d8a1e04c60a4813088e30ecc238449b80a23d3a15cc53f0d1e0ae215ac55f0bee546a024c0491485000e00182b4848f000c12340b5800602d224cc00310f1010e0018042892f000c7e8448580063742240c003120511ee0018ec888ef000c28943a180060e8222ac0030b6d1136001853686fb000c1be443f800612e2210c003181d10760018d528823000c6c0440f800634e2206c00312f9101e0018c9a87f7000c63143cd800631021e1c00317e50efe0018c7c8777000c1df4065800601921cfc003114d0e36001847a802b000c00a43898006200a1c3c0030c790dfe001841086db000c2df436b80061f1a1aec00312510d4e00189248687000c491433b80061e7a142c00305090cce001891a863f000c48b431b80062452185c00312210c26001890685fb000c482428780060a1a163c00312010a4e0018352845f000c47f421b800623ea0adc00311f104f600188f68197000c17e40c38006101a041c00311c501b600188de80d7000c46e40698006235a033c00311a5014600188d0809b000c466402d800600b2025c00301050126525930714fe227a023c003008e012439e87390f7a23f42a6800307822252024c2ed0e16012c7ad8ec10092011a025c0470d9e3b04024c75118ea5e54449404787820bb43858049008e1b3c7ad40498006189c9b982ed0d5a181c38586510caa1154024804b28e61b3c473889711e214042f9835d091613447b8840718d23c9c026895f063e167c873404d84624bcc0bc404b8c4e01241769373052a4392024c00305da1ab438586c52af61ef427788f30a99011e00180470d8a55ec3de88f30275011e001862705da49dc9b9890f2c0a57cc872403d831a39ca00dc6270be500660de85728007006400d80030e5a030c03480470092514c46384b1006706ac2a9401da15e1cba00cc9bd003a00f40198019134624b44d7895105c6000c35c86190d2e006c06184a70096261c3978d2d116212fc3b0909d054a2672025c9510006452c1f188c68067006449680330006006c4b682f3270e4a0448988c72b8223aa019c01d007a0064001892d0066186435c8051118d00f602687cc8067400c46c401f8d62569200ec0c30036000c396801c8033000c00d872d01860064065801d8eaa231c03480470092514c4f14019803e006400e800307a20b1c0ad401d803a185c00c801f0006030c4d189bd12da25443d586bd11d64494455875d0c720f2401e401d8032007c00189a3137a25b44a881c3136a019c4d7801d22920f24455875d006600f6a2c916513521dcc4c34033800625444b681c3136a019c00e89af0e5a030c32682d512a2012c1f8930d122500664a8801f00061cb400c824107e2056c12a85eb009600f402380490d7a22e4489896d0c4245341738033115e22b403387c9234e1f844d786c103c6163421e911f1b7a3a5419980dd043604f48e24067809a012c998403380d2012c024806b0eaa0e1c55340198032254400f8003003b3f7c475896d1f6626ba00cc019003a007c1298003063625444b681c31369007e00d927f0be254ac00d927f04960bb494089a3137a23ac489899d18b2263a00dc01b02a2000c4d1867b003e26f429f8543133a231c4c3816512da0f7484283b125de3f7a00fc00302a2007c309892d11d600cc853896c8067013417283b3047242a41ca8913235622cc8c991b9135e41a44a8401b918e01a403381a700061cb406184a7009a011c024801b02ca32141f983d107ea41a44d189af215e452200dc01b00061cb42a8401b808e0124463867b1a0d000e4e2803300061d443a780c300d2019c00d8019034e5f14bb08c2f0612231a001c03300d201ac19d80030ea20e1c44940038e9e26f4061864d00ce01b400191670979000e061806700da12f40618647067608bc0ca8951118e0cec035806906fe1d443a780030c5626d4184816505260d8c1a192591db908be0618003094e5124149822f11d617fc4d18bcb13390a4e49f893b126a243462c88e0845f0ee4475400387d6000a065c6cb061500ce4e28033028e26f2019c047006601a4033804900d601b406582930f5e1b3c4f092031496031c49083eb034e08ba149c62b019628440238033009a01244fa89e108463b4452580c7024a248444e895c819718ac02380330186129c033804d0096012403680cb0f5e1b3c28784bd05263f0476d904b0aae214c428884d22661d74965836b06da27a44f685870b0a3a5a1b6c49f23ca))) (q (q (ReplayFast.packedGroup 6 0x5447b88a4d0bee16247198a4f146a1b34033c6ad019625ba024c0091496016c5298a4500922194528852f2892290a024c4c92556132401980090e821ef451a83e91476016c52984630a6201240338a51073222a2019c00900b6294c522957b281a2944521852f149500760199504801307b4529860520e20ec400e86a514aa294435884c90e1a29147ab88ab211e10540048151067629042c1837b07c21b5c2b48a2f146a3d7c31482e5063e18b402b4415882a290c0f68a5314962954522861f003a29447ab88af103a520420f84a90992291c2a9946d2bae46cc29a8a4f052617a419d95a30b0510560f68a530d4a0074264870d281a460ca2496d502c6160c20a835d0aa507b600e81ed1486294452a940d148a3d5c455875d0d1e1ac4456884d2dce293443487110e1a154ca24858307c203b20f6c01d14a2295452285e5149500763918a53148a29540f68a430c3e292c254801c8c731cac522462d84660e52315d1e51489189611c823d144e3db45174617913e22b495a460b8e7a55b4a9f42c3849a2ee47b282c28bdf0bd4b5645db8bb637e2186cf831ef60c347fb45d59c8638f41468d628b8f0914b5445bf979e417a2ddc441000916de01a81788923181c22784570921006e385801a81cb039466f41b982be05940dc80568b67099423c859399e2340c0c08d128b1b0c6484897128acf189c2c94563913e213445186b5109201f228ad199237a4d32281c239076e055c85e8525072a210433088a30e3d133e0ab938f093f42f444c91630a4911ce02c88ab211e2184420849e88df1aec26092b311321c742e285c9252110de1e793c1004d108e26f854d2af629242118a710a7e11ba211ca4909be1534abd861f084610dc3e6841f1fb9108e30f84231fb911be3378841114611bc21b87cd254e47e4aef8a6888df14fc3378841114620fc40e8dcb1b5e2974aef946114d110de5368a631b9629aa07dc07b00f203f407d8a2a88331d4444e44118d5a3d7460b43a188b61c1c11e930b0c4621ba1bfc0f906fd0e6e33b8db487171c1c36143898e1a133a1a2d6270ac50cae1c591de82730e6c09c430f8c6e3622182c2f108210aae4e38c3481c31aa407042978d260c3a123c691228d02c61e480b0844f1a0412340af8e1602ba111c6071d0107be12181ee80b7181402d422184861452100c3eb044107ae6ba832482730e941d041358d062f0a086c97b0b6a3a1a084c5170a32012a082c1610059040ea5385bb21f103a694a95690401038620c84552d61036e81a8ed3202d03261958aa6815700d41d482fb25d1023e4f78980808b04bc09a84d3021a225a014c6e52991009e81480452046009c75d8e53020a04e404780c9005252840b48deb1a8a02ac81340298192023c013802924e63282014c04520463cfc07480271d7600a472940c9808a408c0138ebb1ca63bf406d8f3f01d2032206dcefd011e036c0138ebb1ca6041409c81170f0e1e6c44684df1dfa05dc6478deb2a22042206dc0271d76061c9cd8dea811f011481180271d76394c08281390082036c0a680e102063bf40c381891bd640748da8473056e00ec7fd8fb113e203ac197876d022e284c21b808f0f19040e06d81691a8a409c0138ebb1ca6041409c8045204602ac2d940e181b60a240138ebb1ca6041409c81170f0e1df407081691a8a1f4c2d940e1804e3aec72981050272045c3c3877d01b60a2402290231dfa03849f58dea81c3037ca6c40db808a408c0138ebb1ca6041409c8f3f01d2036c650951c81b7009c75d8e531e7e03a414481050272045ca8e878d03061f4480e82ab056e00ec7d8820d059d03260bd8c38811f0bfc0138ebb1ca604e401880411ff61fc4113803b01d6086488095470886407c1c4902a808b0114a2a8174808b51547298f3f01b656540138ca11d7600a608281392a39009e8148cb301c2051428180271ff6539c2948e530052040c086814127fa4084022808f204610ec06497a10b8e3512064cffb043208747ea83872055023e27c97c50b1a3d1c658402781c2051465980271f620324047901c819355344fd402788de1ab433b86710a060d1411185ef1dce0c140139104811f023c1948528811f16dc6f594f11dfa062c047829701c2175406487810f6e32cc23785671a8a16fc81581eb20421bd427e45d581ba4f147ea45bf84620a1a2b3c29703161ab449c87d304aa1e043db85671f0e526473f8577035240ac108943e8b6f0384ab393d902ed0386a78817481b7038406d8d4527b237aa2d9d5671bd515d62ba8f388b5b053c1be851a89ff13fc7ad4227844e01b22d4c02b1e350e2622783872b262684115802b03620e2414194ea8b3b292c524853f14a5165650f8e268a172e841f283dd07c62b0459a9387163d10be263850b0a1a10ba2c9d2770c0e0192169c2d50c1218a4432875110e20fb44b8923905a65b2a276c61f09450176bc0958900b900762a1801d0cb64a82252c4a5024a108c276458d89fe1b2cbe2458781d2155422189e7247d135e26b802c8af70f7451b457987b2117c0ab97290cd21974331866b0ba915ce1ee87aa8ac702ecb7090f908cb0b5412096ae88c33e44230824b270e18a41f3846502ba5aac016455d876205da2a3c6a52d2600ca29cc25102c20eaa19fc69f067e419c17a82f7077d148e2da8f0a8223) (ReplayFast.packedGroup 6 0x2dca083d0a70f660ec40a380431496041c5c64043828e010a0acc4911cf236540c68f288087429c309804314aa010c3848a9d02b22cfc11c82e507661a940d68b97099200740a8816302be0e5426e87f50816217c40e90891752335c1e18b6d05ea15a44b78b8b0daa2ebc6d78b7c835b1a9454e83b305ca1c1c11c81590d260bfc384934d0fea1fcc3fb885f1082171c4e68b8b16da131c2b4860d1752422420596d4810b1a8c81e40438012184c3d983b100860b946c983dd2b8a2a4c9c188ab211e0e440a8801c808700243228363214e184c1b0869305fe1c245888a830c821a940218b37037e02145989725048e168459c94050daa07d4b3f955b01220fd40ed81fb1f163d0c2a7854702c63362042c6a5098e36647ab8b2e8087002432290a70c261a94541864112ce25ac1b18b1106ce0d9435887030d260bfc384863d115e22ac40b881d2266192c0d684b7098e1b5c2b496e712de40f464c8b2d05ee2ce4205853d08ba486c30080430ac2186442e847f090613142618085046e12bc3ab44b796625c9493185a124b212da325c6a50e12132400e96e702c6057c59683c309ba0bd42b484db16621b546238b388c8b002430990a70c8a221c839938307ba190454146458d621aaa320c6b1111e221c42f907326d24d949c1919316222adc59c863d280a579cb83463da706464c1ee84e12c922ce2302c5a10b461812278c70509e1163e03b80f90b1d18ee0a484f90b1d11d682f905908ea410a31cc3dd001118c63148c708c5b4bec3658f928587191492582c32a7518ae6678d3b200909c6138947703f2242a312c3c716751816a028b908b23105c149458fa6fe05ca225c84d0fb643ecaf88296844b08c4a99402b8cae112c2c88225282e28b4015858e8bb717bc7a18451049a00b22e9c3dd02ae22122e3c6b509825864b9545b78d6a1a4c17287908b4f08d411e8a828b4b5cac85697468b3b16dc0bb41c79aca3d82080c27f0202071c02540398e361c7432f86610b9600e41ca45838dae3e0227fc111156d0e2636795d7071113c617383d50982174cb9584c12d8500f66bd8e6f007a3632127c3c1049d13be3179120897328fc77a95fb1e51124660681811e1912066ee817d1e6511ee77b8ddd030e3aba238cc8f02f1115631486532b223a142ed442399923d6406f8da08837053c37e8bd2882b13cc25c437b800e4fc219fcc1d1daa30b40c08aa51c110b0e31482c282e318c431d85f281ef03dc6b5817105da04e471690ef0cae1ab438790e512b6053c02594fb06e105c609c80f705da232c32b40f785da4d1c19f83ad049603dc0b8437192de3d743759532867f0bb4872814f268e04e40b0817904de03dcb01849108390b4e7d18b88855748d40798f7501a5093e176973c84531d543ca413985da1ab438790e5268e053c2408229002204e493686eb0dfa1bec4b7976d091e43bc1d688bf05820fdc932874309de153209cc45305da43940a793470452012c07c80fd00221204356870f29f6146c4b784df09de13fc27885c7055617c4128824f05a604e4016815d264d0b4e2d4840885570bb4872934704520bfc87790f71a0239942d28ede84170a347e141ed81fe51f20cec37106e6012a04acdd50415020604a8e7080b7181c20d925919ae3c9c32396d90099002652580091492016c52a808114a616745228dcb0aa2291c287915481c305441e8912c8103016c52a80810e46294435895b70c265c041e38a27146a29042c1869308e228bc5228f57115e22b442f884d0db6168492c9405149a59bc52740818012292402d8a55148614f4a0887530c72294202dc1470012292452980e1149a0d0c528805b148e02042d082b880b70384526805b14a600245248511148a56ec52184bb08f5038602d84a7001216745298a49247a577a02dca530012292402d8a4d0bee1a540708a4725722912070c0091492294c02d8a4d2bbe22648b185f701c216842ce850f14a23f14332862a80b703842d080090b3a294c02d8a49068616ac5288a4f05721acc5238fc50a2217f42ff84551486289c05c840f00e10386313870b00b6038452384c70a221b3c0ce8a4d0d52180c92c857d0ca60aac20797af1211067652980e1148e143c528868f0012167452488c5118217dcaef889f114621343b08a45221a15642ab86650cea12ac7e285a7262103865298009010229442118a448103002452482b9249e290c92c8a4d2bbe168c44f8a4f10665cbcb2e405b8012292403d807f0a1a114c22b851701c2291c5258a51149a016c94e8949149e294c2d182b880b7145c528807f00f60384526869114960024524850d148e598c227845708a6020446288c114aa153c32c8a530c265c045138a35188a076c0df92231efa3e3c7ca8f130a7a050c2c34049881e5792019c4c7112d002600484c9006615240248a4103da1a7c362834310ca1d4452683d100b654ac8c1835306d60fbc51a82d3033a289a02dc00903da00cc02d831f1485016e019853102a2002402d8a5303da0d0c52686950bee157c36288a905c221941e880491482292c3808627148a1c3422d854303ca289c3048f6700ae28bc11986232236470a18fc1630d8a22a42a486270c0e032c19f81b883db01245208009006615245238a4b00b6294c3138a4509921c34528852f1486460c95286070c4a)) (q (ReplayFast.packedGroup 6 0x2e1c347861d1522009c55e927707623f9c44f87db109a0f041538ae910b61b7414b8e8b1705009e2f586cf0c3a2a443628b870d1e1b345c286d1163619c401383b11fce228444f91a72b962e0c301844b07822ba2013c6cf0d8a18742f58a910da21b5401383b915d2093e12780f68dab1b443678b1b0d9a2e140f182890cfe1ce439d83a72dd200241ef8fb88c3b1b3c3668b850da22c6c33f82450c3a2af40f18609078a4b543a0873b21be3f0a30ec67f07d64de22f5c6cf028d12962f185e10bbe5014196916e81f31c3431486091ece090416a89711f6e119c2349235058203e41f981f709ad103614982f708190eae0f1861d0949067e29f84c123ca20f441982b92776067c75b42fb9d6a57d41d583a90bd6094417d82f30da51b1e7848edf030e384a361c62d004d1b0649785c684f709ec2c64683858e03b2281c53f0a0518de30390e5002a1a0c18280b30c6e05de7b8817688af115c0a7804a8d672acc58c8b1d13922a02355c6e900111a9e2f185eb1c9e39a2352c3f31f220fda095c12b1df5135e38684d7000514b6192816d1bc50e26296836a803b00741c442d3803a0b4a2dfc01d0b7d1a8e00e978c81db007407640e7803a039a34cc01d1d951a2e00e8d348d0f0074778432b803a0caa340c01d18f519ee00e93c08cf300745e74675803a30ea339c01d154519ae00e8bb68cd300746254663803a1a1a32dc01d1411192e00e8b428c8b00745684641803a48aa31ec01d23b918b600e87548c4b00745d34613803a26da308c01d1535171e00e8b6a8b6300744dd458d803a2c922bdc01d15ad15a600e8ac88a8f00745694515803a2d32282c01d16a1113600e8ae2888f00745ab43cf803a2c3a1d6c01d17590dfe00e8b3c86e700745bd435f803a2d6a1a7c01d17690d1e00e8bbc867b00741e7426f803a2c32135c01d15e508a600e8b0283a3007453b41c9803a2aba0cec01d178d043e17a830880d301a475a844d075e119c23482fb005903ee9ec8cfa816f1c347cc8f67017902c600e81d109ea182405883c9016e154c60b8755021e03ec864410f803a1d54314810f07ea138481c410f803a1d5407b40b78792072430482eb016e1c3c12292d5075a3d040618410816f0f2405b8c1681f319e415d834e816f007405b80b109ea1d541e481c90c120bfc1948373021e0fd427080f91cb632f41a38ec5033a57949e28f63045258a20cecec51cb639d47a496290f2a56545fd410fab5648e41bf897081f30bac35683f509c250e41af8cbd021e0cf205bc01d016213d43aa83c90c121b5460b8373016e103c2d889e50c9d02de00e8c1706e61b5427a87550c121ab417f83290caa111c73a819d01f203cc2a995ab19c20fd42708f931d8a1e54b148e5a81630f243da962b0c4e1c2c0e487c3016209bc05b826b0a0a48bc2b740b182f2072430491b501620132282c6270e1618246ff80c3034513d61ba83c9182d12de00e8b9e892300745ca4489803a2ec2241c2f52c6107be17a81ee810f021c06c85050151101eaeb84c90d5a101c19a81cd04ed11ce43f92730dd10c361868cc4842308741088488886f117c99488a111325d44753436d8d6a01f2041c6cb0a320db404143cb803a31545da43c7803a10da1dec01d0779051e00e8b88825f07dc708408594ca12c203ac34d025d00760a38085003a429c35287b307962b7c03a8009003a31e4ae28473076214f4acd8ae48677529ca38920080eb01d400e8aea810b5c040424147ae02051c241425989fe2d02041ccb10a2e020a042c01d15d901d60a3833b0c2601d400e80852e022b9c572848315be29e4300823904b25a1203ad5b724660074b0d80850012118c3098a7906762b7c03a8af107620f1c3a78482878f1cb49c1956d11560544847971280eb0cec2318611001200743a680752ada0ec40a88613079629e45738adf0b1a120a1c8c1510ee102161e3808509220e421e3c3c72e0212da248c4910aa6049c64f4391803a0e4225bc3d1003a0cec8d28391872228ca248d07f23660f1c2f4849107a2327c3a78748892313241e88491096e0f1c27044b7adee4192248d60d078e002400e83cb07230e44241c01d15e911fe0a4862c876719fc37590e486df39ac1b7439582de065a1c8c3dd15bd0e263aa86cf2d150d9e2a4838886cb2eac1a18ba286ab3e2417b82f508190c668d588b306322dca11bcbaf19de2df20fac2e507ba0e4200ec723028e0072042c3d106a90076309801d05fe08dc5d5836716461b540428ba5003a2c8c0048bab1766184c54c81f505ca0ecc1ee8d5b2d7a58dc56341f5803a07d41b28b3a86cf002400e8bb30c262a641f1886b1156423cb5f90a7167508de00e8bb303ea184c54c823706cb0cec2a8423780122cec27a8f8d2d7d07d6309801d1532002411b833b167607d4bb28b6916f215ec5d9874f257d07d611b8699003a2e1c11b9505081600745bc8613153208dc19d8b3b04720ecc1728151072a1fd48d5885f116642245d29251248207d211bc009003a2e4c11b87b3003a184c54c83b10c4a0b9411c851508be2de211bc009003a2e7429e8b690c2256dc8db83b10c4a57140fac74f1765079e2d085a31dd106b642581e6820f3eac59940438dae3ff200ec0431496051c3d983b1020e007419d815117422cd435882e507ba0e448d588b30ffe) (q (ReplayFast.packedGroup 6 0x365c73d4093ae06195cb5b8092830338845ec8bf90016277c16891c50f9e1fa4190843b1c5606041938f1086433cb478783211c51062e81c818b1c2510ae26495052a56373c27b836a86c712ec687435d8da21b2c31642a7892e3daa107c1fd094a41a4a02863f0856192433b8bb906b9039e5378ebf0d3211246af80e725423b32073c2a70d3211240738683254a51248c1820f1c6a05442fb8869113242cc7d784fb0c5e3dac1198e332ba22b72073cd5f1d62117c1b186990a7e112407392551c690d8e34c84491abe3ac430382a70c4e14fc24c836300ca4e142b381510762494cb9c436386c63ac2153c5e52f2629bc75f862d0d32112415386591d621c1c62f86f48bcb5e4c75f86990892357c3948ecd0bca076457883b90e491ca66af979314de3afc31686990c0e1ca4758870d288e511423183c718be0fccb668f671bea031c27d47298a3a14fc9ef468387621a0a239c4730f091126347844886c713ec34c853f0a3a357c02289c914f20d8c54c40e78d32039c1da8ec68e4b1a642fe85431abe12a41814723a6d22c5a390c53f00b1199e1e086668c3b299c518410582ca04142a646158dda02221c9c1570725163e07e858e8b4b0f742d244cf8a7e133a05ac61501690f3e38583ce84531874114448b81da122a277c3eb09dd089637e8224835f0f940d74393a17a0e4c2e590be8e3f347c5e647119d220fca1fdc67707f501760a1805c816b009405a40418082388a099c0f1026518d6385863485f7181c6ce4105a52a56c417d842b02091c2642a9360820b057408244e98e02424c3b78898884f14fc1da8426887b1a3c29f84c10d6a0ae49dd844509d215642ab843d0286460237ac3f30de91c1e0b28dce8deb154c81c46eb8a921b3ca71842e862354ac26486ad0792137476b83108dd305441aa46e58e021d741ed887a86831b9493983411a011b9665a8341868240620c7c3e3031e42dc3d085d12b9d1b76010914288e74e6c239469d9b4636446ae8ce71b2a366c0a0869c830b3cf46f4818520351b5626093208d671b143678c7483a3272c1cb823903a106066ec8eab03023cba183ccfb2b5e0c1c56d469d805e380c0f487772f590dee3b5837a8d031ddc2a1954a841b35bc71840dd841a0374146927c8ce74ef4244453d801212441b9837f0af215a2028c0511f210f3e97d86d1209109be68c8716837f09ac30881bf0c4908a6114826f0a7a0f3a334c6290e1e4fec27782d90c861f722efc679202d02563ca94f1012917566f385d5060e376c7d4828d1f91110681c8e13031a3b7a1c3d455070e11040a691b50cad0726340866903910e1e11886fd08360e1c4cc822507c2177c2f386548c7717ac8d044418882598a22bcbe72b2a2c22118c2310882115a2d9c5f12d9d07ae31d85b303d50ede1db8d7689af5c64189424d8b560b34a2e95848493092412684d68cd319a4339450190862294280457f87d615fa33ec165268919a634085411559199e176870f112629f41f095328c3b19a42a0854316150b7616e91d489a71ab4264833505d61f0c0938f890a35089e38586ad0da21f0c7bc81a28437134c028822682ef02ec10d8177009917ae29f91330eba1e5c8f245758c222a3454992f5152d147e07f8862899b195c2ba86548917039c57544418df653ec635862c82df05bc60b44278ac64e3a1ffc1cf02110f6e32e93148757166c45583b50cce467c8464313837e212c3ed936b21120684189821d0882274a0e2c1c521150ea611e83db0c421cc21d3c02126910dc6354903c85fb44cc3ae850084a30bc417782fd07fe0efa102c3b70a3d036e26091188193094448583be811f313c147808e804f323425b40218042292c01080270da21b3458f8b9b01920fac56083ab16e50326366802117361b4458f86c5173a0324347867f0ce24de454a80db07620f047f38ebf15da227c42d8b990c06112a06dc6cd00422e6c3688b1f004e1b3c33f9277074e4c4c2f58ac08193008425b40458b1a2c7429f86b280431b1436886cf0cfe0114162802126f24bec97b87410e760fac06d404580421b3c36892fb008a1b1416280c925ee08143a082df82ca01a2064c045019108168bd80db9f3e28ea064c6d10d9e4bec36282c518ea1b3433e867f0ce21c2c2a6917b22ba081416f80d306e24bdc01d8d010d39011636286d10d9e1cec39c8021004e163414a889325f64bdc004917115021ba40a88b1d0a7e52f442088a321262b72010c0270da21b143678021008a0a5497d92f71126032439d9171001204943748eaf02a23ac429f930124f652f2064c02722ea0022022c6c50d9e19f433880450d8a1b441d483c107021ce43a080210d9a1b3c06d80c90a8614fc2138c750409109e36286d107820e0439c873f004e19fc385824b270a05ac0b284271d623acc80881250916295a1d4c7390e821b4436686c50d9e19f433f9277252a0ea48ab82070a0e0322022c335141d008630e87390e821b44367867f0ce213340578045026e455c03b8021270a033c04a8008899b1b5430e87390e82009c36886cd0d8a19fc06490c7099a1a64759812500111b5630e87390da21b141c095f921921abe1e080f68c3b002401386d10d8a1b3c09292fb052a224c34c8eae8bd75ba48a8424f8782093a013c6d10d9a1b1436786af0cfe19c42f58b1b170a) (ReplayFast.packedGroup 6 0x1862f080f104e9004600884c9004b1ab426e401189920daca9584c906d61c2c356896f014604a4ab2840b05de0b843da87bd05fe189c0a880110be617d430480930b4251bc19681710c663ce4012920307a2455c1f7822505120c740b5816d08ae027c36c85c10f9a080c01d8213001602dc10c8fad1d6635047bf8e4d00c2507a05bcc931e2a2a0204fc009058a034459480b7013e2f6474989fe813f2f6c005809f17ea083205bca95173a096411c83970fea217c9468b98813f12ac2578b5c8127189c38584c906d600442f986090d5a25bc05181292aca0bbc3da82ff2cba024c3a88d870c860a4c0b195d725f6002419a8ed7052a0b1463a873d00160344acf8203057a076c1328209165218745f28c308127058c26487b50c4e45cc90191570e160044356896f05e20bbc3de802d08260fbc04f87ef07360df418a82d9012605e204fc4c90f7a480c3da862707de1c2c356896f05e20bbc0168413001245cc05181292cba0dac2f9860905fe3b5c14a82c518ea002c06884bd016e080c2d4803f17ca027c1068beb17e9027e10882151921004638584c90d5a25bc051812905e20bbc31385e3013e00b420980112e3e047438584c90d5a25bc17882ef013e00b420980a30f6a0dac17f875106ce575c0049041052a50241628c750e7a002c06884bd040605640ed8265007e18743538be5043a30c2008c70b09921ab44b780a30252047417882ef013e00b420985e30f6a1ef40088253026a1d44a9a94f50d3504d61f79202802313243da870b0d5a25bc17782f106d61ef417f82891ece00242998f390a9253c4112831d02d604d436c86f70b82219408485190c620a8c06b801100165cb401d821984320dba09acc750b85047604f870b09921ab44b782f105de1ed41b587bd05fe189c3e6859f2b6259742cb82a105120ac415980090a66521c8dd94f11dae191c0ed97950026002c4ef811d02b20864730878c81470944289827c8007132436686270e160b3430185ab049a5bfc3548e8f12de105c1a8834b026a000c1b582491ee23d9405143518b563a3cb2e86030afa0b343668371023248e4953873d2d710d262248716865f18b481c403d80121aac9f5803c862f4fac355408982921ab420a808906a23e4a155c00909621aac1fa828707e60adc18b42878c5a32d213bccb5001109d691a8dac840f0cf433d901a800f56342a280071c3a211a0edca1f14c102563168094839300242a781a2830b0f140c241a3897635ca0c2c1c90346459c0c28165020a1d4436c86f70df6002c0ed854f0cf2409476c905d2026398c10e827483b7143c08241c9820a1c3c3718615277e13cc3768f5083470b6c082824505ba04220c2c24505ba598a0a6c2d508ca5b8429190f8826f3d9c16a85b3246a3c7a082c3bb0039028630480d3055625c200ec245078a0b74304814d003a48bc00d401d829a007416a84ee803b00740a68245078a51d41c080e7001202845bc9607158d028609b80a1003a053412283c528ea0e0407380090636196c2a69081252a04140d1820717922b548d18b2a826f053412283c528ea0e04073849904ed0286244801d829a09141e294750702039c304801b05ba061400e86dd245e37840048373018e15a200ec245078a51d41c080e70012182400d82dd003a48bc32d96630a52056200ec137048a0f14a3a838101ce182400d831b05ba1264829801d074e034c0e48ef70746100c050883509a2225a09bc245078a51d41c080e700120c6c16e9053026e15341d380d32cc656ba0c2c14d048a0f14a3a838101ce0c6c24c81850a9a0c6c0ed42778636177a0c2c14d048a0f14a3a838101ce0c6c24c85df030a053412283c528ea0e04073831b0932068c0edc679202507266ee80090902061c9748eae834711240a68245078a51d41c080e70012182400d831b08b2189c16e849920a648bc32d9081252a14e48e481510da6081c33c85271082228c92d8b171572468c5b341858636124418d84990cf2053412283c528ea039c224831b09322d8458e925b0d6e40ba0a6c62d06361264086c67927bd03ce35b82e310921b944444075a80636b423384630be20b1c31680f3029a4bdcb5c81a30d9e15240af829300ea20342178d85091a31ca03ac14d288601d40dd40f38012119c23185f102f205d440f93d902be14c4149807719f60614a718075069206ea072c6570de21704b7686d9083636b47168d6b2cc60a1ca5182dd021a16e4071957b0a9a05941e340e38aa609dc37781c91fde404c8128bbb1cc502662a99273013230ac4b880e5005e03dc1d181db09b606ec1e6402f81323052006d2730db20a2493493d901c6499c07993bf0dee1bec0178c2b0eca10cc167800c81cb4b641ce835b0d1214ca006c9f7000216f40068fcb1d463f947f58d2f1f3a0cbc07242cf864e3344799400d859e1f3c938800d20ae4114701900e801b003421d904c805f00047ec8f45205a352c81b8cd1005e003215fd267058a1a7c03d80f324d249cc9ec855302a20f44314852309ee1bdc78f86530c0e0afc87482770cf2355c2ba44fb8ada2a5454b8a8f0c222a3434a92a089ef0f440e344bb8d0a36c220ac6ad082a0222141c0bb05065074a2a8178889b1a3c349844c894b19e464443219bc6321c190432782860504717418da06238340c68ed88643))))) (q (q (q (ReplayFast.packedGroup 6 0x4f0c07d865b02f2323cb2c40fb82f227ac80840f185220a2c1478bfd10d903765d083e3163d035e1fa8f4d07ed032620a93be816f18b432740b182a25ce2051c23505960982049c4490e31021e31482d50e22472203ac2eb01620f249a3406985aa09047da83450936086c4338f1f0aee3d7c17b812d0229018e17983af1d6a1f2c064405d9dda052c770404b9ebe26fc0b34041a5fe5bcc9ac403f82ae130435a82e7024a0f5465d883109cd00c6001862c8057112438d40299dde3a740c38dc8802700240ab81110c950046208867a80170ed4245400785aa5b6a002d30b232a4972001c009000600143a0940d0e761b3436786c50da219fc33884c925ee0f3c16285070a6a46cc26e886324ce3a24a9a95af0646039a002c00500061b3c362867f0ce21324313833509ba1acc16285ad21ca0c8c1e483110b520a4c0e681b11ed62112002c0050006002436786d10ce21c2c97d86c5000e1ce497b8011058a0e14933800a80230024a9580610649001e2648c7e800b000c01086d10d9a1b1433f8603000a467418486830702039c7fc833d02da17b40e58220800b000c30180210d9e1b44338870b0d8a1ce40038fb7067a001416180610c69001e001860300121b3c36886710e164bec362862720020e040738ed702b100163418ed70025000e38584c9000a1aa44b7800302ca0b1c1cc80688007001438584c90d5225bc01480030012180c1a18627000e00ac97d801103720e0407392f7097100ae35484c906a60bdc17a8163078500a6264836b05de54ac62e829280231c2c003873d09920014354896f0c06189c0dc952b00c2000c72e8343001213247eb80e71dae21da003c003000a1c2c26486a912de0d0c313874b22ee043c29d91b306120fbc0d981b72aa619242d982c501a1000e38584c9000a1aa44b7854921e6043caeb80030dd500163138011000a15240048029006205940af81630a62001c303827d063e0a9cb668683067a004c622802b07da539c190402b84a60bd40da94e706b5004e00492fb0702039c51c40078c4e001401480310a620104304815f02c63cec633870b1ece059400485490022012c00392fb07de0e04005c0e702b1001e3138011000a00a4018816500561c2c298803f00823d9c304815f02c63cec341804b1bee104c1218c6704aa152495384c90a3a0ca400585a12b26001c009873d05f25792009c15f0012189c3a294e70c8e099464280130aaa08c40c0400b8c12189cac886512cba377c25e873d26fe01e46358c20800f102c004800b000e12dc5e28ad907b22d62005c6090012189cac886511bbe1cf49bf861c800f189c02e8647188a277c39e800929ce0c842ca852d0b26321400581eb000d017612a80092bca00ec6ef89b926fe540c38f805d2e59012e0088627000a00a40188531008218240af81631e76319c3858f6704aa059401f85490056002436c875110ca1a7c82495e52d6e0fbc37e89b90652115c005803b1be65cb2020c011005200140188165001215240208179103e4f6403b937f0d060c8439e83c68083004401480050062059419e403f80820cf4484402b800a189c01480310a6205942a4801109921c2c26e869f058a00ac01f804184ce09a40bc402b800a152426484dd0d3e0b1443180290062499ca78848d0a62059400480110082487c204851b029e1a0c02580e706b20d6c39e802a8097189c0ac8a390e7a579419e4041858a059414980410c1200fa020c01b048600fe19e881e806300242a484c90c4e460ca9581730bc211a423393d9006237dc26e869f1af20b1463a8a0f097a31dc515403182e62b3cb014029800a152431384c900621d4434f97af28aa1374014803782d60392018c0050a924bda014d1832a561784233945b20aa37da002c0112af65034a828683236600140a594f902d605a4aa697af00ea31a466040058c4e00443a5957b2a0a057caeb830923660ba4a068029108a4fcc8f182792c1a49cc24685f123c60d340dd81492a261434aab85e1000a05b473394ab020251c473b4005a7e600fc8f183292a26137c0a4850d035205e419e8255006230a40f785c3081e035c4fb80050d3a3d2c01b80630ed620443bb97bf1a1a34544ed8d16806f27dc6618ce9006e05040438cf8806f401c7968f351e2e00dc688847d0b0a2b32002c005027e050c7254005985200fc002804120ba360c0258fbd1c0203747f1404b9c0607a43e797811f350106804901503d23ea2002c9f7185200fc02080930096001472f40939852028c67e404193ee00fc02080931a5e028ea608d4f08723542049c04b06f6274a025c857010e304a020d007008216ec00284392015010669b8d3f03d234a2018d51323c614340a481ef009500a631380110e9655ec8bb91b30be2178400495d706121a0c264853b05d25414a06851d0e16027c0b6833d0126028c0188029298e08ba018cadb0062341c12a91b30be21784aeb800b2b5e039c2419401050210bc21a864d0c922ca45f28ae1043a02dc078833f0886155423c804113ae12d2078c031281a2d942c389ab160102de5f28b291eb2346c60881c0814755ec3138aa524e656540688c2b1bee0fb45f38c6b01ce002c31580a31e3a39e47978e251e56307c46140a3a026392c69e900f0aaa001a04fc00901f605e2049c399066606cc19e846507dd) (ReplayFast.packedGroup 6 0x742e34097879202ba00ec01d0011023e29f868f084e00fc15c93bb088a15642ab843b008708743b4401d80862db400e8b2d00062d8c5b086790a062a340478ab920ea1a3436088992bbe0a145b2408f80862db45b1801d165a000c5b08503151a023c5b48751083211aa047c04316da000c33c8b61003a2cb45b1870b0a062a347b384592332210445182d5099e577c1d886c12d922d9200ec043012e2db405b80032cda1b7433c8ae50ea22d8c34b801d1d36023c05e850111321f948b1857f16ba077488697390cca19b40a89387162e3b0cbb88189066d025e5b18097016f010c5b6800316c1025e55c8043012e2db45468627078a0414122860905ba59844328751162e0f4405b82c90a3e193ca4b85a116ce0a745ae40b799c65b2cb5b40978a7e27245ae40438b8e010c3878009012e02dc7d280c1151a2ae4ae08ae50782134c1f0867916c2085c9368fba81831cb405b83f7012e002402185c7151a2ae4ae08ae5078219f4993867916c2054438440b7812e002402185c7049602dc5468b1726d222ac3ae909315ca593c93f867904e62d8205bc0b700864e1c6a3815102ca025c2e38e9b0cf22d8441c8b66816f010c04b80c12b52258c05b889920e6464c5b340c18e5a18b404b80430b8e093c04780c1113241cc391800881833a6c049409780860f1412282dd0e5a0c6c30481050e1e03047b3956905aa4d5c04b9403018a06149a2908101a2100477191f921f1031616a83c50e1e3d9ca019569048a0b740828fb70142123c77140c18e5a010c18d80090b8e35f40a88b610cf21c2455c40bd811e4c6c9d18a7a816f171c22485c7011e3f9c5464043965a18e40608b5f0a1e03045af80c50b8e2cb405e83ab01d22bfc30c87ab14f62bc49c188b10ec222b442686b108922bec39682470db62bf42d0860f0d5250ac65c841701f6129c05b85e700860b8436095a481f71b5c2e382a515f210347c040c5817a171c59683ab01822d7c194872d018a0f843168c27034a310c09694e681d302f40608b5f0e5a03a407d81270aa103ee2e38b2d075603045af8af1270622ac1c78a7b0eba1cb42148511081e18b400593b910d22bf2074c72d017a03045af85c7165a0eac07480c515ee1b042e383ab1a4a42144bc8af881d32bec062c3e10c5a3382060cb2d0b8e02f435d873311560e3c06280c109ea2a32060c5c7165a0eac0608af6818b171c59683ab01822bdc05e84df0b8e2cb435d873311560e3c5b188ad109a2da434784450cb203a2060cb630b8e372c0608b2d0c3e02f43d595c9115a213426f80c516d21a3c22280e986c2305c1d883c9210a2a7c0a88310818b171c6e580c1165a187c3d583ab2b9222ac3ae88ad109a29ec57c8af108925c942d085c707561cb4341862d0d864214434815115fa54ac62b826d0b3103062e38b2d0c3e02f43d583ab0182372c54680bd0b8e2cb41d584f500162be4374908481832bec27a8aa0817b2c5c59685c7017a260c57240bd962e2cb406085c7018a02f43f140c583862da41eb86bd0b8e0314546894316ca1a542fb9338818b070c5b482e70d7a171c38180c50e2a19e4546870d0992250c8dc83b316ca22b41b5855f1ece54ac43e8ab902a2208a062c1c316d2143c5af86bd0b8e41f4412865f106e4e3400440c187922a345968b1707ae171c1d885ff047238ec05ec61f16b902be120860905aa09fc0e782dd08ed02ae12e8104807718b401d85511c2602bc055814b203102be4a78f970182040202ec0290c5a017433d82c7015e0d8405e803b129e04042a88f971c260306a53820a817b009c00497050aa20ab470981ed19b630da057c62d2b66052c1c080ab801215441a085dc811f2b9462985c680bb0174014867b011e5284b78809b1995023e238805d805219ecab4838101ce00249f580270c5a3cdcbc98e4704f60f8c9b488ad0fc201749678ef905c24c8a02ed595202100a605e80292ace02f433d8029029605740b0800300ba55a41d386dd24ee13bc01a8649040209c42a6405d817a19ec014814b2a9a00240b480270042000cb82805d01ce0fa4a3a80e906ae17c477f81011d42023c33c8993061a30da02ec0bd2e0a017453980bd0296009c001808f94f22a4c308853f061a529c2ea405d817a19ec01497050296553400481690042000c02e80ab07d20d5c08080c7011e2b9a055c16902965c1402e8009006a09ec08080c5018202ac74e8d2b1f9238fc09181210cf2045c23693e68157096c12b828d1a46529c694405d99da096c6e440298cf650dcafb938b017a55340ff81d32e0a039c1c08195020202ac1358611015e4e6c004805d04ae00a202ec00900ba36ac0c38e8c815f05146038c4f2a52232412d828d1a5102ae33d80bd271657dc1c080e7001209ec08083df004e000c2248dc30a7e02ac53c89c915cd02ae004853f271657dc05583b915324fac07d811f015e3e9c35487df0eba09ba07dcbbf0cb611ea055c0090a7202acb78819a817b05d4004867b0042189c00180fb0e8a02f4ab485670702039c334859d0cf23cc47ff81831d5902f633d80fb004202f414c867b01f6008431394f10e9502f633d816102ba03ec94a80210c4e1d2c93980090702039c0ac859d23ae286c03b83bf017904065588569077229ca07dc67b07d2039c1c083eb074a058400480270c4e)) (q (ReplayFast.packedGroup 6 0x12442fb86910d6a1b6426f80150dbe2224443875d105e1c64272800d097e1ab419a8404802b181c05a8003092217dc34886d90c4e1c2c1b0803710621d7438c83b1001a011c00a8fbf1ee202b4aae400d892200346568105166500de1b0841f016a000c2d18b910d9a1ad436c84df0e16139427584bf023e01e405980bb006e019c07340378006168c5c886cd0c0e189c38580370c0a07ec624835904a60fea05ac6b5021214fc05a95df1142227c451885f106621343b0807d128a4c0421e40b582120ae42d0868f2452007492c853f09821ad44d280b5164203cc5778047166e00fc17386e510622144444843c816b042415c85a10d1e48a400e92590a7e1ad436c84df0c4e1c2c194803700fa59c44518891271e09bc22283b1020a02d41b08b7501b6005400541098212002435a86d909be000c2c682d3260200fc36a8831105e0dfc00e87d9110e02840238611005209ac073804f0d26045c370410989be189c00180e9806e15348324029876200a2072c7010569036e0018b33033e2cc206bc3f507e60cf409781d51d3101e69538ca31cd901d6abd80030a99010e0018b8c806f000c09d800906520fb41f4800307a201e401b804300ea035c2488aeb157e2dfc34787832b7a1ad42cd86790bee2224b738b8e81af02640a3826b0b6e15a204cc00b099d01d6320837f16662b7c598844d0a7e158c26086b506da00ac1ed889110e60c0436f404380060fa41f6832900f200dc1e8807500860dfc5998a8316621a3c29f933306da228a021c6d10e16385c25f800300f2002404c80d7028e18442b48043028e055c3308691197603a43128831003a5bfc33a93ba808708e419486130b62002417f86270006010c33c8607044e0ec406d837280871ad4346884f110e155c2ac86df2e4a110c02140d78652140c267868f0a7e2a441d8836d249e1f0c451801d24ae09ba04cc6d10e16385c25f82eb000612445498b7f0d1e1ad41c788311112139427386df2e4a107c08f83610b420c8c10f835a811f140c47488e5011e2a4203cc00909122e4c59d8b9d0a062a6401c8075001500de00483d1166a2e345608b81047a16dc57680750d0e036c5b9400d9b861242000c0a10e1e0024000869f0a3211fc2a6800d006e01e48da9529034e0e1ca2a93eb0cae5bb46d6889328e2528c0948d8a80f30284000854d001a00dc387869f08fe09da01bd57b0e1e1a7c23f815d074a00dcbd9956724e6499caca82b704ea195cb7686af07ce01e44b487650dce503c04c4037874a0e74abd870f0d3e11fc28b8519001200dc3578cfb004e0ab404f8bd701ae18a41f382c1091e549c68e894f2b5d035e34f83f7232e5604084409f883a0e7c8cb83f6806f46d4a2a80e4801b1534387869f08fe14640008009007a00340d191b528aa00da006c70f0d3e11fc2a6803d00020024ab381c68003153438781310dee002428c8001001a46d4b31945527d639dc042d4a30cf20632006c75100121aac0e482bf0019000637d85170a321d442a6870f02621bdc37686e3001202841e880850762027c16780011ea2035c4b7841d0446331c25240018a2e1c3c09880010df61bdc004815b0996136409e842d02f2003418795af15c22b6c2118307043a30fc5fa409f8a321bdc37686e30ea246d4b31952928aa39dca51801d013e1364666409fa7d6515428c9529236a028428b80851ea2035c45f84550a4613ea042c0090e1e04b40428f5112de0e646638eb91df604ac0c393eb1bd1021626c80852a52515424a8ccd00390216004809f073a0212096c009083a5c148c58f19096104a600e899f0451048e5cb853f069d028608280a1018b06acabd40a18246154424c8245078a0b74082905323c6598c43180a1030a1bdc78f8d7c8143002412283c505ba028406283f70345048e12283c505ba04141799281030a020a00cd4910e5e0ec433d88af0176121442f80191a8504860ab84d515d903460689462823b0dfc13580ed24e9045ea2f8624822b301c0c541118a7e04441a18017167e2bd454e94a70bfe08e49948765046e2282088c67b0c520a2428e81110ea255ec43283d100120e4c27f8adf166e2a0c00e85710c0e16842a697032d8a0b5c23b4111967e270c57a8a9d175201bc99440fb8a7e577c5d485b501f60d2c351931b15e903ee1e593a315390386088897f01c204549b480fb1a8e2c4208ac8ab224e0bf400e83b12cd219ea088cb3f0a062a7416a815700720ec435195ad12863c1201cc1570a7e127c01c40fb92fe5d7a02cc24b0a7e18a48d78059003a22ac42a860700ca0bf40a8961681c314fc07d824b2686038493f40fb92fe14fc0808a830bfe03ec5888c5f274e46bc34a8ebc81f72a0c6a3837501f60ec460b41018c120f2416a824104fe0b741ff40978ea22e5c2488b8d0012044445688ab0fc21d7408a8aeb022e2ccc1ee8101071e2e4454987651a8e025c0ee8b1d261e2dfa08bc751172e2e34004811111561d7408a8aeb2b520f04176889314fa5e5208ac4910d2e400c599909324ba2a4c82d801c82234da46df41018c320f742b9900322922a4c57588ab07920b54ad689430eba19e44aa40fb96722ccc1bf8d21166903a611e83d9038903460bf92de8183151c931857a817b051c9318490816f116c22e8346815f0ec4b3686dd07d61d441548028803b) (ReplayFast.packedGroup 6 0x845b8800f0a5e2e4a010c00d003a17f400a84c70d9e003c00180330f82009401b8b79131a2dd43479307113e22643ed9163004202843de8a8f00522b9c027925f0e4e2c6433684c502a24e1c1898abb014e028a010c00d003a003c01b8b79260e22648b18020806f0034add801c8067003400e800f000619e441f88a1260e2de4b3991e4804b005435480330c0615ac0069769003a17f438084c70d9e003c0018679102e20740128b79095255c4855840b12a616041b281b30ac2186c250808b0946097c06c88050eee02a412a96c71f0a1ef459d4025801a0074add800d003a4c1c44c9163113e1a3c00a84c70d9e003c0018679004a2c6401b82850f7a2a3c5979319001100de354860315ce112c01483b5020a2cba012c015001a0074bb38021801227345974015801a000c00e8015028e2dfcadd8b6e801b0034007c50f00e9003600a8003001e0e340828021001a2dfc5b78b83166214fc22f95df1132458c8cc8008801b003c0828021004a006c05d838d0c0e11b431380030e16002480080370bee00e41d8800d001605e429f8b2f032a18ea01cc5f70abe24c443488a1113220748b190b300722ccc5978ab712d614fc3a392ff267a51ac0639739047e08ec25683fd098a33d4b21952e807300e402283d9157d01162928aeb26be2afa01bcba5171e026459b402580361b3c05d8d69071a1c2c16a8465048243e409b87bb0456124c3bd84da8043003c05d8105071a0054001849109120dcc0a3862506fe006c13580212cd20d14232800907620f441f681bd02ae163414b87d725f900861bf86130b62000c24885692e4e002200dc3c9005608b4141400f88da0054001870b001e12443088373028e1c1422f86cf19fe189400d85692e2e1fd401086ad0cce0f847ad837f1266163433183051372485c0a8855c8043000c248845f0e0a18442fd855f046a188c1c1881b10da2164244826b211259bc157933d0011006e67f862506e61224308801b008e1b742bf8461004a09ac073815d10b601440fc83ac8037122467f86250d221b3c001870b06fe006c1d880290d5a00acaa6853680370024001849102ae184411c8cff0c4a17ec263845f0b62006c3df80210fea1fcc3fb8cef10820eb429581f30cda1314015826b037e135a015c6cf0e163d6c182836301950086001849102ae08e447692df0b1a1ed4135401b82ae458c859852b0cda4d32007c01500060084347800f16fe266c54984c719fe17fc5c7800900362ccc7df970f0e322c7403787b515d5006e001868f16e2006c55f8a930bfe33fc0238461015e2bac0498b1d2f56227c3ed82968037000c67f8b8f152617fc11a86230036011c575800d01265eac44588a11c6e11643e0840b04c60294a6e401b80062a4c2ff899b0e162ccc7df8719113201bc8598aeb242e0f8458e400f801e2a3c00d8b2f0a06002200dc00f151e008400a8b6f19fe2dd400d8abb046a1a3c29f9333113e1f6c45087c110be22642ff86cf0e02181c31380030e16011c800802915ce098cb37804f2112489c0528b77008a102c16494dd06760fa422c80f11a91006e347853f2666227c3ed80090a062cbc0238461015e2b9c0278b18801f14fc010868f002a117c0078a910bfe272499985eb157a226441888511112458c2938151004a2cc40478008801f117c29f80210d1e00ac67f8d1904de44344508899098a130c8b1852702a2003c012800902ae2a0a007c15119fe2a5c2af8d1911ca23a422f86070c4e1c2c539862301ca209c11985a7047e08ec00d800f00d640048ac80c7075e1cf4707402b88be14fc010868f0bfe272499985eb221a226444486650cda458cb73852702a20084347853f2666227c3ed88a110be0024281802b156e2b0c023802915620684b3780e7158a0fa4031402b8fb61b3c3858025166e00ac7ad8adf208e15c40f380e68057009426386070c4e1c2c33b802b0a1a0c140658431010100ae0d68ade804b181c313806527090086303862700062e4c5bc8a990a7e00242818b3b008e2bc4994843711322b1c8b1806501624e1200ac00309be005403a8489172614fc012801d004200dc5bc866f1082228caef8ba5071a016c339802a806f009400e80150006137c03a8b93091202840238a99089217fc95c8b788043137c3138003006e0084b984037804a007426f8075002a12240018b930a7e130459d8037153219cc2ff946b16f100de00184df00ea2e4c2608489071a2de45d2866f0abe1a542fb883f107a209c1c58ac7113a2c8a012c4df00ea005424480031726498c42088a3004a577c5d24025802a000c26f80751726498c42088a3091217f429f86030e3a0d241d882850ce600843de805302b604f40e680c30035005605a8015004a007401b85a10d6a000c2488b8f1d2e5bfc4478b9121322dc201bc00324b22e3a012c0b5000600942484015816a000c2488015003a00962978b70802b02d400184910bee1a4435a86d909be00945c880150b423a5c444875d0e3200dc0064015816a000c0128b91002a597201bc0470d9a181c31380030e160ec47df80bb2c4e05dc97880790f6a3f4a012c0030b122dc200ac0b5000612442fb86910d6a1b6420f80151d2e223c444888710be1d74417928d0e321394205800d097e009200ac0b50006168c00a96151721005620f80b50006))) (q (q (ReplayFast.packedGroup 6 0x3c00d936911561d7492e801d0d7a006400f94491525007e001800d0d2e4da4455875d24ba0074456884d07c6400c5438a8507f21dc406392731be2154c424850f15110066006869724ba007480184990c422ccc001838d09321dc4aea937702be102c59b85f70031006e001800d1502007c1f2935d115e22ac458881d0eba1e8c92e801d093202ec58a83f916261dc497180c702a249cc2538193032233c4276811f032a066404689d503b5003e00690030d2e14fc00d801f07ca4d74455875d001e1c5a00fca81156e2ad424c81d90039006e34b86590a7e400c35e83e305c65c549b493252672173495b86171176007445581510a4217142fb84c30fc20bf41d8801b156e1264a1b860d152d006e0aa815302a2006c00f95370ab5007e9b488af0f920f8c00f80eb01be0a6a00fd369115e1f2417183e30d7a007c010829b053e077c168402182fa156200fd6e30f9e1f5441684b300aa1d642ac81e102f60ce200dc3e310c246c435e900d21621cdc99e81df03c612ac2568425274a0b42003c629000d004e1c68344801b000c0098ba100362e3400f800d173a00243589383115a1f840108b8109822dcc30f845f1b8a16940a88b35270e4d1458f8dbb15d90086001800d00362e345d084b7003e2e749c19127003a22ac3ae88ad109a1ac434780132dce2e6443483b12cd21a1c3338026801b006c006401f80062e8400f86391669007e00183d100362e3425b801301424d0c013800915da142c06e815108c2135400e401b80062e84004801b07ba142c0b28b348037000c00484b700362bb434b8ba100261a0c010967d166a0b9400f8d4706aa2e6c0a886190d721fe40fa401f80062e8425b801f17390086001801b0d0600243868ba1096e2c7c010831b0df21c1c16f82c71d360e6471c86c9173900860018b1f00362bb45d084b713062cd200dc0030026593c59a8ba100120f7435682ff0e1a132421584dd02a2113c064801b0a32143c728841d17022c7c1f9812505ce063c70d8a5f1d3d006e001842b02a2004cb278b35174200241ee84b70c5a03e48718a948027000c0098ba1158200241f2802100562bb400d870708560fd40b182c525ee0cbc06780948037000c0158aed15822e8425b8013004a2c7c18584f500362cd2015c00315822e840048021170206bc455908f07ca12dc009935f0e0e2cd2014c00306162f52012cac1004a000c19483f715822e840048021170206bc45687e107ca004c8c6930f05c62cd49a08aec8043000c0048ac11742004c010830b024e2cd458f823d005242c45b940298006004c010830b024e36a45ce8b1f158200960ee81e30eca2e6a010c00317422b0400484b715da008459a83190efd00860018aed00262e845608009096e0c6cae08a948037270454a4015800618b46fa40138006003431684b700122e345d08ac107ca4d84457855116e640e466e845f1d4e004c1fa400d8db20032009c0a1152900365ce800d0002004c0048b8d166a0f740ab8b8100be174c2e78b1f15da491427a86868027000c5d0400d8a1e2e72001c003001a004c0628b9c8027005426f800d0c4e000c010800d00062e340048015001a00fc59a80130d1e0054260801b001a000c0508a9515da13a400d86d906520e04073801509be000c2a68ca68037003425b801509be00343138003003600860748b1e80371a3c00a8009004a48a400e80470d6a00342788b34802b003425b80210d9e002434784c7002a0034001870b15da2e341f087bd163e2cd435b815716e600a454a801b050a3732014c00d0d9e131c3de8b350e160f8458f83d51eb60b840018b8d0bfe079410285790cf22e6c56081f3005500860068b80802b00345c080130d260034001801505ca00a45c6800902ae5a8c1db8021152900a600980150d260b941da86cf05fe003431380030e162e340048ac102ae0edc54a8021253e0f441ea85ed163e0484034801c804300342fe85f7003a0e345cc40158db20034019801505fe1b640148021098e004c349800d0c4e1c2c54a8fe7113e213456083eb074e1b745b98849163e083c79097671736162c5cc4025801a010a010c00d00062e3400982ff0db20084012801c8067041459a4025801a000c00a80a1005233fc54a8b99046a20645b94021801a2dcc0098541001a2cd400680030142272454a4015801a2cd2009c00d096d003e2fe85f70bfe0074590838d15010036006801d0042000c00980a10c22180400484910e0a02dc1b98679004a003c2b482352616206c899974f0705003e01080150d9e131c00987bd04d6003400e83730952000c00784890cf20fac1d384f90aae0a644298a7f0b19009600a86cf098e004c3de802106e6003400784890006124400e861b0c460eb42b489630b1a039c35b86be8027003400e802106e612a40018491016e005426386790c4e1c2c1bf8033002600248e5883f1086210440b881d235600dcab890ab0816029401285d10c3623b41d6858d113a0fb4107960c804b207431384a10946107c05f80250472184423282d52b565b6c2b783c91b4d009600184910e0a1764b128625004a0eb201bc5cb0b8a180447684a30c22163405f82d50add00ce010837f06e6003400e84a9000614f42b48003092218042fc86110c4a0a1413582e500820022012c6a912a50086006801d0006) (ReplayFast.packedGroup 6 0xc01285530022009c1858127193e1c34316800d13165e4c30f915f115e207401480bf00c2489400e86072d9a1dc2014c003004a154c00880270616049c1f980950011009e0018011004a154c38680090c5a009c014802b00c213e44f1402b80060044ab680298006009c01280110e1a0024316816502c614c41e38f6707ea035404a402780060044013816502d603b4361402780060044316877129f255b4bd78dac804b00940089505000605940b1816b0d860c2420380ec804b000c008870d001218b401285dd1a02009c0b284c907ea021c74186ad078d009ea828010804b000c008862d004a5ecc13a952b02ca057c0174025801234248b8815f24d209d40174011800618b40068551004a0044014802b004d00a60018011004a18b42a8800d005200aeaca82ac8023000c012862d0aa2338400485dd005200ac016839d00220fd2016c0030c5a154401280090bba00a47b096912aae406467086c3005a022427e8e65209e32aa016c0030d8600ac012862d001215442ee80291ec25a440858ce101124bbc0bc96a500ba121c7c8402b800618b4086402580061544004862d005a00942208eff028a247c82f81a71b5a528c33c4025800618b42a8802d00623564709954d19c20024015846d0c0e552c3bb878b006617a401280370d8e3b7c008816b08c21b0c73292f3128e406201bceff123e1952012c0030066002431683f507ee04140129705007636b43618eff073a1b1a019c003001218b4352803307ea0414012970500761b0c1ce86c729465e0a019c0030c0e18b467080091f2218c40088eff0d8d00b6001862d0aa233849cd8c072ace549404d8629062e027401586070be500ae001862d0aa2338400e94f920b200b4015939b2f6609d4318402b800618b4015803180060024316952902d20514363402d800653e400e85510c5a180c304802d2a5203d423a807f2b3d00b6001862d20b20074015cd5908f2417a014c0030c5a15447848ce100123d840be8e1327b25ecc13a85bf0c0e0aec750401180060fcc31480090c5a181c0068c2518463dc4210802d022600440b58d0105760ab2008c0030d8659a4008402780060024316803d1a1204547844025878256a4055813901ee1f0cb8281a71b5a528a00dc25d0036000c17586ad0b06154c1848de500520464350401b800600342a88025278e43b400d84e1002607c45068149087d006e00d8025800615441ba832905fe00341fa8289004a28342a58ca90c9a515464b8c6f064e06641b4402580060fd4314855106ea1b2c17586070d5a39447bc8089025e0d6c15582b1056e05bc640804c8037000c2a890390006154465b849d21d9004e72890ed278e0dd436586070d5a18a4b1385ef0bb6108422884d119a626cc379400f8006038400640078006001c1dc85ff04aa0bfc006800f003a150c99488a11132228c40e907321661d84009833d0d86006c010889b01a22cfa010c00316f9006e2a186972006570c8c992d31672351c5894013800e003c00e800d0a864ca44518761113241cc450881d077217fc34b80132b86464c9698b1912c62dda009c003001e0074006869725422df2007c003000e0ee42ff82550d2e0bfc849889920e6003c19e86c30026400cae191931672351c64f915f1625004e001800707720bfc12a800f067a1b0c34b800d167e044417283b707222e5a007c003000e424c44c91630c0e18a41dc85ff001a1c3c37c8f9108c2019422c800f172e14fc44097930d922e2a007c6972b862c7489b8b18800f1a5c17f800d000e006c009801d08c2003a003c00304820bfc00686290c120094b708007004212647cc8551005600c40139695093219aa015c00304823e6424c853f172e400c5994027800609047cc85512dc2126416a8867000e18243148031004e32249338c2303ad009e3048027005500c60778cd5026500ae0018c3d050e0aec2914027a7b25654038402585aa090417f8025239200848b28867071a3412012c003001a4f6415b80270e1a15445069595004a301c18b4027800618a47db8fb5029a18b2012c0030e1a15445544021803a003434b802104820b5417f8543004e5aa423280250056001c01886090c5205cc07794f9245e04cc4b8860b19a900c6001862924ce5654a5d8f1f0dee18b2015c0030c1218a412081f103fa07dc15b8c6d1a0a00ac0b58d0700ae1542015c00305aa18a40cb8d8b29f215444b885230061009e00182d50c5209049ec969d010e009c0b68394804f000c30482d50c52090413f90f92d3618b429181032955009600183f305aa0aa48e496e127b2119468290c71ada5732010c01306360282009c003151e076454e400f8006003c0068013093251245408a93153a0f8c02c4013801e004c00dc0031506400c54e401380060fcc009400f8006003c5be8003001e006c0108697001a001400e8499153900860018697001a0f4c010801d0a8649743c188a12df62d3a010c00307a600845a78aab2b7a17dc1c68bc08043000c1fc83d3018e00842a88df124e6034c9cd80771f99008600180c7001a1c343b8846302a249cc6f78df5003e2a2c24b80bb05f5007e06386230b3656f41da90c1103617242aa84a28037003c00cc0031595003e34b800d2006003c00d936911561d7492e801d00322adc24c944914e9006600686972006)) (q (ReplayFast.packedGroup 5 0x150c003868327022264839804f0bfa11b4001803b001215949b4936123262adc59c83031a8e0cc2003c4c9002a00ec027800d000a150c37d870d0db20bfc72886f7006a011c8198fff17ba3962002c147000e0c2c0038015000a0d7403140058006005401d870d005a175c455908f099201340088151000a0b841bf89970c21001e027800300121a2c2eb88ab211e01340a8811c800b1b8c376896e8007001400a803b0006143c0004003801a0014001804b001200ac00a803b00a600bc02a80190d1a2262002c0090056005401d8021000e00a4185802f000a005c00f801d00363dcc01c970f0049007e01592a10019005e015801500761a5401191f9002e07342c88050800b001c014830b005e0084004802b001a006400f801d0bfa001432e83a0803f00240108019018e005401d800700520c2c019803f230649cc02e8df0800f0084006800900561a5c0038019000a00748c1944902a200bc01f801f1ac1009e9c089571132012c59983a9157d0056013803d0029018e3868ff480c302ec1e492ef050635a416d806c80230f24978830900220176287803c808b17f400691af1bf62ccc7df8b9309ea32b2021c5fd235e1aec99c8b331f7e010c34a8cad12862e3a016c63d008a00b202dc37906ee10fc37d86070106193c05c940a80b3041c02540038006048a02bc0030235015600180fa80a7000c0704051800610aa027c0030e0d01360018dce8097000c5cb404980061382023c003193d0116001832a8087000c6cf40418006285a01fc003012100f600185528077000c316403980062c9a01bc00307e100d600183f28067000c1fa40318006153a017c003167d00b6001835e8057000c1a7402980062bd2012c0031539008e0018ba8802b0024008854b001a005415684530862009c68092fb0b1e020a00ac0110a1e0054008854b00463bfca4a8f470cad008e00a80110052008ca2a8dad00060024000966327d60fcc042402380520c240119525004900a600886cb0052043c4544029870e004400080110d96553400a854b005218a4097802b0d3e000c00895232a9a1b64b31807b00ee03f407a80490caa133406b860701c500ae31484e3009600f2014c0030d960fd403984e30b5e1bfa00ac011002a5ebc00682ad01fe020a013c50f00210096001800908824be436340158022143c00180090022003434f92fb2f5e0ab40e3851908a6027a008c0030c5a003400880250aa6137c013830b024e0fcc64f80292a9a4bcc0158015206a00b40af816b02d200d48728e5b1a9a3b1417794ef0d020ef2016c0030aa60024ab68ceb0a120e22015c0030e1a559c030956c8053) (q (ReplayFast.packedGroup 4 0xec00080170012002c0028035028e0dfc2e995c504d60ec49364005801a000400b800300121a2c00588611082001c0028031002a00ec65b814706fe02f42e9805f003a09ac009858c800f00140188009002e00040018033001e001c2bd8473068d003e0048ab708e61452003c00500060034000801700121a2c00a8007003a00c432287351156423c457803b28c200ccae2815707623c04611800f040e0a0c05d93cd0c9a5072007c00f27960b840e840078002005c00180090d1600140068007019a002a007c861108201841428101003a03040038dc10e260672005c00500021242003c4471b821412000c01500760014000800d001600742a18007000a000c00a803b16fe025c0078027008a010a005c007000a00447df806100162cca008c0150076518400380050006025c55f8b331ed22e3a007c09700b1001e00a803b000a1bdc001800d0a7e004400e8017001e0064020805b0a32145c00d846f000d006e1d886370cf6103c141401980320014006853f006240c200cc005001a000c00a803b002e003c008801d28c214fc1e8803710c21c8419488ab0eba4b2c5c186bb00f9005e0028015000200ea008c005002a00ec0068003235e00040028049001f005401d8097001e0022003d71b1661001600280570039001600a800d000a) (ReplayFast.packedGroup 0 0x2a00ec2878003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30947 : (runProg 6 (evenMask 217) (s30947,get4 s30947 0) p30947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h79 h96 h103 h106 h108 h110 h112 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30947 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z7704 u64 64),(R u1 Z8 1)⟩,⟨Z966,(R Z4624 u112 112),Z966,Z966⟩,⟨(R u65 Z1692 65),(R Z6090 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2763 53),(R Z7018 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3840,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R (R Z5089 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1948,(R Z6386 u110 110),Z1948,Z1948⟩,⟨(R u121 Z2940 121),Z7196,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,Z4170,Z384,Z384⟩,⟨Z1289,Z5360,Z1289,Z1289⟩,⟨Z2226,(R (R Z6745 u47 47) u74 74),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7367 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z710,Z4416,Z710,Z710⟩,⟨(R Z1442 u96 96),(R (R (R Z5618 u32 32) u96 96) u112 112),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2611,Z6917,Z2611,Z2611⟩,⟨Z3385,Z7522,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7753 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4724,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1773,(R (R Z6154 u74 74) u110 110),Z1773,Z1773⟩,⟨(R u53 Z2821 53),(R Z7068 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1156,(R Z5131 u112 112),Z1156,Z1156⟩,⟨(R Z1998 u47 47),Z6506,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2976 121),Z7232,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z499,(R Z4228 u112 112),Z499,Z499⟩,⟨(R Z1337 u74 74),(R (R Z5437 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2313,Z6794,Z2313,Z2313⟩,⟨Z3199,Z7428,Z3199,Z3199⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4442 u32 32) u96 96) u112 112),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1484,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1484,Z1484⟩,⟨Z2666,(R Z6943 u47 47),Z2666,Z2666⟩,⟨Z3462,(R Z7577 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3739,(R (R Z7812 u47 47) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z6230 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2899 120),(R Z7108 u74 74),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z289,(R (R (R Z4069 u32 32) u79 79) u96 96),Z289,Z289⟩,⟨Z1178,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6630,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3014 57),(R Z7262 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4290,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,(R Z5525 u112 112),Z1373,Z1373⟩,⟨Z2356,(R Z6838 u64 64),Z2356,Z2356⟩,⟨Z3256,Z7455,Z3256,Z3256⟩⟩,⟨⟨Z885,(R (R Z4466 u32 32) u96 96),Z885,Z885⟩,⟨(R u78 Z1532 78),(R Z5742 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u120 Z2710 120),Z6965,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3531,(R (R Z7629 u64 64) u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3783,(R (R Z7851 u64 64) u110 110),(R u4 Z157 4)⟩,⟨Z1100,(R (R Z5029 u79 79) u112 112),Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z6306,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2918 57),(R (R Z7160 u47 47) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4128,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5329 u103 103),Z1235,Z1235⟩,⟨Z2204,(R (R Z6708 u47 47) u64 64),Z2204,Z2204⟩,⟨(R Z3076 u44 44),Z7293,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u78 Z633 78),Z4352,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1394,(R (R Z5590 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6895 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R (R Z7487 u47 47) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z928,(R (R Z4528 u103 103) u112 112),Z928,Z928⟩,⟨Z1571,Z6006,Z1571,Z1571⟩,⟨(R u117 Z2740 117),(R Z6991 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3575,(R Z7666 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R Z7714 u110 110),(R u1 Z13 1)⟩,⟨Z970,Z4638,Z970,Z970⟩,⟨Z1706,(R Z6099 u64 64),Z1706,Z1706⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7024 u47 47),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3859,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,Z5112,Z1129,Z1129⟩,⟨Z1957,Z6422,Z1957,Z1957⟩,⟨(R u121 Z2944 121),(R Z7201 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4182,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,(R Z5371 u103 103),Z1302,Z1302⟩,⟨Z2234,(R Z6761 u47 47),Z2234,Z2234⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7396 u47 47) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z717,(R (R (R Z4425 u32 32) u96 96) u103 103),Z717,Z717⟩,⟨(R Z1446 u96 96),(R (R Z5623 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2634,Z6926,Z2634,Z2634⟩,⟨Z3413,(R Z7535 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R (R Z7767 u47 47) u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4918 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1799,Z6170,Z1799,Z1799⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7075 u74 74),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z3881,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R Z5143 u103 103),Z1161,Z1161⟩,⟨Z2032,(R Z6524 u47 47),Z2032,Z2032⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7239,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z515,(R (R Z4262 u32 32) u96 96),Z515,Z515⟩,⟨Z1341,(R Z5462 u103 103),Z1341,Z1341⟩,⟨Z2320,Z6807,Z2320,Z2320⟩,⟨(R Z3208 u110 110),Z7435,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z811,(R (R Z4448 u32 32) u96 96),Z811,Z811⟩,⟨Z1496,(R (R Z5642 u32 32) u96 96),Z1496,Z1496⟩,⟨(R Z2689 u56 56),Z6947,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3470,(R Z7584 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3746,(R (R Z7827 u47 47) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6242,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u120 Z2903 120),(R (R Z7124 u74 74) u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z302,(R Z4076 u79 79),Z302,Z302⟩,⟨Z1182,(R (R Z5245 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6658 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3028 121),(R Z7269 u47 47),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z4306,(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1379,(R Z5536 u103 103),Z1379,Z1379⟩,⟨Z2439,(R Z6852 u110 110),Z2439,Z2439⟩,⟨Z3261,(R Z7460 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z895,(R Z4472 u103 103),Z895,Z895⟩,⟨(R u78 Z1543 78),Z5829,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2724 53),Z6971,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3540,(R Z7639 u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3789,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,(R Z5046 u79 79),Z1105,Z1105⟩,⟨(R u117 Z1917 117),Z6326,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2926 57),Z7176,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4139 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1254 57),(R (R Z5343 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2213 u44 44),Z6717,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3087,(R Z7304 u47 47),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4370 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1415 u32 32),(R (R Z5595 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R Z7500 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z4536 u103 103),Z941,Z941⟩,⟨Z1592,(R Z6030 u74 74),Z1592,Z1592⟩,⟨(R u117 Z2744 117),(R Z6998 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3583,(R Z7672 u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7722 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4656 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1736 u42 42),(R Z6110 u74 74),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2787 117),(R Z7034 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1138,(R (R Z5118 u32 32) u96 96),Z1138,Z1138⟩,⟨(R Z1971 u110 110),Z6450,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2948 57),(R Z7212 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4202 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1311,(R (R Z5418 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6782,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3158,Z7405,Z3158,Z3158⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4433 u32 32) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1470,(R (R Z5627 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2649,Z6933,Z2649,Z2649⟩,⟨Z3420,(R (R Z7561 u47 47) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R (R Z7791 u47 47) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4937 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z6194,Z1815,Z1815⟩,⟨(R u120 Z2890 120),(R (R Z7081 u64 64) u74 74),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z262 78),Z3885,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1166,(R (R Z5195 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2052,(R Z6554 u110 110),Z2052,Z2052⟩,⟨(R u57 Z3000 57),Z7246,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4268,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1358,(R (R Z5512 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2336,(R Z6828 u64 64),Z2336,Z2336⟩,⟨(R Z3233 u64 64),(R Z7440 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4457 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1500,(R (R Z5650 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u120 Z2698 120),Z6953,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3493,(R Z7596 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3759,(R Z7832 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),Z6270,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2907 120),(R (R Z7133 u74 74) u110 110),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4092 u79 79),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5266 u103 103),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2123 121),(R Z6670 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3038 121),(R Z7277 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z599,(R (R Z4320 u32 32) u96 96),Z599,Z599⟩,⟨Z1386,Z5557,Z1386,Z1386⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6866 u47 47),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨(R u120 Z3295 120),(R Z7471 u47 47),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z908,Z4494,Z908,Z908⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u53 Z2729 53),(R Z6979 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3548,(R Z7648 u110 110),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1115,(R Z5056 u79 79),Z1115,Z1115⟩,⟨Z1931,Z6342,Z1931,Z1931⟩,⟨(R u121 Z2930 121),(R Z7184 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4146 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z5349 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2217 108),Z6722,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3092 108),Z7334,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4376,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1422,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1422,Z1422⟩,⟨Z2582,Z6907,Z2582,Z2582⟩,⟨Z3359,(R Z7508 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z948,(R Z4548 u103 103),Z948,Z948⟩,⟨(R Z1601 u96 96),Z6046,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u117 Z2751 117),(R Z7006 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3591,(R (R Z7684 u64 64) u110 110),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,(R (R Z7731 u47 47) u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4686,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z1752 106),(R Z6126 u74 74),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2817 53),(R Z7042 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R (R Z5124 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z1975 u110 110),Z6486,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2955 57),(R Z7224 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4220,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1319,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1319,Z1319⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6787,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3180 u64 64),Z7416,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z767,(R (R Z4438 u32 32) u96 96),Z767,Z767⟩,⟨Z1474,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1474,Z1474⟩,⟨Z2661,Z6937,Z2661,Z2661⟩,⟨Z3427,Z7567,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3733,(R (R Z7795 u47 47) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4952 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z6218 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2895 120),(R (R Z7094 u64 64) u74 74),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z3922 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1174,(R (R Z5235 u32 32) u96 96),Z1174,Z1174⟩,⟨(R u120 Z2068 120),(R Z6597 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3010 57),(R Z7254 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4282,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,(R (R Z5516 u32 32) u96 96),Z1367,Z1367⟩,⟨(R Z2346 u110 110),Z6833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3243,Z7444,Z3243,Z3243⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4462 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1518,Z5685,Z1518,Z1518⟩,⟨(R u120 Z2705 120),(R Z6958 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3503,(R Z7602 u47 47),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3775,(R (R Z7841 u47 47) u64 64),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z4995 u79 79) u112 112),Z1088,Z1088⟩,⟨Z1871,(R Z6290 u64 64),Z1871,Z1871⟩,⟨(R u120 Z2911 120),(R (R Z7141 u74 74) u110 110),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4104 u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),(R Z5292 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z6698 u64 64) u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3052,(R (R Z7287 u47 47) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R Z620 u14 14),(R Z4328 u103 103),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1390,(R Z5566 u112 112),Z1390,Z1390⟩,⟨(R (R (R Z2477 u44 44) u47 47) u64 64),(R (R Z6882 u47 47) u64 64),(R (R (R Z2477 u44 44) u47 47) u64 64),(R (R (R Z2477 u44 44) u47 47) u64 64)⟩,⟨Z3321,(R Z7476 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z915,(R Z4520 u103 103),Z915,Z915⟩,⟨Z1567,Z5982,Z1567,Z1567⟩,⟨(R u53 Z2736 53),Z6986,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3564,(R Z7657 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R (R Z5075 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1939,Z6358,Z1939,Z1939⟩,⟨(R u121 Z2935 121),Z7191,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4162 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),Z5355,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2222 108),(R Z6733 u74 74),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3096,(R Z7352 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4390,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1430,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1430,Z1430⟩,⟨Z2602,(R Z6913 u110 110),Z2602,Z2602⟩,⟨Z3376,Z7516,Z3376,Z3376⟩⟩,⟨⟨Z956,Z4600,Z956,Z956⟩,⟨(R Z1605 u79 79),Z6077,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u53 Z2759 53),Z7010,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3596,(R Z7694 u47 47),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7706,(R u1 Z9 1)⟩,⟨Z967,Z4626,Z967,Z967⟩,⟨(R u65 Z1698 65),Z6094,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7020,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z174 68),Z3841,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R (R Z5102 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1949,Z6394,Z1949,Z1949⟩,⟨(R u121 Z2941 121),(R Z7198 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,Z4172,Z387,Z387⟩,⟨Z1291,Z5361,Z1291,Z1291⟩,⟨Z2228,Z6755,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7369 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z711,(R (R Z4421 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1443 u96 96),(R (R Z5619 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩,⟨Z3386,(R Z7527 u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,(R Z7758 u64 64),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z4906 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,(R Z6162 u74 74),Z1782,Z1782⟩,⟨(R u53 Z2822 53),(R Z7070 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,Z3878,Z225,Z225⟩,⟨Z1157,Z5136,Z1157,Z1157⟩,⟨(R Z2001 u47 47),Z6510,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2977 121),(R Z7235 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z505,Z4230,Z505,Z505⟩,⟨(R Z1338 u74 74),(R (R Z5440 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R Z2316 u47 47),Z6795,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3205 u110 110),(R Z7431 u47 47),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1485,(R (R Z5638 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2668,Z6944,Z2668,Z2668⟩,⟨Z3465,Z7579,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3741,(R (R Z7816 u47 47) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),(R Z6232 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2900 120),(R (R Z7114 u74 74) u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z290,(R (R (R Z4070 u32 32) u79 79) u96 96),Z290,Z290⟩,⟨Z1179,(R (R Z5241 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2100 57),(R Z6638 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3015 57),Z7263,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4291,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1374,Z5530,Z1374,Z1374⟩,⟨Z2362,(R Z6845 u47 47),Z2362,Z2362⟩,⟨Z3258,(R Z7457 u110 110),Z3258,Z3258⟩⟩,⟨⟨Z887,(R (R Z4467 u32 32) u96 96),Z887,Z887⟩,⟨Z1533,(R Z5745 u103 103),Z1533,Z1533⟩,⟨Z2716,(R Z6967 u110 110),Z2716,Z2716⟩,⟨Z3534,(R (R Z7631 u47 47) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3784,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1101,(R Z5031 u79 79),Z1101,Z1101⟩,⟨(R u117 Z1905 117),Z6310,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2920 57),(R (R (R Z7167 u47 47) u74 74) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4136,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,(R Z6710 u64 64),Z2209,Z2209⟩,⟨(R u108 Z3084 108),Z7296,(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u78 Z634 78),Z4362,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1398,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1398,Z1398⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6897 u74 74) u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,Z7490,Z3339,Z3339⟩⟩,⟨⟨Z935,(R Z4530 u103 103),Z935,Z935⟩,⟨Z1572,(R Z6018 u47 47),Z1572,Z1572⟩,⟨(R u117 Z2741 117),Z6992,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3577,(R Z7669 u110 110),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,Z7716,(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z4640,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R Z6100 u64 64),Z1712,Z1712⟩,⟨(R u117 Z2784 117),(R Z7026 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3860,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1131,Z5114,Z1131,Z1131⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨(R u121 Z2945 121),Z7202,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4184,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1304,(R Z5390 u112 112),Z1304,Z1304⟩,⟨Z2241,(R Z6763 u64 64),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7399,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z719,(R (R (R Z4426 u32 32) u96 96) u103 103),Z719,Z719⟩,⟨Z1447,(R (R Z5624 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2635,(R Z6928 u110 110),Z2635,Z2635⟩,⟨Z3415,(R Z7536 u47 47),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R Z7768 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4920 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z6174,Z1805,Z1805⟩,⟨(R u117 Z2843 117),(R Z7076 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3882,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R Z5147 u103 103),Z1163,Z1163⟩,⟨Z2035,Z6526,Z2035,Z2035⟩,⟨(R u121 Z2981 121),Z7242,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z517,(R (R Z4263 u32 32) u96 96),Z517,Z517⟩,⟨Z1346,Z5485,Z1346,Z1346⟩,⟨(R Z2321 u47 47),Z6818,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3209 u110 110),Z7436,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4449 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1497,(R (R Z5644 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u120 Z2693 120),Z6948,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3749,(R (R Z7829 u64 64) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),Z6250,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2904 120),(R (R Z7125 u47 47) u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z303,(R (R Z4078 u79 79) u103 103),Z303,Z303⟩,⟨Z1185,(R (R Z5246 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6662 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3029 121),Z7272,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4308,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1381,(R Z5539 u103 103),Z1381,Z1381⟩,⟨(R (R Z2448 u103 103) u112 112),(R Z6853 u47 47),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3263,Z7461,Z3263,Z3263⟩⟩,⟨⟨Z897,Z4482,Z897,Z897⟩,⟨(R u78 Z1545 78),Z5954,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u53 Z2725 53),Z6972,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3543,(R Z7640 u47 47),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1108,(R Z5049 u79 79),Z1108,Z1108⟩,⟨(R Z1919 u103 103),(R Z6334 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2927 57),Z7177,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4140 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6719,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u108 Z3088 108),(R Z7306 u64 64),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4371 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1418,(R (R Z5596 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2560,Z6902,Z2560,Z2560⟩,⟨Z3353,Z7501,Z3353,Z3353⟩⟩,⟨⟨Z942,(R Z4542 u103 103),Z942,Z942⟩,⟨Z1594,Z6034,Z1594,Z1594⟩,⟨(R u117 Z2745 117),(R Z7000 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3585,(R Z7675 u47 47),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R (R Z7727 u47 47) u110 110),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4666 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1740 106),(R Z6114 u74 74),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2788 117),(R (R Z7035 u47 47) u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3864,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R Z5119 u32 32) u96 96),Z1141,Z1141⟩,⟨(R Z1972 u110 110),Z6470,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2950 57),Z7216,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4204 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1313,(R Z5420 u103 103),Z1313,Z1313⟩,⟨(R u108 Z2276 108),Z6784,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3175,(R Z7408 u47 47),Z3175,Z3175⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4434 u32 32) u96 96),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1471,(R (R Z5629 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2658,Z6934,Z2658,Z2658⟩,⟨Z3422,(R (R Z7563 u64 64) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R Z7792 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4938 u79 79),Z1023,Z1023⟩,⟨(R Z1816 u103 103),Z6198,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 Z2891 120),(R Z7083 u74 74),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z263 78),Z3886,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1167,(R (R Z5209 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2053 u56 56),(R Z6568 u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3001 57),(R Z7247 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z543,(R Z4270 u103 103),Z543,Z543⟩,⟨Z1363,(R (R Z5513 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2342 u110 110),Z6830,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7441 u47 47),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4458 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1505,(R (R Z5651 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u120 Z2699 120),(R Z6955 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3495,Z7597,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3760,(R (R Z7837 u47 47) u110 110),(R u4 Z147 4)⟩,⟨Z1070,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1070,Z1070⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z6278 u110 110),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R u120 Z2908 120),(R (R Z7136 u64 64) u74 74),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z4096 u79 79) u112 112),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1211,Z5283,Z1211,Z1211⟩,⟨(R u121 Z2125 121),(R (R Z6690 u47 47) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7279 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z612,Z4322,Z612,Z612⟩,⟨Z1387,(R Z5559 u112 112),Z1387,Z1387⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R Z6871 u47 47),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨(R u120 Z3301 120),Z7472,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z911,Z4502,Z911,Z911⟩,⟨Z1564,Z5970,Z1564,Z1564⟩,⟨(R u53 Z2731 53),(R Z6981 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3550,(R Z7649 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1116,(R (R Z5060 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1933,(R Z6346 u64 64),Z1933,Z1933⟩,⟨(R u121 Z2932 121),(R Z7185 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4148 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2219 108),Z6725,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3093,(R Z7342 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4378 u103 103),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1423,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1423,Z1423⟩,⟨Z2585,Z6908,Z2585,Z2585⟩,⟨Z3372,(R Z7509 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z950,Z4592,Z950,Z950⟩,⟨(R (R Z1602 u79 79) u96 96),Z6050,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u117 Z2752 117),Z7007,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3593,(R (R Z7686 u47 47) u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,(R Z7738 u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4688,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z1755 106),(R Z6130 u74 74),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2818 53),(R Z7044 u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R (R Z5125 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z1976 u110 110),(R Z6490 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2973 121),(R Z7226 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4222,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1325,(R (R Z5434 u32 32) u96 96),Z1325,Z1325⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6790 u47 47),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R Z3181 u64 64),(R Z7422 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4439 u32 32) u96 96),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1475,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1475,Z1475⟩,⟨Z2662,Z6939,Z2662,Z2662⟩,⟨Z3441,(R Z7574 u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3735,Z7797,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R Z6222 u47 47),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2896 120),(R Z7098 u74 74),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4060 u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1175,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1175,Z1175⟩,⟨(R u120 Z2072 120),(R Z6598 u64 64),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3011 57),(R Z7256 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4284,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,(R (R Z5518 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2347,(R Z6835 u110 110),Z2347,Z2347⟩,⟨Z3244,(R Z7449 u110 110),Z3244,Z3244⟩⟩,⟨⟨Z859,(R (R Z4463 u32 32) u96 96),Z859,Z859⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5726 u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2706,Z6960,Z2706,Z2706⟩,⟨Z3505,(R Z7604 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3776,(R Z7842 u64 64),(R u4 Z154 4)⟩,⟨Z1090,(R Z5000 u79 79),Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z6294,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2914 57),(R (R Z7144 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4112 u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1221 120),(R Z5293 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6702 u47 47),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7289 u64 64) u110 110),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4334,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1391,Z5586,Z1391,Z1391⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6884 u74 74),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3323,(R Z7478 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z916,(R Z4522 u103 103),Z916,Z916⟩,⟨Z1568,Z5986,Z1568,Z1568⟩,⟨(R u117 Z2737 117),(R Z6988 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3566,(R Z7659 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1121,Z5076,Z1121,Z1121⟩,⟨Z1941,Z6362,Z1941,Z1941⟩,⟨(R u121 Z2936 121),Z7192,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4166,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R Z5356 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2223 108),(R Z6734 u74 74),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3097 108),(R Z7359 u47 47),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z706,(R Z4394 u112 112),Z706,Z706⟩,⟨Z1435,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1435,Z1435⟩,⟨Z2607,(R Z6914 u47 47),Z2607,Z2607⟩,⟨Z3378,(R Z7518 u110 110),Z3378,Z3378⟩⟩,⟨⟨Z958,Z4602,Z958,Z958⟩,⟨(R u1 Z1663 1),Z6078,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2760 53),Z7014,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3601,(R Z7696 u64 64),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7708 u110 110),(R u1 Z11 1)⟩,⟨Z968,Z4628,Z968,Z968⟩,⟨(R u65 Z1700 65),(R Z6097 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7021 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z1127,(R Z5104 u103 103),Z1127,Z1127⟩,⟨Z1951,(R Z6398 u64 64),Z1951,Z1951⟩,⟨(R u121 Z2942 121),(R Z7199 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4178,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5365 u103 103),Z1299,Z1299⟩,⟨Z2232,Z6757,Z2232,Z2232⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7385 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z713,(R (R Z4422 u32 32) u96 96),Z713,Z713⟩,⟨Z1444,(R (R Z5620 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2623,Z6921,Z2623,Z2623⟩,⟨Z3390,(R Z7528 u47 47),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,(R (R Z7763 u47 47) u110 110),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z4907 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,(R (R Z6166 u64 64) u74 74),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7071 u74 74),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z228,Z3879,Z228,Z228⟩,⟨Z1158,(R Z5140 u103 103),Z1158,Z1158⟩,⟨(R Z2003 u47 47),(R Z6518 u110 110),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7237 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨(R Z1339 u74 74),(R (R Z5441 u32 32) u96 96),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2318 u47 47),(R Z6803 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3206,(R Z7433 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4445 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1487,(R (R Z5640 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2670,(R Z6945 u64 64),Z2670,Z2670⟩,⟨Z3467,Z7580,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3743,(R Z7820 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),Z6234,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2901 120),(R (R Z7117 u64 64) u74 74),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z295,(R (R (R Z4071 u32 32) u79 79) u96 96),Z295,Z295⟩,⟨Z1180,(R (R Z5242 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u57 Z2102 57),(R Z6642 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3026 121),(R Z7264 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4296,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,(R Z5534 u103 103),Z1375,Z1375⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z6847 u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3259,(R Z7458 u47 47),Z3259,Z3259⟩⟩,⟨⟨Z888,(R (R Z4468 u32 32) u96 96),Z888,Z888⟩,⟨(R u78 Z1534 78),(R Z5750 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2721 53),(R Z6968 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3538,Z7633,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3786,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1103,(R Z5034 u79 79),Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z6314,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2921 57),(R (R (R Z7171 u47 47) u64 64) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4137 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1242 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6714,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3085,Z7298,Z3085,Z3085⟩⟩,⟨⟨(R u78 Z635 78),Z4364,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1409,(R (R Z5592 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6898 u47 47) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,Z7492,Z3341,Z3341⟩⟩,⟨⟨Z938,(R Z4532 u103 103),Z938,Z938⟩,⟨Z1573,Z6022,Z1573,Z1573⟩,⟨(R u117 Z2742 117),Z6995,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3579,(R Z7670 u47 47),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7719 u110 110),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z4642,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1734 u42 42),(R Z6102 u74 74),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2785 117),(R (R Z7031 u47 47) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3861,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1135,(R (R Z5115 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1963,(R Z6434 u110 110),Z1963,Z1963⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z427 65),Z4192,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5395,Z1305,Z1305⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6780,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7400,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z722,(R (R (R Z4427 u32 32) u96 96) u103 103),Z722,Z722⟩,⟨Z1450,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1450,Z1450⟩,⟨Z2639,(R Z6929 u47 47),Z2639,Z2639⟩,⟨Z3417,(R Z7538 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7784 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4922 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1813 u103 103),Z6178,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2845 117),(R (R Z7078 u74 74) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3883,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1164,(R Z5165 u112 112),Z1164,Z1164⟩,⟨Z2039,Z6542,Z2039,Z2039⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7244 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z535,(R (R Z4264 u32 32) u96 96),Z535,Z535⟩,⟨Z1347,(R (R Z5509 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2332,Z6823,Z2332,Z2332⟩,⟨Z3211,Z7437,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4450 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1498,(R (R Z5645 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2694,Z6949,Z2694,Z2694⟩,⟨Z3472,(R Z7587 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R Z7830 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),Z6254,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2905 120),(R (R Z7127 u64 64) u74 74),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z304,(R (R Z4080 u79 79) u103 103),Z304,Z304⟩,⟨(R Z1203 u32 32),Z5253,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6664 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3036 121),(R Z7274 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z4314,(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1384,(R Z5540 u103 103),Z1384,Z1384⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6855 u64 64),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3291,Z7466,Z3291,Z3291⟩⟩,⟨⟨Z899,(R Z4486 u112 112),Z899,Z899⟩,⟨(R u78 Z1546 78),(R Z5958 u74 74),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u53 Z2726 53),Z6973,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3546,Z7641,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1113,(R Z5050 u79 79),Z1113,Z1113⟩,⟨Z1924,(R Z6338 u47 47),Z1924,Z1924⟩,⟨(R u57 Z2928 57),Z7179,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2215 u47 47),Z6720,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u108 Z3090 108),Z7309,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4372 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1419 u32 32),(R (R Z5597 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2576,Z6905,Z2576,Z2576⟩,⟨Z3355,Z7502,Z3355,Z3355⟩⟩,⟨⟨Z943,(R Z4544 u103 103),Z943,Z943⟩,⟨Z1597,Z6038,Z1597,Z1597⟩,⟨(R u117 Z2747 117),Z7003,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3586,(R Z7677 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R Z7728 u110 110),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4676,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z1743 106),(R Z6118 u74 74),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2789 117),(R Z7036 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1143,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1143,Z1143⟩,⟨Z1973,(R Z6478 u110 110),Z1973,Z1973⟩,⟨(R u57 Z2951 57),Z7218,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4210 u103 103),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1315,Z5423,Z1315,Z1315⟩,⟨(R u108 Z2278 108),Z6785,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3177,(R Z7410 u64 64),Z3177,Z3177⟩⟩,⟨⟨Z758,(R (R Z4436 u32 32) u96 96),Z758,Z758⟩,⟨Z1472,(R (R Z5630 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2659,Z6935,Z2659,Z2659⟩,⟨Z3424,(R Z7564 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,(R (R Z7793 u64 64) u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1817 u103 103),Z6206,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2892 120),(R Z7086 u74 74),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z264,Z3910,Z264,Z264⟩,⟨Z1169,(R Z5211 u103 103),Z1169,Z1169⟩,⟨(R Z2055 u56 56),Z6578,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3002 57),Z7248,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4272 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1364,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨(R Z2344 u110 110),Z6831,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7442,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4460 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1507,(R (R Z5652 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u120 Z2703 120),(R Z6956 u47 47),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3762,(R (R Z7839 u64 64) u110 110),(R u4 Z151 4)⟩,⟨Z1076,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R Z6284 u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2909 120),(R Z7138 u74 74),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4098 u79 79),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u120 Z1212 120),Z5289,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),(R (R Z6692 u47 47) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3040 121),(R Z7280 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z614,Z4324,Z614,Z614⟩,⟨Z1388,Z5563,Z1388,Z1388⟩,⟨Z2469,(R Z6873 u64 64),Z2469,Z2469⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7473 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z913,Z4504,Z913,Z913⟩,⟨Z1565,Z5974,Z1565,Z1565⟩,⟨(R u53 Z2732 53),Z6982,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3551,(R Z7651 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1117,Z5065,Z1117,Z1117⟩,⟨Z1935,Z6350,Z1935,Z1935⟩,⟨(R u121 Z2933 121),(R Z7187 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4156,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1276 121),(R (R Z5351 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2220 108),(R Z6727 u110 110),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u108 Z3094 108),Z7344,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4380 u103 103),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1424,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1424,Z1424⟩,⟨Z2599,Z6910,Z2599,Z2599⟩,⟨Z3373,(R Z7511 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z952,(R Z4596 u112 112),Z952,Z952⟩,⟨(R (R Z1603 u79 79) u96 96),Z6058,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2753,(R Z7008 u64 64),Z2753,Z2753⟩,⟨Z3594,Z7688,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R Z7740 u64 64),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z4702,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1761,(R Z6142 u74 74),Z1761,Z1761⟩,⟨(R u53 Z2819 53),(R (R Z7050 u47 47) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,(R (R Z5126 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1984,(R Z6492 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2974 121),Z7227,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4224,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1335 u74 74),(R (R Z5435 u32 32) u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2295,Z6791,Z2295,Z2295⟩,⟨(R Z3182 u64 64),Z7423,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4440 u32 32) u96 96),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1476,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1476,Z1476⟩,⟨Z2663,Z6940,Z2663,Z2663⟩,⟨Z3445,(R Z7575 u47 47),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3737,(R Z7799 u110 110),Z88⟩,⟨(R u53 Z1038 53),(R Z4963 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1828 4),(R Z6224 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2897 120),(R (R Z7103 u74 74) u110 110),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z277,(R Z4064 u79 79),Z277,Z277⟩,⟨Z1176,(R (R Z5238 u32 32) u96 96),Z1176,Z1176⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6600 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z3012 57),Z7259,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4286 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1370,(R (R Z5519 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2350,(R Z6836 u47 47),Z2350,Z2350⟩,⟨Z3247,(R Z7450 u47 47),Z3247,Z3247⟩⟩,⟨⟨Z864,(R (R Z4464 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5730 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2707,Z6962,Z2707,Z2707⟩,⟨Z3506,(R Z7614 u110 110),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3778,(R (R Z7849 u47 47) u110 110),(R u4 Z155 4)⟩,⟨Z1093,(R Z5001 u79 79),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z6298,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2916 57),(R (R Z7148 u74 74) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4114 u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R (R Z5314 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R Z6705 u47 47) u64 64),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R Z3074 u64 64),(R Z7290 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4344 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1392,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1392,Z1392⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z6886 u74 74),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3331,(R (R Z7483 u47 47) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z917,(R Z4524 u103 103),Z917,Z917⟩,⟨Z1569,Z5994,Z1569,Z1569⟩,⟨(R u117 Z2738 117),(R Z6989 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3570,Z7660,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R Z5077 u103 103),Z1123,Z1123⟩,⟨Z1942,Z6374,Z1942,Z1942⟩,⟨(R u121 Z2937 121),Z7193,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4167,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1282,Z5357,Z1282,Z1282⟩,⟨(R u108 Z2224 108),(R Z6736 u74 74),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3098 108),(R Z7361 u64 64),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z707,Z4398,Z707,Z707⟩,⟨Z1436,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1436,Z1436⟩,⟨Z2608,Z6915,Z2608,Z2608⟩,⟨Z3382,(R Z7519 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z961,Z4604,Z961,Z961⟩,⟨(R u1 Z1674 1),(R Z6085 u110 110),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2761 53),(R Z7015 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3603,Z7699,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7709 u47 47),(R u1 Z12 1)⟩,⟨Z969,Z4632,Z969,Z969⟩,⟨(R u65 Z1703 65),(R Z6098 u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7023 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3858,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,Z5107,Z1128,Z1128⟩,⟨Z1954,Z6402,Z1954,Z1954⟩,⟨(R u121 Z2943 121),Z7200,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4180,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R Z5368 u103 103),Z1300,Z1300⟩,⟨Z2233,Z6758,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7392 u47 47) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4424 u32 32) u96 96),Z716,Z716⟩,⟨(R Z1445 u96 96),(R (R Z5622 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2633,Z6923,Z2633,Z2633⟩,⟨Z3412,(R Z7530 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R (R Z7765 u64 64) u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4908 u32 32) u79 79) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1790,(R (R Z6168 u64 64) u74 74),Z1790,Z1790⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7073 u74 74),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1160,(R Z5142 u103 103),Z1160,Z1160⟩,⟨Z2030,(R Z6521 u47 47),Z2030,Z2030⟩,⟨(R u121 Z2979 121),Z7238,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z514,(R (R Z4261 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1340 u74 74),(R (R Z5442 u32 32) u96 96),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R Z2319 u47 47),(R Z6805 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3207 u110 110),Z7434,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z4446 u32 32) u96 96),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1495,(R (R Z5641 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2681,Z6946,Z2681,Z2681⟩,⟨Z3469,Z7582,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3745,(R Z7822 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),Z6238,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2902 120),(R Z7119 u74 74),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z301,(R (R (R Z4072 u32 32) u79 79) u96 96),Z301,Z301⟩,⟨Z1181,(R (R Z5244 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6646,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3027 121),Z7266,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4302,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1377,(R (R Z5535 u103 103) u112 112),Z1377,Z1377⟩,⟨(R (R Z2373 u14 14) u42 42),Z6848,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨Z3260,Z7459,Z3260,Z3260⟩⟩,⟨⟨Z891,(R Z4470 u103 103),Z891,Z891⟩,⟨(R u78 Z1536 78),Z5805,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u53 Z2722 53),(R Z6970 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3539,Z7634,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3787,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R (R Z5040 u79 79) u112 112),Z1104,Z1104⟩,⟨(R u117 Z1914 117),Z6322,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2922 57),Z7173,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4138 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6716,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u108 Z3086 108),(R Z7303 u110 110),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4369 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1410,(R (R Z5593 u32 32) u96 96),Z1410,Z1410⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6900 u64 64) u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,Z7499,Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z4534 u103 103),Z940,Z940⟩,⟨Z1590,(R Z6026 u64 64),Z1590,Z1590⟩,⟨(R u117 Z2743 117),(R Z6997 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3582,Z7671,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R Z7720 u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4654 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1735,(R Z6106 u74 74),Z1735,Z1735⟩,⟨(R u117 Z2786 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3862,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1137,Z1137⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u57 Z2947 57),Z7208,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4198,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1310,(R Z5401 u112 112),Z1310,Z1310⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6781,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7404,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4428 u32 32) u96 96) u103 103),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1469,(R (R Z5626 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2646,(R Z6931 u64 64),Z2646,Z2646⟩,⟨Z3418,(R Z7554 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7786 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1814 u103 103),Z6182,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2847 117),(R (R Z7079 u47 47) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3884,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1165,(R Z5176 u112 112),Z1165,Z1165⟩,⟨Z2041,Z6546,Z2041,Z2041⟩,⟨Z2999,(R Z7245 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R Z540 u79 79),Z4266,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1349,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1349,Z1349⟩,⟨Z2334,(R Z6826 u47 47),Z2334,Z2334⟩,⟨(R (R Z3232 u47 47) u64 64),Z7438,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4452 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1499,(R (R Z5646 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u120 Z2697 120),Z6952,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3475,(R Z7593 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3758,(R (R Z7831 u47 47) u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6266,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R u120 Z2906 120),(R Z7128 u74 74),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4088 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5263 u103 103),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2121 121),Z6666,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),(R Z7275 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R (R Z4318 u32 32) u96 96),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1385,(R Z5541 u103 103),Z1385,Z1385⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6860 u47 47),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨(R u120 Z3292 120),(R Z7470 u110 110),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z901,Z4491,Z901,Z901⟩,⟨(R Z1548 u96 96),Z5962,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3547,(R Z7642 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1114,(R Z5055 u79 79),Z1114,Z1114⟩,⟨Z1929,(R Z6340 u47 47),Z1929,Z1929⟩,⟨(R u57 Z2929 57),Z7182,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4143,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2216 108),Z6721,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3091,Z7332,Z3091,Z3091⟩⟩,⟨⟨(R u78 Z692 78),Z4374,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1420 u32 32),(R (R (R Z5599 u32 32) u96 96) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2581,Z6906,Z2581,Z2581⟩,⟨Z3357,Z7504,Z3357,Z3357⟩⟩,⟨⟨Z945,(R Z4546 u103 103),Z945,Z945⟩,⟨(R (R Z1600 u79 79) u96 96),Z6042,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u117 Z2748 117),(R Z7005 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3589,(R (R Z7682 u47 47) u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R (R Z7729 u64 64) u110 110),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4682,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z1746 106),(R Z6122 u74 74),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2806,(R Z7038 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z208 65),Z3868,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1146,(R (R Z5121 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z1974 u110 110),(R Z6484 u47 47),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2953 57),Z7221,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4212 u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1316,(R (R Z5431 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6786,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R Z3179 u64 64),Z7412,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z765,(R (R Z4437 u32 32) u96 96),Z765,Z765⟩,⟨Z1473,(R (R Z5631 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2660,Z6936,Z2660,Z2660⟩,⟨Z3425,(R (R Z7565 u47 47) u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,(R Z7794 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4951 u79 79),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1818,Z6210,Z1818,Z1818⟩,⟨(R u120 Z2893 120),(R (R Z7091 u74 74) u110 110),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u78 Z268 78),Z3914,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1172,(R (R Z5222 u32 32) u96 96),Z1172,Z1172⟩,⟨(R Z2056 u56 56),(R Z6592 u47 47),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3003 57),(R Z7253 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4280,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1365,(R (R Z5515 u32 32) u96 96),Z1365,Z1365⟩,⟨(R Z2345 u110 110),Z6832,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3237 u47 47),(R Z7443 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4461 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1509,(R Z5655 u103 103),Z1509,Z1509⟩,⟨(R u120 Z2704 120),Z6957,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3501,(R Z7601 u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3763,(R Z7840 u47 47),(R u4 Z152 4)⟩,⟨Z1087,(R Z4994 u79 79),Z1087,Z1087⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6286,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u120 Z2910 120),(R Z7139 u74 74),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z334,(R Z4100 u79 79),Z334,Z334⟩,⟨(R u120 Z1215 120),Z5290,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2128 121),(R Z6694 u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3041 121),(R Z7282 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z615,(R Z4326 u103 103),Z615,Z615⟩,⟨Z1389,Z5564,Z1389,Z1389⟩,⟨(R (R (R Z2475 u44 44) u47 47) u64 64),(R (R Z6878 u47 47) u110 110),(R (R (R Z2475 u44 44) u47 47) u64 64),(R (R (R Z2475 u44 44) u47 47) u64 64)⟩,⟨Z3317,(R Z7475 u110 110),Z3317,Z3317⟩⟩,⟨⟨Z914,Z4506,Z914,Z914⟩,⟨Z1566,Z5978,Z1566,Z1566⟩,⟨(R u53 Z2735 53),Z6983,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3563,(R Z7656 u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3830,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,Z5071,Z1118,Z1118⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u121 Z2934 121),Z7190,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1277 121),(R Z5352 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2221 108),(R Z6730 u64 64),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u108 Z3095 108),(R Z7350 u47 47),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4388,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1429,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1429,Z1429⟩,⟨Z2601,Z6911,Z2601,Z2601⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩,⟨⟨Z954,Z4598,Z954,Z954⟩,⟨(R (R Z1604 u79 79) u96 96),Z6074,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2758 53),Z7009,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3595,(R Z7693 u110 110),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3686,(R Z7747 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4722,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1765,(R Z6146 u74 74),Z1765,Z1765⟩,⟨(R u53 Z2820 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,Z5130,Z1155,Z1155⟩,⟨Z1990,Z6494,Z1990,Z1990⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7229,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z493,(R Z4226 u112 112),Z493,Z493⟩,⟨Z1336,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1336,Z1336⟩,⟨Z2302,(R Z6792 u64 64),Z2302,Z2302⟩,⟨Z3183,Z7425,Z3183,Z3183⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R (R Z4441 u32 32) u96 96) u112 112),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1479,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1479,Z1479⟩,⟨Z2665,(R Z6942 u110 110),Z2665,Z2665⟩,⟨Z3446,Z7576,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3738,(R Z7805 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4965 u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1831 4),Z6226,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2898 120),(R Z7107 u74 74),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z281,(R Z4068 u79 79),Z281,Z281⟩,⟨Z1177,(R (R Z5239 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2083,(R Z6626 u64 64),Z2083,Z2083⟩,⟨(R u57 Z3013 57),(R Z7261 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4288 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,(R (R Z5520 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2351,Z6837,Z2351,Z2351⟩,⟨Z3254,(R Z7452 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z882,(R (R Z4465 u32 32) u96 96),Z882,Z882⟩,⟨Z1531,(R Z5741 u103 103),Z1531,Z1531⟩,⟨(R u120 Z2709 120),Z6964,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3527,(R Z7619 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u4 Z156 4)⟩,⟨Z1098,(R (R Z5010 u79 79) u103 103),Z1098,Z1098⟩,⟨(R u53 Z1885 53),Z6302,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2917 57),(R (R Z7149 u47 47) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4116 u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2189,(R (R Z6706 u47 47) u64 64),Z2189,Z2189⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7291 u47 47) u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4350,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1393,(R (R Z5589 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6892 u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,(R Z7486 u47 47),Z3335,Z3335⟩⟩,⟨⟨Z922,(R (R Z4526 u103 103) u112 112),Z922,Z922⟩,⟨Z1570,Z6002,Z1570,Z1570⟩,⟨(R u117 Z2739 117),Z6990,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3574,Z7665,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,Z5086,Z1124,Z1124⟩,⟨Z1945,Z6378,Z1945,Z1945⟩,⟨(R u121 Z2938 121),Z7195,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4168,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z5358,Z1288,Z1288⟩,⟨(R u108 Z2225 108),(R Z6740 u74 74),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3100,Z7364,Z3100,Z3100⟩⟩,⟨⟨Z708,Z4400,Z708,Z708⟩,⟨(R Z1441 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2610,(R Z6916 u64 64),Z2610,Z2610⟩,⟨Z3384,(R Z7521 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z964,Z4614,Z964,Z964⟩,⟨(R u65 Z1689 65),(R Z6086 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2762 53),Z7016,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3613,(R Z7701 u110 110),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30947 ok30947)
