import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s32410 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3391829) (lf 855787294433968166) (lf 548869)) (node (lf 3288670247) (lf 123157382692916) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301381) (lf 9150621000632472748108) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789388489) (lf 855765302590472206) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793767374980) (lf 3506559) (lf 120959030509660) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 138553766936676) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 9298240000213807661152) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 6789095454835348815892) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 963865983540641799) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 7896134304032744914996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930329) (lf 124807321747488) (lf 136904298930329) (lf 136904298930329)) (node (lf 7986798679) (lf 7969714098252183502870) (lf 7986798679) (lf 7986798679))) (node (node (lf 4093812749) (lf 1117005966346223694) (lf 4093812749) (lf 4093812749)) (node (lf 1630279) (lf 1135033558256894006) (lf 1630279) (lf 1630279)) (node (lf 827491) (lf 855765302456254476) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 990876586725834778) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3375461) (lf 12752126000) (lf 1335435)) (node (lf 12416589993) (lf 16912449590) (lf 12416589993) (lf 12416589993)) (node (lf 52232238784527) (lf 8855446074954330406990) (lf 52232238784527) (lf 52232238784527)) (node (lf 909411) (lf 84671925010446) (lf 909411) (lf 909411))) (node (node (lf 5167521805) (lf 12483338298) (lf 118760544075846) (lf 5167521805)) (node (lf 33538930286613) (lf 1116988373153005614) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 1022420478901846028) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367650955440) (lf 87970862596116) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118207768879251) (lf 1035926879268028468) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 8486511179185817124916) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 1022425978204897318) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238745) (lf 846759199626461206) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1288081172622163990) (lf 138546787287047) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 8486466154191170060422) (lf 8412643141396086767674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644037) (lf 7969687071156861091852) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408175) (lf 855787294031314976) (lf 3408175) (lf 3408175)))) (node (node (node (lf 188423) (lf 3457387) (lf 936849883871707192) (lf 188423)) (node (lf 26941189316623) (lf 126457528238156) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 1026943867054456916) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1071986468854513834) (lf 828740403070435342) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 927837190347636870) (lf 14362402902) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 9002857885867424759972) (lf 9150512897748741242926) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215052822) (lf 1022405086275698708) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023635) (lf 103364025614356) (lf 2023635) (lf 2023635))) (node (node (lf 10268893333) (lf 123154228576310) (lf 10268893333) (lf 10268893333)) (node (lf 12685090977) (lf 1035930175722176566) (lf 12685090977) (lf 12685090977)) (node (lf 6510338135) (lf 118760007295064) (lf 6510338135) (lf 6510338135)) (node (lf 14020088509751603462204) (lf 6789122479731647971354) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11476967587) (lf 1035951068658057312) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 9150548933142830039098) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 855774098549407756) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522871) (lf 936836689732173856) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 118759872987196) (lf 79791760605869320014184452)) (node (lf 8781505959783715651750) (lf 16643981396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595529) (lf 9150593984532266614870) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211047) (lf 114358739402766) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 16643981317) (lf 10805715085) (lf 10805715085)) (node (lf 11511025036863824265240) (lf 9298239972726016966702) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 1022438071759241238) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 114359142055956) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813717) (lf 112155823800325) (lf 2214813717) (lf 2214813717)) (node (lf 14161600707) (lf 125351037141046) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 15235481688) (lf 53332555735073) (lf 53332555735073)) (node (lf 3416479) (lf 8117414153830718210074) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 11677384750) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663171) (lf 963882476215369804) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 12751831052) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260741) (lf 855787294299750436) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3424599) (lf 972881984257458214) (lf 286731)) (node (lf 3825541157) (lf 136351522422836) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 963883575726997582) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803273) (lf 6124994650483552600078) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9597722763) (lf 113258757996549) (lf 108864805060676) (lf 9597722763)) (node (lf 3959857203) (lf 136355548954736) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 9298276031209849946212) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510795824) (lf 8117261028144852451348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704458261) (lf 1080959577006932014) (lf 5704458261) (lf 5704458261)) (node (lf 103916399583387) (lf 9298086853637220974644) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117012018962432152) (lf 1022435873407041568) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 6125057705276382412822) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478164998020239933460) (lf 117653516222469) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 98531217821735768226848774) (lf 7600977394952135344186) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859779) (lf 666609716973174796) (lf 1859779) (lf 1859779)) (node (lf 3440925) (lf 6125057710773940551712) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3506533) (lf 11811930160) (lf 1597603)) (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 9298185947122674466894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 614443) (lf 855771899660337166) (lf 614443) (lf 614443))) (node (node (lf 112159649513604) (lf 13690830855) (lf 8560262142076933308496) (lf 112159649513604)) (node (lf 93091568025198314593337364) (lf 9297996778346138517550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 124803965763596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 958515) (lf 855775198597922836) (lf 958515) (lf 958515))) (node (node (lf 117657878806662) (lf 1116991672560844852) (lf 117657878806662) (lf 117657878806662)) (node (lf 139100906021045) (lf 8855464075059188760628) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402717) (lf 1022424879364341808) (lf 8389402717) (lf 8389402717)) (node (lf 1121531563521933528) (lf 1044939577221775382) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 270361) (lf 1026938369496236039) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 9298086856935755857978) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 84671790792716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 882809991307231264) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3408241) (lf 882809993186279484) (lf 1237127)) (node (lf 97318524510375) (lf 13825114190) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1035953265466703956) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 8117414147233648443406) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 15033491552) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 1035923578652622894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1022420479438716948) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 104463537520660) (lf 1728691) (lf 1728691))) (node (node (lf 10805780629) (lf 136348368306230) (lf 10805780629) (lf 10805780629)) (node (lf 104466222612656) (lf 1008918473160097846) (lf 104466222612656) (lf 104466222612656)) (node (lf 6376054863) (lf 1022435875957178438) (lf 6376054863) (lf 6376054863)) (node (lf 139104597409980) (lf 8117288053041151606810) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 8338730055520019054755) (lf 1135030260326170720) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 8855446063959214129210) (lf 14564335817) (lf 14564335817)) (node (lf 135805189808295) (lf 96766418878476) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 118757993938976) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3375485) (lf 127555966140476) (lf 1384583)) (node (lf 8781505959233624260750) (lf 126458199326806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 9298185951520720978006) (lf 123709085556937) (lf 123709085556937)) (node (lf 909415) (lf 9530228750) (lf 909415) (lf 909415))) (node (node (lf 14027071633) (lf 16912449541) (lf 14027071633) (lf 14027071633)) (node (lf 12416622761) (lf 7527109350565335220276) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 1022405086678351898) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549861) (lf 120956211920916) (lf 16980549861) (lf 16980549861))) (node (node (lf 1812111373) (lf 1026932871938015237) (lf 1812111373) (lf 1812111373)) (node (lf 55530505183301) (lf 138546787287094) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600452128) (lf 1859678) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 891817190159335450) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952419553286) (lf 117659421818926) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 51132727140421) (lf 1135019264605585484) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642281) (lf 936825694615896076) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 990896382632755236) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 12752044070) (lf 1138821)) (node (lf 7046897705) (lf 13825065014) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1117005965339295822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 7231799294908138962958) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403045515) (lf 11678048302) (lf 8560262135479863541828) (lf 10403045515)) (node (lf 12148170915) (lf 6862999539014284247086) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 9298276037806919712880) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 6125039689778361270292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83572884127876) (lf 918833288956182580) (lf 83572884127876) (lf 83572884127876)) (node (lf 855787295844221098) (lf 1080962874132299828) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832722075) (lf 15235022880) (lf 14832722075) (lf 14832722075)) (node (lf 66527500640313) (lf 7305658333195195957270) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6375612443) (lf 125351037140999) (lf 6375612443) (lf 6375612443)) (node (lf 127007486189767) (lf 8412634134196832010298) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 6936651388628737638412) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 747685505382268960) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3424615) (lf 846777891324133432) (lf 172037)) (node (lf 10994520702000933650442) (lf 131953878499386) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912858300559) (lf 9298239990318203011150) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941707) (lf 720654012013346830) (lf 1941707) (lf 1941707))) (node (node (lf 5301985295) (lf 13825064967) (lf 127557308317776) (lf 5301985295)) (node (lf 101716973740197) (lf 8412634127599762243630) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 1022405085873045518) (lf 48934106587159) (lf 48934106587159)) (node (lf 811059) (lf 855785094202720276) (lf 811059) (lf 811059))) (node (node (lf 3825410071) (lf 102263507337270) (lf 3825410071) (lf 3825410071)) (node (lf 12819316910) (lf 9298194940028278063156) (lf 12819316910) (lf 12819316910)) (node (lf 8389369933) (lf 15235153968) (lf 8389369933) (lf 8389369933)) (node (lf 1121531562716496056) (lf 936831192174034966) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6509830161) (lf 1080981567373705302) (lf 6509830161) (lf 6509830161)) (node (lf 5973286981) (lf 1035930175722389562) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 6936696424625011425292) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 12751994912) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598023) (lf 3391859) (lf 104466221875260) (lf 598023)) (node (lf 105015240155279) (lf 131955220676686) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 1117019159478976596) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 936853185627815950) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 15301927012) (lf 5435957261) (lf 5435957261)) (node (lf 11437512781245968695318) (lf 8265105211006091182126) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804116066455) (lf 124804502634516) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131109) (lf 7674728321559367811092) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 14563942553) (lf 14563942553)) (node (lf 103366442483872) (lf 1135019264605519926) (lf 103366442483872) (lf 103366442483872)) (node (lf 1843297) (lf 1022435876628267088) (lf 1843297) (lf 1843297)) (node (lf 210014640652382) (lf 747682206847385626) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10773132748219717271556) (lf 1117018059967332357) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302231115) (lf 8855473085556978401338) (lf 5302231115) (lf 5302231115)) (node (lf 9076843046387410583718) (lf 8117414146134136815628) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 127554087092256) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3473789) (lf 936857586895552582) (lf 1384581)) (node (lf 11216124826914795094032) (lf 125359358771296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178579089) (lf 9298276023513268551766) (lf 132505178579089) (lf 132505178579089)) (node (lf 909359) (lf 6789077440436839301140) (lf 909359) (lf 909359))) (node (node (lf 10134659219) (lf 810743599364210734) (lf 10134659219) (lf 10134659219)) (node (lf 136901614280857) (lf 8486340042399976734772) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297584074776) (lf 1022431474957811738) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023543) (lf 855768601662275606) (lf 2023543) (lf 2023543))) (node (node (lf 6241345549) (lf 1135019264605519877) (lf 6241345549) (lf 6241345549)) (node (lf 97926681115941660810297348) (lf 1080981565829988406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 6493893502061884063756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293449) (lf 104463940173850) (lf 3293449) (lf 3293449))) (node (node (lf 127005338427555) (lf 136351119769646) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947140) (lf 9150548943038434689100) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835916005) (lf 990868890144440332) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 936838888755429412) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 846773493277622320) (lf 1204359)) (node (lf 15637749927) (lf 15301640246) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 8855401038958056620110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909421) (lf 5903651735997144842254) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 442373) (lf 13154107460) (lf 13624369291)) (node (lf 837768498751226002) (lf 918829986595913774) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076869) (lf 1022401787203895308) (lf 51133264076869) (lf 51133264076869)) (node (lf 1085498367919587536) (lf 7231844334202947633172) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 98961684070407) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 8412679166894570913844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120960373571738) (lf 1022425978070679588) (lf 120960373571738) (lf 120960373571738)) (node (lf 13872496542763149099064) (lf 7969822184643240591382) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127759) (lf 136347495596039) (lf 1812127759) (lf 1812127759)) (node (lf 127008023044291) (lf 9298077849736501100602) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 5903651734897633214476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326245) (lf 855785095008026656) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3260777) (lf 104465953439800) (lf 1220741)) (node (lf 12550758563) (lf 13690896460) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 1035945568885194836) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958059) (lf 90169483231246) (lf 1958059) (lf 1958059))) (node (node (lf 113811198697611) (lf 1106004) (lf 127557845188696) (lf 113811198697611)) (node (lf 134702591025317) (lf 927837186387722286) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 1022435872199081998) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 855787293226008596) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 5637586949) (lf 5972893717) (lf 5972893717)) (node (lf 12819308721) (lf 918836583665713206) (lf 12819308721) (lf 12819308721)) (node (lf 139103322218701) (lf 15235219512) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436585663037500) (lf 990874387702579222) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1335331) (lf 1135024762902249558) (lf 1335331) (lf 1335331)) (node (lf 7047159881) (lf 8265105217603160948794) (lf 7047159881) (lf 7047159881)) (node (lf 108202919607636519910162470) (lf 7969714092754625363980) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3359031) (lf 107762877497376) (lf 3359031) (lf 3359031)))) (node (node (node (lf 598021) (lf 3539315) (lf 107764756545596) (lf 598021)) (node (lf 105015105904783) (lf 15033172052) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553901350691461298454544) (lf 1135043453861691476) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906676941) (lf 107761669537806) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956877) (lf 15436144742) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136309) (lf 9298167915131978907694) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 1022413882503069718) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 107762072190996) (lf 8389566549) (lf 8389566549))) (node (node (lf 483355) (lf 1035930177937129530) (lf 483355) (lf 483355)) (node (lf 13356277955) (lf 1026933971449659446) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1022438076188426328) (lf 53332690018337) (lf 53332690018337)) (node (lf 210014640652382) (lf 855785094605373466) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 810740302977712260) (lf 1135039055815114757) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758980235) (lf 927853679062138956) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 972881982512627724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3350935) (lf 855780697229885476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1646737) (lf 3383707) (lf 13960200272) (lf 1646737)) (node (lf 11879702673) (lf 138553498501216) (lf 11879702673) (lf 11879702673)) (node (lf 8265082710607389065360) (lf 8855473106447699329120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194287) (lf 8117243013746342936596) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 927837185984806919) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 8265060178308352278580) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 1022408385615937568) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147447) (lf 6789122477532624715798) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241394709) (lf 1008919575289135182) (lf 6241394709) (lf 6241394709)) (node (lf 8412634141899923931268) (lf 1135030259721961526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709823844512) (lf 5903624713299868942348) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293455) (lf 936833391197290522) (lf 3293455) (lf 3293455))) (node (node (lf 1035923583082487942) (lf 112162266251316) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114897932) (lf 8486529206778466173004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404841) (lf 5534689832924518449166) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244369) (lf 6789194543922755797030) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 846767995719483430) (lf 155655)) (node (lf 3825541159) (lf 125356405981236) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323589) (lf 9298194953222417596492) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 666610816484802574) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1006739467) (lf 3539327) (lf 14765506652) (lf 1006739467)) (node (lf 1080961229026295952) (lf 131956831289446) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1728595) (lf 9298276029010826690656) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 6936669407425293664276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 963865986829303854) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 8265069185507607035956) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117015867454570696) (lf 1022424878290599968) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798647) (lf 8117288050842128351254) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241296397) (lf 1135020364117164037) (lf 6241296397) (lf 6241296397)) (node (lf 56630687948871) (lf 1117024657037197366) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 7231790286609372577804) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 120956614574106) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3391845) (lf 107763951239216) (lf 1597579)) (node (lf 15637815465) (lf 112162668904506) (lf 15637815465) (lf 15637815465)) (node (lf 43435743043599) (lf 9150593980134220103758) (lf 43435743043599) (lf 43435743043599)) (node (lf 909387) (lf 6493974567954688507918) (lf 909387) (lf 909387))) (node (node (lf 9887797105876965343236) (lf 12483354682) (lf 120959567364166) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 1135002771930923054) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1022425976460066828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 855774099086278676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83573018345606) (lf 1080962874132037637) (lf 83573018345606) (lf 83573018345606)) (node (lf 8389107765) (lf 8855446060660679245876) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 1022435873809694758) (lf 6510321749) (lf 6510321749)) (node (lf 136905641238713) (lf 103364159832086) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1288081172622163982) (lf 138547525812308) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 8486466157489772093574) (lf 8486430117691059191866) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474179749) (lf 8117261023746805940236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 8117414157129253093408) (lf 3457327) (lf 3457327)))) (node (node (node (lf 319495) (lf 3506539) (lf 990893079400251448) (lf 319495)) (node (lf 11142328842871013457958) (lf 131955086458956) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1071971074416656526) (lf 1035951066443415636) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1941613) (lf 101164599672846) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 15033171973) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 9298086850338686091310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1022407285298987028) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 882809990501924884) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 125351036895237) (lf 10805780631) (lf 10805780631)) (node (lf 12685025441) (lf 1080966172666970166) (lf 12685025441) (lf 12685025441)) (node (lf 6510338127) (lf 1022425980218163268) (lf 6510338127) (lf 6510338127)) (node (lf 139104664395965) (lf 6936696432321592819738) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013838499) (lf 1080987064797626464) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 9298122885732774887482) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 90169349013516) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178809) (lf 114359947362336) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1106053) (lf 3449251) (lf 990895278423507004) (lf 1106053)) (node (lf 8781442908838841073806) (lf 16912449620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353743) (lf 9298167937122211463254) (lf 132506252353743) (lf 132506252353743)) (node (lf 925807) (lf 972855591146553358) (lf 925807) (lf 925807))) (node (node (lf 11879456909) (lf 16644087928) (lf 11879456909) (lf 11879456909)) (node (lf 94300641405253634983526424) (lf 9298276001523035996206) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 124804636852246) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 972858889681436692) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214813709) (lf 112159112200268) (lf 2214813709) (lf 2214813709)) (node (lf 8338874188302428700867) (lf 126450682986550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 14764761180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3482023) (lf 846761398649716762) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 102266258800686) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1008918473160163404) (lf 1663115) (lf 1663115)) (node (lf 66527500738633) (lf 882782499087351820) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342661) (lf 846766896207855652) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 990896382766972966) (lf 286739)) (node (lf 7046766629) (lf 138550545711156) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 1008919572671791182) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803241) (lf 6789077437138304417806) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403029131) (lf 9060384773) (lf 7969930296323065118788) (lf 10403029131)) (node (lf 3557187603) (lf 138554572243056) (lf 3557187603) (lf 3557187603)) (node (lf 1761491) (lf 9150666050922397696102) (lf 1761491) (lf 1761491)) (node (lf 132507192074449) (lf 693635712783958036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5704687637) (lf 1135002771930857477) (lf 5704687637) (lf 5704687637)) (node (lf 105015911276715) (lf 1008905279020630068) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150593986187843141784) (lf 1022438072430329888) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781975) (lf 6936714444521079078934) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998019837231116) (lf 117656804573268) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 113812943986883) (lf 918836584202731578) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 855774099891585056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 855787295641927736) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 123157785346106) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929432590) (lf 8855473096552094679118) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13355938164704931299370) (lf 7231844330904412749838) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 112159850864772) (lf 13691314252) (lf 118761215164496) (lf 112159850864772)) (node (lf 93091568007182266614972436) (lf 7600977388355065577518) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726246480931749908) (lf 1044959917515800588) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7231871355800711905300) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 1116991671687872519) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 9150611980239078457396) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 1022425978875985968) (lf 68725718556749) (lf 68725718556749)) (node (lf 1121531563521933496) (lf 12751912982) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 270353) (lf 1026938371845161046) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 963872580610719802) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 6051252709085342334988) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260721) (lf 990896382364319776) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3457393) (lf 936853188714823740) (lf 1368199)) (node (lf 105015240155307) (lf 117661569302606) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1080989262411497556) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 846754801579950094) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957263) (lf 15301640197) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 1080959575597416494) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 124807321649172) (lf 119311441649815) (lf 119311441649815)) (node (lf 1108019663920054450) (lf 1044939577087557652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12416393365) (lf 138546787041285) (lf 12416393365) (lf 12416393365)) (node (lf 104466222612640) (lf 1026932871938015286) (lf 104466222612640) (lf 104466222612640)) (node (lf 6376054863) (lf 124807858077766) (lf 6376054863) (lf 6376054863)) (node (lf 139104597278908) (lf 720660609083113498) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 1351717) (lf 1135030260460388448) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 9298167921729048674362) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394310) (lf 828739303558807564) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 990879885260718112) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3391869) (lf 972885284402954308) (lf 1646727)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 9150621006130030886998) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449927759) (lf 127552879132686) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 16912523388) (lf 14027202705) (lf 14027202705)) (node (lf 12416622745) (lf 837768492375031860) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1022413882771505178) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549813) (lf 9932881940) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093861909) (lf 1080976068271767557) (lf 4093861909) (lf 4093861909)) (node (lf 55531042086981) (lf 1008923970718318646) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944727638820388896) (lf 15571116136) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3211529) (lf 936853186433122330) (lf 3211529) (lf 3211529))) (node (node (lf 96218610196643) (lf 123156980039726) (lf 96218610196643) (lf 96218610196643)) (node (lf 44535388872717) (lf 8265105227498765598796) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 114358605185036) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 104464611262500) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 936839988267057190) (lf 1204357)) (node (lf 11342766245) (lf 688182) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1135020364117213262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 7969669057857863204878) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476787339) (lf 12080021509) (lf 118760409858116) (lf 11476787339)) (node (lf 12148170899) (lf 8264952088618760306734) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 1022395190134030348) (lf 1728659) (lf 1728659)) (node (lf 132507057856689) (lf 6789122476433113088020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 810731505810817156) (lf 927840488210939956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855787295844221082) (lf 1116991671688134708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14765670602) (lf 1022408385884373028) (lf 14765670602) (lf 14765670602)) (node (lf 13872496543863466164312) (lf 91269531746326) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214780943) (lf 131948912214021) (lf 2214780943) (lf 2214780943)) (node (lf 127008023060679) (lf 8486421110491804434490) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 855766401967898636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 7674638256163890004000) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3457383) (lf 103366441533496) (lf 303109)) (node (lf 11745452195) (lf 136351925076026) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 9298276019115222040654) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941675) (lf 87970459942926) (lf 1941675) (lf 1941675))) (node (node (lf 81605370723237347941498886) (lf 688133) (lf 990910671586295896) (lf 81605370723237347941498886)) (node (lf 103915996995749) (lf 8486421103894734667822) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775721031) (lf 1022413881966198798) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 7231952420594004721684) (lf 679987) (lf 679987))) (node (node (lf 5972893719) (lf 112155286749189) (lf 5972893719) (lf 5972893719)) (node (lf 12819341497) (lf 9150666023434607001652) (lf 12819341497) (lf 12819341497)) (node (lf 15101305037) (lf 1022420481854636088) (lf 15101305037) (lf 15101305037)) (node (lf 1121530463204868280) (lf 114359276273686) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15100813465) (lf 1117010363385823237) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 1080966172667183162) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 855771899526119436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473717) (lf 7305793446681575456800) (lf 3473717) (lf 3473717)))) (node (node (node (lf 139269) (lf 3424627) (lf 1044939579771912252) (lf 139269)) (node (lf 131404458762415) (lf 136353267253326) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 1135033558256894036) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980517101) (lf 990896381156360206) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288604689) (lf 15435874309) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 9298122879135705120814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108004270019068102) (lf 9932922900) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8121131093) (lf 8117450179329202356244) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 102263507550266) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 113255335444534) (lf 1597507) (lf 1597507)) (node (lf 53332690051161) (lf 124808529166416) (lf 53332690051161) (lf 53332690051161)) (node (lf 25636552814) (lf 855780696558796826) (lf 25636552814) (lf 25636552814))) (node (node (lf 10773348921001831055364) (lf 1117018059967332359) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893214411) (lf 9150620990736868098106) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 846753702068322316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473723) (lf 6936723459416915230756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3506557) (lf 108864402604102) (lf 1646725)) (node (lf 1369155862660448272) (lf 126458870415456) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132506252353737) (lf 8486529217773582450784) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449731119) (lf 6936651393026784149524) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 95666437537838) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 8855274923874838855732) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297449857048) (lf 1022438072027676698) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991351) (lf 8117261029244364079126) (lf 991351) (lf 991351))) (node (node (lf 6241624091) (lf 113258758045774) (lf 6241624091) (lf 6241624091)) (node (lf 125907840311491) (lf 1117010363385823286) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709622460577) (lf 855762003921321996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326217) (lf 1044939577490210842) (lf 3326217) (lf 3326217))) (node (node (lf 783718705347707014) (lf 138550143057966) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344237589254090412032012) (lf 9298122895628379537484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108608659625) (lf 120955675049996) (lf 128108608659625) (lf 128108608659625)) (node (lf 3490125) (lf 118758262374436) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 103365904662576) (lf 1335431)) (node (lf 11879653541) (lf 15435874358) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9150548944137946316878) (lf 1695823) (lf 1695823)) (node (lf 893027) (lf 855768601125404686) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 1089590) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 1482805) (lf 927837185984872494) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 1022405085738827788) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919587504) (lf 7674566191972782178324) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3691192343) (lf 1026919677798285317) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 8855401024664405458996) (lf 1548349) (lf 1548349)) (node (lf 14094516378) (lf 1044959919126413348) (lf 14094516378) (lf 14094516378)) (node (lf 136905775456473) (lf 828744801116946454) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6375563287) (lf 136348502523988) (lf 6375563287) (lf 6375563287)) (node (lf 127008023109831) (lf 927843783457488954) (lf 127008023109831) (lf 127008023109831)) (node (lf 134706081112293) (lf 6789095450437302304780) (lf 134706081112293) (lf 134706081112293)) (node (lf 3162407) (lf 7969822190140798730272) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3309929) (lf 1044939579503476792) (lf 1351813)) (node (lf 12550758539) (lf 117661435084876) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 1080981565829988436) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859787) (lf 855775198195269646) (lf 1859787) (lf 1859787))) (node (node (lf 783705509597364358) (lf 14362001413) (lf 14764720220) (lf 783705509597364358)) (node (lf 134702591025301) (lf 7896134300734210031662) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 124804099981326) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 7231970434992514236436) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 8926167094) (lf 3825475609) (lf 3825475609)) (node (lf 12819308705) (lf 102260219002934) (lf 12819308705) (lf 12819308705)) (node (lf 138553499295948) (lf 124807321976892) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436585662906428) (lf 120956346138646) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 2617548835) (lf 1026943869269082208) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8412679170193105797178) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 8117288045344570212364) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 891800693458386976) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204817) (lf 3252619) (lf 108864268189756) (lf 204817)) (node (lf 105015105872015) (lf 15301640276) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573325) (lf 8412724221582542372950) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484301) (lf 891790797853736974) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805715087) (lf 16107044869) (lf 10805715087) (lf 10805715087)) (node (lf 66524279136297) (lf 8486529190285791756334) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270018969750) (lf 1022425977131155478) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389566517) (lf 891794096388620308) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 1080966174076698682) (lf 12550627475) (lf 12550627475)) (node (lf 13624713411) (lf 1117005965339246646) (lf 13624713411) (lf 13624713411)) (node (lf 53332689952801) (lf 124809066037336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162371) (lf 828747000140202010) (lf 3162371) (lf 3162371))) (node (node (lf 1026913085091496068) (lf 1135043453861691397) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893198019) (lf 8855365009061525962828) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 990896381022142476) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 6936804524210208047140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3408255) (lf 118760007254104) (lf 1384601)) (node (lf 16174686383) (lf 126459138850916) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 9150621011627589025888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911055) (lf 675621314274443284) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 927837189810274350) (lf 12013723795) (lf 12013723795)) (node (lf 1414163272303001642) (lf 8486421107193269551156) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136903762043081) (lf 1022413883174158368) (lf 136903762043081) (lf 136903762043081)) (node (lf 974951) (lf 6936696430122569564182) (lf 974951) (lf 974951))) (node (node (lf 4093911053) (lf 1026933971449659397) (lf 4093911053) (lf 4093911053)) (node (lf 1026930679425286276) (lf 1117018059967332406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709823778976) (lf 6051198665889813790732) (lf 123709823778976) (lf 123709823778976)) (node (lf 3195157) (lf 114359544709146) (lf 3195157) (lf 3195157))) (node (node (lf 1035923583015338118) (lf 113261777895476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301387) (lf 8855464088253328293964) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915977) (lf 5682263785514463297550) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260753) (lf 8560081975002093977638) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 286727) (lf 3490133) (lf 103365233573926) (lf 286727)) (node (lf 7046766631) (lf 126455917625396) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 9150666036628746534988) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 81373390077966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885787659) (lf 1089543) (lf 1556574) (lf 2885787659)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 8855473108646722584676) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 855768601528057876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3556941843) (lf 1008901983103090734) (lf 3556941843) (lf 3556941843)) (node (lf 105016045559963) (lf 8486430114392524308532) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627905540248) (lf 1022425977802244128) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 720658410059857942) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241624085) (lf 1135020364721520718) (lf 6241624085) (lf 6241624085)) (node (lf 98530627489893313900199942) (lf 1135039055815114806) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876195) (lf 7674512144379207122956) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 10335535130) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3424613) (lf 108863462883376) (lf 1335443)) (node (lf 15637881001) (lf 113262180548666) (lf 15637881001) (lf 15637881001)) (node (lf 52232104501263) (lf 9298167932724164952142) (lf 52232104501263) (lf 52232104501263)) (node (lf 909355) (lf 6789122473134578204686) (lf 909355) (lf 909355))) (node (node (lf 79174300680324) (lf 13690830853) (lf 13288325190) (lf 79174300680324)) (node (lf 33538661720085) (lf 7600896323561772761134) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 1022431474018287628) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974965) (lf 90169885884436) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 1080962875541815348) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107381) (lf 9298167918430513791028) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057741) (lf 1044959919260631078) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905641107641) (lf 990896381693231126) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1288081172219478030) (lf 1008923973335646294) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1646665) (lf 8855364999165921312826) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 693631314737446924) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178801) (lf 846764697184600096) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3285391) (lf 120958627840056) (lf 581639)) (node (lf 11142328842871013457934) (lf 136353133035596) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1071971074416623758) (lf 1080987063388209236) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584194661) (lf 855787292823355406) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 15033475168) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 963865983540953134) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1022413882368851988) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 972881983049498644) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 125353251864630) (lf 12416393367) (lf 12416393367)) (node (lf 12416589985) (lf 1116994970222805046) (lf 12416589985) (lf 12416589985)) (node (lf 6510338127) (lf 15235317828) (lf 6510338127) (lf 6510338127)) (node (lf 139104127525053) (lf 855771900465643546) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476983971) (lf 1080987064931844192) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 8412724206189379584058) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 855775198061051916) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 8117540257918819696672) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3187075) (lf 120958896275516) (lf 1187975)) (node (lf 8781505959783715651726) (lf 123159664394326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085573265) (lf 8486529212276024311894) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211023) (lf 118756785979406) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 16643981319) (lf 14026940557) (lf 14026940557)) (node (lf 11511308765289750265880) (lf 98961684086836) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769431) (lf 1044959918186889238) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 118757188632596) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093911067) (lf 112159246417996) (lf 4093911067) (lf 4093911067)) (node (lf 1613893) (lf 131948912214070) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 15235514460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 103364428267546) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 112161863598126) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 1080976068271833164) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 107761535320076) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 103365099356196) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3211609) (lf 104464745480230) (lf 548899)) (node (lf 3825606697) (lf 12482723894) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 1026933971449708622) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063176) (lf 6936651389728249266190) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 8926167047) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 3959873587) (lf 138555109113976) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 9298240003512342544486) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 8559982885914686996500) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83418980840614172431630340) (lf 98964972421172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276699) (lf 1026919677798547508) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454455960) (lf 124805307940896) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136356019618006) (lf 855774099220496406) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2214813719) (lf 125351037140997) (lf 2214813719) (lf 2214813719)) (node (lf 118210990497987) (lf 7896125300132025040954) (lf 118210990497987) (lf 118210990497987)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 90170691190816) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3359079) (lf 7231970454783723536440) (lf 1089541)) (node (lf 3959775267) (lf 125356808634426) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644899552838074382) (lf 9298194954321929224270) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 7969714093854136991758) (lf 1958125) (lf 1958125))) (node (node (lf 1171471) (lf 13825064965) (lf 120960238452816) (lf 1171471)) (node (lf 93091568025196665124454420) (lf 7896125293534955274286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 15234859020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 91269397528596) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 1135006070465789957) (lf 1677910037) (lf 1677910037)) (node (lf 138551150198964) (lf 8855473082258443518004) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241820749) (lf 1022431476434206768) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 107762206408726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 794657) (lf 1035945571099918422) (lf 794657) (lf 794657)) (node (lf 7047028807) (lf 1008908577555513402) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 6493974566855176880140) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309873) (lf 104464342827040) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3482023) (lf 972881985733853244) (lf 1630343)) (node (lf 97318524510351) (lf 123159127523406) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1117018059967332436) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 103363622961166) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731789) (lf 15301910628) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1116988373153251374) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1022431474555158548) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 12751896596) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 138547391594550) (lf 14563877013) (lf 14563877013)) (node (lf 104466222547104) (lf 1080976068271767606) (lf 104466222547104) (lf 104466222547104)) (node (lf 778327) (lf 1044959921408114758) (lf 778327) (lf 778327)) (node (lf 139104060407996) (lf 87971265249306) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 55528894275619) (lf 1035953267547095140) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638143177) (lf 8486529196882861523002) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394278) (lf 101164465455116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 120957017227296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3416479) (lf 1044942878441013316) (lf 1187973)) (node (lf 1369121227842846736) (lf 136353804124246) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 132506252353741) (lf 9150666042126304673878) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 16912449543) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 7896044232040197341236) (lf 16711622837) (lf 16711622837)) (node (lf 103971162662587912732344344) (lf 1022420479841370138) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 127553281785876) (lf 16443547829) (lf 16443547829))) (node (node (lf 6241345557) (lf 1080976069681348684) (lf 6241345557) (lf 6241345557)) (node (lf 97926090784102505085681668) (lf 1026938369496236086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 5460875833932270125068) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227913) (lf 972881983452151834) (lf 3227913) (lf 3227913))) (node (node (lf 127004935774371) (lf 125356003328046) (lf 127004935774371) (lf 127004935774371)) (node (lf 51132727140365) (lf 8486466156383682871372) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205353373736) (lf 8117540246923703418892) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342663) (lf 1044939578161299492) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 120957419880486) (lf 1335429)) (node (lf 11879653543) (lf 14362001462) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 8265105228598277226574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 675618015739559950) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624270987) (lf 12080685108) (lf 990899676470018116) (lf 13624270987)) (node (lf 12550824099) (lf 8855247898978539700270) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 1022398488668962828) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057660081) (lf 6936696429023057936404) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 98966046916740) (lf 98961684070405) (lf 98966046916740) (lf 98966046916740)) (node (lf 855787295844155546) (lf 1135006070466052148) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14765670554) (lf 1022418281489170468) (lf 14765670554) (lf 14765670554)) (node (lf 13872496543863466164280) (lf 855780696290361366) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6375612439) (lf 136347495596037) (lf 6375612439) (lf 6375612439)) (node (lf 118211393151171) (lf 8855355991966666555450) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598382910851810972958756) (lf 8117243009348296425484) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260709) (lf 792721501656055840) (lf 3260709) (lf 3260709)))) (node (node (node (lf 565253) (lf 3539303) (lf 882809992917844024) (lf 565253)) (node (lf 12550791339) (lf 138550948364346) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1008923970718318676) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958115) (lf 6125057700878335901710) (lf 1958115) (lf 1958115))) (node (node (lf 96216999387275) (lf 1089620) (lf 120960775323736) (lf 96216999387275)) (node (lf 103916265447573) (lf 8855355985369596788782) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 1022425976594284558) (lf 52232775720983) (lf 52232775720983)) (node (lf 13651122103079349665842) (lf 828743701605318676) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214797333) (lf 112159112134710) (lf 2214797333) (lf 2214797333)) (node (lf 12819341489) (lf 9298239976024551850036) (lf 12819341489) (lf 12819341489)) (node (lf 16980386013) (lf 124807321944120) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 972859989193064470) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 1117010364392734806) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 1116994970223018042) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 7231844329804901122060) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 882793494203629600) (lf 3506485) (lf 3506485)))) (node (node (node (lf 204805) (lf 3473779) (lf 12752224316) (lf 204805)) (node (lf 131403519221903) (lf 138552290541646) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 1117024657037197396) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 104463134867470) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 15436128358) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 8412724199592309817390) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 15234924564) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121131061) (lf 882786897133862932) (lf 8121131061) (lf 8121131061))) (node (node (lf 7969822190145161576596) (lf 1026922976333217799) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4765294659) (lf 963883575726948406) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051105) (lf 1044959922079203408) (lf 53332690051105) (lf 53332690051105)) (node (lf 25636552798) (lf 792718203121172506) (lf 25636552798) (lf 25636552798))) (node (node (lf 125905424130211) (lf 1117019159478976517) (lf 125905424130211) (lf 125905424130211)) (node (lf 13758980291) (lf 9298194943326812946490) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 103363488743436) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 855775199671664676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3539325) (lf 13289111622) (lf 1253521)) (node (lf 11879702697) (lf 131956428636256) (lf 11879702697) (lf 11879702697)) (node (lf 132506252353681) (lf 8855464099248444571744) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 855766402504769556) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 95666571755566) (lf 12013707411) (lf 12013707411)) (node (lf 16711622809) (lf 9297996781644673400884) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509769) (lf 15234973722) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147495) (lf 84672461881366) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214764557) (lf 963883575726948357) (lf 2214764557) (lf 2214764557)) (node (lf 125907840344261) (lf 1135024762163740726) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709823844560) (lf 78074720927756) (lf 123709823844560) (lf 123709823844560)) (node (lf 3195149) (lf 12751945754) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 12080037940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 8412724216084984234060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 9396011020) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457359) (lf 120957285662756) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 882809992380973104) (lf 1597575)) (node (lf 12416524453) (lf 16107044918) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784583) (lf 9298122896727891165262) (lf 52232238784583) (lf 52232238784583)) (node (lf 893003) (lf 8117261024846317568014) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 1105974) (lf 114362497499206) (lf 1155085)) (node (lf 31339638579237) (lf 95663149203502) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 1022407284762116108) (lf 64327403610181) (lf 64327403610181)) (node (lf 8892402629997261095088) (lf 8117288049742616723476) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5838921751) (lf 1026919680013271092) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 9298122882434240004148) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 15235055652) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 101165136543766) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375563279) (lf 138546787287045) (lf 6375563279) (lf 6375563279)) (node (lf 7896134315035445444742) (lf 7896134307331279798330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132933) (lf 6936669403027247153164) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260711) (lf 828750298675085344) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1613957) (lf 3342697) (lf 12752191544) (lf 1613957)) (node (lf 837765199679471754) (lf 123158993305676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071971074416656582) (lf 1117010363385823316) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859755) (lf 91268994875406) (lf 1859755) (lf 1859755))) (node (node (lf 927820697673220230) (lf 14362386518) (lf 127558113624156) (lf 927820697673220230)) (node (lf 134702322458773) (lf 8265069182209072152622) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 15234875406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 8117414150532183326740) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 9060384822) (lf 5972959257) (lf 5972959257)) (node (lf 12819243169) (lf 963872580610506806) (lf 12819243169) (lf 12819243169)) (node (lf 53332690001999) (lf 1022438074309378108) (lf 53332690001999) (lf 53332690001999)) (node (lf 1711436585126035516) (lf 10067099670) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 2885984291) (lf 1026943867054456839) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 8486466146488078221370) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777095) (lf 720652912501719052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 8560181050895361425440) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598033) (lf 3375481) (lf 114361826410556) (lf 598033)) (node (lf 131404458745999) (lf 15435874388) (lf 131404458745999) (lf 131404458745999)) (node (lf 132505178595533) (lf 8486511197877514797142) (lf 132505178595533) (lf 132505178595533)) (node (lf 1135039063399366860) (lf 108861181181966) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11879456911) (lf 16107217008) (lf 11879456911) (lf 11879456911)) (node (lf 66524279136281) (lf 8855473078959908634670) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108003719927611542) (lf 1022431474689376278) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564565) (lf 108861583835156) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 1135009369605242938) (lf 12550627467) (lf 12550627467)) (node (lf 14161584323) (lf 1135020364117164086) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800657) (lf 1044959922616074328) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293443) (lf 101165404979226) (lf 3293443) (lf 3293443))) (node (node (lf 8412526037914533249156) (lf 1135043454465704056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1695947) (lf 9150512914241415659596) (lf 1695947) (lf 1695947)) (node (lf 66528037642341) (lf 104463000649740) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 855785095276462116) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646745) (lf 3441023) (lf 1044953873557291096) (lf 1646745)) (node (lf 132503030849681) (lf 131956697071716) (lf 132503030849681) (lf 132503030849681)) (node (lf 8855446076609906966672) (lf 9298194964217533874272) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911023) (lf 82473304375316) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 95663149137925) (lf 14161207443) (lf 14161207443)) (node (lf 1414163272303001626) (lf 8855355988668131672116) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 136903762043033) (lf 1022418281220735008) (lf 136903762043033) (lf 136903762043033)) (node (lf 974935) (lf 855771900197208086) (lf 974935) (lf 974935))) (node (node (lf 6241394701) (lf 1117005965339246597) (lf 6241394701) (lf 6241394701)) (node (lf 1026932878448541828) (lf 1135032458745249846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709555343520) (lf 6789068428839538032652) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277077) (lf 8117540254620284813338) (lf 3277077) (lf 3277077))) (node (node (lf 1384489) (lf 12080283700) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835915945) (lf 5903624714399380570126) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342673) (lf 855785095410679846) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 882809991709884454) (lf 548871)) (node (lf 3288670245) (lf 131953475846196) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 9298276018015710412876) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899561) (lf 5903633721598635327502) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033271307) (lf 9060139013) (lf 15570813032) (lf 5033271307)) (node (lf 3691421747) (lf 138553901154406) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 9298194966416557129828) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510992432) (lf 7231817312605183361044) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3556974613) (lf 1035923578652311559) (lf 3556974613) (lf 3556974613)) (node (lf 103916399648923) (lf 8855364995867386429492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454570648) (lf 1022431475360464928) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 87970996813846) (lf 16712130791) (lf 16712130791))) (node (node (lf 6241624077) (lf 1135020364855738446) (lf 6241624077) (lf 6241624077)) (node (lf 98531217821732469624815622) (lf 1135043453861691446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 8117234002149041668108) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 127553684439066) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3457381) (lf 120958090969136) (lf 1597587)) (node (lf 8560118009301034123428) (lf 12482936890) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929465414) (lf 8855464089352839921742) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811051) (lf 6936696425724523053070) (lf 811051) (lf 811051))) (node (node (lf 918813498284261508) (lf 13691297868) (lf 972891875030270032) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 8486340039101441851438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1022438071088152588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958547) (lf 6789149498030877360148) (lf 958547) (lf 958547))) (node (node (lf 117657945956486) (lf 1080962874132037639) (lf 117657945956486) (lf 117657945956486)) (node (lf 16980091067) (lf 8486529193584326639668) (lf 16980091067) (lf 16980091067)) (node (lf 6510321741) (lf 15235072038) (lf 6510321741) (lf 6510321741)) (node (lf 136904835801273) (lf 104463671738390) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 1026938369496236037) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9150512904345811009594) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 8559982881516640485388) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 103364830920736) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3375473) (lf 12348801080) (lf 1171591)) (node (lf 11142328842320922066958) (lf 138552156323916) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1071970524325265550) (lf 1135030259721961556) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389533805) (lf 7305757407988951777294) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 15033171975) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 1008901980485746734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1022418280415428628) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 990896381559013396) (lf 1859763) (lf 1859763))) (node (node (lf 14563877015) (lf 126452763508790) (lf 14563877015) (lf 14563877015)) (node (lf 855787295642878112) (lf 927853678659469366) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 794719) (lf 1022431477910601798) (lf 794719) (lf 794719)) (node (lf 139104597410012) (lf 7969714100451206758426) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12013854883) (lf 1135030259721961477) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 8486511182484352008250) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 7674638245168773726220) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227961) (lf 972865486751203360) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3219847) (lf 12617236540) (lf 1253511)) (node (lf 8781505959783715618958) (lf 125358687682646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178595473) (lf 8855464093750886432854) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584210991) (lf 120955809267726) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (node (lf 11511308765289616048152) (lf 1080962874132054068) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 15234940950) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 990873288190951444) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241394715) (lf 963882479503720524) (lf 6241394715) (lf 6241394715)) (node (lf 55530505150531) (lf 136347495596086) (lf 55530505150531) (lf 55530505150531)) (node (lf 12986944728738600517664) (lf 127558583386206) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3383707) (lf 882809990904578074) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 11677630510) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 42336231399437) (lf 1117004865827668044) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 108861046964236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 882809991575666724) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227993) (lf 1044939578295517222) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 13690830902) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1080977167783460942) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 855766402102116366) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13624254603) (lf 11678031918) (lf 114362363281476) (lf 13624254603)) (node (lf 12550840499) (lf 810743594062610478) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 9298276032309361573990) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 84672327663636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 810731505810817156) (lf 837768495663366196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1035926877187506228) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832787611) (lf 1044959918857977888) (lf 14832787611) (lf 14832787611)) (node (lf 2039929) (lf 855775198732140566) (lf 2039929) (lf 2039929))) (node (node (lf 2214813711) (lf 125353251864660) (lf 2214813711) (lf 2214813711)) (node (lf 118211393167559) (lf 8265060181606887161914) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139018789) (lf 5903633720499123699724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522847) (lf 855775199403229216) (lf 3522847) (lf 3522847)))) (node (node (node (lf 106501) (lf 3408231) (lf 7969840217733447778360) (lf 106501)) (node (lf 3959775243) (lf 126456320278586) (lf 3959775243) (lf 3959775243)) (node (lf 114912858300615) (lf 9150666037728258162766) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941731) (lf 8117288046444081840142) (lf 1941731) (lf 1941731))) (node (node (lf 5301739535) (lf 13825515598) (lf 13959413840) (lf 5301739535)) (node (lf 103916265447603) (lf 8265060175009817395246) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022399588314824718) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 96766955749396) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 1135006071070359604) (lf 2214797335) (lf 2214797335)) (node (lf 12819325103) (lf 9150620987438333214772) (lf 12819325103) (lf 12819325103)) (node (lf 8389369941) (lf 1022435874480783408) (lf 8389369941) (lf 8389369941)) (node (lf 9187586568371679461560) (lf 891795195900248086) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6509830169) (lf 1080981565829988357) (lf 6509830169) (lf 6509830169)) (node (lf 5436416069) (lf 1026922976333430842) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 6789122472035066576908) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 1044939577892864032) (lf 3375413) (lf 3375413)))) (node (node (node (lf 204807) (lf 3359091) (lf 990896384243367996) (lf 204807)) (node (lf 97318524477583) (lf 125358150811726) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 1080990361923141716) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389501005) (lf 891817189354029070) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 15301640199) (lf 3288473613) (lf 3288473613)) (node (lf 11437512781245968695334) (lf 1135002771931168814) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 118211661586583) (lf 1022438071625023508) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389599349) (lf 7305793440084505690132) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416458905) (lf 138546787041287) (lf 12416458905) (lf 12416458905)) (node (lf 104465954111648) (lf 1117004865827602486) (lf 104465954111648) (lf 104465954111648)) (node (lf 778319) (lf 15235334214) (lf 778319) (lf 778319)) (node (lf 1139544861982818492) (lf 855775199000576026) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 55528894308389) (lf 1080989263820882020) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 8855464078357723643962) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 855787292689137676) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 10738188320) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3441021) (lf 13154893892) (lf 1253509)) (node (lf 1369155862660497448) (lf 138552827412566) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709085556881) (lf 9298239994716249522262) (lf 123709085556881) (lf 123709085556881)) (node (lf 909391) (lf 6124994653782087483412) (lf 909391) (lf 909391))) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (node (lf 136901614280873) (lf 8264979113515059462196) (lf 136901614280873) (lf 136901614280873)) (node (lf 103972048106303450790821912) (lf 124807321698330) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1135043461982748852) (lf 5903651740395191353366) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 4093861901) (lf 1117004865827602437) (lf 4093861901) (lf 4093861901)) (node (lf 97926681079912863791333380) (lf 1035945568885194806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961569) (lf 5903597691702104670220) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260681) (lf 990896381961666586) (lf 3260681) (lf 3260681))) (node (node (lf 127005338443943) (lf 131953073193006) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132458639373) (lf 8855401037858544992332) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404901) (lf 118756651761676) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375437) (lf 12752027684) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 8560118009296671146032) (lf 1138823)) (node (lf 12416524455) (lf 15033172022) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 8486466157483194499150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 82472901722126) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11476885643) (lf 12080701492) (lf 120959433146436) (lf 11476885643)) (node (lf 12550824083) (lf 9297969756748374245422) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369429) (lf 1022399588180606988) (lf 48933972369429) (lf 48933972369429)) (node (lf 132506789224625) (lf 855771900062990356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 98966248267908) (lf 98964972666932) (lf 98966248267908) (lf 98966248267908)) (node (lf 846779546229620890) (lf 8265105214304626065460) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14765605018) (lf 1022420480512458788) (lf 14765605018) (lf 14765605018)) (node (lf 13872496543863466033208) (lf 96767089967126) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375612431) (lf 136348368306260) (lf 6375612431) (lf 6375612431)) (node (lf 127007486173379) (lf 9150503897146556252218) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678058756990325784612) (lf 82472767504396) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309861) (lf 96767761055776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3228009) (lf 990896383974932536) (lf 1155205)) (node (lf 11745452171) (lf 113263388508236) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967695) (lf 1026938369496236116) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958091) (lf 855774098683625486) (lf 1958091) (lf 1958091))) (node (node (lf 113811198713999) (lf 688135) (lf 14496284760) (lf 113811198713999)) (node (lf 101716973625493) (lf 9298077843139431333934) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 1022431474152505358) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 101165002326036) (lf 2023669) (lf 2023669))) (node (node (lf 3825410069) (lf 112155286749191) (lf 3825410069) (lf 3825410069)) (node (lf 12819341473) (lf 9298276004821570879540) (lf 12819341473) (lf 12819341473)) (node (lf 16980353229) (lf 1022435875017654328) (lf 16980353229) (lf 16980353229)) (node (lf 1711436585663037532) (lf 118757322850326) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 123156108083344) (lf 1135024762163740677) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 1135009369000935482) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 7674566187574735667212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 8560172043696106668064) (lf 3522869) (lf 3522869)))) (node (node (node (lf 335877) (lf 3506547) (lf 7969876248729490063420) (lf 335877)) (node (lf 105015105904807) (lf 14362001492) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553310987325458780586000) (lf 1135039055815114836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484325) (lf 12751847438) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 15435874311) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813353) (lf 8486511175887282241582) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108004270019068054) (lf 1022405086409916438) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389566565) (lf 8560172037099036901396) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269787) (lf 1035930177802911802) (lf 1269787) (lf 1269787)) (node (lf 5570601027) (lf 1008919572671742006) (lf 5570601027) (lf 5570601027)) (node (lf 53332690018385) (lf 15235416144) (lf 53332690018385) (lf 53332690018385)) (node (lf 25636487262) (lf 96767358402586) (lf 25636487262) (lf 25636487262))) (node (node (lf 125906229436579) (lf 1117019159478976519) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679563) (lf 9298239979323086733370) (lf 1679563) (lf 1679563)) (node (lf 62129454243941) (lf 882809989965053964) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522875) (lf 91270471270436) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3359103) (lf 114361960742992) (lf 1384593)) (node (lf 132503030849705) (lf 136354475212896) (lf 132503030849705) (lf 132503030849705)) (node (lf 8855446076609906966728) (lf 9298185957018279116896) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 7305586274501646270484) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 918829990421299246) (lf 14161191059) (lf 14161191059)) (node (lf 1116994424494424216) (lf 918833285667848244) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930391) (lf 1022407286104293408) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147479) (lf 6051252714582900473878) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093911061) (lf 963883579015348302) (lf 4093911061) (lf 4093911061)) (node (lf 918844288368394372) (lf 1080987063388209206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013430876934635680) (lf 5682263784414951669772) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244301) (lf 891797394923503642) (lf 3244301) (lf 3244301))) (node (node (lf 1035920284480454790) (lf 102266661453876) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 9298167931624653324364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 127552744914956) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490127) (lf 11006623780) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 104465416568880) (lf 1204363)) (node (lf 15637749925) (lf 16643981366) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 8486511193479468286030) (lf 44535523106831) (lf 44535523106831)) (node (lf 892971) (lf 693632414249074702) (lf 892971) (lf 892971))) (node (node (lf 5167489035) (lf 12482723845) (lf 972886377472131142) (lf 5167489035)) (node (lf 33538930286629) (lf 963865983540707374) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1022408384273760268) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919390896) (lf 720657310548230164) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546404981246148614) (lf 1026919677798285319) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 8412724202890844700724) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767885) (lf 1022424878693253158) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905775325369) (lf 855787293360226326) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6375530511) (lf 138547391594580) (lf 6375530511) (lf 6375530511)) (node (lf 8486430125394151096454) (lf 8265069188806141919290) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307766132901) (lf 855768600991186956) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162411) (lf 101165807632416) (lf 3162411) (lf 3162411)))) (node (node (node (lf 122887) (lf 3359083) (lf 107764488110136) (lf 122887)) (node (lf 1433647) (lf 125358016593996) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1135024762163740756) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1663147) (lf 96766553096206) (lf 1663147) (lf 1663147))) (node (node (lf 927837190414786694) (lf 14362001415) (lf 15570108510) (lf 927837190414786694)) (node (lf 6936804533563976614036) (lf 8855364992568851546158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 1022401787740766228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 846758100114833428) (lf 2023651) (lf 2023651))) (node (node (lf 5973155865) (lf 117653515976709) (lf 5973155865) (lf 5973155865)) (node (lf 12685090993) (lf 1008908577555300406) (lf 12685090993) (lf 12685090993)) (node (lf 6510338135) (lf 15235252284) (lf 6510338135) (lf 6510338135)) (node (lf 14020088509751603462204) (lf 127553416003606) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11208532131) (lf 1026943869403299936) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 8855401027962940342330) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 87970325725196) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473719) (lf 108862389141536) (lf 3473719) (lf 3473719)))) (node (node (node (lf 598057) (lf 3408249) (lf 972880879913992252) (lf 598057)) (node (lf 7010555477762724118670) (lf 16107044948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085573321) (lf 8855446079352376918102) (lf 123709085573321) (lf 123709085573321)) (node (lf 1957999) (lf 936826794127523854) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 16107044871) (lf 14026940559) (lf 14026940559)) (node (lf 66524279119913) (lf 9298194936729743179822) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1022435872735952918) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 936830092662407188) (lf 7852564533) (lf 7852564533))) (node (node (lf 102264984453258) (lf 927853682484691020) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 123151745450038) (lf 13624729795) (lf 13624729795)) (node (lf 53332555800609) (lf 14496325720) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326211) (lf 855787293628661786) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682161262724) (lf 98967723868206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197963) (lf 9298086866831360507980) (lf 13893197963) (lf 13893197963)) (node (lf 62129454227529) (lf 1044939576550686732) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227973) (lf 7231952429390097743908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646761) (lf 3473791) (lf 14497071192) (lf 1646761)) (node (lf 16174686377) (lf 136354743648356) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906933904) (lf 9150666047623862812768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040714415) (lf 5903651739295679725588) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 95666437783598) (lf 12013756563) (lf 12013756563)) (node (lf 1414163272302936090) (lf 9298077846437966217268) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136904298930377) (lf 1022420480244023328) (lf 136904298930377) (lf 136904298930377)) (node (lf 974903) (lf 7231844335302459260950) (lf 974903) (lf 974903))) (node (node (lf 6241624097) (lf 1117005965339246599) (lf 6241624097) (lf 6241624097)) (node (lf 1026932878649892996) (lf 1117019159478976566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013430876934635680) (lf 6936642381429482881036) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326229) (lf 118757591285786) (lf 3326229) (lf 3326229))) (node (node (lf 2751782949) (lf 117659824472116) (lf 2751782949) (lf 2751782949)) (node (lf 121509793849485) (lf 8855473095452583051340) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803301) (lf 6124985643284297842702) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375445) (lf 8560118003799113007142) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p32410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce42ddc2870b0221c4437884d10c620cc3de85bb0b6e0b3c1c085d50b1e0a8c7554fd38dae3e2632587389e13161c9164e359fa63c2471a833703263e227edc5d504d61a6a785cfdb1e160b2c7e952359fca3b041519032a46700dc01e846d083148c60b48ce8a45f19dc2318444928314a44a050d78456435a916c5f50e0e486a915d22303c609ac12152299d42489e6df81691e99489633b84630d3d488e2fa92218cea1a6a8e4c739229b45348e45049a092414a3fac84d0fe941262c790489e87487c6d881691e85487e0b081751b391d9e3b387cc898b1314365520d807200ec906521d8ae606da8f7c22b05f5209e413884d0f6540d62db91ef05f53b5e31c869e9a4b3b0c151903483ff07fc6924ecf8cee118c34c4eab807200f47558ecf0b663b5a90dc6750b99486628f90f4a42f14ec87252158e1213dc39452138cf209ec34d52118b0a1b942ff85a6a41f41bc2c78feea41b0bb4162520b909a209a904c6690b69481e42d876d00c1478622c91e100c14816412886310dd480e0a28080a3d747b48f5872c8f0321943c052018a0202028f5c14f23d547fe166885190da214435a51fd896e25da3bdc8670ef547ee18f8a2aa3f30e8422351f78a0247d623a8080a3e7218c3de51f18dbe214e43188530d69203e42d880ea3df47343e9477590ce1dd28f6c15123d7039c04051e9863e22528f3c3c90e5147960748080a3c70d94251476f80c21dbc40851e18eda216c3fc51df867e1a6a3c9c85b0f25477606f8080a3b7054c04051d9850209fc04051d78cf209928eac48b06c20e728e9c529238146e638291b89013218c40451d181d602023ebc7db0fad473e3df91cd909a20ca8e5c28d05f5472643b87cd0ea61abc17d51c7a21621a28e2d16b0c81470e4368818a38306b42b451598b0645628dfc6fb0cd21d428dec0dd017946ee31d86c50a3146e608e82d2a36f0e0c2da51b58ca61d228d9c16702f23a128d8c11d1e4946be1e9840ea2ef0f1c04050c58892175434c50c3a1860c5c862829522ed43e63a5874d0d7a43e28d6c76f00c1430e31f82390476430a3e3c85b0f8d46ae0588e688f9720543e551a98b8a184a8d3c6550d3146963318750908319e434f462b908218aa8d0c535234218c43a651a38cf209828d0c5350e96467e35d8512a33b1bf43aa51718d920a5414b91710a35466e36c8b128ec31d8443547678ece21a439c5199846a0cbc18a5197846a19028cac15d07c644048c9c23b02ba0c5a8c8c07900fa06da8c7c66f0ead207637f87548ecb1d9440e518d8db21cda283c0f90251140e27084be89b7140c03e850689ab136c36084d4a31719c48c4c6ff0ea5461e1ef83db0055461639b91838ec6460637d86690ea545fe3b18736a2fb160c2dd47418c9e1b643a0517b8432084c2d451798b0e162c0fa483f8ece20fc3155177852e45d61f19170a2e702640ad917187c200aa8b7c3d907aa00aa8b6c83110f945ae2c4858b005545a637e85490ea1459e43887f1909a1fc28b2c5390cb61d328b1c68710d621b44245161a192211a8afc6630ea545762c286e90cae16a23e7cfb10f433b340ba8de08ec7453443b44238b061f3c3e987610ec61e844178841048e16ec211862a9063218c418515b8c720c9c1885159870616ea8abc22b22ab0a341805153828e048a8a8c4850979453e2458512a29b21e4434514b909a1e8a8a4c7a3109a21fa8a3c1f30cfa07da8a2c2e500c21f243b7c8450edd450e1ac839e859300ec10981bf03b90afe15f86bd05914506245851481eb03dc07a86caa27f0a3c18840a58cf202ac0528655011e08dc320513d80721b9c08b513b8d861b2426951398072052c040512f8b8a0f048974fbd837e076a1afc04d06be0f4c1ce4fb78cb219543084fb39f663ef41d38fb69f670eb41d98fb2a26f19ec1e98640a25f012c89751358096085c040410f81e6043a899c0f30296043a898c3d70c8144be0fb8029074144b602683c1010144ae7e886831f8544a6182815ea24f00dc052479190ce1e42891c04b22454496109804b037e07da891c1f7002a0202890c04b042a07e23f2c8650fc9447e2348080a23b195c3748748a2370bcc17a8080a2331bfc3ac51178796020230dc61b0e7e21a43b387cd109e0bec31386b48c37186c30f86b505f6214c43187d0a22b03c408a511380ea1412421c7f30c561d9442151118cfe111a887c48b219a146c886c3e1073d442e43c87cca2130a3437f8301220f43743a9447da1d6159223bc47700f211f2882c44b07a20fd2881c7090e594406364851aa1ff18fc11c823b2183430428d50fd872a00aa87dc44b0ad143e63198310a1ef0a3c16350f589c21592879c5850b4d43c61eb8518a1df0bb416150ed878a1ca2875d0c9102d43a608e81a0a1c30c8487050e786e600aa872c48b21c70f7428950d987ba146a869d0d90ece21a486987cf0ec221ec3aa87570d4a186439c50d385fa1aa486950e18a8e056429490d90ece21a439d86a50d521d5486fc2fd21bb21ec86dc86d0f9d43663e6887705fa1abc3aa50d785120bea86ac44b0ac9434e17f861f0e714346434876710ee1d52867c1ad0acd43361ee848b0a35432e1ac83bb0dca0dea864c87910ed431e3b28880a18b14643648316a1871464860c491092600aa307c22b13e11836306807f0c1d) (ReplayFast.packedGroup 6 0x44a61b58590a21f192c39f4fdb84560c02753c21b03b1391e11186149c6b0e0c0588e469283037405f443f8c6e10fa43cd0470e2242da436c3590741219e09d914490cb1d6c3af486389c61c4a430c6df1c691db6022876c90b701149224095808e025242cc0171fb5215e23991f6814b00dc05245a78b0a169a42ac701236d213e026910e8fef160c3fb484d8d822502425c1791d4d21160bb921e9073160c9044837811644a22dcc5830b7116462c085908b6b160c2da41d38066074a0e8c03303a10dbe01a836e86db00d41b64371806a0dc2051c02f0145047e020811e821b00c408640b3807e02ca0f3c04303cd07a602181e8870f01141c34385808a0e121c4c045071116de2c185b6900321b4400482390da208a3b8c8790ee120b643c882c8f7321e43dc47e1908a1f823cec8450f391e564228794903f211441c47ab908a1eaa3fdc8450ff51fae42287ea8fd3216c41b47df90b61f7a3edc85b0fd11f063ed87c08f6f1f6c3db478f8fb61e3a402c81f10091fce40f87f28f1b207c3c6478b903e1e2a315c84d0c5520f6426884a904b218c43047b190c61ec2401c86310051f8e43188248fb31f643f1483b8fb220f2409c7d910251ff63ec87fc8fdb1f643f64815902a20ea3d6c8150f591e5e40a87968fbb219c3ee423190ca08c23adc8650eb51e6e432879a8d6b216435a479f90ae1ad23b9c8550d691dc642786b484631e7c11840618ee601823b5c77100c11da63b580608ebf1da4030400f8ebe003a3aec75d001d164e2c085928b2f16042cb45958b0216522ccc5810b314436026910c885f0134217523f808e48fa7c4c5891f11454e0249152a41b1b9c90651bd808e46f290dc587243539be22e8e6e91e3195447852338caa48ca8eac04d23a9451e0259146a49b038c893517b8b0a45ea8a1c04d2285141e0248506a2d319bc8b44fbd84263ef2899c039226544be10c912e821f00e4087524b8116449a0f9c04b03e507d602581f483ef012c0fb41fb809607ea1d0c04d07410e7e026839e873b01341ce43a3809a0e8a0fcc04b03f1076e01d81da815300dc05441c98b1607221b1c58906c5045601c8114822300e408840c1808e03022e9c5870ba5445601c9114824b01240924129809204a2093c049024d02fe02380be8177011c05d40bd808e02f2053c037014d02ae01b80aa822700e408941238092048a08bc039022d16a62c285a88b5b16142d645d18b0e17422e7c5870b9d17362c385cc8b97161c2e541d9807607620f0c03b03c1077601d81dc83bf00ec0ef4379807a0de21bbc03d06ed0df601e837c86f700f41bd437f807a0dfa2d5c5850b5516be2c285aea487011c921492180762482908c651242145e60259178a19700f486552498a66144a916c54d2459491e1ee86408eb71d6c007476d81ae4912139c0610eda216c3d48272a48b0ea48f040958176024c04a864086c30e842c483610d95431e246848f00551fde33485b6885319bc2148759218e1fda921c0df086248fa217c42f2219490635c86bf0e5148fe04a80bca47b011c0258262a29319c42a780b1223245241234c1d8a9e153460e523b8dca17fc394523987ae146c18786408e671ccc91bc04d09a948b633686fb0eb148061e8844b085147e672b82412021169e37290ed0b4d470e38484d70d761cb281ac6710cd22b7a7edc02307be47e2399c70909aa135c1b0839e8e631cc435b87329faf376c76381751f553e261df83c506c53aae27f92009d4f05840ba8da29d23051c0a2872c9cdf19dc1e984429bff37fc0bc817d1b1137fe77381751be12486034801b03b924766d98e9703063eaa487ce5520ee107c83948f18cee117434f45bb8cee119c34f44238cee1824230869880c701cc038803b007201b403788eb00c6484c2fa84230b760c6c6ff886b85da0afa2ddc063242617d42dd88ea8f9b21e43e691ca8b7700f490888d5119a1b5c2dd47bda19220822ddd183007a48447c488cc884709ec33c8235065e448c130406391d600e40318015007601c42dd84230dce0bb490682bf050a1b0c0f9831b0e563c242ea87bc9067160c33687031cdd1ef646a889b111e22842c1866d0e06079411590348f4715ac3b3d1c310d5108e47585bb1bfe00f49088063002a01c43de81f31e121d9c478891d121e24842c0864b04560a3417d81e50e0619b43e98423109a1e8c489476791d616ec6ff87668f471e8c419867704863f6c2db47678b761d9a737c1e50b6d37fe8f488a092a3254429589528f7b16ec3de47678db600f4908888f1142233486b864b0ecd250635d84c70e5921de43c887723011ef6486803d24221b6c498894511e6435c32587cd10f221a439f85310a3a37fc4a045bb8b761b9c147920c8b77018c038801503e63c2401e92110f7a226c2dd80390076223c44a88d503ca3f541528ea88b77018c038801503e600e401b803b111e225446688d50ce21bfc36d864b03ca3f546e28ea90b76060c39f4dffa46624d23dec06300e2005403781f31e12004c091889b0f7a00440368063017600e401d888f112a23540f28fd7053e0a947538dff1cde0cec0c98e908f7b00f490888cd00e20054031806f03e6004c09187bc9c6b160441087af0b260a9c2ea82d50e551ef636b864b0dfe0044036806301763c2401d888f112a235433881e51c6a)) (q (ReplayFast.packedGroup 6 0x79441a87c105a55026a049152a81711dc24080df088d502607d80fd280d4876074921ca80f1c8438d86ca8243009400f81212759501607a93f0a8070a8c0e8540187420e741af938aa7ff04949fec0fd01f61b2a9fdc08901b2449a0f8c23303e219f413053f982be4ca405d53f7893e4fd6077810c883310643188410a7e70a5411c8316a7e3052408853ef828a085c17b44038b3a100c1bc53ed8d221a2c32053cf878e19549e753d78e4e4f5c9f5c6510c2511162b6869e887f10fc22253e98ac642da9f3c0eb09014f962048480a7c7039423f53e187820e8a9efc62d0c6e10529eed3dd09ce139452b53dd94c213845364f3789763cda9edc683217d4f662eb836ea7af1c9c30a53d581f2454a9e9d39b0222143437380f4a2c7191c8b1434785d20d1a1fec3fd081619029e8c225079a1c9c30b53cf8b3a0de29e6c5a306f54f2e07f86caa793084c0f953c7895e14129e2c0f302214f0e39382f6a783022c05340b386b221b42f8837a8107020c05953bf8112036405e46ab8d561ac49dec7532777437417d5163a2c61cda9dcc21d03b54ede36c85210e7545de01e9176a76b122c26b53b3904a1c529d8c6190ea54ebe3b8885c83d308040f44d239a92348c2d98d5c902b1dac40a85eca75b431c26b52d18db64b429d5c6fb230245b441c53a98d861b2426b53a78d9e4612122c22b048921b61dd886ca74b209443e53a3a1e64acc43653a1807a00dc209539f8baa1cc29cec1e522914e6e0a68116a73305442828079036d4e5e14b8316a72b13840859393890a129a9c8c0e101554e3e0a18126a71b036c05f538b8cf619029c4c0d901554e1e0cc8e28a70b1bac194828f0e924e0e3198316a703042c154537f8d9e1cea25fc485097d4df63269358a6f74dec61d84e718d94dee27284e118a94de63718728a6ef193c39e537581f204929b9c64b26994dc65d2844b17294b8626f92e0a6df1bcc9a6536d80ea04429b5c81d14394da633d870b0736172a9b3c28710a54d963388756a6c71b6439d53618dd61d229afc0e7036d4d76375832b0e914d6e3258a7ca6b30dac2cc53578c9e290a9aac2d505a14d4e18386caa6a3461c32047c78f521f1c173534f8c9e4d3686887369003200443d534b89ee4cea9a4c70b0d954bbe33d92eea68f1bb487945d18dca17429a2c5d510654d0e4008806a6830224015533f8db61b64588533d8e0e4cda994c32f26514cee3849336a57f1b6c95f53398cde446225fc11d09c612fa98ec28d26394cde37382ed0e594cd608e838309854cce8b68832a6631c0c0f28833239f473c167532f8b061c0c429532d851e0c4a995c23b06294c961359324a65308d4974532786461b6c39d5325816219cc12253238d9e1b6462a532180fe01ec286531f823a1c14281c4850a054c761438af2a1df1b9c877531b851a0bf298cc147024d4c5e0708412966b4c5c59a831d17ad4c5e191832115e54c5610b81f8a62701dc03d81b6a623281c1918a8aa38b05740ad830f23894c3e03a8480a61b056417e530b851e0b0a79acf350326398a984c14302454af624292bca60f19641bd53058cfe1902981c2d50e2d4c0637e84e10eaa43ac2b352ff851e1b2a97ec64b0dae1cda97dc08d224d4be63798754a5ef0df484c52f5829e0202924c3d724914bce3108758a5e3116c299857a8ba31c1c2e852ef873610f2976c4e5219d4bae36c86fd09c2206640c8566a5d30c9489f52e78d964b961ae8376a52b0cbc94a47db8fb61fe240cc819102e1d8486492e38e6e18643a852e18baa1ca296fc5d50702172a2e8c5f10ba14b760588e56a59f14bc39b45d18b961744316867d22f64b3c0f952db89be1c4a96cc7630e714b5e43490c90ead4b5608582aca5a7070c0ec52d182160c8c255873f100a21ca967c1bf0b5149a61ac839ca4ab1494934844b24aa21ca966c739238e0bf2965c765219d497e0ac925ea4f714e493d52c98432185a963c18d1e554b1610c81f2871f01f4866838f09ea493c26a52c3893e3baa960c38108794afe191873e8fb30db43ec8060a57b138c25e52bb8cae1ba43a352b9877e0f0439452b78e2620b442e52b585da1cc22d3c6050b4d4ace32c837521e54ac616a82c0a503195c94052af812202ea956c6e324a60f3439652ab8ec2217a954c52f21754a9e07c92a5828a048a951c4650af94a860da911aa53f0894308529d8da2176438a529b844a185294cc26504ce08cc0fb52978296044a94ac23506214a4e14c802102bd4a4604880c09f3f3f447e487111f3d4a3e3b587ad04e14a367e78eeb02c23e12945c5d92253193489452898a7215ea943c879217d4a160d68fcea507047c3c0875ea5031ba487951b78e1201ec27e8731236e1cb293fc6e90cae49f629a8746a4f7196c3a35279812246f293bc091017949d63188746a4e703e40af527188b60f4c21e526f8e0221fc937887c84f309e413a8080a4df47344048839097a1754936c4df0e6149ae2c884a3100a20a2934c52524cf193c39b52658cb614dc3a3525f8456497a931c327223949861ee85350a25497e190873f24bb471c17f525b81be02fa92cc65b0e91495e07481b6a4ab1d942b250f58a4243d2929c6e30e5549461118610a49f03e409152458da6139c389521f89aa134c2478122a41314748a751f78c9646128dbc6e50c21) (ReplayFast.packedGroup 6 0x339268acd5d0ab2359a663c09122d5330e6618d151a660a94663549f818e32da624c5db18914fbe2eb8c009a3716142c38b2b964e2cac2ed8b2883ff4fbc0ff8d1aa93b036404480ba994333b40b18ca0a93746b438894998f920b9a68bc14d0a19332606b80c9196d2cce0a080f102212cbe5998b2e9987345c664829f1985345e15082a31a2d524620480a6a7df082c1028d129a0f341c0bb8165197d341e664816119d9329606680d51949274e4e98ca102ea33224e9c17729211f8635f86c509a618d431d843d1982341c6828d0913a64fbc68642b7856e1f82a48c17b192952360a983bf0a19509e3229426a7df10742598c0898a3052408b47d585fa06243c587d4989b31342eb8c50859312cc16453e581e60452599c5d716654ae659485d916591f862c2858b0fc149ae9358c730bba31e2935c5d90bb631d28f3c3b5226946a600f80a69a07163c681513581a609ca61cc5850b0e30e42ec8c369ab71afc36284d699c735ac6b087111a71333e326836b24d5329e6a2849f1ac1274e681849f1a1126f62c2858906f526a66b08d570ac634424d0c3c306f126661658cd69323052c08b497f8b0a161c03580690c2124ae4958ca702ea333a495c17902fa325248fc0e527c9246635f86b90796479a446c6bf0d724ae2409c54f18291f8610e81dc8eff33f467b82a319810a2e6a58d5b096e338a082c10505160aa23bec5850b0e01f403d86108edf0f2c34b874f81d611fa2e3c6e90e9d169633186f30ea5133e1e0892a800701040018e1686e31dbc27642c9876a155c20e83850fb6115a15ec62d0c66099215cc7eb1021014615181131c09013e0a384cb000f0efc2844003899e011472e82b9099639942e382bd1c0a000c72c90cb06b2172437685a10b4a39aa001c2bd1c0a171c0228e5d0572132c7328e69095e133c0218e3d093e22340018919000e0dc42c682c91c72163c1518e6b1c861c8c9f74007809215642ab8e331cc2050c0748081226a084c72182a31c71000e24f84af000e000c027805105361bac08689a10efa1dfc3f0881306da13b41f285250aa214ec73342bd8b8e011472e82b90996399426780431c7a445415e82bb0dce1bb471c8e430b92396448f8e6b125708648d4491f8e22163c4e945c986b20dea2e3c0451cba0ae42658e651cd212bc26780431c7a01fc1c983c1077a0eec89281f71cd6398472c8e39004a155c2c78371093e381488a93f10dda15f44de4371800e013c02884ed06e21f8440842b9857201f409342b98b9239940228e5d008638f48978e6b0252133c0228e5d004e009407883a11c0a171c2d286ed06f6396424f899913221c442c78e43057238e22d2c4cf008638f49f78e430e222664495849f0546396471c85a506f5171e0228e5d008638f42e386b70dce432c372948d1cb238e424f858f132117260228e5d008638f48978e6b099e051c1df81250a1203c437390cb0e4a1b947028e591c860b2471c82a30b1e247a267c0431c7a011472e8cbd099e051c26583bf024a009c9fe85c9074113461ee8442899f010c71e80451cba32f44d484cf09a21b2c9fe81c712fe07dc03d812292ff011472e8e69197a13449fe8e65008638f41cd85c5292239ac4bf8711254a390a4bfc54f12fd26a60218e3d008a39744d485c9197a525e9fe8128935339940218e3d008a39744368e59292e44948978e390b5a39ac2c789911352138c4e95497a25e525c0a28730a92f049489780250e62525610b81f6a92703c40a08124a92317142e48728a91f06fc0ec548d83ba0b2410f85cca9170a5411c8310a913174c96285caa90f16bc10f90f2a90b0574995541b8da2506a98bc0e9262d520e32a847101c21052a40c65508ba11049fd8414a823139c37994110acd51fe06d92aea8fb1a543478640a8f7153c2a38abca8f30f5c2998516a2e31b248b854778afa06cc0da94730c1251d635083450e6151ce88d80810c161cc2a34c4f70e1251a423a847322361cb439886bb0bea10bc26954698c6e18c42be869f0d3206cca3454718a9e1d42a37c3d308ba4bbaa36c6750bea1a62a35c65326c30ca49b054698c124762351d1d90d431a8c31686a0a8cf1954236869890ab160c42a54658dc646d2a31c14302494aae39b92ab0e2551863719264a8bf0514093545d80ea048aa2dc4df09ad45c628d83e322e1516624584d2a8af21a4864854d0ea151561cd870b09a5514e2ee8712a26f161c89b52c3a1324b0c85b545190fa2094389544f87ba10f2a26c7530c4a0beaa25c7b1104a214c1549449892e1c5aa23c70b0b955116329927ca88717bc33a8698a88313e42be543f8e22128aa1ed3a50ea550ee27b872ca8734b941bb835909a550de2c883f1286b1fcc41450ed86fe0f1c8765433843e0782a18c3c706fd50be16a84df0e5950b6195874aa857198c32484510d0950a632d935ca84f198c37985dd231a1d4a8d7c45b235d4ac643f887d241620942c9871503964ac2a11c6c30581505ea0b887ea83f508ca0f5421851e5082a12c3d72326105c20780e5224d508e29789e6a84343dc160814b0221507e32387370db2279aa0ec82310914ece9d9887ca83717742c854198bae1642a0bc83d0d0d50568648750a8271b6c18f8738a82343ac3a8540f82ae0c02a06c48b0d9546368b08684906b14848c647c19066))) (q (q (ReplayFast.packedGroup 6 0x18542d4559fa90e1854879559dab2e01fc1e381d90b51566e87f9171063156660eb90e6ab2f16bca4381d8ab2b195433b83d31cde10f49fd85c90825564e04580a8a7730a3cac980f321ee4ee41615593851e50840ed807b043a04441615591a2961efaa11c6b728455596a0b95652af9563e11a913e81834a440608093062d5636a2f812702820b0aac5c3d70caa4712ac4c6f30dfe2d9aac3c64b0dae164a8bac6c9052645d428d5585851e464c0ad848b22d64bfaac1c3e30055560624883e10a25447e362864088df11bc88f557f8cee110aabec5dd2af74ecc2d254178cc619142d285dd282d55e63298a5ea39f07948e795778bb220ca915d22b1e1155d61e0839caae71ce43b1881caae31b7c2ee9562834719c42a780b103461d62ab7c48b249155b62ee95632ad74e942d252d9a5b21d4a8fac47323e955a62eb8832aacf0a2418e930caacb09ac16a834898931774624556385b21be438a55478446551a8bfc64722fd556e323955a8003011400053018a7e4c021b0c04d06c1441e37f9106a74701d49e2478f8a9a1e3a874c54d21d1048603781208f831c0c3e046ab8cb24e8a310c6210d5512fe38284bea36f01f48db51898cc646228f2c04923c9102e204840a8b7f08642df550987c2542290ec14924394fde09993f6a8070824a0153d7879a4f5aab0c54710394a7637a929caa7b0f04a9e44038796100a219c3c10865077610e81dca78708949e1548f878e523aa6dc21929b5506e322941a90ab19ac42a54438ca2510a041c0c50105551610d81daa6af191c9ab535b8c8e4d6a99cc54f26711fde37d87f690731bec41c40d981b25512aafc1492789000e01f80028b930eec2e4555d878a26f2934c3bb24d110be1de842ea2870eec8a14fbd80763ef2883d107239539060c981951c8145fe8bf9188aa4b0a4ca92555ba5b24622aacc6012565555ea6785caaaab186430f93bcaaa702c4339854f0eb221fc8a587f5048e18a42165551879a14328edc22123b5553e33e85ceaa9b088c30b47bb90a21eec16742bb82960aeaaa5c3b501ae1d7aaa4c0e50155551e8ec861485770aeca5f554581124efcaa1c67f0175550633f92ae857312cc2ab9541057213b2aa0c4b3083a0e129a3c1d9268e076aa9fc6e50b5154f62e2839eaa7718c4221553981c6492aa9bc0dd255d54d631c863f088d54ce0728409278154c6340847aaa5f00741bd54ef829a53bc088552d8e1213726b3c2231acd54ae04c80970c8154a607582230d2e0a0aa93c0e9090110ce2de8433073d45ee8bd81f6aa4b0a4401553c98052076a0dfc1bf2791548e06f8478aa4319dc1e9951f8caa1902a8cd0c12a27056c01551e582864792a87c65507a639bca80c24d01ba0252904c3d107e13b8e371927a9db71aec360872c909b1354384884d09a537662c485870d8a1afc2698267877a0e7a12fc2670c72097a4e5c5830cc220fa2e3c6570b8d02cea8780b314b110461eb85168167543c28e95130a5e144c2458c630a9a543ca8992090a5e1474a8585170a261aec36489cb0a5a2fdc248841100ea053c6ec848b2a32318c8c88ee31cf6126427184b71daa320c76d80b32a01376629781830936042c59282c3066e492c6ec478f8f1e43a2a8ec28f064a43ba3c7c78f11064462205c40b011646eca56551b8bea1cc2732ce591c0a127c73255118a9a5442208d191262606dca5480e9082154660a181250926144a208c411260f4c1c20a55138a5e14b41eb8bf6a41348249cc550f8a46544a0d1d50f0345545e0a1924ea8331914a0c551581b649daa89c52914c5544640e90e92a1f1e3444051d784f6475aa86c6b70d860b0aa85c14902224f1407b8518aa13008c013849102be1462a83d067030a3baa853c0e12495427e6ee81831d912f8e298852f17c5398e73190a7083e427aa82d1270831540e33a85caaa031b0435d8728a9ff432440e51ada35a204427854fd887e21b4a67835f0cf6110aa7dc377299e0d6c21e54f98ca216a2a7bc39d29660e829e5c101279553d600681d2a9e70d541d443fd87fa029aa78c035075e46b2a77c019002605341e48080a9db0efc04054eb8cfa1902a74c7092225539e1de8435073953963f68060a9230394a4854e385460b9aa70c56f29bf054428645bf8b7e07d433c8614a9bb007c89353c382a64f0aa6dc5c503ed53661e3837aa9af0f041d054d582a61c9c1e68508a9a7038405354d181c2449aa67c35907760ddaa66c3c50a090ea61d48384a997089404054c98f961e1aa63c3bf0739531610f912ca98703cca5054c18022005c04054b9a9720442a5fc0f5022152f61d4841d08ad52ee03a80790a1952e689e80f485631c2438383a083bb0ac40ee54b7844a184aa5ac4651d5552ce33d85cca9630ad494b54af856a44caa56c08d011e1902a47c5a306f14f361e393cc8427084ca4754ab828e4dd2a54c03701c20202218c431086e19021b6c3a706aa0e141b687dd0fcd10ee3288ece887310e421d8640849b093412a8640a94f023c05354a580ea01f423f865508f1528e03d807d0b8a18523b5c76b0f960b82a50c14d0221444e03c91128fd7089410e85a880031fac8d680010709445e23f84791aef195420b4d6781d6445a699c3c308020dda15dc2bb132121164228d7702ca35fa650cca102f6059464c4ce5896e) (ReplayFast.packedGroup 6 0x51bc612461b8a5e0c8430d4b57851a1be417f852f27610bfe369930d064259c437988692192442c3a986250cde0bfcb2b8b56a61b1b4c14683212ce221a4885930ca533097c10c9298ad0b1944b424b6b8e1e2daab55c66322fd2dae26d8b6aad531b4cb5453b18e1e136c3698a652d564ec241fc22b107d59ee1149108a763299424293b096d759ec5b54c5d8e1e136c2c18d4109c63172b56c70f18c6136cb3d56ab89c635029b0c329227e18cc9b056a9890a138c6a08852a5171b4c94556a78e160e6ca2a96a5a7aa1372b51c21903f116de0f285b6a7632144429887b10de4ec2b50d5e900555a7e2ed85b4ad3b1bcc8d2559588ba56529d7c6d3090a4ebab4dc53721c95a662c3860d1ad558662429618ad2f022ca695609904a200c36984ad2c121c4ab4ac99118a20d2ab49c8270559029613d867924261a7ca6c8471014a105aa40c67708ba52042e4840ead2319bc0ac854f21be1d62b47c27b10814ef6338822b27795a36a95815ead17056486f8752853b28042ee86450de61b4c43f887d2c02482c4128593053a1c52b44c649147958062ee85810de61b4c43f887d24162094b008852ad0f194c3a656858bde1a6a41fc67307a220fab41c6d309d61c5c09d813103415a0632890f2ace314bcb3853b1a7621cdab3fc4830d6959f62a68ad0acf7138c83f5583ab02560c289567990d24324885944cacef1cecb3ac323140159ce31282fea8e319bca38517d8cd245f2639c5dd18e559c6190873aacdf0f5c8a752df8dee138c2428809104a12f496f8862ab430764ace95a0acdb036c05e535ba6b61cdab35c52b24cd599643e881cac9b1c3c26d853b17d659345fb561d8da62b4456c852b24ce5994b0e5669a8620dfc1e1869caccf19349ac56658da62b6456a92670c9e4d644375663aa9256f434f564d97c65932b30c4e30a9a42dab2fc54f1849597651e8a790c9e4dbab2dc2b30d9559665f1852d17ed516e08c945aacaf055c866535985aa0dac36987e310064d6489481cb0e220afc08184acacab512c43755578cea555ab29c65314ea29c4b28c5a50f7a579aaabc5ef2aae43cab27d43106fe0f0c34c564d89c642d2b25cee9216a127c84b56498cbe198c33486410b0e2a0ab23c1e522f91ac686d86b0ac8b19c43a9564390d243242d248138a9a204a55ec67115795906331864725b158fe3e8963e8d6b188435a88530fae58fe43e944c8c43189c3104abd8cde2af2b1ece4d032e3e9a8cbc679232d58ee8309059093e3b02a87d50f11e158e60ae815b22d557b6a9595ecac6f3f3477481751be558d66408bc90cb64d82b19cb2526ce2de2b18d0671c9a067c791562f8926057ab16c3090c811ac63588850a74301cc01e803700da445c9d055d38caa1174ae9562b88ba0f4c209562987860dfa5fac73725fa193c5fa4d9983023662a44d5af2911185eaa883cd0c2d4ebe37b93af10c5589e1e2837e9087210c904481b907a206ab12c6570b5d588e01e803b0b5d478e0cd82d08e331b4c40188250e321c5c2ea86ad23c643cab10c46d0caa14ccb0fc3d70829587643788252b6150fe894836b287d586e0f1921aac33138c43196090945585e3db8874ac2b52b40545613a99e43cab08c63b0d95186e14686d90c35583e1dc91aca2eb0a448ba47978db212143cb46b18c4e1ac417d461b890a186a9dac4f70e124ed2b06c65908250dbe2c7836eac1719fc22156098baa0d948795607876246b2b02c7070b95580e35e86c30e5d186e382861aac031c4c24a941aabff012c02685d2abfb072c0e4544b8df20a1ca2545b78cc2176c37a85b6abf700d401783f8abf300c401a84aaabef176c37a8714abeb28a4517936914491e5e2c18796a35301d48d455f381ea0452af8c3dd0a2d57be2269208abdb4f2c0af55e187ae5782af5c4a30f3f20143cf55e980520dccacb48638da6218aad8c6d32b61491e33f9246abcf0daca0d55e582ae145aaf1c01f0221578622d95df8cfe10f2431c6f710c5577603e861780f6185aaedd41d0d091e5e38088528ebb1e5c3ae544b8da6512aaecc3c506ed57261e995c8abaf008c013815eabab116cae9c3d3082944c632a9130a6cf1be49b34497892e1dc2ae8c70b24353e8e1e883f69d7b3af46e881751f453bfe6fe819f1cd938ae715819f1dfd38b6780819f1c59389e7138efb033e3e92790c18103063e8a3b6c41d0ed93c6e7178f03033e3f2a720ce251e4238360cb8e0c9c4b06540c98e4a9c17382c7ce8ef9033e3892705ce411e36065c70555cf9b1e0604ae6ce6d1d3e067c6fe4d8f9b7a35bc0cf8d8eab97052c9e255c988b6110aae3c2350629571687f9171062d16a637685a8ab87177464755c18e12135aadfd4ad014d56f607180aaab7718b431b840eab730f141bd55b78be2566638385cc8b53196487995990b5156d6acb959d06ed0d6e1ad8376ab6752b492647fd80c21ff422b4fd78dca17c42e885a90b5a0eec1ac865906ed24767eb891d02f205f46c055b18dee138c38b483b907617aaad7c04d073200aa0fac21703e956b6072924aab57098412f867f24ed04960a38124a23f447c28955a9a99e43cc1e0959eab4f4fec93b80df27bd56962c2864107ba0f5c1f183e12b4a0ddc10985aea2f7170c8bd55a584c246f413445c38426170c2d4513ba276568e8a984dcab43)) (q (ReplayFast.packedGroup 6 0xc94147831302b644fc31986ed2c465214a4593290da62abcb56907f2cd6138cb268c5f15265aaa122d00b048a0c6c2e18b5718f109162e18b5718ba27241224b5796ae596429d8d632cb21b4c53c8a01265e2fd25abc0a516ae317636990e705b20a1c81e899118b9439e592967b1645402eb2c853b21053c960a781b696af09ec5ab4c5dab4a2b460858ecc8b8702941928ad10b86467a568c0a52652091455796ad0da614bc9ad4aaf8df221bc43488092192591425f8ad08b87029419293290df20be4369966f139214744f5964510f61d849d796352aca31da2d5c6510cea17bc2d586b70b86588caf485cf009a00aa2d5d5ff0b9a06fc0f985ab00e2439a2d4c0a526520c94376828f0626056ca1081bf0a0e44fc31c94850b0a1be4369870f0b52596429d8aaf0e1a27ac97f964509063174792900b23fe21ea557c6510bde584a2d4c6510dda588c55785ef0b9e01342d44c798df21b4c63c89eb2c8a21f443d87612cee512a63cc6f90da631e4b22887d0a5e512e59282d9050e59e29b3c50d09b14d164f5964510f61d84b3b8a78a363029419286ed051e0c4c0ad8585118e44fc31f948509161be4557853b0a252abe376962313d6591443f91cd119229cc9a285a895271474a128373119200aa122caaf048a46c4b2c42458df21b4c5499645048a21f443d876115aa318c2429632a3632abc37c851d18f25914122887d10120f5c369944b0a26120c9b34aaf8df202943698325051e0c4c28394e52cb214ec8d8886921925914b0e8aaea3632fd48d88c62a9cb0294192948b051e0c4c9dc86bb227e18fc38784db0df2144c28e959513d6204cb22907b10f6138c3b093af18c52d5e32a83d716ad512e25f8b16a6930b64191944aa33f14ec052848b227e18fc2894b57846a19e491e8261232e162c2c386c703ee0c64038963893930f5c32a86f9014a1b4ca4594851392467c5ab8a932c8a21fc43e887b239a47cc412876115aa31dc592957705b20a1cab18c7d059e1754385961a95ab4c9c97e8b1e95272b6456a8a9326921604997c2d9064659525abc3d70caa1be428e8c7921ca145cb2293a102b621fc8e6932f0cea2d5a8cfd2950d8e465a4e4c0a5290a522c37c9329051e44fc189863902b64ee435b966f0a3a27acb22887f10f647343b089c92912467c9d7d2fd14e127264e492fd13754d2656c92fd15a94cbe63c852f233f31dcabb8c7c98f314bc56c4b578e165222052c0a5142d231e245934891870f5c29b919f24b1029651580a50c430c741d4c2d9051a1bccb1f862128950296aab8a0116ae1ba419592592ba602945158c7910fa209443f883d239a0a3437986d314e629d446388c3147a160c33495f7265e176cb4493af05ba0b6c24385b50d0e1c4c34284e901ae1134a7283a8aba72d5c19585c70dd2496432b85851456029453a85a510f6436c0ac8a3d14ea0a341809157045227ac923867d08ee2934320844d0a223daa63cc5a5230231e2ad2cb2315f22c7aaabca2b051a02946a0540f82b20c0283ec22b0ce205648844d4194ea29c457cd6010b491eeeb3c87d0814b285c3798b57014a194c9ae8a2b0da60a343dd96b715f2447418d8a0105b25ac4374865326ba19e490995570c021244ad282332b692be6515870f16ae0294329935d1a821c3c26d8b1716422c7cae984e30bb250c483e47bb94560a345ab80a50da6122c3dd8af9223a0c6ca0782d92aae5ac6b3c87d121ae27aab3cc7b12701555e374865326ba09ec33c92130d3e4a6430092432b4a146c11995d72b69503e329935d14012be65ab8a2b0de61c3c0528af91a833504a078a70a96f07943e891f3059d503e16c828d239f29cc8e789ea9a83194c13d867924261a7c1e58613296e4c4c1a74af996ae28ac3dd848b051a0294329935d16422c7c57c85d925162084416910b0fee20cc0f18a9304f619e434f825f04c2490c1148c5ba81e146a3ddc48b2cf102960528a16848b1c3c26d85811a82138c62d40a5814a19d42c38b570ca64d7412283dd0c8208a43dd96b10dd217bcaab85c32c27584c2e756b18e1e136c515828d0de62d5c329935d2c9e574cb5c87d12d525ac2b5cca2b063a472ab58cbeb18b60dac83755d38e1e136c58b8af9163e138c1b5906a8f7714dc47895d305024bea122c0a50cea2d5c329935d14561c3cb5b96b10502091437485ef2aae510c2e196b8848b1c3cb5882810de62804122848514c9091616c86d314e20a3433a8581048a1eec2ea81e30d325ae62e783bd08f15ade5ab96b587ae14dc8cf9264848b16043b88821225228f2052c48b014a28ac5ab865326ba1c3c9868abd2d6a5ac41358a4d267221fc8a589eb01620912b58c6750d361a7c2fb85f92d6211e2b5ac6750b0e0f5c29b91310a32025c11e96b3804a057a052cb570e1e194c9ae827b0cea1a7c90985f92d62194c90985f70cea09ec34f930d014a11e2b58c07501d20bdc1a740a58cea09ecb4285870ca60f5c29b950901495abe0a39550acf30f5c29b8512897f153425f55578ca61ba4aab4b3f967e4c3499c8b9ea61b122cb5390cca34f11748d34b6b8916146cb3c914096af28ac9868b6b16ae5ab2b3dc52f2d554c36515930d05fe2de2986ca2b261a29e2b3cc3d70a75595e19096792ce151be32081592cf54ec633a8587226208a40ac91090cde) (q (ReplayFast.packedGroup 6 0x217e236857a8f730a3442f885d21b643243dc830123c620725e5c35106962f1613d8330815f153c2f385e90b4a22043c6887d104a21fc3fa8663051a1be436991092d06189c314822f045a214c2168489090e02bc4324bb98b020dacaf54b3f94160ea4590c31d14152c7e543930d14a92c5e28e90e50a5a2f7a1b9c65922de0dcc0154b03990e4c346144abd8e16135a557c7b104ad27ae12b9617264d0dce1b9840e939305640c549bf8da658624ddc3212ce2056492e48c7814a285a3e6c32125b11eee297925e8b57555496c441190d218943e6429d87a6520212bc6d30b55029612b80a50cae196cb298a3c814b095c2088327223a02946a080a5050e1eec5918b1f053a16923ddd35d04ad18862c388c6814b095c9ae86210822029419786f90f7659144f547bb84ae104419391b50d6e44749ae80a5065e1be4369887d23e6209450082d92ac60b3c2ea81e324361be48e78a708c430a1c500441184ae10445158621051a195c6a0462184ae4d7451584110c42447418d83a91401188614686d32b4a188416c831d0f75241633e94468c43559cad2441184ae194c0528331242617549ae8411103a24142a68b170c422ee2482d181120a2f1c3108b20920b1be43a9866f167e4c343108b028823095c329935d0da621f441295631401095e12b841114f1170e9488e6888231b4c29796ab14e90c2e43d876105ff14bc97e4257814a0bfc19782570a765964369841106162fd4872965f0da65972208c6f910d22abc864875321ca2af2185d66b14790bfe53c8257014a0cc413d80a5066219e437c86d32cb2104443490c90ea619bc312881d2302442c29d830b05fe2724409828d06020f74af242ffa1ca0bfc60f4411acd61cec1908b8e85ff0bfcb428bc48617596437c86d325fa471c43490c922161d4c312830b0b862722185c2ff167d095e53c80a504ae0cbc5e5841104ae1be4612964510fa202448286f92c8a21ec3b080a50da60c2c63b8c790b0a1b1c31e89bb137e562c18b4c778df2591443d87610da619dc29787370c3e31da63cc48b0caa48e263bca4d273a29ca185c48b0b0e19d4898830b061e231c878851d2cee1bb45384c2584ae029419789ea8823029412b832f08212f2e18d832518f1104653c864b0caa1be405286d30a5e4bf49a6918510d22abc8648b6b2c8a0c3ca3d913715ad095e63b8411014a095c19a88f106361be43698c7d17963094146969098fb192c7e9957325b221a42a786252216472c5cf425784ae31de19880a484af095c208c6790caa0f5c2088bcb17ea31dc9d8858518fa19a4a3744118df21b4c515828d05fe2994242841084af029412b8330964b0b6456ac10b063a0aa2208c3210d69095e2c685810822095c59293490a5e21bc56a4b258c422f2a208c6d304ae2bbc592828d2361095e2c686f90da6095c87384110a3a2dac8aa50e787ae19e42c686550df21b4c88f851d21ce45565fa864b269a565440950e782ae1be48aa91c7179631f487386690bb24424a37861f0d8e4ac28e3c64b25fa46144348bc72192442c1468321289945562c388c72a560a4c0af511f87ae19e432a91550c7a447a8aac3d70cf21954a95962f0a25095e1eb86790d721aec898823704ae146a2e1c15922a9095e33c827b0caa095c0af80130032484c34f83cb0b8546c619081590c964b3212bc6bb0d721adc33c858d0caa1be405286d30e1e575ca9583d72262057c119825701f203cc15f81db00fe01dc03d821f06f6492c286921b2c56105c1cf851d09b22fd44099372a33f19dca87517b81f604a28adc87d25e6214289cd1c70e7d358e33a968497eb318c5fa8d62a203098c0f182cea1cf46043aa8c7d261a597a6afc87d1abe214a805c6310a31358e25f8c6298bb12fc5fac54d101259925abc52b2d552a4e331955a93932e3c5dc852b0c9e15349a649c18caa00f401b962b274102960528a168b9f191c39b45c7844244e2122c075050502960528245064e171c18a83130c7e44022e3c0a5048a0c9c4e0870f13922a4c53a86570dd2522cacb959d0df2171c14286c30d922d5c2d2887d0b9e136cb548a648b9f533cb5294388b8f02941228327138227245498a750b8e147432b86e92916565cace858522b62d5c97294cf0d9645ec2d2887d140220948f986f90da61c3c16c82872ac60b4438c85d50232137c2e784d50e192d5e052832715261ba492c4a93814a27245498a7513d61be4b22829d14e12a4e05283271392029494a82851a812726193948b236a447435e81df06264f9482a8fef1d9a0a9450049c1814a4d841224905897e29922e1c2eb05d2476404084710d3d16ae16c828706464e022d4c39506c5091680582450636170c2d48c78848b09142e185a90b56029448281150da62b4487345ab814a16ac482c29702b60c4a2d5c0a5290a522c32c85ab03f6404448289c90d7a588cb5049059382079448249c9814a5214a4586f90da64d1432c851d152600f4a1245c3a016029412285c3046a16a42c2870f07ae196432096490cfa272418d86f90da62d5c5928c7d19020b642ed957a96af1b4caad8a74939316141eb82350cb2190433e948b290a466494a815b0d7a1964b1195a12bd201a401545c3846a1614328827b0cf2465c13292430d3d16a60528325227e18cc9948245236216a438784db014a) (ReplayFast.packedGroup 6 0x147c41288de9abf19dc9a84c7d8b4a21f441294270aba220a169c04300820b4a594c87b164f436cab34b2586422a4a3adc2d505d20bac3ad4b198b021934491400f84de003c1378a6316170c848d349278c6e105a491c671045618aa46fc4e726b21c5a46dc6d52ac50b7629f91c685b7169443f920b10fa1be414685810da2505cabe94272836214c06b82dd05b611541ab87d891071b44a29456b8906146a1fac64908a20fd42b5862918f90fd6228856b02f60fd23dcc5430ac909be15388c3223a49d413787b911064cbc9ae4883854e447446d88830b4a21f4412925e9107220c58848db8df231146208b0b0da20b64abe47b984de0a9c88e92750ca646d49ae86cd13fa296486a956084df0a9c461911d24ea0a3446384e70f72248c14d86eb0e96147413785a515f2220451f87650a8e11442b2426f8df20a3446f88db148609bc53e4923918e139c6af86d3054e230c88e86f9051a2c9449185a515f221f441287170e260b642ed8b19261a2c9a491c4e70da61be4491885d85b21c5c42e854729fd248e37c828d15fa2ca4491892704df151c0ac826f10392c96153911d16491ee693a88c709ce1b4c15388c3223a1be417c8653236a5a1c9ae86b90a3a4c0c95883dd0cee593c3208229268a0b643dc8716a68b280c4fc836b0a8e4262981c4e70da6150c8c792f310fa069c412930317954cbeabc8a5914722c0c52d4d5f918e139c36986f90e1e0a34257853f090a136c6af881c964b139c36986f9051a2c948f185a515f221f4412871705b2280a86ac2d90df20a3486a52f38cde150ca0850d590fa47cc41282cf0e2e558c0f185d521a94ac615391b50d9a1be414692b10e2e0b644fd52b1904a58fc18e89faa4eb0a9c8d0525f94b655c44fe475d8eba074a91cc4630afa0d4491286a10c6248e263ccc7906a1455e8ab89f2a4bb04745375239a5de47fe11293d6a3c70c7450340a5814a3112884c44b2211220e4419566a39f056498d51c789ca1592884c52722124412441c7d7110655828d8c381107131de2368c76875319e413142a7854e0ea418d8a63234f1be43678410a213058c2b450d58e1e296c9ee929d2ba22972153c3a906560a9c36a89fc96071144a1342a78752201c18d828d0df258fc41287b1277a0ea416c9563054e17540e58b0322ba296cab88a5e96072c044f34807865627f235ac54321a916ae1cd84dc87530c6c36986f9051a16ac05284e72c7e209438985d507521ad48848807219a4da40ab82fd0fae220c2d291811505201e1d486b506361b4c58188068d6b0ea42d580a50df21b4c273831b051a58fc41287130baa1ad42419109223e456e29d90e2a23f19dc8d351098da62c0c88443a98b56029437c86d309ce0c6c146963f104a1c4c2ea86b5090a0ea49de832b13be2c04592911f10f6436c98d8157219a27fa88fc5a523022c6c9b48a82964b0ea427386f9164a22043b28a0713f6148c2a1844f0ac92c962d287530cde2c1a580c653242516ae18d86d316062c042d54b038df21042580c6d306361be4146832b16062c04b3f9260960314d41468b012282055c17e87d10fae1ec444185a50df20a345929691160d2c0629a8b012636055c60fc5150a2e1aec93a4b0385f214d4a84832b0636194c3a386b70d76498460f9141229e18dc1f1815f004a004c00c80f9275a137427a84f9073e476434d8b030d3d307e29a86530e8e1aec9308b012636055c28a4b018fa21ec460f86f9051a2c94b488b00983f1f4440484be900f1b4c18d86f9183e169488f887a8b571be418d86d30b56447c40384bf14dd4556231857aa23f0a34358848514dd16ae2d582f906592c96369828d16492c0e2fc91f48b5716ac369831b051a447c1a18b0322131be48844b038cee2c0a88fc5ab0da60c6c37c828d223e45541a782d5056a1ad4b1f8ecd104a51228aac27b221244de1ee8463219a54dcabf511f86360a3417c8331066a19e45819109851a5a4452a4b03aade106c1ee8463219a489498686a1087a055c32885d507020bf43e9920b239a20e46019129160516ae18d8a8b0df20a34331968a88230a34aaa8739082216aa59fcec11d4205940bd8e8f27823632007c6f90da60a34b2b800e90bf14cc42f400f801e2cfa878d14f21cf18c431b869aa0fb0c7454b4d4180ee01d417b400f801e2c7a63ec165060131e635094d50af931de32a968e983f0a3437c86d318de153424284bf100e20248ad4b1f98ba29ba137c5810da621fc43e887b2416214c86d912926fa122424383010bca06f40e8822f0eb9003e007826e91db05bc6df426fa0fa27ca057c3310699003e463800f015e09ec54540af801e08fc37c86d3151623bc475815904de1d4c057887d05aa0bac17488250eb7307c38a426f8cd219bc58f40af91d223b4545828d0df21b4c3a9910910fe21f4313822f045a482c4298489090e1d6c3d280af0a9e40a482382db04dd02beab78a4714aa2c7c912928b0ca22a02007c5a510fa20948f9828d2ade122c3698c7705ba0b6c2d2887d104a21fc41e8663095e0a3437c86d311da23a4523864902b24424313822f045a214c2448487001e1d6c3f68c790bb6179c58f8387015d31e634386852a961c4a63bc6f905a21c5cafb811909be135c3858a86984b11b43504c1f8baa47d43504bf58bee1c2c33a83930b95))))) (q (q (q (ReplayFast.packedGroup 6 0x90c37686cd0d7649245a5864f0a564d342a7854d15b6282c5b64bbb87ae146a5b6cbbb001e2db25eac6930c812ac6338822b064245349a445b7806200d425642438dda28645e98ab10ce21bcc3a9887b0ec24cbc43f91cd0dda32240f285b704862fec62e8bd518cd32265fc8c5d18ca2f56ab7873798f2231a121cbd3156219c4379875310f61d84997852f0ce21bcc5e9875310f61d8443f91cd22961bb436687370c3e090c8a48a7b04d62f5441985d50d3619dc5274ba18ace159409d80d50ed52d6632a919695632ac43768b59265228b25accbd316b221ec3b0934896b31bcc36687530c4a26ea56dcba1001e2d62558cc89118e1bb456d86bb0dda2f4c366924915623996327852b230932265e98c798a8e31360d6881898931d8c9db4bd58caa28fa5e9c6ed0dd62a025e8c463246654dc91c8c7896972e440078b4a979b1bcc9d9969c977b312c62a85d9189d2ec66248c4c9747176c2eb8c88968301f403d86110e612bc62ff86a0954f1b8c93e4959835a50424abd69d08a211f240cc5210db2139c379881885b70b6c5c98957177a15345d885332551255e16d9416897b024493942db85b612f45d8932f10e221a4864921917460e3c87290cd17aa0f74245886f104a1ec490586d912ae25649608bcd276a135c5e986b70d861bc45a0918b04ae16945538af117a2118c919827b0afa02dc350875b0366557c040821f05892f361f295d706ee0f745d8895712b203e4599815f012248cc5e88e65032e4e742d281b517a6446c39885d522522f340d9860729814b0640e8b40a433122c1f28bb10a9e51c437886f317a613dc9da934b09a64454a6792c2897b2ec4997886921922ef425e9169174512f65de82db17624cbc43490c9097a153437e91a517a2118c85744bd85b62ef45d8932f10d243244ab8959089212f426f84e317a651dc5e890f58cc6197e2a686fd0ea112f622483dd17622ef4242932f10d2432443788090a9a1bf43a884bd0cbe4b025e3c43d0a7b0efc1d042db97624cbc439876510de200c29586d9178e51345de84850a7a150487a84e109462e8c228836b17a22f3433b92190ca22f4c37b82daa89b2f1c5d8932f10e61d942958735035a2f1ca2690d5174551361f29216a89702440af4715a51e08341078714a893047479d518f8a9e463aa23c3cb299550e673481931e7948661b2836b24222f3229ec44b0a7a4862a16c53f0dfa4692a13c76125f95096379875097ab13dc5e98bb10ada13d427c84df2ade2e4c29a86f30da6255c4ac8bd5265e21bc434882521921c4c2ea86a30b4a2f42a0dc5d52251505eab78b92a81f194c32a8b98849308540e2824903e54f762459260a7af1fd421653b18a1e1b2a9d7c12702461c249fe53a18dc61d1a9cecfb91f92127c750537d8292043a9b0c0a92b2608ec18b42b987560ae2982c23526094d6e8ae82130b994d462c29698a6931b64b38436f87660dba790c1751e4148ce231957e8243019c09049c1a46627029a2c6dd26f945f637d917ca65f1b64b3553038caa58aa894c6dd22514bce329935c83bb070c0ee52b1a2724c6a904c36b2d1e484c22485d5241250d48944dff9bfe3f2c74f81831b790b4e14694b705a50e4e385867526d21a6c34c85cb05020e4c23c5275879211e292fc46d082a10649ef83d529b2519a900c52d0a5e2bfa8f7c52f0a5a2fca8d3d27b22af1aec924510985060d421bcc07d06f1440610d8350a18b0cac8d04c5b8642473a585c6eb285926fe4018825137d2c0e32b962287eb0dac1fa4af989323b62505c48b07ba4394a2a856d25dd237e88591ce90870dfc1b145ab87a2210a1fac44b24110de603a847a8603198434242dd8cae4d7216dc4e710de21cc4128765248a43142b242d3851a47ba153c70b0b5509be1ac8378801f2c2c13786f9001e0a9cb2289f2854f2c2c137800f10f6436c0ac9156801f003cab08b0b001e09bc37c828d10fa209416e82a705a608a45318af9248a2a2c2ec8679150e161c89842d3854e0f5c146887d05ba160437c86d110a6120c43d90db18b50a9e146887d05ba1be436891f305a62094585800f04de0a9c16d8a8b07ea187c52383011416237c53143f5851a21ec86d940e86031b4437c82d92ac60b3c38b929d0baa078c2728a872ba229ba16ec87d104a2c2c007826f0df20b749228a6285bb21ec86d8b0b04de175416e867904f60fd432a869d08ba469c585800f04de0a3418091cb14c629540b9816525e50fd616e8b0b001e09bc1fa910522010fd616e887b21b621f4585800f04de1be414683012396298c2738a81164244140b586510dda582216ec87b21b62c2c137828d1516176c16e83d702b20c04114910915010b761378b0b1516176c2ea88810eca003c14683f50c3e291c543852708a22c0c52a936905ba29ba1fac26f161621ec86d8a8b001e0a348e58a6309ce22043b2887b21b621fc3f88a47220a0fd28e3c6630d09469e11491310b0a2a02884c5850cb253ac5435105948e147c531510184f619e42ea88810eca21f48f9887f0fea2c2c007826f0df20a3411486251502291c2c28651248e1a7452a84490a8648042b280ad0e22440287dc649148d2c0e2a1852710fe1fc4882844b11021d9443d90db221215a40bd82fc85b72c2c007826f051a2c0c57c897105b543562a190fa91bf) (ReplayFast.packedGroup 6 0x482c5e98b4508a60a742e588c70de6090c37586cd0d6e2e84af38be92cce30c4ad8871707a202c463784df085a0e045664be990fe482c43e95e725163234505867b25be31ba431c87d104a21fc9058ae10bba579c4318ab72ade2b4a5e9c5cb0a5a1bac22985cb053a231c5a28ba1948e2c7e510956f163d2d1622982430c96172c37986cd0a5e4d32592c39508792b3635d86b709a5253e56684530de6090c4a78453001e1bac5104adb87ba48ca566c6eb08a60c8445c47ef93e629bc3f78a0b14a922e60078a208b97090c22986f31172172c190894e8b97172c513494fa1a23f4a45cc6eb08a6172c41acbb70d3b003c5b445cb929e20d4192932908a6090c32586f30d9a1aec4f3867125b222d445c851d21c6430c56d8a48853b2b342948acd0a3a1a742e584530de6090c37686eb133e268c5928acf18fa315c19281ad0a4e430c5f481570caa068c14e8c12964b4ca42e54acd8d3a20d44a7c6eb14c520d622986f304861b349b9469d88a6313422985230d3a172c3759329154606b433894108d6b1bccb4e93a511051a76291845309ce207496588808b97114c37982430dd61adc4a7881d001e21f443d8881104a1d843b28acd09ce317441a924511062f5c5e185d50bb228bc33a921b26d2172c0f18ba90702554c554827b0a46159435a8449281e1a72566c453129e207443d8761001e090c3758acd176d253e1218aa110f61d844a78acd8a524bf24a7c94f0dd62da24a7caa111021d9443d876110fa090c41a84530486209437992450bca178c36684e70e2e200c375829b0a4616dc4a78ba095434be4229c453229a43842298547229a114c121852925fa21a486486e7103a2d14373914d08a614a412192fd10d2432440e936526522a824f8c54726c920d6325883487eb50d41fa49d789c24e4a3ddc533081d114e373845322ae29da229c6e714ee275c121914d0dce114c4388b1925f9114e5928acd0486114c90591290baa1b9c35e8bd30c5a18c43198c0114a6118c350827b050227c43dd8a33064a0c5c95784428f77090c3dd914c98031b9c5c14bd388a61b9c7678a5317074ce450f4b6781c64f02592c6e714892c66297853117cd2b3643d87610486453497e852f13af1b9c53045ab86d6193428f85aa93ab44dc95780771337184c35044a3890a128a3f7c3d10a9e2c6443f93648fb741247f044a389c2128a2d5c44b0b551e563ca87c88eaf1aec35b95a309a5178619092b088a71b9c2298c550cc61784ac486e7176a090c3758c590c96265c4cd86cd0d761d4c96c887b06361d8497e851d2186055c0bf8c8921c62b340d18c108bc31b9c2298c550dd631643668b2516cd177e190815925b21abc96644538eae1b9c35d8b8308a649242ef85471845177e3ab854d0bc2177c33182430fde1d5c35d845307ae144c28e92fd10e220f48e6920b24920f945c1864b0dce1b34630930d18f6175c8b185910d0a20e406b94f30fb652f22f0c5470ead177e3ab86bb08a64924373854718fd114e5c187570dce1bac22985510a7e177c6369217185d177e3f784530dce1bac2a8852117062f4c5ee847708a214ec856445397061b9c37586bb08a6456c611445397061fbc37386cd18ce30142298bdd0a56198c8bf8b5a88a7319c6028663095e090c3f7864b0dce1b3435d90e31416147497e887110de21a490587f1100643243a991850d5a30044eb89d506d644a425184ab0bc2177c09c91ad08a602841fc4c059706090c3f7864b0dce1b346178c05141614ac8c28c8a98cf1d5c3738c670a9a31b2633c7ef0dce1b34633852b19065aac5b94c838a9a1d5a633c7570dce15345f84b838a9e1d5a3f7c7570dce1bac648854719061fbc2a78c328fdf1b9c37586bb2492301c12187ef10fe482c894916717051fbe3f78b838a9a31c23f7ca0b2302323a3abc6e718ce1bac8cb8c831706198c121919d180e114428f87ef18661d5c43f888124161d94894856522ce1384638519d8dce319c375919719062e0c1eb85230cc61aec28d81570eae22043b2878d0dce1bac35d86b7035a4c040d0856728b631c28cbc24305fe2e0c33192d698cf2e0c8a68243232e319c8ce86e7148a55bc5364c678c8a14ac1b58c67265d46768cb8243061645a28a6c6e70dd62a323f7c6630c8a0dacaf787ef219245343a851978cc6090c37686e70dd61aec35b919710fe21ec9058761233a438c924851d25fa301c1b591290baa175c647867b2433172c2e49098a33b090c37386eb05fe30ca8cbc6e70ea21bfc37e8b5b0dce465c5058b72a32f46fc3738b7e97071b9c5c19197185d2e0e90c886921922e0a8cbd19724321b9c43490c9237e322c505919ca4331b9c3758c9105fe090a5c1c6e726722e0a8cbc2430dce1bac648864b18fe20d443490c9243230bc33791970ea148663738c7f0dd63244121864b106a21a486491bf15064c348ced19d18d9465e37f8b82a2cf17542eb9369191d453637f8b86a293198c3ab47bb8c961eea644d32917691eee36687ba98cf459caf74bd38dd61aec8ad4bd18a5644a4902873e96db2f440da92ae8487090c37686e714fd104637f841095b7055c0bf81a284871bb41218a5a8e6f19e4898424397a61cdc12186ed13da2b6c43490c916971bccb224adb97a64cbc3768a3f0dda55bc5338c5d1431090e99486f317a6)) (q (ReplayFast.packedGroup 6 0x584428d42d38e060b4a30ec8690e790fe63eb88750e790fce1fc861d07e51f362c385850c251d4e8e487530d524eea3a9c7530d4a472239cc6470e711ef611282f68f77087c0ed46f781825082376c3051d991bae33591588dcf1b8496a4625822a4f949cb45e58a62193c95f45e39042172e864915e8b57022c01542bb81820b0415d82c689d716042d54005840e09b43d48793240e00140e84453861e43fa1fac4630ae902361eb86550d3e104c046924c87e31934894851f07e90f3e0e0823c871f1954236830b87ae1eea16dc83522510a9e437932e84871bdc95e40c1879e0c2c229838f0486192c06086bb05b6151c46392490de61b3415383f121c6147497e918510d243243a9862513764ca45c942a7854e0fc61e7830b08a60e3c06086bb05b6151c46392490a9e1bcc12186cd0a5e4bf443490c90ea618944dd932917110a9e1e7830b08a60e3c06086bb05b6151c46392490a9a1bcc12186e70dd61b3415391ef25fa21a486487530c4a26ec9948b8c879f114c1c782430c960b6c06085470a9e1bcc14d86cd06d614ac99789a310e221bc434920b0fe2200c41290c922524d142f185e500660f3c3a9862307ee0fc4068845923c21fe4002879303a10f3e2758717026e12b2185c453071e090c32582db0182153c37985cb0c620f3c31b83dd06160dac295932f134621c4434920b0fe2432489483f12c8a17542248699157d0c2e2e583dd08a60e3c12180c10d760b6c2a388c72492153c3798aab061659122e5c453071e090c32580c10d760b6c2a388c72492153c2a686f30dce1b34289851d25fa21a486496450b962ab455582a7230a2aca2e5c4530de60e3c12180c10d76144c28e92fd10d24324b22886f100621c43f8920b05b6151c463851b0c9649242a7854d0dce1b341b589a322524d1494585e30bca00cc2e586ed0f7a0fc431187528f7b478406180a101964f049578d748ddb240447c82a7120d172e275810909590e3e16d845304862b1cb2886eb0486114c16d80c10a9e2b1c2e5838f0f7a0f74376854d0dce1aec5eb8b45130a2b823ded65118611bb6375838f01821aec22982db0a8e231c92486ed0cba1b9c35d87bd054e19fc22985cb0a36090c37586cd0d721adca95815f01f2135c26e84df07021f34566438f8f7a172c563845305b603042a388c70a9e090c37386eb0d760e3c33c87ef14aa0a9c231843d0702118c13d86a10baa44a44108acd105a2b223f7c3dd15410e3e2e58243158e193406084530a9e1bcc2c086eb071e2ea456187ef079e248c43f96448fdf03042a786eb071e172c5d48ac3130a30b422982db0a8e231c563854d0fde090a4c2c6bb0a36055c289851d0f7a2b1c16d845304864a2c55c88210d66442c7ed438f8f7a114c16d80c10a8e231c37686e70d760f7486c82a7071e118c4ea92328f7b172c06084530a9a1bac3adcbc3001e2dd22e5c0c105b6090c563836b0c9a1aec2298547118e49242a7854d0de61bb437386eb0d9a1adc3de832526524654b288b450b9630b460e8985130e2b0c33a8b172b8a59140ad887d0eae522441293590b92522c81f83390eb52b1e06086bb08a60b6c2a388c72492153c2a686e70dd62f7c5f982a7158e300a5a2cc6f18620a9c64648838de6220a3dec7bd23012b365668a2e9593176441c42a7a6d2515450596af054d2b1e22982430bb21bcc36686bb0d6e2db2441d56b11051f3637987cc9573090c22985d905b61b3435d86b72516333c41084df105a46c426949a3abce20d6902932e85b703042a382da8f9b176495b883885b7114c16d80c104861f345af8ac7231615342a7887f186a302c8e6930d2aee310a3e6c4530f9a0b6c06086f304861aec2a6854f106a2b1460496451702438a41ac0c10d76492422987cd05b61bcc121854f106a2ae45ec964510f61d8429892fc906b114c3e682430c960b6c37986cd0d76438c86c96a70a3a4bf443490c92c8a461456447cd8182114c12186eb133e268c6238b69001e2edc19295c502b615342a78c3f1826282c5a2875685b7114c37582db265220d216dc4530486192c36686bb26522d8c92487cd17160b6c298918496c72eb40078b5e85b74ca4060845305b61f345b18b9b141615345d54b638a9e03023e6c4530486192c37986cd001e2d8c5a9866f0f992d8e22982430c961bcc36686bb21c6436428e815725fa0c8443492d9221659ca16dcb63001e0b6a5c0c87b0a3a509a5b6d3ab23020e0443e84d3104a4b6a5a2cc53070217649d54b1f8cee10f2566c00f17011ef63de928a95432ea40078b5c950f139c463494f97ae003c5c24863801e2d422e5d0d907ba2db4919429da41644a2060cbd3168a253c229829d0b96231c12186eb0d9a03045438aa12652218a543cbd72d3a177435a9601179a21fc43e84e30d66482c4018bc3287e55bc5cc40c181821bac5a2894f14690306229829d0b96231c5a286eb163e4ca45a286eb13e6172c12186bd0dd6114c5a29329064a2a1c060836b0cea1bcc37686b70ce21d4443f920b2252175490c40c1956e2d4462e80c0950f2d1422986f304861bac81a875110fe47345438ab716a255dc6014a8788a61bcc5a286eb206a1d4443f920b0b96090c9458a8681832fcc98680c123562f7a431cb4508a60a742e588c704861bac43183250ce221f4412887f0fea) (ReplayFast.packedGroup 6 0xd9463e85b3184d0226044863b0d8a524428c4d458b0e16241334d3d879643fa69bc355070933e60698d3099bf1afc35c8cde99e7037467c4ce588e2302a61ec0d501a6339467b8d2c98731afc35c8c390e5230f2676cced02ce059469e4ced99e605fc6764d21808a010c6904d1b827634da672c0d5293d2cbe6ae8ce51a99292e2c38d1b165e32442ee8b2c937b35144de955d0d7e18d431d86c50b0a1724269843d1a9e355c6b08d69083a292a602cc051ad52cbe2c38b2f1a35347e68f8a76937b26f46a24c7b98f626b287fc5850b0e1a5c92850fd890a12aa868c21904c5352e6718a891a9335ac6028d56949712cc5254d478d7e1b1436386b90fad337e39686350b0a18bc2c3860d18aa1a7a66dcd471aa6107c6a5428b8516337c25984b519b5337e6a484bb19bd413e0a193748b57012407c85aa937b0f0c4de50499982342c0c18c9aa07f03a481ac151036d3f6e07081b69fa7052492b4f8d80fa04426a3c421084a351a615c3bf1855376e35f86c51b9f012402684d89a87011c9a04d398792345a694cc750e91347e2c2858724d51e763178d1e85cb578c89341e782620b2c0f382e50f3a1f22204c4092a91347e35c87469917011c64547ef8b0e16243f74d1981b606da2d5c58b0b1200dc2d54d13842a093c8bc4d038b0a162c3dd4cf984a24aba0e8c2e30f2a074267bc0892499079e10182cb03cd331e1348c8d04c932fe36f86db1501329e10c8bd2992317642eb8a8897ff1afc2c285870d722ffc3954c8d8b0e162c10a81f69333266467e4c8b8072162c2c4809101e600aa644c3052895321610c81f69333266467c4c839a0a33e42d98d0e98f731ec6b54c7f896e46b263ecd430b1e346263dcd270b66353a63ac2b5132131b66b58d450b1e34725e8c6dd17a130866108d2e989f089435f85850b0e1ae494f91eb189d319ea60912698c30f3462a4c439886317e0ba8163197d315e1128bd298ab088c3e64c4f8c6a18bc34f4bd18c962f42626cca719a9310e9188cc098631f941c24c2f8d7e1ae43964c2b8b0e162426583a0984f344c2c78d1e9847340c67b4c21998a127c6944c199a3a34e41518cd4981716142c38c0980f201dc3084c058d0634c2600c5850b1655125ffc72d079a49425fdc0f9198d2fa61e6861097cb52ec5ecc3c908fd2f4e1e587cc979b13dc9bc4bc38c6618e434d4ba997523d340b88dbe9753059c0be8da896eb2dd4750817d1b192dd60bc8b7497430f248fa850c97270f248ee4b85a37e45b48be4b81918e29da5bac1831b7d2db67e690b50ac642b25afc62d2a752d166568cd502ea344258bc039006e00ec7528dc302ea3e322b0c5610abe42aa583cb070a9e2892583d0e50a9a28a2570c6090c16020256ec45b087d2b26730842521392b1e85790a5083e39a2561c54b21492ace384850c94a3019c035850493d737ac7bd81691dc127163379424938717d4b02473986461ce20c5c323264e585c156414580765312052c18b014a05144e1854d18dd270e5618757864e46820a2c48b028a27ac866815b02ba151c4e189c5190231148b588c715121b8c38487570d9527ae0a285470a9e30820a2c54f1516122c9308a50814b062c559814501492756024804d09b905162a7956f143a2b1c564914f0a3a2b740a28a8913aa27ac5058ae093d72f944f58afc95c34cfc3279267230a21bc6278aaf16591d5e556804d0ead27566078bdb13aa2c1a0a2c48b0a3605740ad8709276a13dc024812328b201bc0a2838122d61cbc36585d5052a1d5c9d595af18552b76245851b02ba056c8a7851d051e188456e8709276a5034024812300de45aa56ed56f26462b745ff935723092b763279267230a21a4864918b26522b72564cac7143a153cab783dd181e2f6c36c852f0c9e2754583828f0c42461461549d58db22752563ca1d01821b342a7956f0e6a2b1c5888afd24022c1c3278a0b230a2cb2563c6cd0a9e55bc5638c0f17ca282c3278531230a313a563c54f2ade14bc5638bdb14162b244f58a88959355bc5ff86cd0dca47dc5fd4ac786460a1c36686b70a9e1794438886f241647343d8825727022a2416a84f70dca51641c0939f225220e46138a0b19091d5e14a90fd155902962a3854f1386271461090cd21ca056c0ae851d22d602945918323188a0454463810b15121c249868a830eae503418683071d711d5e50e828706461b6c4e289c30d7a1d5c3728381072a31d4015864b04724afc438886f239a1ec48be82ad03c657f2052c48b01824bfc38480a4958715342a38c5e957f15342a78c1895671534535424580f60912556c6c32275275619185e5050e21bc3d8825727022a2416a8709287521ce24587090fad1e2e1b592d0831727545598bd7155a1474299854d0a9e2efc5d28a0b145e2e543278bb30db246120c4c10b0bca21cc3c5818b013e02840c4886f100621c490586d90c9e0dac5e8934525a212b410583b9039a121c244813d10c92ab655690e5157d2ace5598abf8a9a2efa55cc36b1da52ace4ea853521ca2ab62a78ba493ab151c5e440a5943a029454449a3896612dc79e4987809a53b24c2c12326cd248e8278ddb03023b1a123d1b92b22091a3a9c6710ea5241e0ac832121a524060ba8dce91f302ec957932a90eb063c72a4835a71e0d3a3f7c3bd07411bae38086ea8faf))) (q (q (ReplayFast.packedGroup 6 0x18cc891815f04c6436405e400980120be445a80150db214bc190800d005b173c43490c92312226a006c8b5002a14bc36c8735125e00e401e8c9311ba192c031873f0caa21bc453880306d643f42568ebb117a137c99d832c801322d400a86d90e6a24bc016852f110a228499488950646002464988dd0c96018c95f86310caa21bc453880306d6062425581570ad5002664f88a1046a22d400a852f0db201b401b803d00e61a043318647037a173c00488a710e20f5c41e800d082e104c299844908fe1a14923858f1379003600a88b50db214bc2e7886f1006327c0de88a7001200e401e800d0baa163c2eb8ed321fa23542998407117a4da44628ed1089e22ba006c62d002a22d436c852f0b9e21bc4018871107a473464f81bd114e0f5c32386630d02228419782351956458c8e38533080e09ac462826113ae113c0f188bd115e1fdc97788d4801300546498647193e22d436c892f0e1e08fc01c80370b9e21c44378869239a20f44018d8d2192198c11886870d120edc10580d10012028c3bb87930fbe1fa40e9836f0bd600340dd84ad237e0b248be400984160024042808703a6272c41d87988463081c067826d0f521e9c3c9877503a6002405141bd802a198c45a86d9047e00e401b803d0a56193c2e78871107a363476c8cd307ce0fac3158689010a06f41188207019e1e94136496d939e25b43728cb0993f00e401d8ea4802b23ac65b8015125e1b8c19387490cb60cbc87c91b5116a229c1b58cb911b9005600a88a090e721fc41e91c6802b226c4978cb3002a23aca3288dc802b0c6c65988b5125e004c00a88eb196e23743718c6516020a642ea8873104244a464f4cb3996622d449788eb196e1b8c3a4874b0cb6229c1b58cb98a6a229c340806d007a01cc462848108a2423a659ccb3065623aa659c013002a0a646598cb7933e23aa659ccb3114e2fb44754cb3863624bc47586e310e62084659889490e722d436e8581051a1bfc497910b0ee24c6c242815710e622f2659c92f116a0dac01c803d225217542eb810b11aa3b0c383833324a532c601d803d0cb216ba655c037007a229c46e84190892471a652c6630d0d328e32993a098cb00e401d8c64992724bc01e88cd242223724eec16302c23632497c8b5125e238c4ee9329112a14bc993886f0f62095c44d49dd9142324c471492f925e277464fc8a717db196c29b8037007a0f5c20b49dd925e277447188b506d601bc01c803b007a01c444d800f11424ca419382f7112a0b647598fdf054a40b24eec92f133f2734466494d893e4252497c99f13ba25349948bed00e201bc17b892f0072042c75b4c9d80824a0a64bcdf721360fac8584c93801e226a4e2c543138931f632885ae98cb0cac4354c3d8b0247c261cc6470e79309e0ce81991e09308e718819b1c0d30867a293871df925766bf8e9502c63a0a4a6c94d001e25725f6c94d125e0b644ee4bbb8dba333a5bdc39f09b92cbe14486e10a56193c18f913905f92c0e3239184939b1ba458149998a9a153c4bb472f86aa01843f693c707090dbe2c794f506dd0eee10c83c10b8a1842137c3bb04dd1266120826c88174e6c06094be81132eec29d405b80b60224aa480c3224e18d420540898932016c0618089133226f41b2862f27120c2c79240898932016c9c889bd06ca18bc185808884d326f41b28c4c8113126406181b70112323402d8499018618d431e862f00fa01ec0a88cf7067a337c13486990505022624c805b01861afc31a863b0d8e161c35c872f01124efc4e681b7232205440908361087927364de83650c5e0c2a4ccc3450e5f332465980cb1a59022601b858b0b12350a02dccad019e016c5f689cd1ab61fbc3978d2b19b2033c69784b7011233ec06185b3019e031465980c3137a0d946628c2102d20284675836d083649da397c9cd17da356c3f78cad018a022406189bd06ca16142c38d3d0e5e32341a28cd7196234246878c831a0a12dc6808c6504a2308c95782b718851cbe4e68bed0112266464686bf1a7a1ae43978d5b0fde300467185850b0e2dec5bf8b73184e2cba4cccc8d133230e467382cb1a4d30e619e8d34939b27346564bed80b6030c81a84998112344202dccad019e03140688089137a0d9431d862f0b0e016c24c89cd0ae61fbc2b68cd7196233ec6828d0b1a1a34f468984bb07de320c20b8bec939b03446ab44999aae1afc36285731962017663e84dc80b71afc36284d7195a033c0628089137a273461c805d187a016c66b8571051612646704c3d937a161c6848cb91a5e15c469e8d130516356469183ef17d901764de83650c7618bc20b85711a21016e2a880cf018a022402d805d137a16142c38c3d196233ec6828d3d1a260d5425b8c83070e2fb463287e506d6202c2764c3d937a15c414584991ac930e64e68cad018a034431a863b19ba32dc6a9843d187112661f7849917c130e6061819b24ee33c24e6ccad018a03444de85870b121fbca6b8cdd196e35446aa8d53096a066c6788c8b199a127c61c45b3829206da044c0cd011216cc64b8195195116ce066808919f2329469e8cab018e324c6898c9f18fa328c2d989cd008e2fec61e49cd937a16142c3803b139a163c64e4c3d819a022464c81911951022661e80c7011232f263ec4351a89022604495330d8a18ec2894c27937a) (ReplayFast.packedGroup 6 0xd47d14b93806600d436b859883f707e40fd807f00520e7a004c00917252e860048bfa973f00246274b6380122e82570c00915c1261e004898696af0024acd44538012114a351c0090d452c5e0048d5e86e700241b94ad580125712557c0092b052ab600495ae88df00242374aa7801245d2512c0092b15273e0049584939b00248fa49cb801247924e1c0092a4927060049518937700248ed499f8012551a4cbc0092969263e0048d6692db0024a394963801251a24adc00922e1254e00493ac92a300248634279801209e24a4c0092541251e00491c4928b002475548578012215a49dc00923b124d600490c2926300248c3492f801245ca494c00922dd2496004916a922f00248604913801244b2015c0090055020600480809223030419b833b2abe43bc15f86c305221cac2ff87ba8dd70794375490d805e09ca397c3a70e5d2426512832114a923fe36b910e8da3192c36891848dd71bac8b6916891ef13dc2ba48f38d8a1b0435d949691d700241e491d0811b18e404648e38db226ea41dc0f310751a9e0a886a683cf080c0f348dd8d922ab246ac8c716c51f7e29187de8ef3025c3bc4329889a0ca2466c143036d223e370888e90d714fc435468981be1a221efc3a71a6d08c61ef82308b5312342d448c581824c2a45ec0c125fd0b0606082c0858f030416342c381820b0a377c0c10ddd22d60a5814d0e6122be36e9208914f1b745dc48a181824ee244dc65524bd2256060958c911f0a2456a48858dc24e02435c52125d5216600483cd044647b241dc149021e4ca40af47f79f6242140cb8e568fd31d8486d82892826187c17d47df8dc24e523dccf3b1cce064c7e647ad9e76066473347a98cf25a3c13d863324791e9e35b86bb09b11e96026804909161c2426c4799809a0124245952c883f3cbc20f8f308f2701340238fc11c62107c7dd478ba49251e4ab7926923aa0ef41df8419214e15da06cc45b24e210fc06c93de8ef3002411c95128883447c22e83d30cee16242c389bd29ae0d9422093fb26051dde004911f11e2088c22e867707a639bc21e950f01ba0f0489686b90d8a1afc3e684fd1d22135a1afc14d1a2e0d7c384850486bf05349e942c581f25174957407181820b1201cc65500e23c242c3922328da00e4124835f28f91dd62fc92208ec7002488d4753a48602fc05e847f08f2024c33c951e8e730024a2346a7a322142a344c43501791996217947c8c5703e441b45eb80f201dc30a456b80121b043948edb044a4bd2256c00903664762252c6cf0db6466a24cc031005e35e2205c14d0815109e004963928190f9e32c95d506df4fec56e432987a2199421342ff81222162164cec102ea375212bc0c105260b1a11bd56f278108c611b80b90135028e228844d173d021e25686a70949021611a82608107002404091db04461caa039c67d2b6e084c7eb406d8ca217fca9f403d80120124901403b840e0344210824101061de43d684988073195433a846b006f17dc34c402da72256f41a640158db61ce2009c653154d004633b8463289d00260428009002a19c44cf88e3002600b41938010805b1b8c01e874920b2196c453836b1169004e01d8009010a238c3718015005a004c4cf88dd0c8a22543388039006e00f418d82a50e92363476c865b0b1e229c03983eb231900ee01c803700763a946e1806d03023f92042c0130012273444d88cd005a1b4446e956d1129004e00980851136003c4504085801231944714009801223aa037c0c121ed01b601d8b17066e3fba016c009005a23ac97988952d0e22d4037806d00722fb429a81b702162cfa016c00911d600b4329831b002a19c444a8327114208ac14490d7277a1f4c37986fb2296238c91588d4805b0c6c00a867106520046450822b220e226a004c08504620044004802d11fe59ec479402d810e0044323802d014624c2016c08504620044331955b1142003c01688e284631b3436c86d71962263a043c0130022191c331889b116a225437f86d906464b62039c00900e6223a042c085002208c404389351292590c9974087810a021cb3d80108463021404380110cc6258c49d853122fd021e36786d9132d02160428013046214c411880870db60044323803b0b9e4614b558869128e24ec8648fd722be2514356878a846300444b18935037b1b64b3d4085802200240de88f711fe4cbc43490c9010906f600881bd12a6254449881d38db25aaa0dec0110c8e028e1908062810f004448689170db22d5a042d18911e501ce8c5889a8023004445a40718cea270a031c22b0ea5004644d8009002224240318a89001e462c4ad887d00261ec412b892480c700240088909231621ec3b0932f05fe25b2016c03900760c6c43591e88023004400ac009111d004e01c803b01820c9487b4011a31621ec3b0932f002a004c8c5887b0ec24cbc4408765006e00f4008891112520f5c32a838f2606104c4e08b81150e244c224851d0f71004e8c58013231621ec3b0932f002b005439a8062802b1954453401391c62abc43e4011818200e401d88e3001e004487b88a080230c94450400da34a1d8c2e74009802a22d429788b50012005436c802c8013002400688b502162252006c92f0182483499482ed0d861b2439588dd125e005439a806f00da004c008807100e619e413d80630bea)) (q (ReplayFast.packedGroup 6 0x1ab42a385232382205c864874d903a2862356c451089e28fcb4d8a4e8d57151c2a6854f14e2299c527956f27ba28fc52d932f15010aee15d80c100f60874a5f82c28c8b076c17491008c4705dc6df461f8cda591a2f6cebf05463f8a2dbce9702f636022dac74b0e9a1af49c14599a3220dfa2a4cc912bb65062281c51f12ad13ce03e930e89e3087c112807086031924228830086bb0f1c1ae837a89870b0414881f287fb52b41fe44c1863e1fa21ffc6310c6e0ffca5694d28973148c5c044b38b0a1b9436544ad829a5332254c11d0a05129e10d82c088af1c1c2f886e50e550fde1de84352a450fcea3286530e0e17d4911833f24a50f563ff87af0dc2042c447942f094d062e2e480d881eb159440d868480ab0f541b14001800203d418d83f3064a062c4e3894b125a0a1c01980312ac2015443e418b806600c444986db11320a1c0c543f387e6234a02ac7b100aa0ab21f9c0f5063623a444f83f30cd2441c44c43f38c3e460c39e40f586360cac19388b3113e224c37080f5006200bc3c489c886df039423d43299b2e37bc25b8de6854f022c0af423786f215da07ac03300622fea02cc64b17da23fa02bc6dd28310006627800111d10156370899c80a749b42544001854e234c0008057046e014c02a8059055603d42a689ae81eb153449f81bd1311016637284f70e121ca439686050c0e0bd402c804d0652244a02cc70909ee487a02ac88900aa153407a897480ab13dc2a6897480a7015c45682a711a6000402b82370dca19a437d82ab00a61b6402a8059234a21ec3b0852f0b9d016636c8035137a00c44b5852b00b2200c25c8087135e137c384934b096657cca678ed480b321f43ac40558cb214cc8d7956f10da0162029c2a711a6000402b823700a6140427f84f7111601541b78607128a06d4978436f8cb21b94355805988b614cc1b7961e80ab00d40188eeb21324f1497290d880a70aac37d8033006a00c44c991a510fe20f402983e51dd63fdc84c90b7299e168c25990a50e6226244d182ed2229014e323855100a6015402c8033006a25841f985d5238e115c3fc880f09e6424c2d18ff287e7222c3728731256614cc649432992924a8a155c5ff087508de4bd898d0df619a411b8943006a00c436c8329223221f440182ab070212cc4d384b921fa25a428e80d8865300d401884df09ee269c24284a9282a1ffa11bc23709ee15344d34237805e00d4018854d134e12ccab793b5219a533c59980f91b06048c03a823680af0a9c00088d300ae153c1948943267221f44c682ab8df61b6415586690df600cc01887b1106216d42ea873105aa0bb464f891a86530e041c189a7059b13dc25942ab806a00c426f84f7134e12148a893430951015e46982a707e60e0c2a4916900ae24e437286690df621fc8e685b50baa221c43d876110fa202440186d9090a57e48a8932f24de147426f89332566324a02bc8d3054e0fcc1c186690df645a443f91cd0b6a175443e88090fea15245c282ab0dca000401780310dd6015c19482cd12c2222c32c92b30d5643cc6f38edd080a22d484e8683204a09e447e42cd90121214166879680af154402c80570bda207c408811d07ed116616a8730859b0b3426143f780aa016426184c1090a13ca1f9c8bb055713dc3d284f701eb1c249a586e50e5a1ca430282f505e602044a48035137a00bc018857d01ca363407a9296854f234c15382aa87cf19442318ecf244a1804256944112750aae4ca8c4f13b61b644d9956f1cca25ba153c8d3189e276c4ca82a712fa0e0c4be82ab100621bc997896f0a661e2c56142ab8db200d40188caa854f313c4ed800113a20a9c4b7845b0cb212bc299830b10da0f9a153c9950db212e440182a68003234c62782ab0c9a11644ed86d7172620a4402800109722652000c64d189e276c5c98829100a1fcc410882d0dae15440178035132a14ac1fb83f31772188c00044b38e12516222cc2ab11a612cc2cc864d172620a43f987e310de2014410882d0dae154401780350c8a0fdc1f98bb90c4600044c4934b0bca2452000c05300aa016402b8035006216dc25584f10d5a20443fd800108b2175c2da46458a3a14ac4c484f70e12453ca2c842f0ae9166636b864d172620a440284b91272234c3268b93104243242cbc6690b2b153488c44b9806a00c429590fc8967313c2598703129512ce627894b09661b744ce44b38c9a00cc01a8599105220142598595133912ce4ce864d006a00cc2cc8821105a20ac3db85970e62175441c83810cd220a440290c9006a00c44268759136e12cc25c84a88b2f00cc01882d505da327c4964595806a00c426f84f7095212144db42ab91a6313c4708c6512e2252c2cb8c7713b2175c3228595104220b441c83810df620ac3db90c9241619a42c18759055624b49a589b7070657844c142ab870200cc01886df050e1dcc15584b905aa26dc27b884c8b2f242cab789b7245a21f4401887f241600cc01a80312492267435d84830d821b7425492e10b2d32ae29790fc993f0a1c1554c9385ea0bcc4a4846f0afd3196469864b172621de43b8820989f2384371853525762c2c9d0874b0c860c6c19380330062224c465889f0dbe0a24b498c4e8b2b00cc01a85d70b29313e01980350dbe16625fdc8030f6257e435982ac97db48145c94bb9805e) (q (ReplayFast.packedGroup 6 0x434082f327860d04199833f03c2484c35093152a9215b43f480c301be1d3404f80a1820a02847d7858f1f510416765858f1d850286050858f02ea375a050c1751bbd027e0218fed1f163a8c7ec8fe71c6e0ecc107813504824a3a005d2f30ca6519433b800b2786477a005c65328ca14dc33b966319461e242c6962725e64e6c38783f30a3a000400592130d36494c890827f06860cd438481e1013e02843f98fed1faa3f747f38dc10766084402180cd10ce0b2c98c8f0c81433e647c582a31d2d027e04f800b28ca19dc329869b066a0d0c29b966325e64e6c3c480a125e627f2050c58d06d6589c6eb8ec302ea3ea2005c6530846137c3c4831f19461474a32831b0baa182c38d87e30892119c2b680a10c9a002c0e686dd22520dac5dd8821286e1acc08241cd835a2962083c6df05121934894836b104250dc082d10b0c520bea050c5370f12160418f8ca30a3a0fcc371809f05121b7c4558a41010213f451c8a3b090a1c043b883d4813f14dc97989f88017002c3f184670c16194c21192f328ca4e6c04f833702a2272c7588ae11cea012c44e82cb1d51027e00592f327363a82005cca30fc61a5c38d87890b1a4bcca1985d50ca6519429b86772cc64e6c18f870f07e61474000831b0dc608bc19b800b0f221dfc36f82890c9a0f74320822905f61f4c3e8910b24161ec443091290b220a8c0e681cf116e0d9c1b48105013e028408388648f23175426f89fd22522eec41086b3221605a417e400b9b5e36ac09b820905460b9c3e2877b0f221fec086800b28051fee2c6836b2cd236d2117c64d08ce1a5c38d85d50cee0d3c0a88ae1008e4a6444e889111b2225c146883326620a8c11747e3a5e6194ca3285370cee598c9cd869f06860cd43e745378a6e328a14cc02700520a623c4c1a50bfe1f8c036431f8f1217fc0d29465064e0fcc51787890baa0c7c371926514461fe643b91288f13194c9099465064e0fcc51787e30f1228340f289e28fe71fcc2c78d248fe73b2c151903a8fd31a8434d867724e91f8e32986e306fe43cc651853525e624840f0807f00ee01ec179896d0a0a1c2492947898ca61b8c18f837f21e64994909870f28ca0fcc651851d00020c9c34086ab2b7a0cfc1a1833522423ff47ea8f8f201e37148038211019a04ec2c783b312aa2052355c37f0dc6499465185350ca6484c387946507e6147400092f30d021a8434d86770d5611e403b80750186037c07481f9022e1d34199925329d21cc23a6cfd51f1e403c8038ea91c76082c2c783b3026a00fc40a46ab80fa01fc1e4811703f21cc41999009200e127c754437f8dc64994651853525e6194ca3286ab22ba589c1bf873107860cfc35046ab8d560cfc753873100525762355c6a10d360f0c33b837708f200a403b81d88bcb2ce41438ae883cf06ec0f344c1850e28321c7c2592486190218fd465064e289a117c82d10c106963bb8a810d560c7c51684c1060a0c3c1178a7111a2056c0ae89250f12280c19181a5147e0f5cab7853314ce15343a6887b0ec2005453e8a25071e54845ac86752b4e21b452789ed1c6a29ea0d2c77715021e2450186db0c9e179429881a510d2461453390c914f6463c9868a4e8f131ddc54087890a5e296a3c4c31f145a13041178a710f1228fcab78a670a661aac182830d14322254a24478981820c7c51684c10eee2a043558305061a23443278531034a299c4e786210e1229ec9d38a7e834b0c7c51684c10eee2a040ab822f14e21aac37e854d065e27b450c8755023a22043c681a5015a02c45278adb14b606f453e47778d560c7c51684c1060a08bc8d08a7088831ddc220919e8d5b122c4b1851a898308bc538831f145a23442608a810a6a0c9c49a44c1863e28b446884c106362b52260ca5b0a5e4d8c43490c9231e293c8668a670dfa15343aa422f845e296a254c67709a11226440876521a908be1178a810a8e06b429084a90ace137c4358a670912130443d8761264e4cec50144a9902e43242604489845e2a0463c8a7e845f148c18f8a2d0d560cbc4f68a190ce2151c0d686ff2232504443e8a7f101208bc25486ad14f90c7e18f8a710f12296c50c86ff063e29c42448a7d0fc621f4404854709521ab63568a668f13438454044898fe62864117848915011306ab08a1889130c7c8708a70863f13045018489150232fc18f84111431122624486e30fe51226a228488898312249798a810fd229fc9a58a670dfa15343aa887b21b61e22244c4c114ce153424489071501122653e848910f6436cab390c51405130626087f394fe1fa60078a18898329f4244887f107a1c242608a811dc62f3451f85d50c92471c22693dd149d130653e848910f613049a58a028913198c32f8a672292153c2448a4e8fc7151c8a447b79fc240ac1518eb88913282c244479792023ae23c5c54712b11d7614881da8d574214355854f0a9a21a45278a67261a4324244d18114f5121e2a39084855b06d40d982ad15c213fc2b986a2855b06d40d9896d15c211cca3a42a988ea11cc3b187310d2e0d3a117c6ff1196233c1f9865326ba4e84a328a7b14060c6c19385830cd228b429a8a7114b6042c2a386e10eb208b614386ff10fa21ec3d8885321b60aa415684870912472c16b822d045e1d723c4cc5b14311d9e9c78f2a8ad315a43b3873c8d5b) (ReplayFast.packedGroup 6 0x8ac88389f480e7002c016832b140e198c3848585064e27dc18d86e300e6281437d940d050a5a2a02bc02d0656002c371805703cf49944fc40578b1a1c241f290ed140e11441b583e50aa2423c23b930d140a175c02b941d060100b600586e30e961d2492c911d0c5e079c29a81a505f600b450089fd140e0dac228831f0e1243b4af98ed9211e4164aa481811bc90c7e371874b0a6a0bec88e81a503ce00b44fe836b0dba002c5038a010a3a27fc25189f50ffe1c142e5402d86fe1b8c3a5853505f61d24321851d0016108c52f8451005a0c7c2ea91c70853211c864915f0dfe284a18fc7090e52137c2a3831e805b108c214837f0dc61d2c29a82fb0016297c228911d034a1b7c2c0851d14ae284c016870522be14fc18f887d09be47cc429873109624d52016c6e30e96108c214837f0a6a002c0f387490c5e447492c94331426295c0d6811d08aa5a5401687670451115652b811d0baa297c22c89e708aa1f0419d939914ba1c1c3964459865e289c33181590f1d115652b811d0baa279c3e08a5d0e0e17f4af984550e5a517c77b8efb054a39b222ac72722264422214c2871425108e88e81a50dbe1b8c3a5853505f61474005836b0216108c35986af050e12ac3ff90c922be2872211c42902161b8c3a5853505f644740d2836b0dbe079c3a4862f0a3a496400584230b021bc438383d114d229ac2f180568853042c371874b0a6a0bec88e81a506d6079c3a4862f24b21c24211d0ed07e757cc76c437fa23a069436f85810dc61d2c29a82fb03ce1d24319862f0a3a49640058a5914ea0dac08584231456189450b82870dfe0fcc8768ec31d760f44532940d061a43341bf8e8708ee29349c8816f089a3612211ca590216069436f858105120c741f990ed2be63aea1f9c6f10e1229941e8c4850f3e43f21bfd0ed2be63aec74381651d310da6228831e86cf57cc4c881170e0e2d021abc1e128660bcc398431f88fa452217dc1e70dc64964169c01313f10b460c0817b1d3d0b3e232845f010109ce318862d008e01342234229845236cc7d081811d2d08a63cb81770b6d081e9f490ae83cf0bb437187490c5e44743a5800b03ce08a41618207267a1cc43dd821f0c2200947c642298d860a443dd9252840f079ca50840b029a009438481db0c8a01fc2b7850483cf0bb4a1182bf08164cda0f1cdd31d7e05d47d241dd82f636a20e7c07900fe0a0a051c0a326e22f22051c0a3171e113c5c441cd9eae3dec3418f868387156c2ac90aa820f404c8208ff103ce3cc2009c01310f62c9c0838287141d041e009887f239a21f40058a3d1486288c193911d141e069437f86df187a041c3618707252a2904ab489e4820f120c50786ff0dc60c9c3a486430c5e18b488e800b14860694331887d23e621fc41e91cd24161b2c08382d505a204140f181c30b9a29042eb9569210e0cbc4f241c3834a229452188a90baa4f442c886870d0a0d5c10080d708aa070c24a81330fb1070e83f830d06763dfc0c68fc8820f1b8c19387490c861d2c28e800b1486198c440876510fe20f4396925309be1754343826b0a8e0d440d38566820b1bfc16740ad838616ba04fc7070be24d6a009c00b147a290c0098a370a864522009d42d230228ec9868a4080171b8c1f994650ca614dc0058013013e29044558a3d020a46fc2a1853f146e02b451d4105813e14dc18f92f3165227e2056c3672205027e04f8013063e519418d92f30ca60fcc44b8a0513ea2804381810505aa0ccc19f836705a627ec4ef83d10896150c33c8b01253202b42144105813e4bcc00589f507e62814381801314021e2437187310e5a175438489ff0cd214fc3ac887f241644a44fe409f80161e242c0831f19461474a32831b0ca61b8c14486df039a073c04f83330e621cb42ea86f12252041c410844922161dc4b4790d7090a27a204fc789039a0dac4de946506360c7c00582890ca6041433b83dd0c8208a417d910b013d04163c481cd06d6002c29b858d020a1cc4a18906e820b1e240e6836b28ca0c6c18f800b002614dc2c68ca30a3a0d040ee85d5286204140838fa920d6158c46441dd8f12163497982f303c2519419f83411946002c38783f30a3a000434086ab06fe010c8368fa920d640747f3820b077204f489a41058f12163497982f303c2519419f834105ea07341b5831b063e002c29b870f07e6328c28e80010d021754a188ae1020e04147d4906b203a3f9c06183b5027a081c13941cf8f1207341b589bd1946519429b831b063e002c2c6870f07e6147400086530d021b8c38487a5281a1ca439690ed03ba17541a08333067e0d9c7d4906b1fce041c082901d027a073c8f3436788460cfc2dd8762839b0c7c00983f314b229742a38b29237d027e41087af2252223c2ea84588017073404f85d50ca64bcc65187890a6e002c2c0831f0a3a27e44fd864d13fa44a44578821107e277a117ca371482215451d41cd845e1f4c90581cd10f6027c2ea8789001614dc1b3912914924ce45094367946e4ce4507422faace0c7a0e6cb27063d041602280431162235c454866b0b7220bc4119129116d02862a38812813f14dc04f87890b1a4bcc13f81e128ca56f419a83432c4e4e6c0508fee813f0fcca32865325e6328c3c48537013e494c38486a10ada444c3f4409f8b1a589c9cd870f0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a12064c0c9019e35ba2cac0ef023d164679f81931cd5163e0cb81931cf516360c98e7488ab037c22a45838772526a2c0c6e521e51596909827b05790816317863b082508062b28205041e08047ff42058aca3fe410290168acb080c108820d1ff50a8615082a51fb914feade91270cb252b229bc20929c5130610a81f285c3532417044b191b62c8c46d9245162112ae24a817b1089128e5448451089e2f720f2c70b09b1041616c81e50209125e0b5816f1af112567a1895c89133bc47a281931c351216610818f031a383a1f6c18d03223852005c3ed0016308a1f6ce191dde067c7a543e9890a0fb46f983e91bc90fb61f583ed212d12168478deb07de42b2241cac70842107472e424783ca152c1c1824688b318341e091432b3d11561e1848087ab0bb41a543d19f9a061c6df437d9f9a05b4750436789122712154c2a908e611d442b876304fe0d3a17fc14f01d21ce2169c0c12cb50a66999918a848f02c433991b9048e1efc31493d68013011c00441c183820762117c0eb0d2e0f2c23d41e78b463ef202bc76f09f2263a029d3fd28c500b60a885048027287416c8a888017063c6134001a8c21154000802d064e002c2968a228017002c0168327065611540f3800128c2004c511810b00a5004e000802d064e0b4c22a81e70dc2042c009822d1455004e01683270002015c51440018dc6000493d81e708aa042c02b802d06560c9c0058013147614b4029c6e324f614d4a84874725760df431781a506ce2ae2009c001002649fc0d240138dfa1154242800103ce0a2408586e1002600b418d85810b1a30f43b8885110fa1ebc3ff882f0dce072c14c83d10a3a08bc2ea858f00a508be01683272a121b8c3a386330c5a49ec455801300ae002c22c872d24a64ab4280822f0bfa25140da82ff22d228da17fc2cf0af508be455822f0c224984af882190d92124c17f81c900550f4622a81e70dc2042c14486fd053200b418d84850b021dc43d786e710a220bc371800124f6015c1e883d50b1e1166360870724c208ba14cc5810a5a0dac1e8400183ce0a2422a810b0dc20b4c00986630002121437e822d08b2214c43e829888b316042c181a508ae29ca14cc595142d08b6291942d1002275a000c70f005a0a6495d851d0026115c000858d03ce115408586e105a6015c18d88bf14d2160c50a822d23110a66169866303ce1154085802d06361b8c14c82890de25a2a0f3c6e303ce49ec016832b13f200b4195805713fe00b4195832713ee00b4195801308aa1bf4242852d03ce27d41468535257606942c086dd114e1dcc26f920b28361cc20f3c2d3005a0cac02b845503ce14b4500845113fe1384a16853f08f9079e37181e688ab1154403802c88ab0b4c02b802d064e198c5138a572ace437432f4367a7360d9a169c2d300162872169c02d064e002c518802d0656002c503800b00ae0b4c535437f8a6a307a169c705001600b418d8013064e0cac98e8a5f090a1b84358887b05a6165c54142d38e0a1b8424286e30e0e115c92985d5034a16043b89265104244a4521401380ae00b4195831b00160b5422a845900260b4c241837f140d120e005801314bd0dfe44787af14d61b8414684850e0a0dfa169cb6516e22b9c44787b5100a1f7c29a8b76802700b463a833300262b44169437fa2161dc431391ca85a7004c22a851d005a015c19586e313fe14d49328a0105a60da6270853f06d102b624287052669004e02b801307e6198c22c802d06560c9c18d89fd06fe5a2a04fce851e8a05d46cf401385e600b4195805708aa1d1404f81e10e0e0ccc00586e30a6a49940568012813f1b8c04f4459805a0c9c22c8a26813f17c404f85d121e619ec9344459805a115428e805706560c9c0058483092a2bb45798459102e14d4577845109c214fc2b2449580ae00b41938a29005a31d416a832706360dfc24a4483805a0c9c195848300ae00b419386e3092e49945c64497805a31d416a832b064e0c6c371849524ca179224ac6fd090a042c37088850f5e334c3b844838dc649945744459a19250b429a8aee88ab00b463a86e30e8e196c1998341123a564c60f44299f563b1c0b08f6e838f071c0fb4013805a0cac0098af68847059c0b08ee685a700b419582d287e71bfc37d86fd16dd0dfe14484c0863f05a40b18e9685f7037404040f59d423a3c0c68e7c815b29641f290ed14be069490784292855015e07a80570e1200b43718487015a296207ac7090dc600b4199872d09ee137c92985d505f6015c0058a5f14b2192433184510a8e149c07a42fb8e1200b437180ad05f65184009430181b603741a742fb80ae00b4195946115ed02b627b872d068214d42bc4073809608640404057815a015c08580730e121b8c14cd265034a00b419586e321da004c1b589bd07e502b603981a500ae1c24016832706361b8c93d921509ee43b42ea872d05aa0ccc63a80ad141a288c1439129104e2212056c10b0b021b84144888f0f661ebc9059129141e1bfc7628ec3092a1dc2039c709005a0cac19386e30b0a195c2d39265281a0a64ada83770159015e384802d06560c9c37189f700ae280493d921509ee27e44fa85d50e5a0a341998c750dfe49fc0d290ed0b021b741b591291d8641ac24b882080af015c0d2802d06560c9c4fb800b140e0c6c331807313be) (ReplayFast.packedGroup 6 0x1ec631a87b08b2b04b42ca497b82923f6a322c0d50c8916a6360840a87b7011c5d0418987b616a202cc05903110016019800492e30534a5c41d1841207424b0c4fb0d0225c4872847727c625824b8d0e512e125d6182834e92e313ec34093e312ae1c24205883e901f203c83c496f8e4a258a4b5c6cb279620a24b4c081138613c24b1c4fd275d0db67df836d1f7109860f5826092c3557420b495d8dca181c39545c9843e0722246d5b90b92123426e4959a5ca533c26e495787922556074847e92733bac49c90469297235453b41fb8b8a07ea4a4c0df17b1250e31d86350885205684d8815204524fe1e6871b0a1124e61518ff6925b42bc9ed9028924f3bac0c18df4924b3e947e581851d3d248675f817f1dcd22fe893807703b517762ee88be9237457c8b08ca4922b16242c3863b0c6a2f1a480d3fb1201242e316863304c12406480890b02ce05f46d2490b9e9605c46de490781aa031c72f4423920e108c7a5816d1d3d108e21181791d15241e7c08ee702c23f2a480cdf11f02058c7e548fd854e17c2474c30d0661235e10d88d691c354e42f848d9a95a449a46bc75d03c1234e010912691a34bec18a47c191a21f040c881951de523467a48f0303363f2a43bc8771e9a3c1c0cd8fce919f037c957487790ee06340c88f3c91972ea4464cfcd1be6058c7c143ef9b7e0fbc7dc48bfa7de2ff245dc3cd116f567c30648b385da0d42458c0e90ae62f62442c8851ef522be0cb81951c2d16469fd859090971f143b881790fb1120e2418ac9158d211e423884b1d41211e0bc8846915b399c455cf3b033e42ea454c02306f5229e2b781b6914b1fec3b881830fb11dde7838fcf033e38ca2cbc5970eed227e1c7809485930b247d346278c4e1f12409d22913ba204c74748999e6642bc0cf8e60912f365c0ba8e7c8193000419640c581920312449c8932b9e389a449c89302f605dc2c78d6c9127389470681e2911f05ec0bb8d8c91170cb41a8474d9bfe222c78d81950e99222e4458197032a05e46fc488b9b1e060cae64889826a04bc73e43ad87660eb48444887826a04ec75b48859cc2067485748779dea06547c247898f12058c0b08d7c90cb3e0c77481691be5218611084aa90af39047d3485383821902428cdf71fa205d477646278ff605d43b845918f8a164433986830c4d212e0bf8ec0908f06147d348458042321241fcb752c6d20f606880d7019635c2418c1751b9120b614a802a905754e41a7482981160c1c0af46278c4e3f0a40ac683211d0df640a837d1dd2059c74748278d0639aa411c16102ee3d923dac12d026e3c72064c0d3019119ae1be87b50cd520561be816102f23e0a1bec37d1e9903d607a8815244d207e0b4816b1ba9206e74681811b4d205607a8161102705d46d448119e7e3c5c3418f32901f1a0c84348078c5a249a402c2cb2079200617682c08f5b1eb47c147ffa0ca3e0c0b78df28ecf1d9c1e88fa68cd741940b28f828107038c04145a78f8a07340c685a70cd61a0c79f47f38fe63ec23fdcdc91bee1a0c6f547f3a58e3dd2285c06b00ce142a3f4c4ab069d1dc67578eed0d063b82370c6e10ee21a0c83c42b581820ad439547d9a15a409c34190bc87db409c75784a12045002e00583ed0fb11f8e34085870b0a2fa46a447df800214ea3ecce2103263bd21f6c18f07d91f4e06e80828f232dd43c8466b8cd63d5a22bc45722491e463c88fcc8fa31b5c92a47c78bfa02023e2d12b1f2d1f067c0818d1e711efe72481651c391ed60bc817f02ce3a0a159c2b325a51dc67b9818d1e51179601285e487b310641e2841900460f6498347678ece1dc46e881631ec11d9e0b2817f0ecd071e89281c700e11ece317863b081d105e317863b082d1d76161875d057d1ec631e8cc68f5f270c161435b878a0d6a3cbc07f0f2d1e8e14880708f3f01e403a85088f2f01ec284479190963a240b18d868957054c17b44979d3606046db44958956125424b8d991cfd1e266cd81751d011dfe0bb817b1b091b8e37185e30c8e1e8c39e47739886326c62f8c9502c232623b8c17d02ce36723b7c22305f51d9e0bd8da28e9b36540ba8e788e73342c67f817319d117c63a685f10e7235e40c38e9c8e9b1d340bd817702fe361a3a6cebd02f205f46bf4739830a3c846dd45f19b623c8474a45dd8bba176c5fc44898be21222382cafb089a2c12251c4a314ed1c060cb818f1ef11b9e32390fa8dc72e8cae18c868d634a041e686b08dbf00c401a802f1b05175e2eb86de8913122473681311d251b867a9818d1e29175e06985d68dbf175c06b80cf1b6d1ace0188033005e35ea343c0410d0d1ac630a860d043e5892355c0410d5517c609a85f08d5f024434446ab808a010c7884687808600fc70446858096085404046739f2e38fc0c98f168cd73e5c0c68f16840f395c7d881931e55070e0e182068b0708442c145e38bc629da244c137026a04b477c42fb808e0bea242c4850911193610d8221057d175e2eb80cd01aa371a2ebcdad01a23e4a062c5d71c4603146d6464581a2032c6b746279cc2064c79945f1827604bc73845e583b601c22f1c5db18e516362c68e008baf03340638d708ba302d407645bb85220a4c4e18aad06c516e605b80ec8b6f04c473e45a79ef63f0c0c68f3284db1f1c1364405880a523a2cbc5dd0bae)) (q (ReplayFast.packedGroup 6 0xb4a061c4fd049a01b447886550186439c90986a10e12122c92b925b02121c941a783050a3504263959353275e0ccc24240c380da1c84384848b07ae4d4c28d406d8e12093400084fb07b614ec03680c303d2296426f90e121ca04220f4c00114c5030e1ed84fb0e120934064806d2c4e0304176872b0bea1754000853b00120c6c20b80c3049628f2061c6d90e120304176872b0baa0a6c20584fd09f61c3c25793b70a460fb484b8ee9208a21c4434820d026e0b9c8e690c90f861f243f2879b0f5612345178411156207a41389015018601ca246d1bf1072150c1ef4417800229e4000853b21ca1c2406082ed0e5617d42ea8001091a06941f88416891b000452344178ff230b21edc24d0e12000419680c105da1cac1ed865508e21a7c31b968f0e121cac2ff84fd275e0cc41a7848d262d0f6e27e879915c101b6372865100da1fac4ae43878c960692159c0212d650936004831b049a0acc1c38c44875b4e446f942b394ea0c6c159438794be0ace9db88692192151c9b5424d80020024545424b97a20692084cb9b17162ebc2a187d081eb19bc275406d80da1b9490882b325cd01762ff952f15c1002600480f50d020cfc1a1833517fe01742c285870d0234449a88d570bc6156c6b4405d8d022ffc1e486bf0d8a14340a3838700ba1ec207ac24b021203d4004868100020e1c87287450cfe0f7412684d084970424004834306564e6c1258109000252ec3408009070e1d141d683d3a47e0932180c0470fa5092e125883e84ab17345bd425384aa2502125d53906f9042612992170012094c07a824b067e0cd418083d3219a54dc04882750cfe093421e86590992261c08484fd0ddd0eb60048343066a1fda1c3c1cf048a143215ac53b0a2d094e125800924f22daa125c009066a0d0c1038147249e2daa09ac24b04a6190207ac0f500121a041e4874f0686439434093e70e9e0f4c2038777086e540207ad3d50d0200241e490cd0e9d01860ce8e288013002407a80610b0a161c00085971ad503d620b80090d7e01846a483c901ea30142c285870d72147418d84df16d604d46b582b50dc60e1c68842b599ce06546b441358d0235241e4891f2aba18d431d84af18560f6ca05844707ca255c6988d6b1a2233546a78135075903d615a8d1680c31a04004955d0d7218bc2c388bb0efa0f34605897f01021afc363800100c2530c27884270659018634080092aba1ae43178587098e22ea004c0f500120544aa88721066e01849d785bb9e5622bc84245af9d9a37840b48f7485a7395c79581991ee903d607a85af135e0b4a2d0c5bb0c410b4e20b80f500120f3434095510c2e01ec0a386150e16168429d895905a516862d7800901ea55440a9834f060a1a041e6807b0c2a1c2c0a386170cb2122c1eb930d09ba2f942de84130b4257b205ec0bd001516be00480f52aa2051c43b42d389161d0c3a282d30b5d1cbe4188eae899724c4aef40f580121c844b180090e121c8407a84cb0dc34fec00544cb8116042207ac7770e120024390897101ea024408442d3a81a0b4c96944c780022daa084d3cb02be0c1ca064009882e042434083c9001252ec286814702a62f94a708777079212042038437113e0d3a084c10913260024a5d924b12d504260848009166652ec81a862686db05a40e64109801224b440894bb206a06543e2400989fa002492b836d0012018449684fd0212126619b9020821304240ce924f03990e1e1a0872a86db20440048061125a0db40cf8e3e86db067c084c8271cc1018627e8d18801313f438484fb082e12bc26384cb0dc21f7c15a86810f8a247c1f28401001203147d984991d423f447cb8fcf1f7e3ee4719820f084a0184084836c80131f1400481fd0d02252420d84991b7e3a847cb8fbf1f720db406781090e5d0186022876900c21f743f683868e5f011439746e1882e131c38486e112de494c29d46e18d0213ec20b86e1123e131c2658709056a12bc1f284070802265444389a7075a40a40cb8e3f12c240824d3d0bf032e39ac4b09086875b0eb44d3488792de221a4d3c20f01a6011436f875f0ed21f943ee83870f39265685281971cba41d44b0c94901be10dc44f479d9bca05d476c438786aa4f641c346e1898e13f4927896a898f105c384868110ee1b8426387c48dc321dc38484170d022634263c7df0eee101c4a48437012210c4344830909ba1aecaf642b5856a4e6a20bc681098e105c6a48c0b137a0d943d9879d1aca46ec9e094c3016620fa20bc4c7137a0d9434083c912c21b844c984172a4d1b863408d651a224d4468f85551ad1131e37084c7132a0f34a6f4995932a1b844d389afa976492a4d3c4c70dc255440a6837c933b49dc3bbc84b0eed265626386e12aa2053441f499381c240d24c1cb33107d22be0cf8e56909722bca1c45919fee0a8c77544c78dc252ec4c190350b22131cb3793c10a2916464258591130526364968989832a20424c1c84b0dc252ec81a87fb0fb205f43e2484b8dc21a048728be48dc3212c3708727069e000405990828dc325843ec884b00021c24059834f0f8a122c39282ed12de1b2c3708307130525ae3e281cd032224b2425c3370e12122c205884b0e4250244c4896b107d262600593fb107d212e19b89611095260e9e592928a6f04dc29b497d825a4fd2414c0ff1051) (ReplayFast.packedGroup 6 0x27de4fb8a09001e27d2533c43514cd29f61d783b7212129ee1d883b9211929ce27e84fb01011f1e2fd87c694e30ed41d790568eff0c7450644978efe125a150cca119fd0a7e1508ea3053e3ac2537cf9d02ea372a534c117022a4e6c0904a67877a11fa46cc0e311b1297675b8f5d02d23732429d433043e196442949cf939e2e2234ec69d176d003637986cf0019296e19089f68ac315841918321152128a65148a6e94af293c5908af4949f0c741918a34948331444324a3fa13e420251eceb51b96060c8214a37a7821f243cf857c945b1e44182891c945719dc9fd8e6f098d280e37e8a0294530c8c4ff4a2588da195420a4a23aa521cc2311c0a70c4528669bf937714891ff633e826481a303443fe4a0ba7ca4f043114a07948a003c5074a05a1be45a2501c6f30dfe2dca500d3e52b2620fa4fccfa71baa058c7b2475b8eb631c2311cb3f0c460b224f6cb33102527a66f9906503023ba24eecde12106060c76649dba9ae10fa1c8c67b072217ecb0245fd83de17f4acc47138d9e1c4a4ecc9450e51275e37986fd1781274636c86cf17691a7634e8c58939f2f740078b469393020449d8774938f2a8461940638642191c8af806310f61d84a0f49c58db24b3a4dbc6d90dae2eba4d9c6c30e5926be8308f23096a419a3c4c245069d0b463c482d0811f023c20746238302188a4d3cd0719fd266e7608fa702c23d924cac14d2bc509b6106826c93271d8461c48879baa221c83248478e3e0d3a2f6cd0d19a205d4654431f8bda40c204fc09f063e36cc0b08d8085a33a4c6d781691e81078e16881e28e5f1cbc7cb47dd908e1f7483242d185a236f40bb8d8892ff038c633496f839a1f140b187fa92d708e414a81c892c70cb411449618c6218dc34c495d81820b0c361872a92b3022428a49578d761b043954841857a2102016c3c90059203e407902091b3103446c436d8ee20db43fd431986320cb24a5c6310c6e0f5cadf49258782528c0394205937a0d941024921843a0762457c6c718020b1a270c4e1115d23f603e807508fd13965da84e5175522be5f084e717e11bdeae388f8838722bc0e186f6915f070c7e4487590ea3dfa3edc7db0349180e30186010101217642e8f8490eb41840b58ee490bb3bac0b59066907310f4aa0843e827304cc09c813f1ce12086344802329cd201e80c8e4b0482400a3f6c8751ee11c76391871d0d951bde7e785571f85138627284e117cd145e2c78e0282ff15540bf8001118d05fe2aa85170dee24d40bf815d02b65604050802b07ba0a542838513252a252c36087ed266e4f923f6c5f1293a1ee20bfc17f01e61bdc2aa80a107ba144c457894a82ff145c37b815d02b6560401582950a0e4a542f8949d10ae06140bf8efe8def145c49a90bb0a2e15543f688fd2652055c0ae815b2b020f5c01585130dee1b0447981cb037e075ca8393c500fa01d41bd9127255e106440391171aee111c42e94f710721754ac38821219220748a48a1c91fb4f944ab8925030a24823f6c555104d064e72a8f2703263eb228bc7ed0a2e1f06af880a08a2f1fb42aa87c10a2e418a3e0c5550fda1fe428b87c12926517c418caa70585145e28b83d7104d1fb62aa87ed118e20c405083dd0a261b2424990ef2926247c0af809110ad20c63f68555123e20c48318fa502fa374a3f6c7ed01420f74289849327ca23f23f6c55502ae1fe49f287ed20c6417c24d8ebe918f29dc4638a5892af418c7d293e502f23afa4a5ca77118e153461a4949acea29e248fca79064228aa45dc7310e5a1b94a1848af8d823b6c99b82f50225221e0be8fa690c72e3c0078b4890bb318c6408b790cc604743c7817f02fa364241cc52f188120c615380ff01e643bc4a5482797c62fdc2968c468ff328048fd8a788fdb311c8698bac89431284772413b826604fc77c412f827604bc78c47eba16a3cec25b90a287a30f440bd817f1be51f764238fcd02ee3ba23e9d1e314611f4632c87ba8f9303949e047c3a4ba28822a4c6610a91160e09f85828f6304c478046db8db21b5c36d8b0c8f5708d419791d68f374cdc36190ee8efb0f0c1de83628ed34f942f8475398262b3c61f8b690dd6314a3a2c69706a11d0e5cc8863180d1b8e13183308dab1b3c9b741eb846607aa325c63304c5158683e8aa88abb15745b645558aaa1582061c2f10185185e57087288bc711c423580808ac33f3485a85592175157e079968c8abb15847e4855d1f8515562aa8fcf0abe42da02ec60900b915562a985551f911686060848b0b41165e31886370d3d150e68f935089d73dc476481691bb9131e9fd80a92a92023c221448d9dd637d40ba8fce890b3e146fa81691dd5109e2138e9f1b7a05a47a5444b9bd23b7c0b48f78884f109c74581631b11109e0ba81611b49105e1f6899a8823037c3a943ed879a0f2435041eb83d6098a1edc6f30daa2172036c00100da1b1c35c83db0e121e642138b6a87b70cb4176806d0d8e1ae43848b6b29860b9e0388d030e5509f6023804d087d01b6036833509fa13ec1a182e7066a09f486695370fed09f619a89410fed09de13b827d01010b9e13a827905f6012410342718a524c9a126c64f0a4a112c2b441e987f61a7a061c2ef010101b6000824d018614ec878806d0e421c9c27e8709091650349a993af06060d3c81a810981b6))) (q (q (ReplayFast.packedGroup 6 0x18d401685850c5e161c34f82e70c1a020a1cdc34106860b9a177c02d0b0a161c5de42e7805a18d42c2862f0b0e1a7c3068d4a854b15cc81f4205840a14ea150cd3f19aa0a9468e40838106052a0efc071065901b627b806c829726f41b2858516d100fe01f8d131a41030e17687f8810726f41b2862f0b1608749a340459702346c684403f808a00fc65a402d82961f84041815124ae020c0a581df13f218bc31a869f01860bb401687e10d7e1b1c2c285870d7224ac39541df8fc2020c0a8814b26be1b1c3f0802d137a0d94317858b01860b0c163872705de4d1a061c02d0c6a18bc34f80830fc2052c4de83650d7e18f436385850b0e162c35c81df26262fa43f1872b06760c441cd402d8fc2020c0a5806d005a18d4041862f06861a7c04187e102961afc2c285870d724c4c1a08be90e55020e3f080c305ce020ca6182a08107020c173840909f60f24a9c82e7116513ee676873887931f849cd80c285cf1f84061814d01060f240a5806d0a09030e061899b010656b44d340c38f66000427d85ed0ee6020c31a85870b121f840a5806d0a7a0f2435f863b0d8e1ae40508447008e037c5c4832d01860b9a27dc409010713ec35f86b901061cac176891889f71f840a586bf0d8a161c2c4891500da13ec4cd89a70b5613741cf93fb128524563f0814b16e9020e04186bf0d8a1b1c35c8b710fad020e3f0814b0106266c2f6806d122a0282041c7e1079a052c35f86c50d722dd403689d509fa269c041808b16e52dd648a89a9814235a2495c2c1043e2fa248cd39b0fc1223610f82c08fc330bc3f082ed13211f8635f86b90e5a1f84446807900ca03a45cf9240911b052c35f86b91e4a1cb23f0c63b0d8a144c00085850d7e1ae439485870e5a1f8448c929f044a34f40a5853b11e233945bc47e18fc2052c4de83650c7618bc20987de8fc3351c0a586bf0d8a161c2c484090b56135c3f094d724811f8636286bf0b56135c4d489bd06ca18d431d87e1087a0a2c9df8c1519b632ec0ca8cae8f6724ac3d991ba82971afc36286c70d722dd45bb888d16ea1afc2c285870d721ca43968919044a052c94f8b41139922365ba86bf0d7215f4396888d170a18bc35c8d28911b1ae435f872d0e521b146ed888d09a52e162be8b750d721afc39687290b0e1624a6b949317092e0609f813d19f92dd631d86c50a2600045ba8b810ade17b431a84f70ada24543178773133626645c48b8b0d322afc0ba8d48971713fc2808727171624ec5ff4b8b8c6a1b1c2c2862f0b0e111430884f106592e2631d858b0b1205744e04b819702000431d85710d721afc39687290d8a146c5c48ddb059a22364468b9e97131ae435f872d0e52161c2c4904f29ae2e16145933706760d045148d3a970315f435f85850c5e161c35c87290e5a246469e8225253e489423a8b799bb2351401e828b0d721afc396876304d2262a5bbd4c30fad2dd636292492b26351a5b9c6350c5e1a7c6059126934f269c6838ce902d63302150cca10542326c0b78ce896e31afc35c94c32b961cb25b7c0f9054d2d0600c8b4096db038c46c80aa96d331b40d24b398c6a18bc59c869a969301ac03487cc82eb344466a816102ea33d4a9c8cac9683019c0884b3f8c6a18bc34d834f1673315c34f4af38b821832558d38f05a52956a6b85f91225158e83c856320fd27ee3468bd483d319540f486408f47194432a93cf13421a822afc2810c7218cc49d86030d320f0cb4043cf8c7218cc2af423d879e1e8c11e47b3937a0d94ac995ad0f6527a6558837c93a7039c141499b93a6326c67f8181198124ae49590488ed327a43b4488794aa0c8c4fd43d187a2221a402d011100a3caa411c99b10462bcc7504b2980fa01fc17b4ac79f623b340b08f748e8f1adc360900b0e8d15a6323856882cf059c7be8ac71f892c9e853818496471a849f5869e919b038446687b1a7f60b4a309d4bb206904ee34f86a10cea184a097c13b025e1ec47cd4b218b0e0f749c54b1181e60a9a4fcc0e70b6505f619e8335092905960b289f882cf059c6d0817d1e8d059e0b381711b712c160708f2487371f4c3ed41e5873607924c3c98709ad1c5e379943d0e2d2bee76481751f592bbe57790aa95731c2455c47b58cf209dc22245b78f6a16da57bc3b7075e426a3cec79d1f712bb6ad692892b2523b601880351db1077688a93e52736045c03e8aa882cb05944768f4c82cb05940ee49e9a6fa06164f48afb030e06146c6417395ee2bb40b981851d1d2bee6ea81831d812bde7b28ec102da419257ad5330591292e9a88c191495208e411816b1e990b26164888f911e36fc0c08ea095e705947474aef8d0642e2576cee91f0605ac8324ae99d9a37840c0905495cf13dc8e14ad180da470a567c6331dad2b2633b8b5f0d3d2b1e0b18dec95870eac1d890889573143c26b481b903605ac0b78d8a9563045c08a807529b90ff607283fc94f71bcc37f8a7a9553122c26a84d70e16213a537ca6f1d692a0609b8a809543135426b870b073d2a466f181751da92a060988e72929718ec4a5495389aa01344a94a7f883256ec9fd95c894fb1adc35d84d6929b3b9c4a690b294f71bec5bf4a679e8a05b474b44c58992131252dc0df14cd295e52b8a7b21520ecc8454925924a17142f54a57876a29f2527ca57149e296a09dc13d0275) (ReplayFast.packedGroup 6 0x4c12430c02d16b1104601684108b5300b42d4435f805a0d7a205c02d0815212e01695b2908b00b4a8047f9805a50323f7c02d275d1fb601693b08fc700b458b47e1805a54aa3ebc02d248d1f3601691308f6700b445e4773805a52b2218c02d08611d4e01693ca887300b421c473b805a51f239cc02d27f91be601694048deb00b4a0046e9805a501a04ac02d0129190601686408d9700b436546e39f0a3f3c24692771666212a368c50b2a661232363c07501be049c3bb403d966617b4174803c8d8b1cc419293292a520d4235fc2e905d6273235cc2e905d60b3a358c73b18724c8a34ecaa51582003c54d466b8c6618e434c463d8bd6189a31dc321146518d6011802907c2245a317cc5918e22e1c59b854d023a042c73d45fd87ba577a2efc3210bbe1a94354968a8bdb0c9446245e5a6c2078a134d59304d1172e3ad84e30d39092e1258a60850f141c103424797e62d445ef8ab718062bfc1438246806b1d4c2e5887f10fa482c404912918d230a45be8035190d172e1f987548b8f00b40608b33275e517c094807b0bc916de016938916da02a4350884504c516ae5a6800f1729162637a85888b17524c17345178a2e57321e9c941005a03741e9411596ca003c5d940bd9666045c08a93e500ea007c24990d90179140e54493230a051626330969e8b0f161c7168197032a384a2c3cf351f8d161604893f889f730e427d85ce8a071bcc50e800f014a4d3c5ca42ef8c8e198c17785030d525a2c4e8455b8cc6191c252855b2d56177c4348b3d219243d22b5c633268d156e25285ce8a870f74b0542ef8c8e0bba29cc54d014a2c6c6378c3b165e2fba285c269084d140e331832113a20bba27dc32113a1132e5188159051a5a442f086d9181d12c62d2918123122dfa222cb5d16120b6461943c98b4a463c5ad43bf83264fec15b439b8a9e15345aa43198a9e153455d42ef8b9e177c43489d70b950186177831900c23d1218cc191032e386a177c7ed1f590b9e134881285172d7c14542b795f63772154c02d0a1e4d4a150c6bd136509a69c4826885172c844ed42698016049c8d4812884cb116c53f420595ce2b420ffc4e70a0507d613e84ca820b0a1c08241df855a0aa20bad17b1129052e16a85b6821f150498f40ad8cfa17f2041c6f909610166298805880b71aec2b5404591c219aa01fc6e90d6100d62a580ac805b18ec3628513006a019c01f8065114e00b201fc035007e016a016c0351bb600b45a4804d009601242c3804480b700b45a4804d0096012435f86c50b0a161c4ea850b051626d44d289ab135a176468a8c82807f00b401a8b49009a012c02486bf0d8a161c4ea803f0ada01161458c7a807f00d436286bf13aa019c035802d0a1215f201ac03f008a00d44fc8083021e011401a802d00b6338c0ff8a768107043c01f8035005a18d431d8d3d18aa0f0421e86bf0d8a134c4d4403f808a00fc0a48082821f011401a802d0d7e1b1426d8d17077e2ccc26e408384d2011201fc03f008a00d401686350c5e1a6c0418d111a7235a46b58d610ab2347a01fc585021e00b401f410f805a161c2c2860d167e043c192802d0c6a161c2c2860d0c5e1a7c653863d008a18ec362851b19161b8a087c02d0b0e161430680450c6a1afc317869f17a601ec36286c70d72043c3eb4045808a18bc35c874903be0d0c0ba4045808a077c600814a808b01140ef803503e901160ba81df0b0a162caa284090686081431a862f0d320112102c17503be00d4016919118a9077e01a81df005a18d4317869b1ad235ac2a38d1e83bf05d401a802d05ce4c4c5e9417582ea077a0ffcd691a2215646b041f59a7a08120efc03503be10245a241df8c6a18bc34f8083805a150c6b48d570ab63442022cd6b005a26f41b286c70b0a161c63682c705422caa01fc5870c1a2ce41a840358aa2020c2b8856d03ea34f407581df007e11cc2e3893b1802011467181410069016e15b814a807f020c13281de806b34f401689bd006a161c02d8d5b0fde323401f828b03fe31acb038d2283bf07d40418d3d03be18d4a3385712b7a2d120fac02d010607d4132862f0c6a1a6c23987cd00f609a631d86c5278a146a132c5330ada18d431d86c51666356c28d87ef19164f14223837883eb020c2b8802d0c6a1b1c31781df08e61a6c59c87cd09e20d4429a863b0d8a0cb45c4851a83bf15b41344083810607d40ef80830ade2d120efc08303be07d6a618d4683bf020c31781df0c6a00b436385850b1607d4aa28c61058e1a64525808303be07d42c2858b2a8a1b1c163802d10c107d604181df0ade18d4317844506a200b42c385850c1a162ca4a89a70a6616ac01686bf0c6a1b142c49389278228dc4a1807904a9077e041802d0d7e1b142c3858903be053459993fb05ca250c03c8b7b0f3d077e31e86c703be3004ade9539066a0cfc03885390631077e041856f0d8e16142c581f5069e351c576808b060a22fc0ef41f581060b9c31a86bf0ade00b4362863d0b0e162c2c4833327f6250c13281f505de16ac925807904aa1e7a177cd01199605846774269805a26f41b28c4d04d24d42173c02d0c6a161431785870d3e1832134c02d0b0a161c5d882ee810714d42be80832abe351a041c57d0a3a00b42c285870736020c4578c01068a09a46618b0f161a2c543688b128107)) (q (ReplayFast.packedGroup 6 0xcc411f85fd018204ac29e95d92632041c39586f105a224b450e935709950b4617e86a9136e056416842fda6ae1cfc434910b050a26243e242b192de530c3134285943a473c052410785364d5c3878c090c221c6c03980ab03fa087c20586ab0bae01c42448285154e055c16882b1020e269c53794f129310b4636c86d7136e30dc5028c0c85631cfc434910b05fa28bc58180a48397072c2fa80bd0ada13fc28086a2839702f428084ff09ee15b428e893b0d46165c57885d50e421c9c38d834f06a2229c18d81cb12860cbc192830306c22c7c29983870db61cfc43891cd04d2109c18c854d0736153c4198c16839714cc05e850109fe24ec2b686a30e4e0d4438d88a70c1613dc57885d5069e1c8415881c706362b841c38acf0a3a0cc4095867904c616dc05a89c300e21fb40e582d106de1b5c61b854d084d0dbe39f887110d2482c8858593175e316c5b042d1870e1b6439f88712416164c0d242b18e6a0cb2144c6510c061a62123c931164a00aa117c651087617bc9128601133d077e5118350818b045454440bd8a6a009a01ec28902161f5201ad11d11424e12016caf51045009e299857d005a00d4013803d03be11d4245822f0a9e304c4e383b3017a1114584810b048e146c56382d10189091e05e854f1352140c95388871dfe3904182858c845f15f40168035004e00f454681df08ea122c11780bd048e146c4a58426848f54cc0f1832d03c60c1415b422f88ea0ecc35f9287081208bc348868b069e227c3bb8b33084e03e447041df86f2122c35c84fb10ed00f62be8027005a00d48669533151a4c348668463089200f42c280bd05920c143e7403d8e86253c56685a50c92176c43940278a6615f40168035004e266c60e803d017a142c28389a90b0e18bc2ad85ca807b0ecc35f875b1796271c18d916910fa21ec40490db1442473c54684bf176d009e2be8465006a00b4013854d187e1d6c01e80bd163a162c505810b0dd9009e2be8027017a1b42013c57d006a162ca998026806b15f401a8709267629a429982cd077a1a549da83fd06dd00d62be802d0a660ac423a847308c625b40ef876305421cc476d951b0baa17fc3a283a32c520f3c2888539065a0cbc1238c1d006914e62e389aa856315f40168533056214e41bc8127022e30742ad850b2a6626ca2adcc1d0a1654cc0f18305077d14e62be85330562117c23287630e623b6c86c850727ca25c40aa898f11150ac699b82ed0d861b0439883cb0d8a04ac15885390d8e11ea29cc3dd21b2141c3c442d192960ccc16843b38ab61444356403d88ca117c2ad803d2652077695787768257575c31a40c58a36252c24a402d8a7215f40ee846d08e6122c358857d03ba14e4236869508c611cc23a851d02ae54cc28888212bae0ddc2f0802d0dc6153c4e7402d8d9e1124327926710e221bc43487f1104a4324afd89a900061bcc34087772c8a1ae43fb8b3301f204ac5e2879d02be031439780970e2a00b41d988508bc311b42f08a07172d1786231864f0bc2223c36c8a60911f193c31d873f10d243245c145e196b630445d386d90bc120862be8463135211b423a8503254e1dda358c4fb15511ab635f86b08d2b118c23984750ec6546c35682cd0e620e7c34b868f9286575a281c51112861ac434786950a051ac64a183250d1e1a544a3834a8a7315f40ee846d08c614e42c5455b864a2b5229cc50713521dda281c511122a282a27dcb33104112c692d825d071d0f3e28d802d06c6141c3bc83cf02a9077629981dc894b4a9c4a143fda76a122ca2a899321b1077629c857d091612941fe81dd096220821fec3fd09630de435c43fd8182122c553851b0c4218c431f8637085e0ff44f684d4894b156c29c848b0afa147486c95330962077444786b110d2432425284fb15111296245945514f61294b2044fb943a003c052881c8963122c86c94550b0a140c27d8869219212c24c9c0f9249e4a948db48498e12030439682af0ff12086409851b01ca529a35cc9a9249e1dda2adc5390afa0b349da83bd1666156c1b7c37906de493c409455b8afa156c29c45858d7217b49948943048a4f122adc2cd077a4ed4245846528aa43643b191b7249d14e6299857d133615f442484650a3a162c0ab95330a0e1ddc9578027017a12343e78539065e156a013c4650a0e1ddc95780911042117c06086b90b0a009c079875302aa1f3c386896904b6553a4bac8cf0eed21262be846508be14743b18edb21b254cc22f84650ec63b6c86c83dd0e6217542248507136a25d432380bd238e223c4c98848936b117c23287631db643640ab83dd0a0e25d44b880bd0a7226ce19681e29357146c921800a9353037c93b458b8b1621da4d3ca911f69266e363847b00fa049c4ce887692eb117c232876312e2575c39882a1266e0ac43c4c4650f12055427882ce8f134f14079858522220cc43c449718e621b149f28155131e250e4ba835092570c941a6402d805a4fb248cc02d13f50ff601683fc83d300b40f443cf805a0f3a429c02d10a52456016962c898b00b426248d9805a236238ec02d0e391cde016873691c300b4b464135805a04d245fc02d26a5227e016889e917b00b4b0a48af805a4ffa29fc02d0a7d0e3e016838e80a700b402942bb805a0aea1ffc02d07fd19960168664914f00b44b84895805a) (q (ReplayFast.packedGroup 6 0x120c4bb89990b8d1806300858d009a011c9178999210918062c685d70b6e0134023804900d6135491794e10ae6120c4b9852f210517be20582c28bc301340248fbb1e0a3f1c3c991fc8baf011c02487768b971c343d945b780ca005c2db88ef00020c9c21d92f3236a449c35b86bb0b9614d4034806705ee00640898065009a01ac0db8985118e294424a835103860c3c288873a8b970c9c000806700ca01a417b8535036e0d2a2dbc8ef113a00042db45c7809a01242dcd0b71346429223ec47d0ea116de451800f11cd16b6026804920e63c9c25b907a8b27013402487ea8a1704c428542fd8cf20bf21e7d69d0de60f3a2c6c06700ca011c02481b70eed162e4f688768b0b1c0c30f44b389161c24259458181fe20b40af457d9c56065c0ca8e108aef1bcca2885a48ac73ec47ba81912109111e43684468ab703044e186ca8a8b19c432f43eb87ba2b6c33b8845244903461f580d08a7b066c78f44fb8ac63ec2118c7730461138606d85b2897701b442443618ca61f8a170c00b16660d820ecc4e1099a4c62028c325051e2002025c1431666048c14982c28037006c726804b1c6605dc5a08e048037006c72183411c66014400d8e43003252c470281611cae20dc71040518096006c721804900a20ccc1034051809638cc6ba817b1c99012e00d8e4300960d1419d80b904be47e4448401b80362d0470280491c2e12ec02584fb0b2a04c471e820305c1006e00d80690536076414d805083b3076471c44bb8092385c0268e5d097639a2028c06700320142285c2030596327224cd3fb02c902e62858f9709323c5c814819f1c7e40849fd80b91b923abc0c08337203514e6384872d2196213224cc4992036545c7ab80f102d63aba078c0f127e114ae1e580728a33575c17794c68173067c0cd8e3f1eae51fca8a80b91075142e2858f17032a40a2285d029032e064471f8f5701f24a9404881a7083f250c0af43f5883e38521aec1b503660202166c6970afd038e295874080bb13dc38480e3242a1aec6e7873100ba1a8423984750ec5017602e84f701c61cc41108709242a1aec6e782f5017a2734285405d89ee0172071c4f70bea182407182cd276a213c1fa80f906b912fe37d81a287eb13dc1fa86090c1617d447b857913961cca1aed3090179072e2a78a4881c713dc3d2405d897e0ab2011c5330caa11b4071830b0a7215fc070802303660172071c539004617fc236865509ee14041eb830b0a660d7402e94830a321ba40718829039514e601185ff0a66226a011c023055a309423689610a662894033806900d625fa011cc2508da25842998a250afe140427f802300d225fa011cc2508da14cc2bf84ff12c2289432a840f01c6251410d953f06f6008c926450b8e620d142bf4503a3aa145227ecf3120820b2c80944fb9c7a0b2c70b44e18e72454a265c1750eed131e599800a873702f42bc4215842a0e6a261c8d92b7912fe024923688ab4a94b014447888e115421e443b864e5a1a1fec0bd0aed0fe63b2854523a50fce0008beb0a8e06b47e786a709c242da1ead55511be18721e7d3a524890efe4e6893b0d3d0ece31d8a8c873706fc2614379a3f240821b7c0c10e120bb499b872b09fa2b821b0c3611d3e37f40ce8e7e86c30d84701818f1d150d860cb81911bf50c6627a84f912750c0e36792aa85fb2b3c1314147828e013c2848b1f079a2582177c4d1087e19ec29e42e795ba550c93842d192c2146a05bc063017a02dc299879f26320774994832f04d24e6c3e742a9842e56aa142c34b19e60d4205bc0b7017a018c2b685330f3e4c6428e88770eee0774a618a3724ee17f40038153050a0c6c1a8825106950a165018a1910d2442c24682ef0509072e35094d506a102de03180bd0f2e02dc0e5879f04974c640eec1dd10ed072e13d9329065e1fa205bc533017a15b498c80630a3a280c05b83310159041e0ca8fb0816f137c13d968f016e1a8432186cf0baa4aaa05bc27b2d1e1a8432885d529aa0d4418d824b17ce2d3c5cb861b17e102d6374862680c702f403184ff0a0202d429984f726321ddc43b9389298654dc3e782c90666250a05ac32f04f22d5c1a68847069e1c9415440ada10a3ec40ca8f2a80c702f40318707015a102c56387cf10560a9c3928752815b13dc98c8707066202b44a2867d10ee1ddcaeb825b016e531c2e940638a661cd40e580bd0ada13dc05a850109fe09e416883312b7a04ac29e80632736258a031c33107aa0bb418d8063087e1dbca9b895721b1018e4a083f3020e1b64031848317350b4619893190fe6530ca9b95d7077e14f421f8abe816b14cc05a42b1931a1f12083c3f32c8102d639a80bd0562041c27b812b0a7a15b419885fd01690ac61a6834f05da0cb2083c31b11660bf205ac331020e1b940e580bd0e6a04acaec84f70ada02d419683510e4e16042d6862d0c66449413193fb0562419a05ac10703964d5c05e812b2bb213dc2b6851d05da02d42c089570c62146c0ab9593056224b450e8a3107f24c6a158c2b1157d02d608386e5017a13dc2b686070e3625142058331025609a407680b513861fb41734107839602f428084ff09ee15b439a93190a3a041c1968351069a1c9c3b1833105fa0b4433f84c70b710bf639a8a4e85a31cd4196851d05a2419a083c12b0a7a22cc176831b069e) (ReplayFast.packedGroup 6 0x58c49fd818489d703c4b18420981e213ac104450587ee4fec16444eb81e240d406d9630891f5454a3f8437071e41521fbc0f11e460fdc1018f64885f15c492b440383363d921fbd55f050b03c4104cf231f4e06548334191838a0072063c0cd018e3752078c0f11f4e419cb1e81911eca4a9c14240f181e2419c1fb8e4d033a08221fbcec127f6207c1044211886a416a104d5171ec9079e819820903ce3f92101c19b20cd031e06393fb1c99011e023960c83cf40cc1018211200a079c834435985260b02127c59f0f7508161d583b120b60d6482c41c585d2440416041ab843e168c9e493cc832f1c1c385850883272acc282418d86b210cc20194db0b8a0714217864082f7088c0c341698ade40d20b1cec91cea067c7004109a0a23c7c0cf8e44805f2ccc084802f013f027c0b18195032e364c9fd8e0e82c7064c9fd8ddc813f3eb477e8db3033e4fec714402f82122ccc04f870f02c6530c7d8802f035606a40bd819520a2064c83d94af207206340b4820d0406407c806824f2a6d06361da83ab20ee1abc839416980821ac443341639dfa05ec78f80f31e4e065c707809102be0c949f24109aabe027e08481630f62027c0b18ef11d0a04b401880410ac6231c3878d9f0302060c7af8f6f06820d0c7ac8f53041a033c0b480db206a3db4398818d1ed208147a782cb228a0ed41d88f6b1ece10041fb4205840a44ba0c6c12d006201041d58c7e82d30b4c0b1c8c70ac6000404f938f2612123c05980891edd027e0b486ad013e2ccc7d8818d02c6364a0b4c6ad118e00042758b33271e050c98481b7091e036c059816901124202275c2d301b616cc35484ea8d6304748d646ad919a4fec0304169833a38040b48d728d53066c73a816927f6364a084cb330fe604242d946a782ba005a351c15d00551a66249802a8d2b15c405e43af875e0342336ceeb030237d2314c527238117662ec85db179d185e0ae83f4884724042638422885310a48d98a66885b151c942442b8d2a289a1c1c0b10cda15341c18855085610b42ea84490c524c943504037806e19d430b8077077d00de33a8473006d1a56509800f14c11a2e56782ff1785197e24591410a3615b42cb464f893a2c8a04ac6390c66037c04a458185021632132c1252956124c86c418b8316099200bc0170b01156e00b855a8737005c1cd435d802e0d721b0c01706c10ff600b83fc86df005c1b74247802e091a144c017051108be00b822e8c87005c3da463b802e1afa18cc017063104ae00b812a804f005c01343bf802e0efa05bc017016d02f600b80bc80c7005c0314635802e18d2317c0171061157e00b855e85ff005c17f461f802e1f1a30ec01714e5186e00b89d88c2f005c4e44603802e180a2d0c0170b41182e00b861682ff005c0bf45e3802e178a13bc01704ed180600b89688bc3005c3d74057802e015a167c017059d0ab600b82ac87cf005c1f3405b802e016a2ebc0170ef1171e00b88ea8b6f005c42c45ad802e2d8a2c6c01715c1161e00b8b5688a7005c229457d802e1a8a1b9c01706e5152e00b8ad4896f005c557446f802e11ba24ec017139911fe00b89c287eb005c4e042e7802e26ea13ec017295109e600b899684e7005c4ad4187802e45da0bcc01712a1020600b827880d7005c4a34069802e2512033c0171275019600b8934809b005c4984049802e24ba023c017125100b600b89168057005c015401d802e020200dc0170ec5006601687dc802f0194026801700d2006413e801b0b1a0b9c02385d70ae2013402484d512ce00740358b4106ee262c296894c808f171c00dc01700ca013400c806705ce029c139827d008e54d4024806909aa006c00e806b0a9a26c44b38b21135a2d041bb898b0a5a05e42c3874d0afa127429a8b03137105e62b8964a80cf0134024806909aa15342a389a480330134024806909aa006c033806500d605e40db847f0032061c0e189a4830f152c2a0897880330194035801b02f211fc03381b7009a012403484d50bc206b44d2801912f105e63008178803301a40268019002e011c0248e6307ea12dc08e8e5b016206647bb85ad02be0cbc47a41798b6e01ac00d806502f211ec026804900d2135400c8017008e259c4bb89b107ea113472f80b10332240c7bc890f065e057a0bcc04d009201a426a8019002e51e4299815702be16dc0bc8757030e180495489b88c0316dc2e3c0690b8d061e0d3804d009201a426a898b2a2224f20bccb41009a012403484d5008e1ee42c3851702f2126c0c345b7809a012403484d51331061e4c58fbb096e3c12034c06900ce01ac28687990a0901a60c3853300d6019c00b83d700ca007403485b72a0a0dec32c8c67082916de02380490ae61dda0c3c5d700ce01940db85730ade061c00b80a7003a01ac1bb83e88b27249c85d41878092011c3bb806700ca013402381b70ae610fc241895e8037006c2c68187004616dc297853112c9006e2c680470036175c02485930ae222aa2c9c58d030e01742eb804d008e182c2b7922f090642ec2a68976830f18042eb833d0b1a061c2b986a10baa1ea426f804d008e48bc2db8483130223ec3798713274a2d2a0c3c6010bae019419b858d009a005c023804909aa182c2368571014e58c4460804d0092164c0c383288c1701342c68047245e013402484d5008e))))) (q (q (q (ReplayFast.packedGroup 6 0x6e140801b0c12030c335896105ea0ce419f80c929160c4418a86bd0d861b2407f860b1f121a8a064c2ed067e04fa061c2f5067e00cc13f8001013612742e385e3009b14ec0bf403384fe0a04000836f0e121874026833f0672006c17a860b0d7a00cc1de87a700be293c953831280671c24140827f0c3a013417a860b0d7a09ec00d8bf52242182419c833f24760dbc1ab805d095e000404d866b062213ec38780c320963e848268fe12002414c09e80d50066082c021960e809b09fc140861d0e1248ec1b7827b01361cc4a8d868d0d260134090834b0e625a8c150835701920c2448a81c900910326064834a8243000404d804d06960a041b7832d0b0e0136140827f0c3a1cc42c6951b04f65a8c30482a10e1248ec1b78357109a0484198845312320724026910c827f00040eb40ef8caa103a04dc34301de04fc0b18203068a039c04d85b3068623140b180ef067a252414481cf8a8e19b20b1c0e7013616cc1a180ef067a073c1448162839f0d141a180e7013616cc0e780ef027e1dfc4fa41cf8c9a073a101ca0d064228820f3c4571f7904fe04d80e70b6604fa0e7d11d0eb904fe1a18345067a04fc0bd80ef100a092418a90a702c505eea8b8252827f05ec13d809b0686039c19e81b72322073c0f3813f0e1e5774723867d01de14fc0b141e786864474000954c827f0d0c0f3813f03ad073e073809b206a05ec13a8343068a0cf4398829f039e44740f3c3b30405073e46b875d050505ee04d81cf262605ec0608001068644741a2833d11ae079c4fb41cf868a0cf481e834300be293c1a18345067a0854025826a827f0d0c1a2895d0b6e1e6a04dc205027e0ab44e9833d027e00040d9809b022e0d0c073834504461cc40b4820903ad04fe04d8343039e0cf41a1813f0366026c08b80e704130a240c2413f827e026c1a181cfa342075a09fc209067a0d0c15c856f0ae204fc14281cf052e4c2410280e711f206cc04d8117290a14cc0538108839f08141a1833d2916130407388f90d960c4c18895170c7218fc3358a7d0b9a110c0e783a284130cf41a180e7040a23e4a45813f0ade15c40d9809b022e0d1435b86c306223a9c31986390c7e1d24221805f110e153c10442858ade0d0c19e830b0d860c4c142951709a90c2e19e8343057215bc2698285a71e0d0c2b7809b0eae0a1402f42b98d92143c189417b868646d44e9413f81ce088c0d9891302f615bc2b8809b022e0d1419e903d1d9a41fc837907520f204fc24f835505724212135c26b1e550a7e81e907f0e22421a144d0a711a10a0e0f38a0884a70c4c14b930883cf0a7c3db41d7949e017a0b1cde103023b32088c19d1cad026e10281b306860d1419e804b013654dc9e29539021304240b181811bba35cc0cf8d92813703040d9834301ce0d1408882ad00ce09fc23981e70c065564144822f0abe53e44b0939104a6026c0eb802c82230cf41a28343040a06cc073804b05a602ec00f81110c9a0a0a16fc6c90d86261c46e426b85964042102c34300be06cc040820504ea0d141a181e704d60b7c19e958f03660d4c5318a3502b20d64234865906ea0c2a1acd391148e14b449193c51edd0d4e1908b072552289a135c20504ea0d141a181b303ce0b7c19e958f04f60204135856f0406063417183b306a617542ed887906b20c8451396610a9e57d21acc8b914690d4e379891b0a661b9a171c6050e610b7e102827503660d0c1a2911d03cd0816102853503660d0c102811722ca4e440c24205840a080a16bd0510a7a3d7a102c0e704ea06cc10289130b6e0d0c52792952332545c36186c909b20a1651482118a9a16e2102c2750686039c1a2833d0406293ca45929523323a9ca8b86bd0d861b2414b937d0c36081426b8a290a9a082682392870b222822102c0e702d212da101c34300bd079e3ae8111004a55141ac418d94620c84545412d8cce198456f40cda7f6033208fc437071e025421840cd90ca0334465410d8e1201b439640f1879a01ca066c0db2be248fca8540c79f9e03346fa405f80be03bc0638fa681df13ac9fd805f1baa033c80d833d20a9017e275805f0aa2082483090670aae417407783a50756084420840ef8412418402f90670aae417406f855320ca15647d380f1135e154479183f71d8204b4018804101de58ec1e184011a66063420894cf06a61d7c20d8c3120b503be104906100be419c2ab905d2486154c83285591f4e03c44d785511e46079c20d8435086e416c26a80ef07120e141ef85b106a6416420084471342080c328848f1ec903be10480f1135e418479183f71d8203bc096803100821f9c3f2877b10160434277811f20660b7c3af41e781e23c8ca8a8402831b0f0c0fe81e7029e007202fc20901e226bc078805f023e0a1442b411f850a141202fc05f041241840788f2307ee3b04077812d00620104819850b200a047c1b891ad09362a1c82a9065017a419cb18819b01b6096c9578f64823f40cc104906101e23c8c1fb8ec1025a079c82c963b09da202c40687810ef6165416b93f680bf082483080f11e460fdc76080ef025a017c1da83b107720eac102905d20b241a482d801905fe40cc0c6811f0f0e1e0c3e5877b080a48d44be84e905c51016a478405080206120c6c0f11e460b2c0c69004850b0cec82a4209850a082407883f70ade) (ReplayFast.packedGroup 6 0x53c053417b8f6604ac2ad40d9aade03620b8c86f10fa4b8a06cc3dd0a661964a3c9249235e036422d84152b02022c08083750dea0dcca7e8233293905b634088fc82d7026c05c414788421074727413982e205b46c64117950204e481741098c5a192a053c109014d044e3b887fb0302017a06ac8430091029e06a93fb01360cec053825f01aa038408b834111a2044c0be40a781aa0384053818f04fa234c17b85fb2929044e1bc8560814f045c06a8147031e0d04582809b014e0d04070833b11a2017c4c88b350ee205ac0e640a781c210bc23780a7003e044c0b9414781aa2c1404d8147184a4e420a3c0d5160a0ab43de411781aa051c58240d5822e036c1a080d50676017c527817b05a5045e0be80d506820cec08b418f82124c4c0c78147868203548b2939082130d0419d90a7028e51fc9be95170211063e1798d4106820cec02f8117949e05ec37b82d281ab0d0404d800116520bdc6a09313042e08948b2811700be063c06a836d0a961f4a06ad11d085e11ec2da874b01aa1adca59418fad0e10bc2be40d5949e026c0d387d30c1a0db440d842f01aa17720bec34100bd051e19d809b031e08d40fb82f702fa051c12f41f780ee0aa20c7d5d70566026c19d892104fe3c948c8931301b635040c7825f000207dc8a38a4f0e0e23843a986e50e460dec3ed427fa6fa017c5278535030907cea8a80912c5e438a0bec09b06760bdc00080db03e605f4ad58235014107ce17b8001028e02820c7c33b01360bdc48582bd028e036c00e817d056654541c881f682fb0bdc00091990141051e04d833b291607cc0fb823523321ff4a8a80db07220072092ca89014a4a1a077c0551839024eaaf951c80cf017c6e681811d6d004e5448a1d00264ae4596829915290116ae6858f1bf2065428b401b8036024c13f8045029a16a403385c7079a25842894045808a024c04d883e808b0a0402283352a72024c04d801b0852053417240458036024c13f809b008a053403385c7078a0f344b0812501de56f2092c01b0136024c02294c30ecd006e049801b013615e40c74093813609ec140809316660772049c093013609eca9c9537024a0cd4164412581361fda049c09b0126002c599809b0126018419a88228127049413d828101762504010801f012619dc1b087cd0a75049604d827b050202f418c8147066a0a0c092800b293a02ec4ca8494824b0a04599812529ba05f2141c147066a026c05e8319016e09eca9c95372986078c56d91a11839051e04d80bd063202dc2b6801b04f6051ca9c953729862b6c29a8c1d056d051e03087f3028e250213bc01b069d09d606e868483af007417485ec811f023c5858c5103ae0612047d39129a2196c04742498492592a135d0b51dca060c0b68def214e3dfa134c55109ce184c85b425387d228e2125c33b227d092624d8af880c72d740d18aa280bb57641bb83c30ae90156298852f1471008e000856f00c615b427f850100ba09240118c1d04ee12a41ee876f01ba54dc1738054849301742b7856d09fe1a84a6a85f50046018c02e8c1d00220e843478634804714042b68023049215bc27f805d04d2078c213850f056e0c14196812b066a15f438d858d066217442ad424988164f142d4871b05a108f606b80cf1bd508c605b857a845f0e042c24215851a1bfc1ea420b8afe063e2aa88c682ab0f9458580d5034e055406a81a7107e03540d388cb16164f920aad59313d102aeac980ab22821e7a06ac3e51616035419380652b261da206ac1550002063c29692bb01aa137c53081a51106297a06ac1550a5a149c52c80d5161631441f293912342075e19b89dc81ab055429692bb2a12149c52c83e501aa15fa0c7c15508760004296842a82ab05547e6818f013a2c2c520418f96163f349be8155013a06147e68337210505561f283ad1f9901e603c807701d2039c09d40d5aa9226841f740c3a86258a435040bf9586424c1d390a0807b06b401e40a1865a075a046cb09097e2cc202ac9570a35014609f85128073403480f82411ca900ce00d8325116500be2488362803709ec000801b00a200bc198832d027900be13f827b00660234028809b0502006c0618001088202fc01c8335005e015405080d50e6216040aa850712923e94725818f1ec5035698c894910ad015612580d4805f00e419a802f050209ec0468033013609fc00d80c3088202fc02880012926215c00594c30386252201cc281013600cc046844104f602fc1438586805f0234019801b088200e4017827b2a5210041fd846b12ae1cec1d18239047601541fa405180a20236017809b050209fc00d80c30fbd014600d80510bda00cc04d8281088209ec046801b00a217b4105408d817e1cc498c8331040d014600d803301360a0413f80c3005e09ec028808d29de288a028c001095a1cc476d85ff0c1206ac044837b00a2575a046c65505020f5c0468413123222d4172420b87ae09ec34b85ff0c12246404688a90479082651685f0840b03343df40498092185a0efc7e1046105feaf8850282c70aac117413f8ada1a5209ec34901360d2a090c6810a910166191805881ab077c0e1402f813600cc140802f263209ec0ee40c98a46149451c402f81360a0413f801b018600cc0bf8731066a1a3434b86930aba212c017891c818701a405e82cd0e61)) (q (ReplayFast.packedGroup 6 0x2a07dc68101f61b8440940fba736102c060870b116d03d6245851b0c621a048a090d901464ed42b78abd14fa135422c813f013624b4408819b0399032e2a583370b0d028eab7848b010e146c31b8631014622f44f640a3819655bc34080a30a3a14d4245808721b2146c1f1813f16664c240a194d3013603ec1b685d501ea040c4f5844d2d5606f436686cf0fde3042081cb330d02028c29a813f010e122c86c956f0196146c1f194d3261203ec04d836d0baa03d437f81031826457c2d7887f0676482c52e9129185212cc4e385ed088903d607a8b5d0207153c226844a81eb27ac2268b53265e0b6c43481a5219212cc1e440cbaade122c04390d90a360f8c59980f501962d1a07ad56f0d02028c51c851d0a6a122c04390d90a360f8c59981d317be032e2a7928d29a61212051d56f21ca4504a8b93d5046e493a043d51727aa0e6a041c0f300e101e60668e2e80d7241c7e080cb1c610196032806b000200d4b5a88630a8e06b497c88810eca28e454384b90acd01961f2806b00ca000401a88d5024201e408a8653010621f48f98825010e003c57588db07b617542728b010726278c0828a2e810f00d4041887b21b62cecab38ae48107151c97c4079806a01ac46a8a870a3e151c8678547006a205c86492f880d7019401a86f300020be41939263118e230c2a5815700d601e404184510a8e18a487591a4810700d4000806505f2498c46383271186152c0ab806b00f2198c51c84b90f1501e650e808315fa03d451c406b864e0194000854b27ca230c8ca92630ca6006c21d851100d63504053862280d704f44a1806b00f24c4c8c8867708f204ea041ca1d014a149c0d6956106ce21f444088250eca1e34041856703421c4426f84e726f604646078c4b0916079494e8a8280cb000401a80c125e60cac05182f9265249644638087143a029497c88810eca1e340328527035a040c2b3867109ce2b2a081c001118e4bcc19593290182496417c80a5006a4be4440878d00ca149c3b2887f239a0a3c0d692ed2822159c26f8c3b0a9618840ab8a830342046426a822f1595019617c80a50002231c01a86f3156a19c40d6810300ca055c0d190e917b643941f94103806a1474a088a38810f00d40518001118e03041959259051e198c0908a390b4a2a1c25c86d310fa220c38b857710060b542ea85db118a040c116808707e60d94310928117f1048600088c7006a151c09040a3806a000446392f301821bcca14815909722a1c0d781b1014607140ff83cf2d3a1ad42ed887d172228bc32b89bf261a077a0e2c03525e60004463942902b206bc0d88b43038a31745df41c5806a1bcc9799429000212e454380a3261a071454140a3814611f4331866f1749077e01a83f303fe2efa0e2c03525e60cac37991bf10fa2094922911d0bb106c60008547118d06be00088c70a8e00d4007800125e650a40ac8a870972231c50e803501820a6c33181ff079e5a7435a9411126624dc2f485e710fa06940d881af0cae1dac38c4159818a28e44638547118e0486228969d11021d9431440098012136a07aca8707b500f6067826c806b5ad401a8757006a00f4000814d172d00d60008a4514c200f45198327223a06941b58a770a8e03d401a802925ed03d6504810b232a152c05493e503c6166476a403d8002048428e853514ee03d416e803c824300040aa8a4481eb000452280010a4e03d454492f3007b282418e800114c2056401e40f58a4e0004530836914da069436e84510aa21924340836b02422a149868a5308ee03d41f8908f0c1e17541378904837f07bc12f414181fe05020bcc25f0aca14ac42041758cfe077a0a6c53502a900ce02680c900660ff40e188c68193006c1f68033051e013456783170d42165c06094c30586054ca6a9551098a2c7c278801d26524a44076885f2b25025610f801c809b4ca404a828f02ea464c02682c3019225d418b93f30c7e00b2064c09b06761a2c89f404d809a01ec9e2854a809b01340a4849d24ad0136994804d24b60254265404d818246d404a814d08ce118c23080c9003a052402640c9851e0322075c2eb05d20072064d31303890256119809501d605e4074847501be11c4a35828f062e493c463853b0f7203248824179851e03ac18b817905d207140c8d55f118905e604a828f01d60c5c927814d003a0ef426a40eb812a0a3c060863f047608e40bc819101d608842af801d03b61df416082c700560ce4079932c83230a3c31c8633012a06fc12b819101d20cec00e888d1785064614780950322071424e41918c72025431981bf04ae0a0403b8190850303048da830f0c7e178c15a425787961a6a0c8c28f012a064210ec0bd229d06fe04a81bf093a495c1a641bf812a01dc1a381b70c7604f20a0c0f304ae0874161409585d604f40df8235012a0c3c17585ed0282052400541bf851e4ca414081bf05d60b02140c28f05020c5c0a682eb0bda05243a289432ba2199426a4281851e0c5c9538141118909fe048868909a9013622e8463009908ce11982f1118a0524019423385da08cc0a6858d0e6108ce0748032829b0a3c0a690ef051e05341618153058e08742d6414d829a08cc2d6828f243a0712119d21d0065088611084a6842f126400541f7ac961064129418f96660df20bed5810739053eac9848c814f) (q (ReplayFast.packedGroup 6 0x16602c831f13e901de02f888703464ce443f89e513ce0a740d24057810e004c3ab80270366135401d82f9027e026c9da80a7007e0f040da8073000a2b3c01b8049072a54543d5956f14fa533c0a28c7d0baa122c26b86f1034e055c1828057100a01663ab956f034a153c0318b5305b62d1a02bc6870072201454c8a8f00c62a7402c81a4800b004c3ab8027036a06cc04384d500760be409f809b276a029c01f8145078201ccab794cf0916135c53e8abd2d2e056c9f8815d143a029457984fd2b3e4c443168633006e091ca8a8005060a4212002c83d022e0c7c7858807203229c4002403f8d42049201bc0292752122c26b84d5276a06cc0da8aa106ba00dc01f857d00e605140e4403f95e6049201bc3e703aa049449281c8802700ecab7848b09ee13d401b82f90eae004c385840b0f660274043815b02ba137455682950ff21bbc01f8057027e510c040403f81360d7405385f303da07541134013806e00ec009854b013a0c949cd40138132133435b803705f213e427a84f7007655bc24594c302b600fc8a790e5096e18c431b835b00ae15cc04d95152d2e06d41ae81d7014e165c0f59487014a004c51e4057aade15ec3e48057014a37fa01fd4c3006e00ecab7813f0ade00fc1928077010100fe2b78037027e530c04c86c3007655bc01f80c900ed026601b84f509ee00ec245840b0f6602740ae8099117e1fe400b830d2b0204f42b78d4105ce0d3204ec2f92ade122c8a0851b0b0e152c09f856f0c6218dc19a8597117a0294213409989ee00dc3ab86ef0916102c27c803b2ade026487181630ade020617c80808133122c04384dd006e1ecc20582f909ea00ecab7839f2b0204fc2b78077010302940a7407789f213d418c857d2786250a01fc2f9014a179201bc12b09f213d427b848b00ee00fc18c865f010e137401b839f24c2058c56d86ef0122031a01bc03f0632197c043807709f213d427b956f006e358c31886530dde453cac987530ff204fc2b7815f0afa02442fc80ed05bd00feab7812b2bb213dc01d8a1d018a2a2400785ab014a00fc9868ba5267221ec3b0932f029a2f5a01fca2f007e46fa03bd56f0256576427b803b0de21c2c03b8081143a0314544800f0b5628bc05286690eb200fe5178a8910fe21ec905876125164cbc01f408189f213d418c8081229e04fc2b7857d015e0d448ff8642810318c431b859721ce0efc15282250e8901de264870b0de255bc09595d909f213d427b803b0636020404c8331066a0274008865f0cf2193c03b9277013e04fc8a7863f21a2439a04fc57d04320bf204eca1d018a2a2400785ab145e0294334875910fe21ec90587612516038c01fcbcf007e2f5a04cc4f70076023418c834f0ae615bc2cb914e811b2874544800f014a4212040cc7506820ccc26687cf06820ccc04e809e80af11cc23a914f0c6e18fc318958121ca122c08284f9093a020402b86c30eea099c26e40818c6e18fc02b90e70a56172202bc0570d0a086c12a86c30391010e0409536807700ec27a8681013218c48a7813f01ea028c9da956f0086034406e808c81a318c4316930d16be53ec21e860d01220624264859b018f005c3fc408d8d020264318914f007615bcab780a3276a03d40219593298613e427a862d0a6a0b2404680c70b36167406891ff0bd6250c050812b0c01034624581970b4222fc19640c78dde18349648621032e174c1cc8016811b02443bb404381ea55bcac980f5013218c401d94c3229e15bc27c84f5027e18b4051956f0aa212bc04680dd08362d7ca7d80c705f609d436f8f331b2e3cb47898f0703fa2bdc021888901a1037607a80990c6200ec8a7856f014649e43bb40c78c5a2d7ca7d8cf301ba0bec13a82e703fa122440280c70b2a3b32063c0410f0a041c85780c729e24262046c0f5013218c401d94c3229e15bc09f862680770264318914f027e14d407a80a3276a55bc2458551095e2af426a93a9017a533cb4b955f0076026c408804114ae1b7c05c88150ee2204411e8aef0266127c51c8371041e325a01dd55f2d2e069ca6783810c5a18cc0ab86810782185494d89251c8e13c410f80b9039202840ad815d048e5454084803b13fa072c49c403ba586048401d810b14121c143698589105e1d84081808d152d00ee6c68ea51d5a00ec702409981ea028c9da86812ade122c07d969701322af453e84d709aa041409f955f299e56a457981152abe325c5d881210d0605aa090cee1211e127c85541159472177485c8eed093e426a04cc09901ea03ec051856f21ca5454456409981ea55bc07d969701461a0428e90e52b02017408288b104a655bc051851d21ca041407d8681116213e427a80f52abe54548a780990c6e18fcac09697276a14b404d8017036a0d7445280f1043e098c0e48049139e0cc42a78a3e820b5604872848b157a13541338574820701542e740fb81ea55bc1cd94c301f604fc3e4883e81f7028cab780fb27121dda07dc0fb01ea15ec28885350736530c05193b50eee0244245930d0592040c21c839509920c242ad80a082071a042fe88392a6e18f207dc0f50af6144429a839b09f213d405193b529861a0424582c90eee0f4c04892772522189c2f5867d032e24540bd80a081eb028c9da956f091643648a0851b027e18c407a80bd09ea0d6c07d85a707a6) (ReplayFast.packedGroup 6 0x1b607c809b0612048c9ea807d048a070c3a784070fad00d6245833f066a026c13b84bb0e1201b408684d30e621b941e082230c220eec98685bd07321d3c01a83d701da214c059896b0c2d035e03c805500da184a043c6330c5a098203cc055273101a62a3967c80bb1a9c1394055836a017403481fd0e1e01542b780790026054c2b9809b0082054405c90451dd204dc06b87d9010e24fc390821f202a014c7fa81bb1e76051c16581d081af01042b7904502a63ba409b80310ae642b485d84ff0aa21db4851817d2a1205fc0f982ee80bb004c0a980550ade15cc2a8809b008205442848007079a0f143ec80b9217642b48228ee9214623b410680d680ab01e40da856f0ae6004c0a99509023607cc177851902724f0402e805507d2120c0554139a49204040af82a707b1046ea3c814c80f3004c03c40d7826e1db203cc56f02a6035c2c9856f013615cc0a980d700f2560417c81390236012209cc6a1114a029208dc1b502a20f34039835d01d3087c4b540d781ae0cdc0da924b27f6058a06bc56f02a601be5938172808301042b781b506760d0405382e901d604e427a83c502a6035c974948b0ad601ba06bc173030a0a9cb4b81012491010681f80a7018203a419d815126be02e43509079210e203c0ec80d7076e083c50e8f2b00824d7c05c811b1fb624346f040e9879a0544393850c81cf03a4073419f803606cc52a86a083330bb405340e781ce036c56440b7834e02da0cbc2ed064a04f20c6c0af21c9040e1908214812b1cc41ab82e3012900d6ade818d015e030435b809b067e070c45d8a59020623249f28034831b026c1cd41898d42093c34f41839ca606747b7412b8256535c2fe416b8aa2069c032856681a329840688647138a21a4864918900ed059e19a80b8819b03040ec40c9a71a4b7419b8e4a818f15d43f584730745031606380c9018a1bac0664163956201820acce59033e3cb20a9c153036a444a0a9c5b30b5215bc0a941559f0a3cf40cc8e6882a705249e28514829f0bb409e414d80f24e441be414785360a8c053904482773e1477a819f1c4101e603c8864807b411c6fa803d1e7904e61e68153003904ce39682ff0e5103be34c855a8003000407740a180020282096c001025904c60008202824b000460e411f80021d6a08bc001149d0456000888682170004514410780022562082c0010f85040e000882681f7000448f40f580022522078c00112110226000808881db00045b540e380024c4206ec00115a503460008a8c819b000461940c98002323a063c001170d03160008ae2817b000456c40b380020cb2057c0010a7502ae0008bde814700044f9409f800229e204ec00115150266000865c811f0004531408d80021bba043c15101e1020606687ac80f304e474781831b5101de0008a2100ee14bc5094077810201e403b8a1d21ea285203cc001144201dc50e887b0ec202342e74077800201dc50b80870cde284423186691436186403c8a2104f61a842ea85f50bee17e450f835d0de60ff426f8302810f01e403b8a17010e31dc50740878102021c50a408d8db2284a043c00114421bf45099457265d020603b8013142d01e60008077142e004c50a86fd144215343aa887d101201e4008846314260e041188243055a287a03cc00113c201dc50b8013142a1bf42a6875510fe47343fa914b144228441c18a1b00f2026c1568d63143e0e1c36a40798002278403b8a170026285437e854d0eaa21fc8e6914b0fea28441c18a1b016221ec3b08a21016e020400d80791ac608140d2831b11fd020603b8a170026278450a854d142202c42e140778002288403b90e1141901de2a38001010228542458a2100ee21ec3b081ad04e227d43d987091426206450f40778002020450a848b144227c48df89e1143608d4385930d0f6628444fa8077143a06b41918737049a283a040ca13000228840d6886a80ef463c0008a21089e0fe44404065800202ca01ec13100790006000806480c7047c2584059855e0a8202bc90f028e39442129070807f0cdc02f403b8a521cf2007cc1b173a003c5aa40358492592c2509092800349fc8d38535161600d40aa800106fe4f9451c803b2c4e15cc047403b84d6138c0098a3a800314d40aa803500022c2c51c8a0122821d1c51d84e300761e442058166807702acaa4820a805b024420f4025804a007c01640378d420f042e282192a7a2c8c01485be805b1d4c01640138026122c01b8005010e00fc26a93b5025600ec1cd8105013606d40d98337027e023435083c100e62a8456795ab28fe12a201fc013007e00dcab7839b2d2e557c574403fa342001401b80130736021caaf833b27520b0c0504037800a004c01d848b2282146c29a813f017a18c431b809b0d3e00dc0c6805e806f00ec8a0813f0916146c31b8631002602f404d869f066e00dc9da808c806f122c8a0851b002602f419b83ff004f2ccc2d7400580261d5c00291410b0e152c19b8026800b004c1cd800502b6004c9848104800b056c3ab8013004e4fc404381b50366135400285ed03ae0c941c685d704950016009848b010e135c378956f09aa533c53e93b50eae009c0d981b50136069c0ad93f1027e055c17c803b014e00fc2ea83c1028a00145678c7d006e01241ca95150f56015c03b8059110e018c0d18323151d)))) (q (q (ReplayFast.packedGroup 6 0x1da02ec027209e029409f81110126557c1ee85d7009201740e581b5013606cca8e883901ee029c04a8811225e0722052c11121c61aec36080a50ae9024e049811189ee01e2049c1cb0126009c1ee81b50366029c3988edb21c604fc41c89130c0e1b6c28e96ab00ed024e0498026820b0cdc3cd40fd89fe14040a982f30e3e1c94167857b0a1e1b2c186834d0602081a07bc119276a0412076c0410279034e0c786e1119500760bf817d0039032619b833b2abe04da025c17b0141009e06480f70142009c02580c9004e0cdc06980ed0336067470b805f27f605bc6cb402781a603b40cd80fd27f6009c79540fd81a6044407640f781960322076c0c901da2ccc842833710b903b684280c9066e017c0aa80d302de4fec6fa40d39eea0324029833b066e032c05080130c5e524c07b813a81930884029404b86760cdc025405380a621dc07e80ed025102a692181d480d702240a18942807f15342a38a64806344cc9be894280430e6c132879f03b9006619d88770666572c00c400b819e034c6df40058142002c00281ef00be0c1419b928c800b51ec2a7854d000a2aea005c1ef007e02840a181ef0192250c00580210a8e088c526402185c2109c211840900d602f411380311f2a09047c892c52d46008409c80a8806300c40d681a902c21c047aa8f5b048208347a8885b03f63dda064c54f0162392c0648e03060a089e71881611c3d07be08a80a30a9e46aa051c9df0646028a0cfc3cb249254c20cac337036606d4009819f0226244caba94d70be6150c04c8259087105ce0f784d10cf60612099c80f0179046e9fd811b0591018e0b98062824712340ca889681bf0f2c06f81230265089609f883e80a3512c92180508443088400582238736004c98c4221a7f6162a105c6630c8e4b6454986fd167907d61c089a31e6e16e205dc02b071610fc0fa80ba83830704109820a813b0ea404e40698d0201a2059c6810165067e0cf809c81cf039c04e4139827202720c4c1890139031e063809c843b455404e4037806e027210dc68b01390136026809c806700cc04e417982f20272011c0230139030e061809c8433588404e421587d60272107c36f0139082e8d1809c840b18ec04e401b80360272101cb1f013907fe3d1809c83fb2c8c04e41f7978a02720f7cac9013907b6567809c83d71a0452d41e98d0225520f2ca2b0139077ea81809c83b3180c04e41d78f5602720eac5970139074e20b809c83a31a04a9341cd8d02128a0e5c2ad01390046008809c838b439c04e41bd90c202720ddc911013906deb47809c8363358c04e41af888202720d2c6812b51068656d809c831b127404e418b91e202720c2c6810c29060e2ff809c82ff17e404e417d8bee02720b9c691013905c633c809c82cb195404e41638ca20272099c6810901043e236809c82071a0430640e388c6027206ec473013902663408098817b1a8404e4069813a01a406e8547002602f206ec0dd0a8e004c52c40dd81ba0f94009818d28f5037606e947b0a9e55bc55540dd80261b64323854721ca4c3428e918515ad01a604e80690a9a153c06e8abb158a036436c8a3b0a9a2a7c29896aa816f14dc3ca940280a3124c02840a58ae604ca026c325009900be1f0802e813b297c05b809d21c2287405280e3016e2a24134928481c728c404e80b70a421b6405280e30dfe05c4404810f14d5038e04e80b701c63124ab040e38e12122c3d980e2816f02dc4f7810305f2029419790848207027450e852f020628c205bc0b70456238c04e40b782c629ac0b2809d0a5e058c0528671016e29d206cc53301b2062a05bc157013a2874283811d0f1e02dc79c41658a8a21ec3b08a7528f2290c997809c82a7054c1a84163802629d20a9c143027905362f68330828f13dc10e4143866a026c0a381650286131c411414781360cd40a3839b29860b243ee853316cd051e679801b066a0ce404d814700320b243ee84c3029a4f540e188c70a0e4f5439889930b7a21320a6c09b0eed051e04d8cf316661dda0a1c2512939049ea6181c2820f3c3c1208e0e811304f401a834e8103517c41a405380ca041c0408143036e036c044805303064202044c081028606dc06d91912626272c5998107028e053404488c710ea155c4424089829a020419d91912626050c13e89cb1666019476d8089024e14e40fb414d81da01e20a3c0811666041c42e4139959e19d40f440818102022436086bb0df2032c0a3833b027102060328080828f041c0298065027a2c143ff410780ca0cdc1a080d7020e06dc2d9814301da051c0448edb118e0b4c9fd85470909051e3e090ba820f03b403a812701b60cdc16940fd81fa041a029c0ed01121aec36086f900a6058a08bcf250279014e06586c10d76014c36480db1e4a0b0c08b82d682731b2419b81378586045c02f411ba7f60c6c07b811b02c9048e2038062823703dc59980ad012203cc08d936d0175046e18d809101e6057c186929481ef557c9f8801f01ee4364b36410daa1a05ea036c50711e64362030c6bd069e0a840868078806b00d419a809b0ac6141c0564035806a0cd404d80ac806b122c19a809b006a146c86683e3237a018201ac035118e01b404d801b0167493c9ea84f3038501b619a809b00da09ec16287f680db59bc01a88c7066a026c03684bd0fed) (ReplayFast.packedGroup 6 0x53402f80cb214e073c07a4011804e000400780110136545c98981990072065c01882a1003a06e401081e109660052010c70f0046019401040238e1e2ae401f90391d9202dc7f540219d8e3fa405b9036803b00e40ad815d0056560455c8015807e4212008c011004e12941038027002224ac01893fb0f9d004e054801327f606f40578208802752749488209031602ba008c001004e00449949537002500460008027003a000401a80272a6e08d4a9c86250451003e0008027001e026c01a80110279003e013800f1286009c008800f804e545c0148039004e545c0108001001e0c94184834126fa4c4c8c885bb28fe545405495ab02e2070400a827f0045003e0108001001e04f2010c001004e009401780210073035c076402f804e000401295170053036c2dd40218002009c0128117004e000401290a72a2e0c94184834126fa4c4c8c885bb012251fcad582130046008438581f112a500964958089069a3ec46a094af24961e82011cf2b1d9a42147f7903d20fe0a8c25a89fe80431acc0c280b91d9a37847f7903d20fe0a7c84380cf11ca0a8c2c1401d840e4a9c044401583fa02f42e28202802700d4a42924d040e2ccc1144011a54e02b2007c01b04360cec79292e91a81001e1768152800b545c2dd4003860a575c0508017066601c2000c0070022009ca8a81b50366000c00d955f0002004c0028571021e1f24026818d040a0acc0078179066e0b0c0a086c9096d003e1988014800b000400980c1000e0044013951500aa06d40d980030036072c2ba80bd03da143c00e85cb27c20acc3868c850d9602744748057001e1a742a680388003004c0018011036a009c0e580a124960864003951503ae029caaf80550036413c01080bd038a15c406e95810a260e7436081df00024a1c53680c51632031a000c001000a420a010c011004e000c0da80a124960864003951503ae06cc00d81d92866007406193e1005e0124b51896a8007004400380130006009c0d981b500f2557c010951d014e1cc476d8095033e187c924857527c21444011835d00e6181c4b580d480474f84013904f2a2a01fc1e38363009225ac0fc832f0b75008605082b3266e0bb4361873100e213c43dd82e306b900568418001147d000e0098011000e009c9c795150b76000c01383050026017c0138305000e00440ab81a7065e0cec00a8a030146068c08a401583220042001c0130022001c050829b004e4e3caeb95150566026c0d981b500f2557c00180b90b760cdc19d805f0586178415f86c90526022c25b8067027e052c106823d0226051410f818709061b7c05f800f0ed60ca40fa811d030239da008c013002a0044003802724ee26a41fe857b00461e7a00ac011004e001c4d483fd002a4efca618231024a078a00ac0070022009c4d483fd24ee01d40489279277e005415995d72896028407780f3127e189a00ac027060e001c00889a907fa49dc93c93bf002a143ca6180b50f3d00560138007002226a41fe93bf0412530c01340118eee141c01340078022004c0128007004e0084aaf8029066e01e419d805f029a03442d2887b0ec2012c4fe8015011d012eb30810a808705cc40740298052001c0098011004a00840da8027209e557c04d947f01b25a5c1ee841b09a22d7c41c867b299e010c0d28103101d010e4768079013602e400185510182029c068903d0296083402192c3024205641d78ecd093e37ba021c9fd05b201da014c0130022009401080272abe0364b4b813f13b9004600983dd00da00442a191110eee04fc22f958121c60e8436486c10052026c0df835c8053117c197835d066e0aec0504011802603640038027004a02449fd801119e60cbc05082b32bae512c02880ef01e617f438681950b82189a008c025000e004c03680ad004e024433f8079013606cc008813f0a1e17f4014804b0e1a170440740298136021489781328023009c04883dd2b0207cc2ba889507ea021c1674007834200440718027004a0854009863302c6001c1fe947f01ce00a404d80bd099e0074ad5832f025500a6071800703660ff2003c025002600440718029000e05442bd40298342009c01280130f3e4abc07180110122143c10a81630f2e023401482510ade013c0564029817a074c2e08397002e1b2a012c029004a009a014c05d0052008c10e402580b6009402e94c309fe14041ee8029028e54749789593044a575c313804305dd016e012805d298613fc28083dd0052051c05080d926ea016c034802301fa0c1410395930086189a034c0290af6016e012805d027e09e487182f312ad009602e84ff0a0200940508069027e016cac0804880d30f74014814700ba1c8438d8501004a0284457857b0a1e1ba418680ac804b0f7402e87210e360094a618029028e01a42bd850f0f66512caeb82ee80d3017409f827921c61b24278405d80520e6a02dc465059e01cc0744029822200a409f845f08ca016c87140298052028400980270222575c15983dd00ba036c048883901de1c1ca6b92b480bb00a40508013004e557c08881052bae134431c814f05160d043984029802601740148027209e029409f809301b205740ad955f02ae069c1ee81cb036a026ca8e8839017603dc1cb835d102232143038099112a51fc096811900be0c1478a9085020e01a208cc10b0f1e)) (q (ReplayFast.packedGroup 5 0x26013801d118e00940d68fcf0a82007ca99800900561ddc056827f01be00647cf8a6c8057007401288c7035a007c015924f016649cc0b6840702e90026a618008803f007c7e1402b919e0cc43fb4009803a00241644025804a0f4401280d3130620fc3bb80ad01e63222012c0d327f600943fb862b0eed009606987dd2746492a00ec027003a009419b8305014212ec18d802b085a027a015c6630c8e177c10586a50db2457c43d876100762962012c01101420bb400e8035004a018425d80710102079c4028076804b0074012830500210096050801d0976007401a94932abe03cca57802d0eed00760128153004a007417691152266085a012c01d029244f401287090df1009600e809b002a0094198897b047e028414d819916661c3c01f803d0171007600e80150142017c07d81310a8e207444087650f36137c0b54025833204f200ec01d015e1f7200ec8230fba017c012801d2a66143c015401d803a078a012c05f0fba001c01788230a1e5474012402f880e103424b402585da575c1618025021a03fc8bd80cd16de11543f088dd0866125a015c15305da0284008830d02861c743e281770ee100a601380a1019a03e492784bd0386238403d94a502124c340e3400d8a8e003200fc007015d00360e68451089e00340554007803e0f5c22480530a1e001c46381c3024e136c99094bb0052033401584c9291a1ecc01280090112008c198402b90722672014c0a1095601aa003c007003e11240148011014100a602980a100524a9c035402980a60c14186850f02a6050c38e82b10179001e00f80072a3a014cae5806a800f014c060829b0e1e007c1eb80071666530c58895cb278a03cc097872d0e6201f403d944b0e0e382c10386451f6e0cc409a823f04da19ca003c053000e12ec28382b307ae1124176803501120cc4011877727f6024412c825d0c4e000c3e88640804b04340458091112500861978010803f008400f8337002a028403c80532bae557c064847f0f36022c46381cf00bd007e00f8487118d007e010801501424644989807907ae11240cc80532bae143caaf82b3004a043487782bf003e022cb0193cd008e1d72012d55f0136429c02c933d026601c47db81ab082500862248020804705940db40218916005405091912626026c010802300a6575caaf951715424ea4ae080c9058603ac0d780db0085008e2458035066e4c4c8c8801501424cec02995d72a2e2a8455e8133030a06ba010c0d7008205440b493132322184c00a80e106be064c05080c10bde0afc14982910e561d740d58046803b151c07a401580020054aaf80ca802b004419b832f0676) (q (ReplayFast.packedGroup 4 0x9ca8b80a102be005c08080f3021a0cec2dd4003804e002400180f31666512c3bb4003804e0024003800f0662000c045912701ca008cac94003859200343bb800d0012003c1998489000e0cc40b8823f03ee009caeb82b30122096412d80a9000619040c481ff00c61a2436f82010d56059c091800b1f664a3a007c0ad001b009c953800d00020222006c027249e01d428392a7001202840008007066207dc10781710052231a004c009000e009c008830500660004035801b006200849538001000e215c02280f50a8e028c0bb81e31c62079405881148013001c0138011060a00cc0008cf30062004a003c001003a00248c89313013600540508007066e009ca8b95d7056616ec04881f301b654540778511001a04cc41c85c10309003600e8007004e002400a83372a2e16ec0f9851d01ae0c6c46381a7089209fc0f582110a8e15a408f4007803a002400a88c70142464401395172bae003c00b85bb06620cec00381e903a2101c7e981750bc1001ea8b800d000d005e00a80a10122036c27080171e4a0b0a006c5bb0a860cc2003c51d2a2a2264003800c801f002400a80272a2e007402f88c703e616ec19880190a86019400740198012495c0a4806e801f42b422780f080130024013800f060a017c03592a702361dda007c01d001e) (ReplayFast.packedGroup 3 0x100120054000c0030142003c0008027000e0bb40dd813c8003009c00780072bae006c0508001001a4c4c00b800b012e001419d83310eba05c404e805f1fa61344078803709050016013800f2bae000400b8004801f0044000800e8023035c1a08007004e0acc05080590e62060c3dd955f00e1003e00680272a2e0d0419b800f0142009c15995d72626057c23f81db01050036003801b02c6003419b80d70362009ca8b800f000e028415995d70b7603bca3f870d04fe06da007c0910b7500360139517000e058c00680910fc205c419885ba801b009caeb80010017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32410 : (runProg 6 (evenMask 217) (s32410,get4 s32410 0) p32410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h31 h63 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s32410 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R Z7588 u31 31),(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R Z5081 u22 22) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1961,Z5699,Z1961,Z1961⟩,⟨Z2704,(R Z6892 u31 31),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z174 68),Z3885,(R (R Z7791 u31 31) u111 111),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R (R Z5181 u22 22) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,Z5848,Z2082,Z2082⟩,⟨Z2859,Z7057,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z431 65),Z4219,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5364,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2287,(R Z6314 u31 31),Z2287,Z2287⟩,⟨(R u57 Z3013 57),Z7197,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4544,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1765,(R Z5501 u91 91),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6739 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,(R Z7392 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3775,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5100 u22 22) u86 86) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1986,Z5734,Z1986,Z1986⟩,⟨(R u53 Z2726 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u14 Z243 14),(R (R Z4134 u22 22) u86 86),(R (R Z7826 u64 64) u128 128),(R u14 Z243 14)⟩,⟨Z1300,(R Z5219 u91 91),Z1300,Z1300⟩,⟨Z2154,Z5990,Z2154,Z2154⟩,⟨(R Z2910 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z523,Z4294,Z523,Z523⟩,⟨(R u14 Z1510 14),Z5398,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2360,Z6422,Z2360,Z2360⟩,⟨Z3092,(R Z7254 u111 111),Z3092,Z3092⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4583 u106 106),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨Z1815,Z5536,Z1815,Z1815⟩,⟨Z2600,Z6774,Z2600,Z2600⟩,⟨Z3538,(R Z7444 u31 31),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R Z7720 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z5133 u22 22) u86 86),Z1135,Z1135⟩,⟨Z2026,(R Z5768 u106 106),Z2026,Z2026⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6989 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4156 u22 22) u86 86),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1336,Z5265,Z1336,Z1336⟩,⟨Z2214,Z6110,Z2214,Z2214⟩,⟨(R u121 Z2937 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4342 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1644 96),(R Z5426 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2408 15),(R Z6581 u31 31),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3184 u64 64),Z7296,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4656,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),Z5556,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,(R Z6797 u31 31),Z2647,Z2647⟩,⟨Z3579,(R Z7476 u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,(R (R Z7762 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1177,(R (R (R Z5154 u22 22) u86 86) u106 106),Z1177,Z1177⟩,⟨Z2062,Z5799,Z2062,Z2062⟩,⟨(R u53 Z2807 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4177 u22 22) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1415 u32 32),Z5308,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R (R Z7162 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4473 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u65 Z1700 65),(R (R Z5467 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,(R (R Z6686 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3331,Z7358,Z3331,Z3331⟩⟩,⟨⟨(R Z916 u86 86),(R (R (R Z5058 u22 22) u86 86) u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5663 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2679,(R (R (R Z6855 u31 31) u64 64) u128 128),Z2679,Z2679⟩,⟨Z3637,(R Z7522 u31 31),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R Z7600 u31 31),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R Z5085 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,(R Z5708 u106 106),Z1965,Z1965⟩,⟨Z2709,Z6904,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z202 65),Z3930,(R (R Z7802 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R (R Z5187 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),Z5860,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2883 u64 64),Z7064,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4238,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1481,Z5371,Z1481,Z1481⟩,⟨(R Z2292 u106 106),Z6330,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),Z7202,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4553 u106 106),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1790,Z5521,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6745 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3454,Z7398,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5106 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2001,Z5741,Z2001,Z2001⟩,⟨(R u53 Z2735 53),(R Z6937 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4143 u22 22) u86 86),Z7835,(R (R Z279 u78 78) u86 86)⟩,⟨Z1311,Z5233,Z1311,Z1311⟩,⟨Z2160,(R Z6018 u111 111),Z2160,Z2160⟩,⟨(R u57 Z2918 57),(R Z7098 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4302,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1533,Z5404,Z1533,Z1533⟩,⟨(R u14 Z2364 14),Z6462,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3099 u128 128),(R Z7263 u31 31),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4599,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u4 Z1825 4),Z5540,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,(R (R Z6778 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3547,(R Z7453 u31 31),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R Z7733 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1156,(R (R (R Z5138 u22 22) u86 86) u106 106),Z1156,Z1156⟩,⟨Z2030,(R Z5774 u106 106),Z2030,Z2030⟩,⟨(R u53 Z2756 53),Z6997,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4164 u22 22) u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,(R Z5272 u106 106),Z1340,Z1340⟩,⟨Z2223,Z6130,Z2223,Z2223⟩,⟨(R u121 Z2944 121),(R (R Z7142 u31 31) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4358 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5447 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u63 Z2418 63),Z6634,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7303,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨(R u68 Z1862 68),Z5568,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2659,(R (R Z6828 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3585,(R (R Z7482 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3873,(R (R Z7768 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1181,(R (R Z5160 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2067,Z5805,Z2067,Z2067⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4181 u22 22) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1431 96),Z5328,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2256,Z6234,Z2256,Z2256⟩,⟨(R u121 Z2977 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4489,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1724,(R (R Z5471 u91 91) u106 106),Z1724,Z1724⟩,⟨(R Z2478 u64 64),(R (R (R Z6706 u64 64) u111 111) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3351,(R Z7363 u31 31),Z3351,Z3351⟩⟩,⟨⟨Z942,(R (R Z5064 u22 22) u86 86),Z942,Z942⟩,⟨Z1935,(R Z5670 u106 106),Z1935,Z1935⟩,⟨Z2684,(R Z6871 u111 111),Z2684,Z2684⟩,⟨Z3645,(R Z7535 u31 31),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R (R Z7604 u31 31) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5091 u22 22) u86 86) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,(R Z5714 u106 106),Z1972,Z1972⟩,⟨Z2715,Z6909,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4124 u22 22) u86 86),Z7810,(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z5194,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5869,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2897,Z7069,Z2897,Z2897⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4266,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1495 u125 125),(R Z5378 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2330 109),(R (R Z6346 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3072,Z7220,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z709 15),(R Z4567 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1797,Z5526,Z1797,Z1797⟩,⟨Z2581,Z6754,Z2581,Z2581⟩,⟨Z3489,(R Z7420 u111 111),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3787,(R Z7694 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1044 u22 22),(R (R Z5111 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2007,Z5748,Z2007,Z2007⟩,⟨(R u117 Z2740 117),(R Z6943 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4147 u22 22) u86 86),(R (R Z7842 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1316,Z5252,Z1316,Z1316⟩,⟨Z2193,Z6042,Z2193,Z2193⟩,⟨(R u57 Z2927 57),(R Z7119 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4314 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z5410,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u14 Z2368 14),(R (R Z6490 u64 64) u128 128),(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3103 u128 128),(R Z7280 u111 111),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z773 14),Z4608,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u4 Z1833 4),(R Z5546 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6783,Z2613,Z2613⟩,⟨Z3566,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R (R Z7738 u31 31) u111 111),(R u4 Z147 4)⟩,⟨Z1163,(R (R Z5144 u22 22) u86 86),Z1163,Z1163⟩,⟨Z2044,(R Z5780 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2780 117),(R Z7003 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4168 u22 22) u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1364 u31 31),Z5278,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2235,(R Z6158 u111 111),Z2235,Z2235⟩,⟨(R u57 Z2948 57),Z7146,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5452 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2454,Z6654,Z2454,Z2454⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7329 u111 111),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z885 u22 22),Z4681,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1874 53),Z5577,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2663,Z6844,Z2663,Z2663⟩,⟨Z3593,(R (R Z7488 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3877,(R Z7776 u31 31),(R u68 Z166 68)⟩,⟨(R Z1207 u32 32),(R (R Z5172 u22 22) u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2072,Z5814,Z2072,Z2072⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7042,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4190,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1436,Z5335,Z1436,Z1436⟩,⟨Z2267,Z6270,Z2267,Z2267⟩,⟨Z2999,(R Z7179 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z661 14),Z4505,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1736,(R Z5477 u91 91),Z1736,Z1736⟩,⟨Z2495,Z6719,Z2495,Z2495⟩,⟨Z3357,(R (R Z7367 u31 31) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z956,(R (R Z5070 u22 22) u86 86),Z956,Z956⟩,⟨Z1945,Z5677,Z1945,Z1945⟩,⟨Z2694,(R Z6878 u111 111),Z2694,Z2694⟩,⟨Z3675,(R Z7554 u111 111),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R Z7649 u111 111),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5096 u22 22) u86 86) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,Z5721,Z1976,Z1976⟩,⟨(R u53 Z2721 53),Z6917,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4129 u22 22) u86 86) u91 91),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),(R Z5210 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2147,Z5966,Z2147,Z2147⟩,⟨(R Z2906 u128 128),Z7074,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z493,(R Z4275 u106 106),Z493,Z493⟩,⟨(R Z1499 u125 125),Z5384,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6374,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3078 u64 64),Z7243,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4579 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1805,Z5530,Z1805,Z1805⟩,⟨Z2585,Z6764,Z2585,Z2585⟩,⟨Z3496,(R Z7435 u31 31),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,(R (R Z7702 u31 31) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5128 u22 22) u86 86) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,(R Z5756 u106 106),Z2016,Z2016⟩,⟨(R u117 Z2745 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z323,(R (R (R Z4152 u22 22) u86 86) u106 106),(R (R Z7848 u64 64) u128 128),Z323⟩,⟨Z1329,(R Z5258 u106 106),Z1329,Z1329⟩,⟨Z2200,Z6082,Z2200,Z2200⟩,⟨(R u121 Z2932 121),(R Z7128 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4329 u91 91) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1637 96),(R Z5419 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2388,(R (R Z6530 u64 64) u128 128),Z2388,Z2388⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7287 u111 111),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4616,Z811,Z811⟩,⟨(R u4 Z1838 4),Z5552,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2636,Z6788,Z2636,Z2636⟩,⟨Z3572,(R (R Z7467 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3841,(R (R Z7747 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1169,(R (R (R Z5150 u22 22) u86 86) u106 106),Z1169,Z1169⟩,⟨Z2055,(R Z5786 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2785 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4172 u22 22) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1398,Z5296,Z1398,Z1398⟩,⟨Z2239,Z6186,Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4404,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u65 Z1689 65),(R Z5458 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6674,Z2461,Z2461⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7344 u31 31),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R Z911 u86 86),Z4713,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1907 117),(R Z5653 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,(R Z6851 u31 31),Z2668,Z2668⟩,⟨Z3613,(R Z7503 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3881,(R (R (R Z7786 u31 31) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),(R (R Z5176 u22 22) u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2078,Z5843,Z2078,Z2078⟩,⟨(R u117 Z2836 117),Z7049,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4211,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z5356,Z1447,Z1447⟩,⟨Z2275,Z6298,Z2275,Z2275⟩,⟨(R u57 Z3003 57),Z7191,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z665 14),Z4528,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1761,(R Z5492 u91 91),Z1761,Z1761⟩,⟨(R (R Z2503 u111 111) u128 128),Z6733,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3388,(R Z7385 u111 111),Z3388,Z3388⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5076 u22 22) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1950,Z5693,Z1950,Z1950⟩,⟨Z2699,Z6884,Z2699,Z2699⟩,⟨Z3691,Z7567,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R Z7594 u111 111),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z5082 u22 22) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨Z2705,(R Z6898 u111 111),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z176 1),Z3886,(R (R (R Z7793 u31 31) u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),(R (R Z5183 u22 22) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2083,Z5850,Z2083,Z2083⟩,⟨Z2878,Z7058,Z2878,Z2878⟩⟩,⟨⟨Z440,Z4220,Z440,Z440⟩,⟨Z1474,Z5366,Z1474,Z1474⟩,⟨(R Z2289 u106 106),Z6318,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3014 57),Z7198,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4545,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1782,(R Z5503 u91 91),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6740,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R (R Z7394 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R (R Z7666 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z5103 u22 22) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1990,Z5735,Z1990,Z1990⟩,⟨(R u53 Z2728 53),Z6934,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4136 u22 22) u86 86),(R (R Z7829 u64 64) u128 128),(R Z251 u22 22)⟩,⟨Z1302,(R Z5220 u91 91),Z1302,Z1302⟩,⟨Z2157,Z6002,Z2157,Z2157⟩,⟨(R Z2911 u128 128),(R Z7086 u31 31),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4297,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u14 Z1519 14),Z5399,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2361 14),Z6430,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3093,(R (R Z7256 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4584 u106 106),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨Z1816,Z5537,Z1816,Z1816⟩,⟨Z2602,Z6775,Z2602,Z2602⟩,⟨Z3540,Z7449,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R Z7727 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z5134 u22 22) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2027 u111 111),(R Z5769 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2753,(R (R Z6991 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z334,(R (R Z4161 u22 22) u86 86),Z334,Z334⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2215,Z6114,Z2215,Z2215⟩,⟨(R u121 Z2938 121),(R Z7137 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4345 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1646 96),(R Z5427 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u63 Z2409 63),Z6602,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3203,Z7297,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z845 65),Z4658,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),Z5557,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,(R (R Z6805 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3581,(R (R Z7478 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3861,(R Z7763 u111 111),(R u68 Z159 68)⟩,⟨Z1178,(R (R (R Z5155 u22 22) u86 86) u106 106),Z1178,Z1178⟩,⟨Z2064,Z5800,Z2064,Z2064⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7028 u111 111),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4178 u22 22) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1418,Z5310,Z1418,Z1418⟩,⟨Z2245,(R Z6222 u111 111),Z2245,Z2245⟩,⟨(R u121 Z2973 121),(R Z7164 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4474 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1706,(R (R Z5468 u91 91) u106 106),Z1706,Z1706⟩,⟨Z2472,(R (R Z6697 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3335,(R Z7359 u111 111),Z3335,Z3335⟩⟩,⟨⟨Z917,(R (R Z5059 u22 22) u86 86),Z917,Z917⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5665 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2680,(R Z6860 u111 111),Z2680,Z2680⟩,⟨Z3641,(R Z7528 u111 111),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7601 u31 31),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5086 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,(R Z5710 u106 106),Z1966,Z1966⟩,⟨Z2710,Z6906,Z2710,Z2710⟩⟩,⟨⟨(R u65 Z206 65),(R Z3934 u106 106),Z7803,(R u65 Z206 65)⟩,⟨(R u57 Z1245 57),(R (R Z5188 u22 22) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5863,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2891,(R Z7065 u111 111),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z459 14),Z4245,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1484,(R Z5375 u106 106),Z1484,Z1484⟩,⟨Z2293,Z6334,Z2293,Z2293⟩,⟨(R u121 Z3039 121),Z7205,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4556 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1792,(R Z5522 u106 106),Z1792,Z1792⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,(R Z7402 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,(R Z7688 u31 31),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R Z5108 u22 22) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2002,Z5743,Z2002,Z2002⟩,⟨(R (R u53 Z2736 53) u61 61),Z6938,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4144 u22 22) u86 86),(R (R Z7836 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1312,Z5247,Z1312,Z1312⟩,⟨Z2161,Z6022,Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z7099,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4303,Z546,Z546⟩,⟨(R u96 Z1539 96),Z5405,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2365,Z6466,Z2365,Z2365⟩,⟨(R Z3100 u128 128),(R (R (R Z7264 u31 31) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4600,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u4 Z1827 4),(R Z5542 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6779,Z2609,Z2609⟩,⟨Z3548,(R Z7457 u31 31),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3829,(R Z7735 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1157,(R (R Z5139 u22 22) u86 86),Z1157,Z1157⟩,⟨Z2032,(R Z5775 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2758 53),(R Z6998 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4165 u22 22) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,(R Z5273 u106 106),Z1349,Z1349⟩,⟨Z2224,(R Z6134 u31 31),Z2224,Z2224⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7143 u31 31),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4361 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5448 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u15 Z2419 15),(R Z6642 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7304 u111 111),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z864,Z4668,Z864,Z864⟩,⟨(R u68 Z1863 68),Z5570,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2660,(R Z6836 u111 111),Z2660,Z2660⟩,⟨Z3586,(R Z7483 u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3874,(R Z7771 u31 31),(R u68 Z163 68)⟩,⟨Z1182,(R (R Z5161 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2068,Z5808,Z2068,Z2068⟩,⟨(R u53 Z2818 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4182 u22 22) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1432 96),(R Z5330 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2258,Z6246,Z2258,Z2258⟩,⟨(R u121 Z2979 121),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z658 14),Z4497,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1729,(R Z5474 u91 91),Z1729,Z1729⟩,⟨(R Z2480 u64 64),(R (R Z6710 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3352,(R Z7364 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z944,(R (R Z5066 u22 22) u86 86),Z944,Z944⟩,⟨Z1937,Z5673,Z1937,Z1937⟩,⟨Z2690,(R (R Z6873 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3647,(R (R Z7536 u31 31) u111 111),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7620 u111 111),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5092 u22 22) u86 86) u91 91) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R Z5715 u106 106),Z1973,Z1973⟩,⟨Z2716,Z6912,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4125 u22 22) u86 86),(R (R Z7811 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),Z5201,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5954,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2898,Z7071,Z2898,Z2898⟩⟩,⟨⟨(R Z490 u106 106),Z4270,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1496 u125 125),(R Z5379 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6350,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R Z3073 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4573 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1799,Z5527,Z1799,Z1799⟩,⟨Z2582,(R Z6755 u31 31),Z2582,Z2582⟩,⟨Z3491,Z7428,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3789,(R (R Z7696 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5112 u22 22) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,Z5750,Z2009,Z2009⟩,⟨(R u117 Z2741 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z304,(R (R (R Z4149 u22 22) u86 86) u106 106),(R Z7843 u111 111),Z304⟩,⟨Z1319,Z5253,Z1319,Z1319⟩,⟨Z2194,Z6054,Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z7120,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4321 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1633 96),Z5412,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u109 Z2376 109),Z6494,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨(R Z3104 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4609,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1834 4),(R Z5547 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,(R Z6784 u31 31),Z2623,Z2623⟩,⟨Z3568,Z7461,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3837,(R Z7739 u31 31),(R u4 Z148 4)⟩,⟨Z1164,(R (R Z5145 u22 22) u86 86),Z1164,Z1164⟩,⟨Z2046,(R Z5781 u106 106),Z2046,Z2046⟩,⟨(R u117 Z2781 117),(R Z7005 u31 31),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4169 u22 22) u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1367 u31 31),Z5283,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2236 u111 111),(R (R Z6165 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2949 57),Z7148,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4382 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,(R (R Z5454 u91 91) u106 106),Z1659,Z1659⟩,⟨Z2455,(R Z6662 u111 111),Z2455,Z2455⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7334 u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z887 u22 22),Z4683,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 Z1900 117),Z5578,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,(R Z6845 u111 111),Z2665,Z2665⟩,⟨Z3594,Z7491,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3878,(R (R Z7779 u31 31) u111 111),(R u68 Z167 68)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R Z5173 u22 22) u86 86),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2073,Z5838,Z2073,Z2073⟩,⟨(R u53 Z2822 53),Z7043,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4194 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1438 96),Z5336,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2268,Z6278,Z2268,Z2268⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7184,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4516 u106 106),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1744,(R Z5478 u91 91),Z1744,Z1744⟩,⟨Z2498,(R Z6722 u31 31),Z2498,Z2498⟩,⟨Z3359,(R Z7368 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5071 u22 22) u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1946,Z5678,Z1946,Z1946⟩,⟨Z2696,(R (R Z6880 u64 64) u128 128),Z2696,Z2696⟩,⟨Z3677,(R (R Z7560 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R (R Z7651 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5097 u22 22) u86 86) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z5722,Z1977,Z1977⟩,⟨(R u53 Z2722 53),(R Z6923 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,(R (R (R Z4130 u22 22) u86 86) u91 91),(R (R Z7817 u64 64) u128 128),Z225⟩,⟨Z1288,(R Z5211 u91 91),Z1288,Z1288⟩,⟨Z2149,Z5970,Z2149,Z2149⟩,⟨(R Z2907 u128 128),Z7076,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u15 Z499 15),Z4289,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1500,Z5386,Z1500,Z1500⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6394,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3086,(R Z7245 u111 111),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z718 15),(R Z4580 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1808,(R Z5532 u106 106),Z1808,Z1808⟩,⟨Z2597,Z6768,Z2597,Z2597⟩,⟨Z3498,Z7439,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R Z7703 u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5129 u22 22) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2022,(R Z5757 u106 106),Z2022,Z2022⟩,⟨(R u117 Z2747 117),(R Z6962 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4153 u22 22) u86 86),(R (R (R Z7850 u64 64) u111 111) u128 128),(R Z328 u79 79)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨Z2207,(R Z6090 u111 111),Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z7129,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4330 u91 91) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1638 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6534 u31 31),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7289 u64 64) u128 128),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4650,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z5553,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z6789,Z2639,Z2639⟩,⟨Z3574,(R Z7471 u111 111),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3854,(R (R Z7753 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1172,(R (R (R Z5151 u22 22) u86 86) u106 106),Z1172,Z1172⟩,⟨Z2058,Z5796,Z2058,Z2058⟩,⟨(R u117 Z2787 117),(R Z7019 u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4173 u22 22) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1403,Z5298,Z1403,Z1403⟩,⟨(R Z2240 u111 111),Z6206,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2953 57),(R Z7155 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4406,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1692 65),(R Z5461 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2463,(R Z6678 u111 111),Z2463,Z2463⟩,⟨Z3317,(R Z7350 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R Z913 u86 86),Z4721,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1909 117),Z5659,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,(R Z6852 u31 31),Z2671,Z2671⟩,⟨Z3620,Z7512,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3882,(R (R Z7788 u31 31) u111 111),(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),(R (R Z5178 u22 22) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2079,Z5844,Z2079,Z2079⟩,⟨(R u117 Z2844 117),(R Z7050 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4212,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5358,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2276,Z6302,Z2276,Z2276⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7192,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u14 Z666 14),Z4529,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1762 u106 106),(R Z5496 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6734,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3413,(R (R Z7387 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5077 u22 22) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1952,Z5694,Z1952,Z1952⟩,⟨Z2700,Z6885,Z2700,Z2700⟩,⟨Z3692,Z7576,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R (R Z7596 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R (R Z5083 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z5702,Z1963,Z1963⟩,⟨Z2706,(R (R Z6900 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z3903 u22 22) u86 86),(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),(R u1 Z181 1)⟩,⟨Z1235,(R (R Z5184 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5853,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2880 u64 64),(R Z7059 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z446 14),Z4228,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1476,Z5368,Z1476,Z1476⟩,⟨(R Z2290 u106 106),Z6322,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),(R Z7199 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4546,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1787,(R Z5504 u91 91),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6742,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3778,(R (R Z7672 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R (R Z5104 u22 22) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1995,Z5736,Z1995,Z1995⟩,⟨(R u53 Z2729 53),Z6935,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4141 u22 22) u86 86),(R (R (R Z7831 u64 64) u111 111) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1305,Z5224,Z1305,Z1305⟩,⟨Z2158,Z6006,Z2158,Z2158⟩,⟨(R u57 Z2914 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4298,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1527 96),Z5401,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2362,Z6442,Z2362,Z2362⟩,⟨Z3094,(R Z7261 u31 31),Z3094,Z3094⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4596,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨Z1818,Z5538,Z1818,Z1818⟩,⟨Z2606,(R Z6776 u111 111),Z2606,Z2606⟩,⟨Z3545,(R Z7450 u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R (R Z7729 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1153 u31 31),(R (R Z5135 u22 22) u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2028 u111 111),(R Z5770 u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2754 53),(R Z6992 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4162 u22 22) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,(R Z5268 u106 106),Z1338,Z1338⟩,⟨Z2217,Z6122,Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z7140 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4346 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1649 96),(R Z5428 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2410 15),(R (R Z6626 u64 64) u128 128),(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3204,(R Z7298 u31 31),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z849 65),Z4660,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z5566,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,(R Z6809 u31 31),Z2649,Z2649⟩,⟨Z3582,Z7479,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3866,(R (R Z7765 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1179,(R (R Z5158 u22 22) u86 86),Z1179,Z1179⟩,⟨Z2065,Z5802,Z2065,Z2065⟩,⟨(R u53 Z2809 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4179 u22 22) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1419 u32 32),(R (R Z5317 u91 91) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2248,Z6226,Z2248,Z2248⟩,⟨(R u121 Z2974 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4476 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1712,(R (R Z5469 u91 91) u106 106),Z1712,Z1712⟩,⟨(R Z2475 u64 64),(R (R Z6698 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3337,(R (R Z7361 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z935,(R (R Z5061 u22 22) u86 86),Z935,Z935⟩,⟨Z1924,(R Z5668 u106 106),Z1924,Z1924⟩,⟨Z2681,(R (R Z6862 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3642,(R (R Z7530 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3726,(R (R Z7602 u31 31) u111 111),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5088 u22 22) u86 86) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,(R Z5711 u106 106),Z1970,Z1970⟩,⟨Z2713,Z6907,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z207 65),(R Z3935 u106 106),Z7806,(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R (R Z5190 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),Z5864,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z7066,Z2892,Z2892⟩⟩,⟨⟨Z464,(R Z4254 u91 91),Z464,Z464⟩,⟨Z1485,(R Z5376 u106 106),Z1485,Z1485⟩,⟨(R Z2294 u106 106),(R Z6338 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3050 u91 91) u127 127),(R Z7206 u31 31),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4565 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1793,Z5523,Z1793,Z1793⟩,⟨Z2560,(R (R Z6747 u64 64) u128 128),Z2560,Z2560⟩,⟨Z3465,(R (R Z7410 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3784,Z7689,Z35⟩,⟨(R u53 Z1041 53),(R (R Z5109 u22 22) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2003,Z5745,Z2003,Z2003⟩,⟨(R u117 Z2737 117),Z6941,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z281,(R (R Z4145 u22 22) u86 86),(R (R Z7839 u64 64) u128 128),Z281⟩,⟨Z1313,Z5249,Z1313,Z1313⟩,⟨Z2162,(R (R Z6026 u64 64) u128 128),Z2162,Z2162⟩,⟨(R u57 Z2921 57),(R (R Z7106 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4305,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5408,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u14 Z2366 14),Z6470,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3101 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4604,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u4 Z1828 4),(R Z5544 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6781,Z2610,Z2610⟩,⟨Z3550,(R (R Z7458 u31 31) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3830,(R Z7736 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R (R Z5141 u22 22) u86 86),Z1158,Z1158⟩,⟨Z2033,(R Z5776 u106 106),Z2033,Z2033⟩,⟨(R u53 Z2759 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4166 u22 22) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1355,(R Z5274 u106 106),Z1355,Z1355⟩,⟨Z2225,Z6146,Z2225,Z2225⟩,⟨Z2946,(R (R (R Z7144 u31 31) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4362 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5450 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6646,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7306 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z873,Z4674,Z873,Z873⟩,⟨(R u68 Z1864 68),Z5572,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2661,(R (R Z6838 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3589,(R (R Z7485 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3875,(R Z7774 u31 31),(R u68 Z164 68)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5162 u22 22) u86 86),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2070,Z5811,Z2070,Z2070⟩,⟨(R u53 Z2819 53),Z7038,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,(R (R Z4183 u22 22) u86 86),Z384,Z384⟩,⟨(R u96 Z1433 96),Z5331,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2264,Z6254,Z2264,Z2264⟩,⟨(R u121 Z2981 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4498,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1734,(R Z5475 u91 91),Z1734,Z1734⟩,⟨Z2491,Z6713,Z2491,Z2491⟩,⟨Z3353,(R Z7365 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z947,(R (R Z5067 u22 22) u86 86),Z947,Z947⟩,⟨Z1939,Z5675,Z1939,Z1939⟩,⟨Z2692,Z6874,Z2692,Z2692⟩,⟨Z3651,(R Z7537 u31 31),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R Z7629 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5093 u22 22) u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,Z5718,Z1974,Z1974⟩,⟨Z2717,(R Z6914 u111 111),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4126 u22 22) u86 86),(R Z7812 u111 111),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),Z5204,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z5958,Z2138,Z2138⟩,⟨Z2901,Z7072,Z2901,Z2901⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4273 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1497 u125 125),(R Z5380 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6358,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R Z3074 u64 64),(R Z7229 u31 31),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4577 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1802,Z5528,Z1802,Z1802⟩,⟨Z2583,Z6760,Z2583,Z2583⟩,⟨Z3493,(R Z7431 u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3792,(R Z7697 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5113 u22 22) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R Z5754 u106 106),Z2010,Z2010⟩,⟨(R u117 Z2742 117),Z6946,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z310,(R (R (R Z4150 u22 22) u86 86) u106 106),(R (R Z7845 u64 64) u128 128),Z310⟩,⟨Z1326,Z5254,Z1326,Z1326⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7125 u111 111),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4322 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1634 96),Z5413,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u109 Z2377 109),(R Z6498 u31 31),(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3158,(R Z7284 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u96 Z804 96),Z4612,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1836 4),(R Z5548 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z6785,Z2634,Z2634⟩,⟨Z3569,(R Z7465 u111 111),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3839,(R (R (R Z7740 u31 31) u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1165,(R (R Z5146 u22 22) u86 86),Z1165,Z1165⟩,⟨Z2047,(R Z5783 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2782 117),(R (R Z7006 u31 31) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4170 u22 22) u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1394,Z5292,Z1394,Z1394⟩,⟨(R Z2237 u111 111),(R (R Z6166 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2950 57),(R Z7149 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z595,Z4399,Z595,Z595⟩,⟨(R u1 Z1663 1),(R Z5455 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2458,Z6666,Z2458,Z2458⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7340 u111 111),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,Z4697,Z894,Z894⟩,⟨(R u117 Z1903 117),Z5579,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,(R (R Z6847 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3595,(R Z7492 u31 31),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3879,(R (R (R Z7781 u31 31) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 Z1213 96),(R (R Z5174 u22 22) u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2076,Z5839,Z2076,Z2076⟩,⟨(R u117 Z2833 117),(R Z7044 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4196 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1439 96),Z5338,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2273,(R (R Z6290 u64 64) u128 128),Z2273,Z2273⟩,⟨(R u57 Z3001 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4517,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1750,(R Z5479 u91 91),Z1750,Z1750⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3373,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z966,(R (R (R Z5073 u22 22) u86 86) u91 91),Z966,Z966⟩,⟨Z1948,Z5687,Z1948,Z1948⟩,⟨Z2697,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2697,Z2697⟩,⟨Z3684,(R (R Z7563 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R Z7652 u31 31),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5098 u22 22) u86 86) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1982,Z5723,Z1982,Z1982⟩,⟨(R u53 Z2724 53),Z6928,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,(R (R (R Z4132 u22 22) u86 86) u91 91),(R (R Z7822 u64 64) u128 128),Z228⟩,⟨Z1290,(R (R Z5212 u91 91) u106 106),Z1290,Z1290⟩,⟨Z2150,Z5974,Z2150,Z2150⟩,⟨Z2908,Z7078,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z512 15),Z4290,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u14 Z1506 14),Z5388,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2348,(R (R Z6398 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3087,(R (R Z7247 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z720 15),(R Z4581 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1813,Z5533,Z1813,Z1813⟩,⟨Z2598,Z6769,Z2598,Z2598⟩,⟨Z3503,(R Z7441 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3800,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z5131 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2024 u111 111),(R Z5758 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2748 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4154 u22 22) u86 86),(R (R Z7851 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1334,Z5261,Z1334,Z1334⟩,⟨Z2210,(R (R Z6098 u64 64) u128 128),Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z7133,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4332 u91 91) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1640 96),(R Z5422 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2406,Z6554,Z2406,Z2406⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7291 u64 64) u111 111) u128 128),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4651,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),Z5554,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2645,(R Z6790 u111 111),Z2645,Z2645⟩,⟨Z3575,Z7472,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3858,(R (R Z7758 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1175,(R (R (R Z5152 u22 22) u86 86) u106 106),Z1175,Z1175⟩,⟨Z2059,Z5797,Z2059,Z2059⟩,⟨(R Z2805 u86 86),(R (R Z7021 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4174 u22 22) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨(R Z2241 u111 111),Z6210,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z7157 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4414,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u65 Z1694 65),(R Z5462 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2465,Z6682,Z2465,Z2465⟩,⟨Z3325,(R (R Z7352 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z914,Z4722,Z914,Z914⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5660,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2677,(R (R Z6853 u31 31) u111 111),Z2677,Z2677⟩,⟨Z3633,(R Z7513 u31 31),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3883,(R Z7789 u31 31),(R u68 Z172 68)⟩,⟨Z1218,(R (R Z5179 u22 22) u86 86),Z1218,Z1218⟩,⟨Z2080,Z5845,Z2080,Z2080⟩,⟨(R u117 Z2845 117),(R (R Z7052 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4213 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5359,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2278,Z6306,Z2278,Z2278⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z7193 u31 31),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u14 Z667 14),Z4541,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1763 u106 106),(R Z5497 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6737,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3417,Z7388,Z3417,Z3417⟩⟩,⟨⟨Z970,(R (R (R Z5078 u22 22) u86 86) u106 106),Z970,Z970⟩,⟨Z1954,Z5695,Z1954,Z1954⟩,⟨Z2701,Z6886,Z2701,Z2701⟩,⟨Z3696,(R Z7579 u31 31),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R Z7597 u31 31),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R (R Z5084 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,Z5705,Z1964,Z1964⟩,⟨Z2707,Z6902,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z182 1),(R Z3914 u91 91),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u57 Z1239 57),(R (R Z5185 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),Z5855,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2881 u64 64),Z7060,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z452 14),Z4235,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1479,Z5369,Z1479,Z1479⟩,⟨(R Z2291 u106 106),Z6326,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),(R (R Z7201 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4548,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1789,(R Z5506 u91 91),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6744,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R (R Z7397 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3780,(R (R Z7684 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1018,(R (R (R Z5105 u22 22) u86 86) u106 106),Z1018,Z1018⟩,⟨Z1998,Z5739,Z1998,Z1998⟩,⟨(R u53 Z2732 53),Z6936,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4142 u22 22) u86 86),(R Z7834 u111 111),(R Z277 u86 86)⟩,⟨Z1310,Z5230,Z1310,Z1310⟩,⟨Z2159,Z6014,Z2159,Z2159⟩,⟨(R u57 Z2917 57),Z7096,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4299,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1530 96),Z5403,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2363 14),(R (R Z6446 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3098,(R (R Z7262 u31 31) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z758,Z4597,Z758,Z758⟩,⟨(R u4 Z1822 4),Z5539,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6777,Z2607,Z2607⟩,⟨Z3546,(R (R Z7452 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1155 u31 31),(R (R Z5136 u22 22) u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2029 u111 111),(R Z5772 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2755 53),Z6994,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4163 u22 22) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,(R Z5270 u106 106),Z1339,Z1339⟩,⟨Z2219,Z6126,Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R Z7141 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4350 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1653 96),(R Z5443 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6630,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7302,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4665,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),Z5567,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z6823,Z2658,Z2658⟩,⟨Z3583,(R Z7480 u111 111),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3868,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨Z1180,(R (R Z5159 u22 22) u86 86),Z1180,Z1180⟩,⟨Z2066,Z5803,Z2066,Z2066⟩,⟨(R u53 Z2810 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4180 u22 22) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1420 u32 32),(R Z5323 u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,(R (R Z6230 u64 64) u128 128),Z2254,Z2254⟩,⟨(R u121 Z2976 121),(R Z7167 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z656 14),Z4480,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1718,(R (R Z5470 u91 91) u106 106),Z1718,Z1718⟩,⟨(R Z2477 u64 64),(R Z6702 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3341,(R Z7362 u31 31),Z3341,Z3341⟩⟩,⟨⟨Z938,(R (R (R Z5063 u22 22) u86 86) u106 106),Z938,Z938⟩,⟨Z1931,(R Z5669 u106 106),Z1931,Z1931⟩,⟨Z2683,(R (R Z6868 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3644,(R Z7531 u31 31),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3727,(R Z7603 u31 31),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5090 u22 22) u86 86) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R Z5713 u106 106),Z1971,Z1971⟩,⟨Z2714,(R Z6908 u31 31),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4122 u22 22) u86 86),(R (R Z7807 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R Z5193 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,(R (R Z7067 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R Z487 u78 78),Z4258,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1487,(R Z5377 u106 106),Z1487,Z1487⟩,⟨(R u109 Z2328 109),Z6342,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,(R Z7218 u31 31),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z707 15),(R Z4566 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1796,Z5525,Z1796,Z1796⟩,⟨Z2576,Z6749,Z2576,Z2576⟩,⟨Z3467,(R Z7414 u31 31),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3786,Z7692,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5110 u22 22) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2004,Z5747,Z2004,Z2004⟩,⟨(R u117 Z2738 117),Z6942,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4146 u22 22) u86 86),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u15 Z290 15)⟩,⟨Z1315,Z5251,Z1315,Z1315⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R (R Z7117 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4306,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1581 96),Z5409,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u14 Z2367 14),Z6474,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3102,(R Z7275 u111 111),Z3102,Z3102⟩⟩,⟨⟨(R u14 Z771 14),Z4605,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u4 Z1831 4),(R Z5545 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6782,Z2611,Z2611⟩,⟨Z3563,(R Z7459 u31 31),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R Z7737 u31 31),(R u4 Z145 4)⟩,⟨Z1161,(R (R Z5142 u22 22) u86 86),Z1161,Z1161⟩,⟨Z2038,(R Z5779 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2761 53),(R Z7002 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4167 u22 22) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1363 u31 31),(R Z5275 u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2230,Z6154,Z2230,Z2230⟩,⟨(R u57 Z2947 57),Z7145,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4363 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5451 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6650 u64 64) u128 128),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3209 u125 125),(R Z7323 u31 31),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z879,Z4678,Z879,Z879⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,⟨Z2662,(R Z6839 u31 31),Z2662,Z2662⟩,⟨Z3591,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3876,(R (R (R Z7775 u31 31) u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5163 u22 22) u86 86),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2071,Z5812,Z2071,Z2071⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7040,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4184 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1435,Z5333,Z1435,Z1435⟩,⟨Z2266,(R Z6258 u31 31),Z2266,Z2266⟩,⟨(R Z2998 u106 106),Z7173,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z660 14),Z4501,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1735,(R Z5476 u91 91),Z1735,Z1735⟩,⟨Z2493,Z6716,Z2493,Z2493⟩,⟨Z3355,(R Z7366 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z950,(R (R Z5069 u22 22) u86 86),Z950,Z950⟩,⟨Z1942,Z5676,Z1942,Z1942⟩,⟨Z2693,(R (R Z6877 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3671,(R (R (R Z7538 u31 31) u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,Z7641,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5095 u22 22) u86 86) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨Z2718,(R (R Z6916 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4128 u22 22) u86 86),(R (R Z7814 u64 64) u128 128),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),Z5206,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2140,Z5962,Z2140,Z2140⟩,⟨Z2904,(R Z7073 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4274 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1498 u125 125),Z5383,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6362,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R Z3075 u64 64),(R (R Z7237 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4578 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1803,Z5529,Z1803,Z1803⟩,⟨Z2584,(R (R Z6763 u64 64) u128 128),Z2584,Z2584⟩,⟨Z3495,(R (R Z7433 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3795,(R Z7701 u31 31),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5127 u22 22) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2013,(R Z5755 u106 106),Z2013,Z2013⟩,⟨(R u117 Z2744 117),(R Z6950 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z317,(R (R (R Z4151 u22 22) u86 86) u106 106),(R (R (R Z7847 u64 64) u111 111) u128 128),Z317⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨(R u121 Z2930 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4323 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1635 96),Z5415,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u109 Z2382 109),Z6514,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4613,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),(R Z5549 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z6787,Z2635,Z2635⟩,⟨Z3570,Z7466,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3840,Z7743,(R u4 Z150 4)⟩,⟨Z1166,(R (R (R Z5148 u22 22) u86 86) u106 106),Z1166,Z1166⟩,⟨Z2052,(R Z5784 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2784 117),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4171 u22 22) u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1396,Z5293,Z1396,Z1396⟩,⟨(R Z2238 u111 111),Z6174,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2951 57),Z7150,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z599,Z4402,Z599,Z599⟩,⟨(R u1 Z1668 1),(R Z5457 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2459,(R (R Z6670 u64 64) u128 128),Z2459,Z2459⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7342 u64 64) u128 128),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z899,Z4699,Z899,Z899⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5582,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2667,(R Z6848 u31 31),Z2667,Z2667⟩,⟨Z3596,(R (R Z7500 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3880,(R (R Z7784 u31 31) u111 111),(R u68 Z169 68)⟩,⟨Z1215,(R (R Z5175 u22 22) u86 86),Z1215,Z1215⟩,⟨Z2077,Z5841,Z2077,Z2077⟩,⟨(R u117 Z2835 117),Z7046,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1444 u91 91),(R Z5353 u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2274,Z6294,Z2274,Z2274⟩,⟨(R u57 Z3002 57),Z7188,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4520,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1760 u106 106),(R Z5490 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u111 111),Z6732,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3375,(R Z7380 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5074 u22 22) u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1949,Z5691,Z1949,Z1949⟩,⟨Z2698,(R (R Z6883 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3686,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7657 u31 31) u111 111),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5099 u22 22) u86 86) u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,Z5733,Z1984,Z1984⟩,⟨(R u53 Z2725 53),(R Z6929 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u14 Z237 14),(R (R Z4133 u22 22) u86 86),(R Z7824 u111 111),(R u14 Z237 14)⟩,⟨Z1299,(R Z5213 u91 91),Z1299,Z1299⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R Z2909 u128 128),(R Z7079 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z517,Z4291,Z517,Z517⟩,⟨Z1507,Z5397,Z1507,Z1507⟩,⟨Z2359,Z6418,Z2359,Z2359⟩,⟨Z3088,(R Z7248 u31 31),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z723 15),(R Z4582 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1814,Z5535,Z1814,Z1814⟩,⟨Z2599,(R Z6770 u31 31),Z2599,Z2599⟩,⟨Z3517,(R (R Z7443 u64 64) u128 128),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R (R Z7711 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R Z5132 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2025 u111 111),(R Z5759 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2751 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4155 u22 22) u86 86),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z332 u79 79)⟩,⟨Z1335,Z5264,Z1335,Z1335⟩,⟨Z2212,Z6106,Z2212,Z2212⟩,⟨(R u121 Z2936 121),(R Z7134 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4333 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1643 96),(R Z5424 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u63 Z2407 63),(R (R Z6566 u64 64) u128 128),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R Z3183 u61 61),(R (R Z7292 u64 64) u128 128),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u65 Z840 65),Z4652,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),Z5555,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,(R (R Z6792 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3577,(R (R Z7473 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3859,(R Z7760 u111 111),(R u4 Z157 4)⟩,⟨Z1176,(R (R (R Z5153 u22 22) u86 86) u106 106),Z1176,Z1176⟩,⟨Z2061,Z5798,Z2061,Z2061⟩,⟨Z2806,(R Z7024 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4175 u22 22) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1409,Z5305,Z1409,Z1409⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨(R u57 Z2955 57),(R Z7160 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4472,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5466 u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2467,(R (R Z6685 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3327,(R Z7353 u31 31),Z3327,Z3327⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z5057 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1913 117),Z5661,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2678,(R Z6854 u31 31),Z2678,Z2678⟩,⟨Z3635,Z7514,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3884,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R (R Z5180 u22 22) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2081,Z5847,Z2081,Z2081⟩,⟨(R u117 Z2848 117),Z7053,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4214 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5361,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2285,Z6310,Z2285,Z2285⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7194,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u14 Z668 14),Z4543,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R Z1764 u106 106),(R Z5500 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2506 u128 128),Z6738,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3420,(R (R Z7391 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5079 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1959,Z5698,Z1959,Z1959⟩,⟨Z2703,Z6888,Z2703,Z2703⟩,⟨Z3707,Z7586,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32410 ok32410)
