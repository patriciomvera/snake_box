import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s24980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1106004) (lf 90117) (lf 90117)) (node (lf 12416524453) (lf 9371873829932193398836) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 103364159832086) (lf 15638012103) (lf 15638012103)) (lf 8389501005)) (node (node (lf 1812045835) (lf 1026932874152804428) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 1022401787203895308) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 103365904662576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13872496543863466164312)) (node (node (lf 46732801122323) (lf 102266258800686) (lf 46732801122323) (lf 46732801122323)) (node (lf 104465954029718) (lf 1022431475628900388) (lf 104465954029718) (lf 104465954029718)) (lf 14832722075) (lf 3227927)) (node (node (lf 10551960982613441822734) (lf 139654889193596) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 8523341883) (lf 6493947546356924235790) (lf 8523341883) (lf 8523341883)) (lf 59930430971941) (lf 3408225))) (node (node (node (lf 1597575) (lf 17046757502) (lf 1597575) (lf 1597575)) (node (lf 12550758563) (lf 9298086856935755857978) (lf 12550758563) (lf 12550758563)) (node (lf 1695947) (lf 122056126218266) (lf 1695947) (lf 1695947)) (lf 16040911023)) (node (node (lf 81000834017446539126980612) (lf 1117005966346223694) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482931) (lf 1022413881966198798) (lf 1482931) (lf 1482931)) (node (lf 123709085556937) (lf 8117540271112959230008) (lf 123709085556937) (lf 123709085556937)) (lf 14020088513050675347516)) (node (node (lf 1253401) (lf 126455917625396) (lf 1253401) (lf 1253401)) (node (lf 136901614280873) (lf 1022435875017654328) (lf 136901614280873) (lf 136901614280873)) (lf 1826911) (lf 3457325)) (node (node (lf 11476967587) (lf 9150512896649229615148) (lf 11476967587) (lf 11476967587)) (node (lf 11806195463340117327904) (lf 8191147080333092323342) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 108203214782563847118798918) (lf 3285391))) (node (node (node (lf 1613957) (lf 95666437783598) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 1135019264605585484) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 8117504229121800667168) (lf 121510062301387) (lf 121510062301387)) (lf 974931)) (node (node (lf 1187857) (lf 1117015861816655968) (lf 1187857) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 1022420479572934678) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 8191237178713918963774) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 115457101795695841518534718)) (node (node (lf 12416393365) (lf 125358016593996) (lf 12416393365) (lf 12416393365)) (node (lf 855787295844221098) (lf 15235317828) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690018337) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 7527109347266800336942) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 122055320911886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500738633) (lf 3473789))) (node (node (node (lf 1187975) (lf 1116991672560844852) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 9298167932724164952142) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104501263) (lf 8191201135623248773156) (lf 52232104501263) (lf 52232104501263)) (lf 8389566517)) (node (node (lf 11879456909) (lf 1135043454599921784) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 1022408385615937568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 120960775323736) (lf 66526426865689) (lf 66526426865689)) (lf 3293449)) (node (node (lf 6375612439) (lf 16912449620) (lf 6375612439) (lf 6375612439)) (node (lf 139100906021045) (lf 90169349013516) (lf 139100906021045) (lf 139100906021045)) (lf 123709890961569) (lf 3408207)) (node (node (lf 8486285992611741450374) (lf 1135002771931168814) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503843527) (lf 122055723565076) (lf 15503843527) (lf 15503843527)) (lf 909411) (lf 12080021509)))) (node (node (node (node (lf 155659) (lf 15301927012) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 9298167918430513791028) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 122055857782806) (lf 14564335817) (lf 14564335817)) (lf 8523735143)) (node (node (lf 10403029131) (lf 1117004865827602439) (lf 10403029131) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 1022413881831981068) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092016033906830) (lf 114361021104176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641238713)) (node (node (lf 83418980840614172431630340) (lf 123156980039726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 1022413883576811558) (lf 3825639449) (lf 3825639449)) (lf 14765605018) (lf 3359007)) (node (node (lf 6509830169) (lf 9371729710346070769708) (lf 6509830169) (lf 6509830169)) (node (lf 140200551866543) (lf 6493974567954688507918) (lf 140200551866543) (lf 140200551866543)) (lf 107598678076771388835266596) (lf 3391845))) (node (node (node (lf 1335443) (lf 918828890909671468) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9298167921729048674362) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8191147090228696973344) (lf 1679437) (lf 1679437)) (lf 16040927441)) (node (node (lf 774698310208405636) (lf 125353251864660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1532083) (lf 1044959917650018318) (lf 1532083) (lf 1532083)) (node (lf 14027432081) (lf 127555697705016) (lf 14027432081) (lf 14027432081)) (lf 14020088509751603462204)) (node (node (lf 5972893719) (lf 112162668904506) (lf 5972893719) (lf 5972893719)) (node (lf 33539064487979) (lf 1022421581634715708) (lf 33539064487979) (lf 33539064487979)) (lf 8523604047) (lf 3375413)) (node (node (lf 1351717) (lf 1144008871808499756) (lf 1351717) (lf 1351717)) (node (lf 1441185969377509408) (lf 103363622961166) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 131407277777095) (lf 3375481))) (node (node (node (lf 319495) (lf 1035923580733145134) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 9298167931624653324364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 8191327234213792120864) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586)) (node (node (lf 5435957263) (lf 1144037459715145824) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 15234940950) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054487) (lf 118760007204926) (lf 14967054487) (lf 14967054487)) (lf 140203706269886)) (node (node (lf 14564139161) (lf 139651667968076) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 1044959922079203408) (lf 1548349) (lf 1548349)) (lf 53332287299617) (lf 3547567)) (node (node (lf 56628003282983) (lf 9371783754641110941742) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 90169885884436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196222757233557544) (lf 3383707))) (node (node (node (lf 1187973) (lf 1144013270459334708) (lf 1187973) (lf 1187973)) (node (lf 97318524477583) (lf 9372081009808703979598) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 108862657576996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16980582645)) (node (node (lf 14027202705) (lf 98967589650476) (lf 14027202705) (lf 14027202705)) (node (lf 12819308723) (lf 1022424878290599968) (lf 12819308723) (lf 12819308723)) (lf 12691900403601361141784) (lf 3244301)) (node (node (lf 1812127759) (lf 136354475212896) (lf 1812127759) (lf 1812127759)) (node (lf 1135011022429913260) (lf 103363488743436) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1013431976714764448) (lf 3244369)) (node (node (lf 3825541159) (lf 8486529190285791756334) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 6789095455934860443670) (lf 5436416071) (lf 5436416071)) (lf 614443) (lf 12482723845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644087928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959808043) (lf 7600977394952135344186) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 87971265249306) (lf 5302231115) (lf 5302231115)) (lf 8523735087)) (node (node (lf 11476787339) (lf 1135019265344110668) (lf 11476787339) (lf 11476787339)) (node (lf 11879702673) (lf 1022431474018287628) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412305) (lf 127555160834096) (lf 53331750412305) (lf 53331750412305)) (lf 136905574121656)) (node (node (lf 810731505810817156) (lf 138550143057966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8120639529) (lf 1022418282294476848) (lf 8120639529) (lf 8120639529)) (lf 68725987057749) (lf 3260709)) (node (node (lf 15033704600) (lf 8264979109117012951084) (lf 15033704600) (lf 15033704600)) (node (lf 4228358177) (lf 7674566188674247294990) (lf 4228358177) (lf 4228358177)) (lf 134705543946405) (lf 3359079))) (node (node (node (lf 1089541) (lf 1116987274514333740) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 9372080998813587701818) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 103364830920736) (lf 51132727140421) (lf 51132727140421)) (lf 15973810384)) (node (node (lf 1171471) (lf 138546787287045) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 1022418280415428628) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 104466221613116) (lf 5704933443) (lf 5704933443)) (lf 139104597278908)) (node (node (lf 3825475609) (lf 125356808634426) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 1022439173821022268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15101321423) (lf 3277113)) (node (node (lf 88255274414891845003001860) (lf 9371954890327439704108) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277955) (lf 107761669537806) (lf 13356277955) (lf 13356277955)) (lf 1071984270166999238) (lf 3473785))) (node (node (node (lf 1368199) (lf 1144009971924451374) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 9298194953222417596492) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 120957017227296) (lf 936861435992506508) (lf 936861435992506508)) (lf 16376414386)) (node (node (lf 3288604689) (lf 1117018059967332359) (lf 3288604689) (lf 3288604689)) (node (lf 134702859493557) (lf 1022413882771505178) (lf 134702859493557) (lf 134702859493557)) (node (lf 14899937430) (lf 118760409858116) (lf 14899937430) (lf 14899937430)) (lf 3416479)) (node (node (lf 12550627467) (lf 126457662455886) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1044959922884509788) (lf 33539064504365) (lf 33539064504365)) (lf 12986944728738332016672) (lf 3342661)) (node (node (lf 10847144904496058220550) (lf 8486421103894734667822) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 7969822183543728963604) (lf 1630279) (lf 1630279)) (lf 15638257865) (lf 3506559))) (node (node (node (lf 1253521) (lf 1026922978548154426) (lf 1253521) (lf 1253521)) (node (lf 105015105904783) (lf 8486529217773582450784) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945543) (lf 96768163708966) (lf 122609573945543) (lf 122609573945543)) (lf 16980549813)) (node (node (lf 1812127763) (lf 11543412780) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 1022438072430329888) (lf 12416508055) (lf 12416508055)) (lf 16711950553) (lf 3178773)) (node (node (lf 6375563279) (lf 136354743648356) (lf 6375563279) (lf 6375563279)) (node (lf 1564735) (lf 5682272792713718054926) (lf 1564735) (lf 1564735)) (lf 1859683) (lf 3490133)) (node (node (lf 7046766629) (lf 9372062977818008420398) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 6789122477532624715798) (lf 5973286981) (lf 5973286981)) (lf 1958059) (lf 13691297868)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (node (lf 12550774955) (lf 9150503897146556252218) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 101165404979226) (lf 13758980291) (lf 13758980291)) (lf 1958095)) (node (node (lf 7453250302387237781643) (lf 1008919575154917454) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 15234859020) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 104465953177656) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1040507)) (node (node (lf 1252013892092182534) (lf 113261777895476) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416622745) (lf 1044959919931719728) (lf 12416622745) (lf 12416622745)) (lf 16980386013) (lf 3326247)) (node (node (lf 2617548835) (lf 9298077842039919706156) (lf 2617548835) (lf 2617548835)) (node (lf 4094107697) (lf 90169483231246) (lf 4094107697) (lf 4094107697)) (lf 1099004218327990436) (lf 3309929))) (node (node (node (lf 565253) (lf 810743599364210734) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 9150512914241415659596) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132458639373) (lf 7674728328156437577760) (lf 51132458639373) (lf 51132458639373)) (lf 15570960560)) (node (node (lf 927820697673220230) (lf 139646903238740) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538930286613) (lf 15234924564) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076869) (lf 118759872987196) (lf 51133264076869) (lf 51133264076869)) (lf 14093884496544902529118)) (node (node (lf 10805780631) (lf 139650460008506) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 1022431477373730878) (lf 105016045559963) (lf 105016045559963)) (lf 17114587343) (lf 3473723)) (node (node (lf 125906229436579) (lf 9372062976718496792620) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042021443) (lf 114358739402766) (lf 55531042021443) (lf 55531042021443)) (lf 66527500755045) (lf 3375485))) (node (node (node (lf 598041) (lf 98961684070407) (lf 598041) (lf 598041)) (node (lf 34637770711055) (lf 1135020364117213262) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 8191147092427720228900) (lf 1695823) (lf 1695823)) (lf 8121131093)) (node (node (lf 10805715087) (lf 1117019160351539302) (lf 10805715087) (lf 10805715087)) (node (lf 134702859460757) (lf 1022439171539320858) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777753) (lf 118761215164496) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 4228128795) (lf 15033172052) (lf 4228128795) (lf 4228128795)) (node (lf 8389107765) (lf 78074720927756) (lf 8389107765) (lf 8389107765)) (lf 123710025179345) (lf 3342663)) (node (node (lf 15503532199) (lf 8265069182209072152622) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106405347334) (lf 103364025614356) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16712016041) (lf 11543814188))) (node (node (node (lf 1646745) (lf 1144016568994218042) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 9372081023002843512934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967695) (lf 104464745218086) (lf 131405666967695) (lf 131405666967695)) (lf 8121147495)) (node (node (lf 10403111059) (lf 136350985551916) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 1022418281489170468) (lf 12819161239) (lf 12819161239)) (lf 136904298930377) (lf 3293461)) (node (node (lf 6375858199) (lf 138553901154406) (lf 6375858199) (lf 6375858199)) (node (lf 516143) (lf 7010438366023221690382) (lf 516143) (lf 516143)) (lf 1892579) (lf 3277145)) (node (node (lf 11879653543) (lf 8265060178308352278580) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 91269531746326) (lf 7047159881) (lf 7047159881)) (lf 130857051963562) (lf 13825531982))))) (node (node (node (node (node (lf 90119) (lf 15033475168) (lf 90119) (lf 90119)) (node (lf 15637749925) (lf 1144013269855010868) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 104463671476246) (lf 14027399365) (lf 14027399365)) (lf 8389500973)) (node (node (lf 1812062219) (lf 1035940073407561804) (lf 1812062219) (lf 1812062219)) (node (lf 3288719405) (lf 1022405085738827788) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 104465416306736) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 13872496543863466164280)) (node (node (lf 46732801155093) (lf 112161863598126) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465551376534) (lf 1022438072698765348) (lf 104465551376534) (lf 104465551376534)) (lf 14966939803) (lf 3277079)) (node (node (lf 1318945) (lf 783720898799976492) (lf 1318945) (lf 1318945)) (node (lf 8523341871) (lf 6789095451536813932558) (lf 8523341871) (lf 8523341871)) (lf 57731139018789) (lf 3490145))) (node (node (node (lf 1204363) (lf 783720902088310828) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 1144016568389894202) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197963) (lf 6936714450018637217824) (lf 13893197963) (lf 13893197963)) (lf 17114718415)) (node (node (lf 9887797121270329483268) (lf 1144027564110495822) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550840499) (lf 1022420479036063758) (lf 12550840499) (lf 12550840499)) (node (lf 14027432137) (lf 118759604551736) (lf 14027432137) (lf 14027432137)) (lf 14020088513050675216444)) (node (node (lf 1677910037) (lf 136351522422836) (lf 1677910037) (lf 1677910037)) (node (lf 136901614280857) (lf 1022438074040942648) (lf 136901614280857) (lf 136901614280857)) (lf 69825498701903) (lf 3359023)) (node (node (lf 12013838499) (lf 9298086849239174463532) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969646010416) (lf 96766553096206) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 108203214782563847118798886) (lf 3482023))) (node (node (node (lf 1105927) (lf 1008901982968873006) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 1144026463994544204) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 8191291205416773091360) (lf 114912724082829) (lf 114912724082829)) (lf 974899)) (node (node (lf 1140973581) (lf 1117015861950873696) (lf 1140973581) (lf 1140973581)) (node (lf 93091568025196665124454420) (lf 1022425977131155478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632852) (lf 107764890763326) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114710238)) (node (node (lf 14563877013) (lf 126457528238156) (lf 14563877013) (lf 14563877013)) (node (lf 855787295844221082) (lf 1044959921408114758) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332555800657) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 8412553062806469427246) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 127552879132686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500738601) (lf 3506557))) (node (node (node (lf 1253511) (lf 1116991671687872519) (lf 1253511) (lf 1253511)) (node (lf 105015240155307) (lf 9298194954321929224270) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465414) (lf 103365099356196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852564565)) (node (node (lf 14026940557) (lf 1144052852743716988) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1022413883174158368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769417) (lf 122060286967896) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 4228128783) (lf 17046683732) (lf 4228128783) (lf 4228128783)) (node (lf 139100906021037) (lf 8191147079233580695564) (lf 139100906021037) (lf 139100906021037)) (lf 123709890896033) (lf 3457359)) (node (node (lf 1384489) (lf 1144009971320127534) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 127553281785876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909387) (lf 12080685108)))) (node (node (node (node (lf 286731) (lf 15436128358) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 9371954894725486215220) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 6493974574551758274586) (lf 15638077641) (lf 15638077641)) (lf 7449927759)) (node (node (lf 11476770955) (lf 1135019264605519877) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526761) (lf 1022420478901846028) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 118759067680816) (lf 1712209) (lf 1712209)) (lf 136905641107641)) (node (node (lf 10182981059645284720644) (lf 125356003328046) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639541) (lf 1022418281623388198) (lf 8120639541) (lf 8120639541)) (lf 14899822746) (lf 3490079)) (node (node (lf 6509830161) (lf 6862999537914772619308) (lf 6509830161) (lf 6509830161)) (node (lf 17114325167) (lf 6789122473134578204686) (lf 17114325167) (lf 17114325167)) (lf 134705812644037) (lf 3424613))) (node (node (node (lf 1597587) (lf 94566926155820) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 9371954898024021098554) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921925) (lf 96767761055776) (lf 44535388921925) (lf 44535388921925)) (lf 16040927409)) (node (node (lf 918813498284261508) (lf 126452763508820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466531) (lf 15234875406) (lf 1466531) (lf 1466531)) (node (lf 15101206729) (lf 7231979464182001549372) (lf 15101206729) (lf 15101206729)) (lf 139104664395965)) (node (node (lf 2214797333) (lf 113262180548666) (lf 2214797333) (lf 2214797333)) (node (lf 33539064422427) (lf 1022424880169648188) (lf 33539064422427) (lf 33539064422427)) (lf 1843423) (lf 3391797)) (node (node (lf 55528894308389) (lf 8412724198492798189612) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 8191210130727875624974) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 3408249))) (node (node (node (lf 581639) (lf 1116988374025961518) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 9371954907919625748556) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301325) (lf 8560262115688654241824) (lf 121510062301325) (lf 121510062301325)) (lf 2007267)) (node (node (lf 2214731789) (lf 1035953267547095140) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995749) (lf 1022405086678351898) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564253847) (lf 120959030493246) (lf 14564253847) (lf 14564253847)) (lf 3162371)) (node (node (lf 1269787) (lf 13825114190) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 15235416144) (lf 4094124085) (lf 4094124085)) (lf 12986944728738600517712) (lf 3195205)) (node (node (lf 56628003266595) (lf 918829987132964910) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026930679425286276) (lf 96766955749396) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257893) (lf 3408255))) (node (node (node (lf 1253509) (lf 918836587491065914) (lf 1253509) (lf 1253509)) (node (lf 131403519221927) (lf 1144037459110920276) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 118758262374436) (lf 114912858300615) (lf 114912858300615)) (lf 16712114405)) (node (node (lf 1543675923) (lf 102266124582956) (lf 1543675923) (lf 1543675923)) (node (lf 12416606359) (lf 1022425977802244128) (lf 12416606359) (lf 12416606359)) (lf 12691900407449987383320) (lf 3260685)) (node (node (lf 4228079639) (lf 138553498501216) (lf 4228079639) (lf 4228079639)) (node (lf 138551150198964) (lf 118756651761676) (lf 138551150198964) (lf 138551150198964)) (lf 1013431976714698912) (lf 3260753)) (node (node (lf 7046766631) (lf 9371972905825460846638) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 7010456384819777716246) (lf 5973286983) (lf 5973286983)) (lf 109412288176133264657432618) (lf 12483338298)))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 918836584202731578) (lf 3959775243) (lf 3959775243)) (node (lf 5167996995) (lf 6936714446720102334490) (lf 5167996995) (lf 5167996995)) (lf 7449731119)) (node (node (lf 13624270987) (lf 1144026464464650316) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 1022438071088152588) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 7231970454783723536440) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 136905573990584)) (node (node (lf 98966046916740) (lf 139649654702126) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639513) (lf 1022420481317765168) (lf 8120639513) (lf 8120639513)) (lf 68725987057741) (lf 3309861)) (node (node (lf 15033704592) (lf 9371783753541599313964) (lf 15033704592) (lf 15033704592)) (node (lf 4228325425) (lf 8191075022739054264334) (lf 4228325425) (lf 4228325425)) (lf 1099005867797004484) (lf 3424615))) (node (node (node (lf 106501) (lf 1135001673023848492) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 927853679062138956) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 7305766425083811184672) (lf 44535388872717) (lf 44535388872717)) (lf 15973810352)) (node (node (lf 3154255887) (lf 138547391594580) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 1022420479438716948) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 107764756545596) (lf 5704933395) (lf 5704933395)) (lf 16980345020)) (node (node (lf 5972959257) (lf 126456320278586) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 1044959920737026108) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 17114603743) (lf 3359035)) (node (node (lf 88255274414894044026257412) (lf 9371972904725949218860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624713411) (lf 7674737325460087685134) (lf 13624713411) (lf 13624713411)) (lf 1071984270166999206) (lf 3506553))) (node (node (node (lf 1630343) (lf 837768495663366196) (lf 1630343) (lf 1630343)) (node (lf 34637904994343) (lf 9371981929517390020684) (lf 34637904994343) (lf 34637904994343)) (node (lf 990906280989769868) (lf 122056528871456) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007157)) (node (node (lf 5436088337) (lf 1135032459349426276) (lf 5436088337) (lf 5436088337)) (node (lf 101716973625493) (lf 1022420479841370138) (lf 101716973625493) (lf 101716973625493)) (node (lf 14497136790) (lf 120959433146436) (lf 14497136790) (lf 14497136790)) (lf 3514795)) (node (node (lf 102264984453258) (lf 136353267253326) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860085) (lf 15235514460) (lf 68723570860085) (lf 68723570860085)) (lf 123710025212121) (lf 3162439)) (node (node (lf 10847144907794660253702) (lf 9150503890549486485550) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027628456416746422278) (lf 8117396136133673811988) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15638257833) (lf 3539327))) (node (node (node (lf 1384593) (lf 1116994971095728186) (lf 1384593) (lf 1384593)) (node (lf 105015105872015) (lf 9298185957018279116896) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 101166210285606) (lf 131405666967751) (lf 131405666967751)) (lf 16443547829)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (node (lf 12819259559) (lf 1044959918857977888) (lf 12819259559) (lf 12819259559)) (lf 15101272217) (lf 3195157)) (node (node (lf 6375858203) (lf 138553766936676) (lf 6375858203) (lf 6375858203)) (node (lf 4228341807) (lf 5903633721598635327502) (lf 4228341807) (lf 4228341807)) (lf 827491) (lf 3178841)) (node (node (lf 3825606697) (lf 9372080992216517935150) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 7010483406417541988374) (lf 7047028805) (lf 7047028805)) (lf 1859787) (lf 13691314252)))) (node (node (node (node (lf 1138823) (lf 17046683653) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 9298077849736501100602) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 103364428267546) (lf 1679563) (lf 1679563)) (lf 1958063)) (node (node (lf 1155085) (lf 1026933973664432206) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1022399588314824718) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 7969876246530466807864) (lf 123709085573325) (lf 123709085573325)) (lf 1007675)) (node (node (lf 10268893331) (lf 12080283700) (lf 10268893331) (lf 10268893331)) (node (lf 16711622837) (lf 11811971120) (lf 16711622837) (lf 16711622837)) (lf 16980353229) (lf 3375405)) (node (node (lf 2885984291) (lf 9371864818334892130348) (lf 2885984291) (lf 2885984291)) (node (lf 4094107681) (lf 7674593210272011567118) (lf 4094107681) (lf 4094107681)) (lf 1892455) (lf 3359083))) (node (node (node (lf 1155205) (lf 837765197128482862) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 9298086866831360507980) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 107762877497376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 974965)) (node (node (lf 7600842263877932630150) (lf 139647037456468) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 1022401787874983958) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076821) (lf 120958896275516) (lf 51133264076821) (lf 51133264076821)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 113263388508236) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1022439173955239998) (lf 103916399648923) (lf 103916399648923)) (lf 17114587343) (lf 3506491)) (node (node (lf 99517413531813) (lf 9372080991117006307372) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 8191327224318187470862) (lf 55531042054213) (lf 55531042054213)) (lf 57731273498697) (lf 3391869))) (node (node (node (lf 598057) (lf 1008905281503756340) (lf 598057) (lf 598057)) (node (lf 91277957943850287122169894) (lf 8412724217184495861838) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 96768029491236) (lf 52232238784583) (lf 52232238784583)) (lf 8121131061)) (node (node (lf 11879456911) (lf 1135033558861054054) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1044959918455324698) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 8560280156475442823248) (lf 66526963769429) (lf 66526963769429)) (lf 3211529)) (node (node (lf 6375612443) (lf 15301640276) (lf 6375612443) (lf 6375612443)) (node (lf 8389107757) (lf 7674521151578461880332) (lf 8389107757) (lf 8389107757)) (lf 123710025179297) (lf 3457357)) (node (node (lf 11745419427) (lf 8412643134799017001006) (lf 11745419427) (lf 11745419427)) (node (lf 15503794375) (lf 104463537258516) (lf 15503794375) (lf 15503794375)) (lf 9150634525732254580904) (lf 11543830572))) (node (node (node (lf 1646761) (lf 112159112200268) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 9372081032898448162936) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 8191291208715307974694) (lf 113813078204559) (lf 113813078204559)) (lf 8523800679)) (node (node (lf 12013756563) (lf 138550008840236) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128038) (lf 1022420480512458788) (lf 104465954128038) (lf 104465954128038)) (lf 136904298930329) (lf 3326229)) (node (node (lf 6375858191) (lf 139653412798566) (lf 6375858191) (lf 6375858191)) (node (lf 8523341871) (lf 8117243010447808053262) (lf 8523341871) (lf 8523341871)) (lf 1859779) (lf 3342681)) (node (node (lf 12416524455) (lf 8486421107193269551156) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 8191147084731138834454) (lf 13490512069) (lf 13490512069)) (lf 8389501029) (lf 688133))))) (node (node (node (node (node (lf 155655) (lf 15033491552) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 8412724202890844700724) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 7674728322658879438870) (lf 14564270277) (lf 14564270277)) (lf 7315497005)) (node (node (lf 5033287691) (lf 1117004865827602437) (lf 5033287691) (lf 5033287691)) (node (lf 3288719401) (lf 1022407284762116108) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 107763951239216) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13872496543863466033208)) (node (node (lf 10182836929063844724740) (lf 113261375242286) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1044959919126413348) (lf 1515577) (lf 1515577)) (lf 14899970250) (lf 3326231)) (node (node (lf 6509830169) (lf 8264925065921484406828) (lf 6509830169) (lf 6509830169)) (node (lf 12819325103) (lf 7010456380421731205134) (lf 12819325103) (lf 12819325103)) (lf 107598678076773038304280644) (lf 3514795))) (node (node (node (lf 1335435) (lf 810742499852582956) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8412724206189379584058) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 90170691190816) (lf 1663171) (lf 1663171)) (lf 17114718383)) (node (node (lf 112711552835723) (lf 123154228576340) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170915) (lf 936826794463068174) (lf 12148170915) (lf 12148170915)) (node (lf 15101206733) (lf 120958627840056) (lf 15101206733) (lf 15101206733)) (lf 14020088513050138345532)) (node (node (lf 2214797335) (lf 138550545711156) (lf 2214797335) (lf 2214797335)) (node (lf 1116994424494424216) (lf 1044959920468590648) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 6510338127) (lf 3457327)) (node (node (lf 11476983971) (lf 9371873825534146887724) (lf 11476983971) (lf 11476983971)) (node (lf 1441185969646010400) (lf 101164599672846) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 108203214755541699262988326) (lf 3424627))) (node (node (node (lf 122887) (lf 1026916381478387758) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 8412724216084984234060) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 8560226086891635212320) (lf 121509793849541) (lf 121509793849541)) (lf 811059)) (node (node (lf 2214731791) (lf 1135030260326170720) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593222676) (lf 1022438071759241238) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 114361960628286) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17114710206)) (node (node (lf 12416458905) (lf 136353133035596) (lf 12416458905) (lf 12416458905)) (node (lf 846779546229620890) (lf 15235334214) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332555800609) (lf 3440961)) (node (node (lf 8412526040113757855876) (lf 9150422825756193669166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115943860034904068) (lf 82473304375316) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 108807751456828358694338600) (lf 3539325))) (node (node (node (lf 1384583) (lf 1135006071070359604) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 9371981930616901648462) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364581849158054887438) (lf 104464611000356) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 7852564533)) (node (node (lf 11879587985) (lf 1144052852877934716) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 1022418281220735008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 66526963769369) (lf 3178765)) (node (node (lf 6375612431) (lf 125359358771296) (lf 6375612431) (lf 6375612431)) (node (lf 139100905971885) (lf 96766418878476) (lf 139100905971885) (lf 139100905971885)) (lf 123709622460577) (lf 3490127)) (node (node (lf 2751782949) (lf 9298167915131978907694) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 5903651740395191353366) (lf 1646665) (lf 1646665)) (lf 909355) (lf 12080021511)))) (node (node (node (node (lf 548875) (lf 15435874311) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 9298185932829023305780) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 6789122479731647971354) (lf 15638143177) (lf 15638143177)) (lf 7449927727)) (node (node (lf 13624254603) (lf 1135019265209892940) (lf 13624254603) (lf 13624254603)) (node (lf 97318524526737) (lf 1022421578413490188) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412365) (lf 120958090969136) (lf 53331750412365) (lf 53331750412365)) (lf 136904835801273)) (node (node (lf 810731505810817156) (lf 126455514972206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 1022425978204897318) (lf 66524279119913) (lf 66524279119913)) (lf 1810525) (lf 3178789)) (node (node (lf 10805772432) (lf 8264952087519248678956) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044462) (lf 6936696425724523053070) (lf 139650796044462) (lf 139650796044462)) (lf 134705812644005) (lf 3457381))) (node (node (node (lf 1597603) (lf 1026915281966759980) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 9371972912422530613306) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688581) (lf 7969822190140798730272) (lf 51132458688581) (lf 51132458688581)) (lf 16040730801)) (node (node (lf 7527046280383705464964) (lf 136348368306260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466515) (lf 1022405086275698708) (lf 1466515) (lf 1466515)) (node (lf 15101206673) (lf 8191210156016643063868) (lf 15101206673) (lf 15101206673)) (lf 16980541660)) (node (node (lf 3825410069) (lf 12482936890) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1022431477239513148) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101321423) (lf 3424565)) (node (node (lf 55528894341157) (lf 8486511174787770613804) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 104463134605326) (lf 4765294659) (lf 4765294659)) (lf 128108608413863) (lf 3424633))) (node (node (node (lf 1171591) (lf 1135002771930857479) (lf 1171591) (lf 1171591)) (node (lf 846771849111306380) (lf 8486529206778466173004) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 118757993938976) (lf 121509793800333) (lf 121509793800333)) (lf 2007219)) (node (node (lf 3288473613) (lf 1035953267681312868) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1022407285701640218) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966907031) (lf 122058542137406) (lf 14966907031) (lf 14966907031)) (lf 3195139)) (node (node (lf 1270046982567772170) (lf 123159127523406) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4094124077) (lf 1044959922616074328) (lf 4094124077) (lf 4094124077)) (lf 12986944728738600517664) (lf 3227973)) (node (node (lf 10846892702916925472774) (lf 8265060175009817395246) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 6936804515414115024916) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108608659625) (lf 3441023))) (node (node (node (lf 1384581) (lf 927843786745823290) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 1135033558256894036) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945547) (lf 120957285662756) (lf 122609573945547) (lf 122609573945547)) (lf 16712114357)) (node (node (lf 1812111379) (lf 112161729380396) (lf 1812111379) (lf 1812111379)) (node (lf 12819308711) (lf 1022431475360464928) (lf 12819308711) (lf 12819308711)) (lf 103972048137830297449857048) (lf 3293453)) (node (node (lf 6375563287) (lf 139653010145376) (lf 6375563287) (lf 6375563287)) (node (lf 138551150198956) (lf 8117234003248553295886) (lf 138551150198956) (lf 138551150198956)) (lf 1013431976446263456) (lf 3342673)) (node (node (lf 3288670245) (lf 9298194936729743179822) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 84672461881366) (lf 7047028807) (lf 7047028807)) (lf 1958115) (lf 12482723847)))) (node (node (node (node (lf 1204357) (lf 16912449541) (lf 1204357) (lf 1204357)) (node (lf 11745468587) (lf 8265060181606887161914) (lf 11745468587) (lf 11745468587)) (node (lf 5167996939) (lf 90170288537626) (lf 5167996939) (lf 5167996939)) (lf 1958119)) (node (node (lf 11476885643) (lf 1144026464598868044) (lf 11476885643) (lf 11476885643)) (node (lf 11879686289) (lf 1022439170599796748) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 103366441533496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 136904768684216)) (node (node (lf 98966248267908) (lf 102266661453876) (lf 98966248267908) (lf 98966248267908)) (node (lf 11511308765289616048152) (lf 1022431476434206768) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 68725718556749) (lf 3162407)) (node (node (lf 123156108083344) (lf 8265060173910305767468) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325409) (lf 87970459942926) (lf 4228325409) (lf 4228325409)) (lf 1099005867797004452) (lf 3457383))) (node (node (node (lf 172037) (lf 1144008872278605868) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 8265069198701746569292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 7674701306558673305632) (lf 51132727140365) (lf 51132727140365)) (lf 130857454665904)) (node (node (lf 5301985295) (lf 138546787287047) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 1022438071625023508) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 108864268189756) (lf 48933972369477) (lf 48933972369477)) (lf 139104597278908)) (node (node (lf 5973155865) (lf 136351925076026) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 15235252284) (lf 105016045559987) (lf 105016045559987)) (lf 1827023) (lf 3391803)) (node (node (lf 88255274414894044227608580) (lf 9298194935630231552044) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1017924579749298371) (lf 108861181181966) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 1071983720075411622) (lf 3187075))) (node (node (node (lf 335889) (lf 918833288956182580) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 9372081008709192351820) (lf 26941189316623) (lf 26941189316623)) (node (lf 990904631520952460) (lf 6936768495413189017636) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389599349)) (node (node (lf 5436219409) (lf 1144039658604183652) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 1022421579353014298) (lf 134702591025301) (lf 134702591025301)) (node (lf 122060287819926) (lf 122058944790596) (lf 122060287819926) (lf 122060287819926)) (lf 3547567)) (node (node (lf 2214813719) (lf 138552290541646) (lf 2214813719) (lf 2214813719)) (node (lf 68723570860077) (lf 1044959923018727518) (lf 68723570860077) (lf 68723570860077)) (lf 123710025212113) (lf 3227975)) (node (node (lf 10847144907794593103878) (lf 9298077843139431333934) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 101165002326036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712016101) (lf 1105925))) (node (node (node (lf 1646737) (lf 1135009369605242938) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 9371972933313251541088) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 8191201136722760400934) (lf 114912858267791) (lf 114912858267791)) (lf 1135043461982748852)) (node (node (lf 10403094675) (lf 125355869110316) (lf 10403094675) (lf 10403094675)) (node (lf 12819259543) (lf 15235022880) (lf 12819259543) (lf 12819259543)) (lf 16711885001) (lf 3227925)) (node (node (lf 4228046863) (lf 139653278580836) (lf 4228046863) (lf 4228046863)) (node (lf 516155) (lf 6493929531958414721038) (lf 516155) (lf 516155)) (lf 843875) (lf 3211609)) (node (node (lf 7046897705) (lf 8412553066105004310580) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 87970996813846) (lf 5973352521) (lf 5973352521)) (lf 1859755) (lf 13825515598)))) (node (node (node (node (lf 1204359) (lf 17046741118) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 9371864826031473524794) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 8191210137324945391642) (lf 13758980235) (lf 13758980235)) (lf 17114718439)) (node (node (lf 9887652990688889487364) (lf 1035941172919189582) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 1022401787338113038) (lf 3959840803) (lf 3959840803)) (node (lf 14027448525) (lf 8117450199120411656248) (lf 14027448525) (lf 14027448525)) (lf 2072701)) (node (node (lf 1253527) (lf 123157382692916) (lf 1253527) (lf 1253527)) (node (lf 16711622825) (lf 15235153968) (lf 16711622825) (lf 16711622825)) (lf 139103322218701) (lf 3391789)) (node (node (lf 2886000675) (lf 927836086876094508) (lf 2886000675) (lf 2886000675)) (node (lf 4094042145) (lf 8117315068041846112270) (lf 4094042145) (lf 4094042145)) (lf 65427989127207) (lf 3391851))) (node (node (node (lf 1220741) (lf 918829990421299246) (lf 1220741) (lf 1220741)) (node (lf 103915460059277) (lf 9371873843126332932172) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939107644646129676) (lf 7674737335355692335136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 958515)) (node (node (lf 927837190414786694) (lf 1026943869403299936) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538661720085) (lf 1022405086409916438) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 122058407919676) (lf 48933972254741) (lf 48933972254741)) (lf 14093884496544902398014)) (node (node (lf 14563877015) (lf 13690896460) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 1044959920871243838) (lf 103916399583387) (lf 103916399583387)) (lf 1843297) (lf 3522875)) (node (node (lf 125906229502117) (lf 8264952088618760306734) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 118756785979406) (lf 55531042086981) (lf 55531042086981)) (lf 57731273498665) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 1026919680013271092) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 8486511193479468286030) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 6936804524210208047140) (lf 44535523106831) (lf 44535523106831)) (lf 8389566565)) (node (node (lf 14026940559) (lf 1144040758115811430) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 15234973722) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332377) (lf 120960238452816) (lf 53332287332377) (lf 53332287332377)) (lf 3227913)) (node (node (lf 2214780943) (lf 15435874388) (lf 2214780943) (lf 2214780943)) (node (lf 68723570810925) (lf 7674566187574735667212) (lf 68723570810925) (lf 68723570810925)) (lf 123710025113761) (lf 3490125)) (node (node (lf 15503515811) (lf 9150512897748741242926) (lf 15503515811) (lf 15503515811)) (node (lf 13893165251) (lf 107762072190996) (lf 13893165251) (lf 13893165251)) (lf 909421) (lf 11678031918))) (node (node (node (lf 7379454317793767374980) (lf 112159246417996) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1022395190134030348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 101166881374256) (lf 131406606491791) (lf 131406606491791)) (lf 2039929)) (node (node (lf 801725406134829203) (lf 139649520484396) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 104465954128022) (lf 1022421580024102948) (lf 104465954128022) (lf 104465954128022)) (lf 1117015867454455960) (lf 3162391)) (node (node (lf 10551960982613844508686) (lf 138555109113976) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1040447) (lf 82472901722126) (lf 1040447) (lf 1040447)) (lf 1859747) (lf 3318163)) (node (node (lf 15637749927) (lf 9371864822732938641460) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 96767089967126) (lf 14027399367) (lf 14027399367)) (lf 7315693645) (lf 1089620))))) (node (node (node (node (node (lf 548871) (lf 15301910628) (lf 548871) (lf 548871)) (node (lf 15637815465) (lf 8486511179185817124916) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 8117504223624242528278) (lf 15638012101) (lf 15638012101)) (lf 1957999)) (node (node (lf 9597722763) (lf 1117004866700378188) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 1022408384273760268) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 108863462883376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13872496542763149099064)) (node (node (lf 10182981044251920580612) (lf 11677630510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825639465) (lf 15235055652) (lf 3825639465) (lf 3825639465)) (lf 14899970202) (lf 3162395)) (node (node (lf 794657) (lf 9297942734051098345516) (lf 794657) (lf 794657)) (node (lf 17114325179) (lf 84671925010446) (lf 17114325179) (lf 17114325179)) (lf 107598678076773038304280612) (lf 3375461))) (node (node (node (lf 1597579) (lf 837764097616855084) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 9150593969139103825978) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663115) (lf 91270202834976) (lf 1663115) (lf 1663115)) (lf 16040714415)) (node (node (lf 112711552868493) (lf 123154362794068) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170899) (lf 1022431474152505358) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 122058139484216) (lf 123709085556881) (lf 123709085556881)) (lf 114852565098911132447113276)) (node (node (lf 3825410071) (lf 139650057355316) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 15235219512) (lf 1531963) (lf 1531963)) (lf 8523620447) (lf 3309873)) (node (node (lf 8338730055520019054755) (lf 1135001672419541036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969645944864) (lf 8191201123528620867598) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 108203214782563297027211302) (lf 3252619))) (node (node (node (lf 188423) (lf 1026916381612605486) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 8486511192379956658252) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301381) (lf 114359947362336) (lf 121510062301381) (lf 121510062301381)) (lf 679987)) (node (node (lf 3288473615) (lf 1144037459580928096) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 1044959918186889238) (lf 103916265447603) (lf 103916265447603)) (node (lf 14967054535) (lf 8191327250706466537534) (lf 14967054535) (lf 14967054535)) (lf 17114579134)) (node (node (lf 14563942553) (lf 138552156323916) (lf 14563942553) (lf 14563942553)) (node (lf 855786745484361882) (lf 1022438075651555408) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332555735073) (lf 3522881)) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 918844288368394372) (lf 87970862596116) (lf 918844288368394372) (lf 918844288368394372)) (lf 13282196222757367775272) (lf 3359103))) (node (node (node (lf 1646727) (lf 1144013270325116980) (lf 1646727) (lf 1646727)) (node (lf 105015240155303) (lf 9372062995410194464846) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 107763145932836) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852433461)) (node (node (lf 14027071633) (lf 95669054717996) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 1022420480244023328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12691792317210304249880) (lf 3195149)) (node (node (lf 6375858209) (lf 126458870415456) (lf 6375858209) (lf 6375858209)) (node (lf 103916332548268) (lf 8191201122429109239820) (lf 103916332548268) (lf 103916332548268)) (lf 1013431976714764496) (lf 3211601)) (node (node (lf 3288670247) (lf 9371954891426951331886) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 6493947550754970746902) (lf 4899528773) (lf 4899528773)) (lf 811051) (lf 12080701492)))) (node (node (node (node (lf 548883) (lf 15436144742) (lf 548883) (lf 548883)) (node (lf 3959791659) (lf 9372080995515052818484) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 7010483408616565243930) (lf 1663051) (lf 1663051)) (lf 8523735119)) (node (node (lf 10403045515) (lf 1135019264605519879) (lf 10403045515) (lf 10403045515)) (node (lf 11879702701) (lf 1022425976460066828) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 122057602613296) (lf 53331750412361) (lf 53331750412361)) (lf 136905574121688)) (node (node (lf 83572884127876) (lf 136351119769646) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279119897) (lf 1044959919260631078) (lf 66524279119897) (lf 66524279119897)) (lf 53332555767885) (lf 3227941)) (node (node (lf 123156108083344) (lf 9371756731943835041836) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228358201) (lf 7010483402019495477262) (lf 4228358201) (lf 4228358201)) (lf 128108474179749) (lf 3506533))) (node (node (node (lf 7158066364012550996100) (lf 1035922481221517356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 9372062984415078187066) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 101165807632416) (lf 42336231399437) (lf 42336231399437)) (lf 15638077617)) (node (node (lf 918828891648401540) (lf 136347495596039) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824099) (lf 1022407285298987028) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 8560145037491505184828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980541628)) (node (node (lf 5972893717) (lf 123157785346106) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1022435875286089788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17114603743) (lf 3473717)) (node (node (lf 88253503491431971867082756) (lf 9298167914032467279916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5570650179) (lf 7674728318260832927758) (lf 5570650179) (lf 5570650179)) (lf 131407143297191) (lf 3449251))) (node (node (node (lf 1237127) (lf 1144009971790233646) (lf 1237127) (lf 1237127)) (node (lf 846773498580074636) (lf 9371972922318135263308) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 8560280130087163756576) (lf 990906280989769924) (lf 990906280989769924)) (lf 1859763)) (node (node (lf 5435957261) (lf 1117018060839911524) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 1022408385213284378) (lf 103916265447573) (lf 103916265447573)) (node (lf 14899937478) (lf 127556100358206) (lf 14899937478) (lf 14899937478)) (lf 3293443)) (node (node (lf 12550627475) (lf 125358150811726) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 15235481688) (lf 8389107771) (lf 8389107771)) (lf 12986944728738600452128) (lf 3260741)) (node (node (lf 88859811084653856798556166) (lf 8412634127599762243630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 7231952420594004721684) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16712016103) (lf 3473791))) (node (node (node (lf 1646725) (lf 102263507550266) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 1144052852273938516) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858300559) (lf 122056797306916) (lf 114912858300559) (lf 114912858300559)) (lf 16980549861)) (node (node (lf 5570207763) (lf 113261241024556) (lf 5570207763) (lf 5570207763)) (node (lf 12819308695) (lf 1022435873407041568) (lf 12819308695) (lf 12819308695)) (lf 15101272265) (lf 3326221)) (node (node (lf 4228079631) (lf 126459138850916) (lf 4228079631) (lf 4228079631)) (node (lf 138551150149804) (lf 81373390077966) (lf 138551150149804) (lf 138551150149804)) (lf 1013430876934635680) (lf 3424597)) (node (node (lf 3825541157) (lf 9371981913024715604014) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 6493974572352735019030) (lf 5436416069) (lf 5436416069)) (lf 1958091) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 16912523388) (lf 1335429) (lf 1335429)) (node (lf 11611234467) (lf 8412634134196832010298) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 96767358402586) (lf 13893214411) (lf 13893214411)) (lf 2089199)) (node (node (lf 13624369291) (lf 113258623828046) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 1044959917515800588) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396644407632502259728) (lf 8191210153817619808312) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1024123)) (node (node (lf 1237015) (lf 112162266251316) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 1022439173015715888) (lf 12416622761) (lf 12416622761)) (lf 15101305037) (lf 3309863)) (node (node (lf 123156108083344) (lf 8486421102795223040044) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228259873) (lf 6936714440123032567822) (lf 4228259873) (lf 4228259873)) (lf 1044961022799544484) (lf 3228009))) (node (node (node (lf 303109) (lf 1144008872412823596) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 8486430127586663841868) (lf 97318390292645) (lf 97318390292645)) (node (lf 59929625468997) (lf 104464342564896) (lf 59929625468997) (lf 59929625468997)) (lf 15973613744)) (node (node (lf 783705509597364358) (lf 138547525812308) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538930286629) (lf 1044959918052671508) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 114361826410556) (lf 48933972369429) (lf 48933972369429)) (lf 2089087)) (node (node (lf 10268893333) (lf 138550948364346) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 1022424880303865918) (lf 105016045559979) (lf 105016045559979)) (lf 2089183) (lf 3440955)) (node (node (lf 99517413499043) (lf 9371981911925203976236) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 8117504219226196017166) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3219847))) (node (node (node (lf 598033) (lf 98964972666932) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 1117005965339295822) (lf 34637904994319) (lf 34637904994319)) (node (lf 990906280989720716) (lf 7010555471708161441828) (lf 990906280989720716) (lf 990906280989720716)) (lf 8121131109)) (node (node (lf 9731956877) (lf 1144039658738401380) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460773) (lf 1022425977399590938) (lf 134702859460773) (lf 134702859460773)) (node (lf 14899789974) (lf 8560262142076933308496) (lf 14899789974) (lf 14899789974)) (lf 3383707)) (node (node (lf 2214813711) (lf 139651802185806) (lf 2214813711) (lf 2214813711)) (node (lf 4094074925) (lf 15571116136) (lf 4094074925) (lf 4094074925)) (lf 123710025212065) (lf 3293511)) (node (node (lf 11342766243) (lf 9371864819434403758126) (lf 11342766243) (lf 11342766243)) (node (lf 12027736542807803314182) (lf 7969840197942238478356) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16712016073) (lf 98964972404743))) (node (node (node (lf 1384601) (lf 1144016568860000314) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 9372081021903331885156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945487) (lf 103365233573926) (lf 122609573945487) (lf 122609573945487)) (lf 8523817079)) (node (node (lf 12013707411) (lf 126455380754476) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 1022408385884373028) (lf 12013854871) (lf 12013854871)) (lf 16711884953) (lf 3277077)) (node (node (lf 6375530511) (lf 136354877866086) (lf 6375530511) (lf 6375530511)) (node (lf 8523341883) (lf 6789077437138304417806) (lf 8523341883) (lf 8523341883)) (lf 1876195) (lf 3227993)) (node (node (lf 11342766245) (lf 9371783757939645825076) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 90170020102166) (lf 7047094345) (lf 7047094345)) (lf 1663147) (lf 13825064967)))) (node (node (node (node (lf 1335431) (lf 17046683655) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 9150512904345811009594) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 104463939911706) (lf 13893198019) (lf 13893198019)) (lf 16040911055)) (node (node (lf 9887797105876965343236) (lf 1117005966212005966) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840787) (lf 1022405085873045518) (lf 3959840787) (lf 3959840787)) (node (lf 15101206735) (lf 107764488110136) (lf 15101206735) (lf 15101206735)) (lf 14020088513050675347548)) (node (node (lf 1237139) (lf 125356405981236) (lf 1237139) (lf 1237139)) (node (lf 16711622809) (lf 1022420481854636088) (lf 16711622809) (lf 16711622809)) (lf 138553499295948) (lf 3440941)) (node (node (lf 11208532131) (lf 8265069181109560524844) (lf 11208532131) (lf 11208532131)) (node (lf 3825606689) (lf 91268994875406) (lf 3825606689) (lf 3825606689)) (lf 57731273252903) (lf 3457387))) (node (node (node (lf 1351813) (lf 927837189676056622) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 1008918473160163404) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 8117459193125526880288) (lf 114912724082885) (lf 114912724082885)) (lf 974947)) (node (node (lf 927837190347636870) (lf 1035951068523839584) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337380) (lf 1022413882503069718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 127555966140476) (lf 51132995510293) (lf 51132995510293)) (lf 14093884496544365527102)) (node (node (lf 10805780629) (lf 123158993305676) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 15235268670) (lf 105015911211163) (lf 105015911211163)) (lf 53332690018385) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 9371756733043346669614) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 120955809267726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 66527500755017) (lf 3441021))) (node (node (node (lf 1106053) (lf 1035926879268028468) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 9150593980134220103758) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784527) (lf 101166076067876) (lf 52232238784527) (lf 52232238784527)) (lf 8389566549)) (node (node (lf 10805715085) (lf 1135043454465704056) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1022407286104293408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 8560280160873489334360) (lf 66526426865737) (lf 66526426865737)) (lf 3260681)) (node (node (lf 4228128791) (lf 16643981396) (lf 4228128791) (lf 4228128791)) (node (lf 103916399665325) (lf 8191093036038052151308) (lf 103916399665325) (lf 103916399665325)) (lf 123709890961617) (lf 3359055)) (node (node (lf 15503581351) (lf 9298086850338686091310) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 118757188632596) (lf 15503777987) (lf 15503777987)) (lf 892971) (lf 11678048302))) (node (node (node (lf 1006739467) (lf 1008918475777507404) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1022399588180606988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 8191201142220318539824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66527500640313)) (node (node (lf 1220629) (lf 98967723868206) (lf 1220629) (lf 1220629)) (node (lf 101167016493206) (lf 1022424878559035428) (lf 101167016493206) (lf 101167016493206)) (lf 14967087259) (lf 3211543)) (node (node (lf 10551960982613844475918) (lf 139654620758136) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 69823216705583) (lf 5903651735997144842254) (lf 69823216705583) (lf 69823216705583)) (lf 1876069) (lf 3375457)) (node (node (lf 11879653541) (lf 8265069185507607035956) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 101165136543766) (lf 14564270279) (lf 14564270279)) (lf 7315693613) (lf 688135))))))
set_option maxRecDepth 524288 in
private def p24980 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0e2fd85730cc21a5c427887704220a6c19687330f921e1c39487b90b120b0c35384bf1171305601d803f0432093460a8e35007e31941bd87dc982b01a4009805f067202dc01f8c251732055c60a4be3902e2f8c7178cce9b7708446b1c6a11ac636ea667ce2d008238d41be8ccf0b06330a71ace0b10391d8e3d187629c5f0d6470586611c5d38ce6c48e3186f60ddc41d4e2f8bf62074714c37d1b112f8e5f18e291c5b173c4054e2997c616dc1b888170bf6198415983591b1238b42168d9d06d60d647148187186138a62978802885b17ec2b986610d2e00ec02088771c52213c108829b065a103c39987c90f0e1ee42c286a70a1a10b422a88929c5b0e1c40e4be3902e38bc2c18e0905020dc42fd803d06b2198434b8e2d17c538be704828106e217ec01e804106b2198434b8bdd1c5b1a8415d8e2b8f8a1b541d14d898d2e362435044ed897a13b2714c877109e084414d832d0c1a359a38fc1ad0e3d1e7e2fe86650ae61a6c108829b065a1ccc39c87c90f461e1c3cf85850bd610bc2158a909c4f0a6c15f4d618ac23582712c2a9070a388e1b783409c430db41724e1f807600fc147821504911c7e33285730bfe0a0c10683570b0e08c43c587af0e3d38764328e158cda3852701c2831c05386e2f886369c330dac1264e178a6215b270ac03d007e0a8470a47238f921c8a70ac31b05c537be0f28b0e814701746f780a29c27186424f86309c2301ac034818c9c1f186c10e838504fd3836034806d052d382e30b86c49c1300ec01f86330be20922703c6150b65381669287409c07083412d45938aee19ac2ea85929c031e8c3c64dff8c12168236ec7a70dba01726fec4971baf375c02e4dfb8f161ebc3df4df9827601f26fbc26703c11bf63da86fc9beb13ec03e4de5828a37926f9c31f00f913b627681071be31dd4379c7b70de513b61f884ec9bdf1b9c36d4ded895a01f23d2c04f00a20c0a324c7af0f4a1922395c7bd0e551dde3d387769bd71d9c373c7b70dcd37a61c682fa9bcf051c6f2c0e500f9378e027805105fd3786204868e9bbf039c03e4ddd901201f24fac359069e27d26edc4ed0b5701742d587789baf375c36e4dd98eee375e3d387689bab0a5403e470f8f4e1c3a6e9c8d511ae01f26e8c0dd00f9373e67483a29b9b052403e4dcb84860db26e4c20f06aa0cc26e3c28f0c3609ea6e2c1ed035d370e301835b0d4937063128d828e931874362473d8e921cf23cac7a30f29359e2f58d670e7136fe141825c9b7b0f842d84dbb8f8e1ccc35dc6990d76190c1964db99a4a1ee26dbcd730bf136d63de87808ebf1ee43e4875e9b6719ec30486b89b63077c13c4daf81b602e26d6c5f30a1136ae10283249b5312742414da785060e9a6d2c40700f9368610c8d7b85520d12158cda1068a142415782b11af51c1e3da87069b4716ac02e4da18bee14223cec79d0f7a1d822d6c5ad0bb51b5e36b871a9b3f1e7c2f54d9d8c2e1b0a6c6c4211b1935de15782b11aee142a368c6d10f75366e25284529b3308742fc46bf8d321afa6cbc3e10325365630786be9b2706446294d918d2e180c1ad82830d4a0e9c3dd87bd0e851e0e30c8d508da71b4c3c14d8f870e1b226c6c6190bf1108e211841f005d362e34c869f1b1335ac6c3c6990cf6182435d45a78aea169a6c2c5790c3e0f842da46a98c02197c3544d8387121b126c0c38b0d8935fe2bc857d03c11e6e36b879b0bd535f62f587b90f921e6a6bdc4271aed35e604b814f1aef1094017441d883a10640174d758f261f326b9c57b0afa00ba3adc7a30eb535c628e86b29adf1a6435d4d6d8aee35426b5cd630f8d1e4e3d787929ad3084412d4cf199e217aa36fc6c10dbe096a6b3c7a30f3d1ae634c86b89acb05241924d638f921ee2392c7a30e491b7e39287a30f9d16ae3d086de84d701442d5826b03c10b9e01f81f7033e070a16ec2dd0c9a0b9a6b0c0e5032d02a601d8243015103de07b86509abf0a8c1a04d5d8c3602a4046821f0bf1356e15082fc9ab300f433681149aaf157431b45af8af216bc2fc4d55833e07026a9c2030bb5354610c85f88003003400084bf077d353e02881fb00f9043607a810c9a9b054c19f8d4b8a0617e26a4c0f5028204326a3c2151a8b106c2fc4d43828a06326a0c053080201f269fc2451a6934f607a82d3021934ee1238d349a730ce40a94d3781be063269ac03b015134ce0a281948ea71ed43a94d31894201f2697c66f0d5d34b6205807c9a5703cc0894d118a5a3442694ccf50a16349e21283e29a4b1f243994d239a2e152a690c48d0a9d347e34c837f0c22084435f8d07066133ee2b986650bfe33ea68ec2a305c9346e2bb85928e8f106c28446d58daa1d1a68cc2a90ca1345e673877e9a2b1a942ef832c9a2714d4688c4210a09343e29a8cf49a1b1984301835d0d41342e15483409a071a6468186d70f72342439a86d10f961af435f863b0bba1a82684c32f0c7a33da683c7cb1a0b1ef439a4d038d321ccc3e3832f0c861af2680c29b065933fe1548cfd843a0d0267dc1ad0b1133e6246854a99ef0cc42ef86a099eb10842854cf38d32184410686bb0bd61f2c678c7bd0f3933be32d830b0d0933b61d883fb0cd60f2a675c2830c220dec1d186bb19d31d04673c7c90f8d339636987d0832715e431081df0b6906460c880710325) (q (ReplayFast.packedGroup 6 0x1c4a366c7b70d991b8e3db874a8d971ed436546e18f6a1c5202ec6e300b91b6e370805c8db31b6c02e46cf8db20172008c6cf00211b3636680109b2b1a646ca432d8d360cb2199c69b06650cbe34d832e8d3f1a5c34f46a78d2e1a9a352c6970d491b0634c86c08b0f15cc2c345898ae61622693c0531a4d36d62bd8db49b5f01346d74e078af2381a680c49d1a01371e10a8dc684d707e413540a981c202a26aac1f71aa9352601e8d48821b00f408641e180a207821f1c05307c5070601f81c09c6b146c3a340ab807602aa0d3c57d034d0ed62bd83b4822700f4089410f807a043a05dc04d017502fe02680be8b6b15e42da4d2b807a34aa05ec04d017902de02680b68173013405c40ad807602b2057c03b015d044601e8110822b00f408a45958aee16522d9c5790b6516c62bc85b0837f00fc0df41c5807e07120e1c03f03850f2602083c8878f01041e343cd80820f321e5c04107950f3e02083ce9a1b1a5c68645978aee165a2ccc5770b3135fe0268e3499db01446bf479d808233b22f5c79d0bd52d86115822716c11b2e3658010812702dc04880930bf1390602e81050de61b6a71fcc91191619fc63e4e398ca203f471c4e3d8bea194271dcc31196e152465c4e398bea38e2276c12f007213b271cc5f3013235ca672cc31192a0e7c64047658c12168a233c6990c1e119c3608ce50ec938d606e846f1c69349e2358d269c6f192c3474e35812602e2719c21d070a09ea717c04d00a209e25cbc57903be2e5a716c66b0baa1a3a712c41b0a160cfc2fc4e238bfe06b41184dbd8c3215e42e78dbc89ab014c26a4e118afa17d40e182489beb104424684669b83329c1cf8c5298f32eb412a8c78999f0c7c6674dbb828e065a6dac3ff080a0ed26b1c4f91be9353609e813b0d25340630c84170909333e18e807c986b176418e8690986730cc5c7845d186930960c3896a97c7186424e8636966f339c3c34afd8cba084446ec37f11b91eee6da87ba91bb1844399c6971ac51b5e36b8732908715cc3c387290b0e0afc2db8823860a1a423e3c65d0bf61a8634b86a084cf15e45cb4003904601042c980031c2a2172001c8170006387c4218afd0d2e17ec32e86a10f721f2470a87c7102e23740018e1f10862bf4411885306d20ddc1338cb091bb000c4118e1511b92bf61ad834f104d237630d8d8110cd210e70a88170006208c6e08843043a333c34b80410b26217432e85fb0d421ee43e487c71c3e099c1548e2284cf0dc46c3885f0af2099a421ce1510cd208e15980031c3e205c1ac882310860da459a4823902e0acc0018e1f10860da41ac8e1f0c3601042c98d811046237446a887106ee32c246ec359007e23746318cb1035a0ddc413472f8e5e1c863d1872090470d643308e1f0082164c1b8826710460d64330803f0bf623746c48c63035a20ba46ec03f17c620d2411c8d5104620b2133c61b0b9e16cc133879690b7318c5ec82bb1929210e001821d0566387c712442d8076010425284568007205c020859300063094216857900d601a470a885d1072214c68085fb0cba0dcc4338d9d10b614bc0ca442d902e198461280030af201042c9806b00d20d642168845109217ec719884f1b3a14bc0ca88430e6b061c57a442d902e0d6461280030af201042c9803f0e6a382c6a688dd10ee0dcc57e8b3711aa160c2164d4d86f62cfa39ac0030bea00fc01d8c250566205c1ac8d4d06d2092414086610d2e01042c9803d06e22ae458382bb07461d0c3de87bb0e6a1a8460a85fb10e135362f685f500d200f401d803f008201b45958ab3049a353414b863316261a341418b2f097a20aa612c0030bea15e440b8c251c21333e01d803f06920d6c6678dba9c2301042c9803b007e3854161885d1072217c43385fb0cba0dec6c4834906b636ee12688249acf156c0ca4d4d807a00fc5598afb05762c7a612c81706b2198400185790082164c161881d184a0dec42288490bf638a2612c03f160e00f455c82bb164e0d6459a80690026017c59f833905de02dc56e8ac902d22aaa001c00318493406718869710ba20e442985fb0cba18441a78dba999f00f401f866d1a39309670a87e290b7214c1a7801300d2017c05b88390d2e005c03681e10a5e216c0c386a1172a1eec3de8743184e09541d34c2399d20e92351c6970d4530561088d00972f173c70340039c2201042c98003100d208e3018d891195171e0e3828104b5000e40b8661056601a403685fb00060a5c3cb85c706d22e5c2fd8573007e208c1ae8be3835a318a411c0170026088c34b8835104e208c4178617069e084414d83730c1a17e4196840f1acd171e034806d052e17ec33082c30b8e2e5e5cb835d035a2f8a609c619093e18da5f1c03f184a316c14183971b1221225cbc661104620bc1ac837b1b111e5e2e7878d8c2a18ca2e3c06900da0a5c01f884f106a0a0c0d68c5a85870e1c7054003902e19f45f18c15058638c411285fb0ae6198434b803d007600c401f804106b238cc6128c6717922d84350812b01961f043dd87a30f7a1e343a185870b6e0fcc704828107460c1c2e387970f321e9c3be86e90dc20274001805c8587205c5f18c15172e382c427887706b20dcc1614b9786e2205c5f18c15056601a400a801300be00fc1ac82c31b3a185c05b8d4d06d6304c6118157172d) (ReplayFast.packedGroup 6 0x73a38cc74b0e313e6e37081cd04a202da7ccc033019e1b3a7cbc6d90de6041a7cac14501b23692050c6e70dc602841e282250afe07127c9c2d302213e462af86368e0b19cc2cc44878e961c12240c481090d1c5e30e86c885131b6c38b82888e7f0efc39f86ee9f1f17bc2294f8d8e7e1bea7c5c53d03213e263a083a49f0f03cc0874f858c42077c2d94f838ce21ad27c0c4430bf13dfe0f78037008e049c6d14f7d825e3dee07581189ef31da47bbc70102313dd607d86509ee703ac08346f9854219420d1c1a30385016e2c681c280b3016402b805b035e1c4c37c86ed1ee30414004809c9edf03d40874f6d85d619427b5c2f70ca13da678081069ecf163c1e54f6581da041a7b1c08901553d8638986f89ebf0ec41e34707855a00ba372c7070dc93d7604380d701711aee6738d250d753d6e3a187411a0a339c35d4f598c9e0bfa322c69b0c7e1df439c87cf0d7518fe31f86451eaf35bc7aacd0706593d4e0ff81c29ea308040e04f4f8cbe144435141d1833206c40e8857f0b36176a6d2c0411b493d362c783ce9e971dec3414f4993220d6c5144f478bba35ba38ec71d07453d166fd85849e87190c1964f4185da381a79fc141059e0c9279ec61104221cca79dc4bb020d3ce606d826d01253cde36d87270b913cd60438f3384da02da798c6030cbe1a826bac67b1b0e35d43d6425d84220972797c087016d3cb63bd87cc9e570a3c1c64f29833206ba793c24103813c9655b82bd16093c8e1a5835711d5262e1ad834f06b2262a790c0410076114278fc1871e3b1afc68b854e9e370d643514f19854619b47654f178286045277ec2a91df93c561be8d949e270e646174f119ad61a8a787c0d901793c3630f81dd0b693c2e06b80ae9e1305a45c7471d8e3a1d0a783c6d30a993c160f88da29e0719543514e5b8cbe396a767c5fd1d9d3c0637586f69dff0a6c1a5832e9dfb0e1477dc21d068d13a66d184e89df319dc35e44e98ef213a277bc48d188d3bd61b186ae9de718043524d9186f23642778c379041a3afa72cc31b1cb13bbe3e887c30d7e1af42ee863b0d3d1b161c386c48f7b0d3c3de4eed86c21aba775c66d1dad3ba633b8ecc8dbf184436f4ee78c3e0f842d84edf87063b7a772c6430d813b8e2fd869e9dc30d4c3d74edf8c221afa72cc2a11cb13b7632f86a29db719c43574d818c4a360276cc6690d253b5e18d86929dab08541254ed38ce61942768c2150bf13b3e1de85889abf0a8c71e8d5e9d9b1a7c6b586bc9d9738f41a24e938c3e3a4a764c087005d3b1e301869e9d8b19cc0de85949d870a8c1a14ec18cc21a8a75fc0b50c26097275ec07b1d7701dc27e4eb9816a184c6fa4eb78caa393a75ac5f704953ace0398077031d36de0a8814f067e36da758c14709fa01d40ca4eaf85060e8a756c35f04953aae0de85989d530d3410783309d4f189c2fc4ea58d7a345c2a64ea385461942750c6a31d3f1eec2a64dd787ee07d424acdd709293a761be86bc9d3717ec32e869e9d3308646af4e97811634d274ac4cf0abe11fa708c41b1c213a4e1f0847e9d231e042a64e8f8c3a1b0a746c60306b61a82745cd6b0d713a263aa87688f031e043bf86d119ce1a7c2ee86b89d0f064461b4e858b6e3a0e26c86809d0335ac3504e7f834606fa13dc0dd04f539f62898e4f091a390e72187c29cf71a8473ccdb9065d39de28e86ac9ceb05546014be1897a2f82739c3bf0e7e0172738c66f0d5939be1ff84010d1d39b618282de9cd7023c05b4e698cd2379420686929ccf1b443d54e65829213f2731c6570b721a0a730c1410221397e04780be9cbb16e46aec5fd1ab9396e30186a69cb319b41704e5782321bf43674e55830e1532729c08f0171394607c81528ee3161426087710f1d393e2898e4d8c021a7a725c51b0d59392621085190a09391e06e80bc9c8b039c0c74e438da6152a708c5170a0937fe5ca815f16f937de0ff81c49bcb19a43484dc98cb2371626d86809b8718042898d8a9b3f14ac2824d5d877a161269ec211066534a631186c29a2b036c05e44818bde1202684c5b90d01210e3328842814700cc05146df8d321b7a67bc6971a2933ae34b8cf6812701340494c158aee38423e4c03b1ab91ef634b8d088f6f1a6467547b580a634a23b2c5750ec91ebe34d8c148f5b15d46ff47a780a237da3d1c2051bc91e8634d8dc88f3300dc6e247918d2e370a3c5c1411a7916962ba85a486631a6c19845858ae61612082c035020916862ba85a0836700dc0d941b1806e06c20d7c037035d0f0601c83c0877f00e41df43c380720f0a050c03301410276019809c813f00cc04f4119808e0462084c0350211073e02481ce83a301240e841cd809207320eac04903a9042e01a810a878b00e41e241b5806e06d20e9c04903a5041e01a810687ab012c1ea43d780960f5a1e9c04b07a50f6602583d88d7b1a6435e45a38aea168a38ec7bd0e391e263de87888f0b1f243c847098f921c223a7c7a10e9d1c463d087108dd71e84375476b8f421daa3a6c7a70e991c063d387008deb1e9c37a47558f4e1d523b8c7850ee11d763c2875c8e171e14385477d8f46367a3bdc7af0f591cb63d7872c8edf1ebc3b747518f5e1e2a39fc73f0ea11db639f877a8eb31cfc3b6474b8e7e1d62393c77d0f311c5e3be87268e2b1df438b47138efa))) (q (ReplayFast.packedGroup 6 0x242c76288e688db19dc39d87ab0f961ae46d9860f121a241477389070b6e3712231c1bd0c2e363a162c1bd1faa0b1448481bd0a4e118c48786691c861ab4357850d06920d843af890d1b661f343b7872d09823f7c2368906898323fc47385d51f86242c0d68c6e88db23fc473873b194e11b42c985d51c5a0edc7e984d90982191c15f446d91fe239c48581ad18de08040e2446388c623fc1858677058a2424293846d121a3ef46d9446d858a24242938cea88c719dc16289090a4e06f41b086710d6a143448384db08c61f343e8877b0da61cac2a6839b16623462231cef906e2357a0dec2c31226118c0de890f18da11b4776891088db0b0c48981bd121e3964236890b0aee118c6368ea29cb30b0c48981bd2006243a236c2c3122606f4487846318da19dc151873b0f961b442368ffd1c7b3ffc4864c6d8cee148433886731222241c48585fb0a5614d448489051f56183c74541bd88c60a8c3368ed7037a1942236c46306c231b448841bd8fbe1f7423182a31c7a19b47ff890d0586244c346846d06c224440de8b269c7b19b4347869109ee13d432883210bda01f431980e90c6111b6151866d1c7a0d1476b8e5909ee3dba231c8ff0586244c2909005121e402c485846311ce06b42ff846d122219a435783490ebe24346d98ce710860a6461a8651038a2c1a3afc2670f2e18a40fc8fdc88db17fc0d685210e7634341ae87c10f7e1ee4700872d19ce161c6d985b7121a18546de85b1120a131c30786951ff20c1432182be88c7401448782c31226148439d8e43122217ec74e890d0af218546de85cf0c5216c46a88905091611b41e8840f0c1e0d24231875f0d413a76802890f1c86244416189130a4236cc3e586d12011390e3348ef48c5318542e7863088db086416189130a42122c7d8864b0c9a19a41a08911120e0dc42fd8e4308da1a543148f41121918a639d8fd71b1511b610c82c312261cec2e785d70c5218bc4868d510496362c236844301c63a742574fb18916086416189130a421cec77a89110bf6390c34785b70b9e18bc48682471b6606a47d84e4389b213c448389090a22390c7d5500b8aee19ac68c5005a00a14ac484500986b21f1a803c73b1e35401616189130cee0c2c8018fbd8f9a1dec7de872aa0071484800c37d1df12f866de8be09fff15e43284ffd8bf639b62dc8e6c9ff70e6c3424ff99d021ae27fbcf4f120d34a625286308a7714ec6944ff58a6e1b227f9cd731a313fc63348e4a9aef142c2138d769fdf0f842674feb9b663fac4864fed9fc6241a7f5c5791a313f9e29489049fcb0df46b74fe3858a244428a8e1112053a7628682c512221454481841b1b3d33ae2bc8d1919d6244c38bc537070e1c5a675c2c5121219a4487890709b619c447f873b0cee0c2c671c6850f52339c74e4be19e2a2412411ccd517c2338a1c7cce71b6506f6182867b0c121cec1c785df0bf6180c48588e71046243c18588ff054219cc0de82df120e0d241af890106ee35bc35d87cb0f7234143518f4f19d61434484814b1fc314ac28348239fc216dc7f2890b0cd6208a7f0c3050cf6182439d8fe70baa242c2fd8fe11c02161c7f181a9056e0d241a788ff120219b415182de9fd3078417d4fe7860a0e3c2fd890b0cd61a427f2c5b70b72243c7ef89110bf60e3a7efc3051bc90e3e39d8fe3071e3f7c6c54fe38e7638a27f0c7c10f9e1f1c1c78d6e9f6f17fc18581ad1f6d16263e6877b0b113f7e4838fd78a22145448489031f9b14ac7084c6d8e760d7c74688e68e571cec34246ab858a24422c4cfbd0d010b1616285190d650b167df8669121e3f3435583490cde242c33888ff120e0c2c7eb890106c6242c47381ad0bfe1cec3ee8fdf0f621eac700872b0b0e162416285b70b7212fc4868c6d1aaa381a7efc73b0d06398c2db890d1c0e18540ec86330c623f7607482969faf3f3414d8fd70e6e1f347ec891306ee3f6e6b785e506593f662978d9c9faf0a6c34d830b1f9a15cc39d84b78e5a1dec32482c1096e1a12713c30b1c4d3f566ce89129fa706a40d6859512153f4618586829f9b19e47e6890c9f9f19fc2604fcd8cee244c299c5331d1d3f2e7968d6e9f8f0f1c1d884ce8f1f161421d875d8eba1e3a7e2c52f0d853f0e10181c49f83101c1e7473b9f8a244439d89090ca63efe28c86ac8e773f1c3298fbf121e1ab4357873b11ce0d947e0473b8e7624041b08fc08e77083c1938225069214347e189130c7a194c1b38ed709b2382c6ce83710a420cb439d8f07830e3c1a702ce0507453f0e7e18fcb1216198c4834fcb9f963f067e088fe9f973f144888fcd1f96239c1b28d2e9f9b3f14488863b0ca61abc1b0890106ee1af46c38523121a36f44824fcb8f9634147e289110c7a194c357834906c224041bb8fc9841e0cb27e3c9111f8b197c4834fc39f7e243a7e0c667120d3efe32c89069f7b136c4834e6d8f9e1f34700877b0b0e1a0c0d48e6c9f7714ac2674fb98546347416f8141021d3d2e7a587cc9f6f161c34187898f121eaa7dac1471c893ece6738d6e9f632cdc2c34faf8cc20d4c3504fad920e3eae288865f0d3d3ea62ec800300f93e9e1c98ccc8237046c2684fa5810e035c69a80ab1eba02dc20b86271da13e8e06c818c9f4303ac0844f9f8bde11427cec3e7075a041c7c683be8e9704fc08741cf8b3e) (q (ReplayFast.packedGroup 6 0x1e403d832481df03bc3258fbe9b4b04e40c64115827e0452089c0f5022516f6201828c8b7715dc2bc82090bb601e419240ef8b7603bc6d285bc9bbb15dc2be8e9c9b4b15dc2bc886392ce16e44b245bd8b7a2d5a394cd250e5116f62dd80ef0cfa0d942f685f30aee15e47ea85db00f2102c20383250c6e090c22888630b7a27e2431cb4b168210cc54c46cd86163d2c6c345bb81de19f42bb85790b761b3420488631d76176a561c58315d1218e2dd86cd081203bc33e83650aee15f427e8f1700ee05240e18fb10aee2c9c55c8b071fa60aec48f47718096011c56146cd8b7603bc33e83650ee201e403d840b064a1b323b8c3650b7603bc3b88fd50bda0a4c319479f92ba16e44ad47718af215dc33e85db0d9a0c9409d84718af215ec26984d108e20f8a2ddc0ef0cfa0d942bb85790b7638f47a088631b76065c03c80770bb61b365ab8b4f0cfe2c9a2dec30b164d16ee077867d1fae17b42bb85790c6218dc149840d0bb516762bb857d0406070a2b8c5fd077a1dc21d7cb41097a2d3a1d0cae9097a2bba160c4771eb90a2e14a863681df3f747d8828b06c60d94077428d8aee15ec1e5418b81c618da077c34901de175c2ec83af051a0a041218295051e18bc1d0857d0af20784325818b0b7615c4405880f0b3a0b022ddc64b0fc61f9c2ce81ca8317192c3ee87df031616766678d4d1dda1a4a2b8c29b0b6e08441b9860d065a1e7c69287410ae23d642c0c305074515c62f9864b009e35346d2807d08a21fc21d0c57d0af2078432587ef0fd60e8403e428d8aee15f42ec81c30bae17b42fa8637049200ec22580e301560a3400d8570875f17642eb85ed0aee201c40483af0c6e3054071828d0ae3333c72143af8aee20242bc88070afa192c14a828f00fa07841d0cd4d063e3d62077c3490bda17d42b885770af2192c348868f0c6218cc1828e3d1f7a0524204828104860a54147818b03960b041d08f1501de201c6ee43a18fde1fac73740ef86e603ba160c80b101e01f20e5c7e30fce01f20c5c7dd0fbe01f2077c665053616f42dd869b042218343d787390e6e3494392872d0e82096c12e82c1057e0e8402481cb0b3a00d40958581031619243be86d901de0ebc04286cc9fbb3ec4145857712e215dc2bc8fd31faa176c03a8079081a102c0cb8fd7969e2d2c2a48af49fab01cc03b82930412065c7214fd38bda15dc2bd86310c662d5c11f8b070b062d04223840307913ef614982090c653ec632586ac9bc7193c6f148af807a22ba7d6cb05156e0aec5924f4180d201ac0cb4f15830e2bca77ac141022923463e58d05065d0a2e4b4828b11a13a2e592839f1631396620283ca9c7b38f40a28069032d0a2e745828b1cb139be0a4807d040a3c5272cc377167d0a363258e3d1b761a4a145c3650bea15dc2be828d1dea0a2c0e1828f04910a3635b8363071a090c2f685f51c5e39bc1b28191051a390a145c5f51cb20a2c78ac20104913bd635b836307193bb632785790afa01dc0a481e105fd39be3258e6f09ea1a3a737ce6905de39bc34684d29dc7175c3184de18c96102c6f04e6f8c9639ba76bc04f00a6135a146c5770afa0bb418e81c31dae0a344018cce9daf17b42fa824904f200ec06b8cce9d3b08040e14e598c961a4c72c8de49d170d8c4974e5980e6081c6dd8e4395ea2c9c1cf8b1c9c7b218c6994cf5851e18ca468c96d0bda1b0e29b86c2915f03d40448d7290c701cc07280df18291ad633786b485b7011c16d8b7c8b5716ac2734859857616b60888b6e85b701245cf804b176a33d41788ba510b219b433984cb177a16b420083fb17860b6c5d845ad8ce619b40248b9f00962ed46e28bb10b5a2f0c16dc67f11a222bc5cc84bd05b62dba42cc04b176a21642658bbc90b334ac5b78049173e0bc45d28cf500962ed442c84bd17620fec431485980922e7c42c82bb17320b9c2c6866b178619fc45748639a562dbc67a804b176a1e741d88dc50b16218c5e145ad83fa16b2468c67f0b0623426e2c3b10795363e3a7877890c733d40248b9f05e22e9433f88af10c612f415d8bb1173216441e54d5f8842121267ac049173e2aac7b54ceb96de0aec5d24c61833e06fa1a0c0e11a690abe157822106812d9e5b38c61045231fa636c0e101d21142395c0d91cd511b631685f888c717dc28542c586fa362a0dec46d12120b14482849f0c3206f467a842102a2121405b80db18250b162368909037a3fb4162891108c6244c395890d08da24240de873b1c22240c300869f0f72339c2948db28e5715e4231891308da24241628911037a241c7f1872b0ca20a8c47f90070f72339c2948fea8e57118c48982c512221cac47f900717c31ee4473cce70f5714a478a472b88c6244c30782c512221cec339866d1216243c77186770f72339c323c5290d7111b623689068983106c282446d88da23fc1628911098216261ac8f4e8983118c48985270e761efc3dc877b19ce36cc48684c1121e19dc26d86b90d02183c2db8ee71209130623189130a4e1ee46738db317c22432236c4631226149c1628911054611b4487866d120e13043dc8ce71b6638f2260c5110e763b8c48585d5098111b623189130a4e0b14488873b0cee191c2db858908c6244c293846d0da219dc16289110d7217747d6464788da1b4448384c18e7614447d58ee30c06) (ReplayFast.packedGroup 6 0x54a870ceab1d8a437e20383c6a1bb105c22950db9cde350a86cc0e10159326e102829697a32f4c25d84bf19352f3e5e784b917a1435e10c82a306be0d1274cc35f1d3143560b28b749aef118c6bb83449df70e2477d50d3811a02aa7ffcfff01120932868c0e1015d433e2f7844e87670ecc1e641b9837200ba67fc38519fd433620785f880bb01743ac8492a19701d4864c0790319431e02983df005d43160fd81e0a187038c8314ca1826e0b8a64ec0e503192f4e6508bd3097a3272860c33b0a1142fe13b8daf04fd1d5621a8754a17b118c6bb83469f0f186420b8d0108fe40646e284509ea30a8c7c380f51a3a3d441704f8785463ee40e0807704023e1a2e3c6150c6a171c70350bb83be3e1417d85b7060a1a0a85cce5f017e02441a250b7883636da73dc7c70f723494673865d0bf639ec19886430bca35ba7a3c5fb0cba161a3a1c6770caa1d0c3a086d119ce3d1c35050b5884a1412698c41b1aa1129e2538d309c4f186429684848e5308641234351869606b41a887291c4d41a61ab8283041a388a830c35711e11e0e21087829f93184429480b520d21b02740ce811add37b62558dec86a30a6c1a88fc883a307940e84f6782463d9a7d4c5d71f51363e1f88d8e8eab033c3aa4e7387ce39ca164c14105913ede3328fb69c0b0d2c702463f8cee41822f0c5e10c7d34b62018d2c9bbf013c6ef5011825a40421eac3f307a93b4e2bb8ed2a0cf10948334ffd83ca3ff2859c12b020d3e561048f94839f07ac0e74e638cf2398a75cc5251d714136101904ca16311dc723509b8406426a239c40108e53e0e1b08f8280b7080c02d4f2983ca3ca27c9c1411f253c9e0ff8f269c9314b472447658cf61d923d6c67b0f591e9e0fc87a68f1700f43c54901837a2402850c0d7214140660439018a11704fc7b742db808a0b6a6e2c3fb1b8902ee06b80ba9d5719cc7554d2787fa349a6aac03f1aa90a9e153908a9c4f196c7134df1825e37c2702c3731c0a405a857c1c705f53b561478ed4a15b1cf43e286a2a157112c31b4469816a184c1c185290d821f3c392876304c217a423450a9881a13f26e6c2051b99429e0ff81bea14b16541e550a381c602ba826c407209942860438f5d0c4e02da84fc66b0b29427606e84771ca53d362038f4ca137163c0e14f3b81da04bc79d5099826a1b72003c0390e9a1b7400383bea12f0384831509581b639aa849c0e308963d8a848c0210795423e2f88246a11b0ecc1e34d2d8082038c224807d00420f222d4c2071a59025e04b80950bf111ce2d4847307c5422e152802ea11311dc843c0dd095d421630c84170bf1420e285814f005d377e09c8dde9b1f363c1df508186b20c2c3e38e671cc541fe20b8d0120fb099483dc0db012541e6208843aa0ef19a473b50758af615e4267907387fa0f8a13ec13f031909d613e85f104e941c63e986bea0d341a40be506f9a2e1542836c0d91ca541ae29b8504a0d31c2c3e85067804e00ac0a98508a0cb037c831c0891a69418632a8ff8a0bf256428a893ea04f18542d84f7382463dca3aad02708b61d5282ecda30ef213aa82dc3c720860ecc23f5059886a415e03f80c3013d41567c080aa87ff0ffc03e50538aba063a828c55703213f560718fd4a09f15840c7448788ea02e208cc119090e0f5a630c02b18c141362c785da9b1f363c273504b829240ca824c4070795346e68d81c2a08f037c0554ed385423b4a822c3ab07a5410e1d883fb078d41060678433013d40be040809e8eab1da43b387550dce40bc1f483d2a07f082403e503d8baa18ca81dc2f50ca140e622c8492a06f021c06b80aa85d30ba4328503584063502819c209064940c621c83bf205f003404f502d811234ea803c0f5200d40ae00a801d00f940a6009801b00f903de07b810ea04f0fa422d8492a04b003c00484390e7e027a811c439013d4086038807509f9407e1d983c8a03b1da43b386f50dce0414004809e9ab304446ac80f69ce7012c1d68e7285ab08242ed42c982220b2416a8650a0370b3c7304f7782563d926a4c2cf1a910236045808d0bf13d9e0758f7698c3101c7b341f783ee31827cbc0351f2d0f561d6859f07a9406606b8d349e5f00ec06f807c88df11bc23c85f88c47188c36444818902105c23f8f8f0c4e3cba80bc34b06e61eba80ac6550d4109be1b28f8284cb099413785f8a02703b425f8f9ca02303b415d8104a01f155c0c7458d8b1a0b9a806c02d0385402e0769009825e12ec6f8c1071be2139a803c143021d06c60f281990361401622a84ae9a5b03a46964fff848e093407080aa963f0c6c77a4af9811e35ca558c5f51ffd1cc63988af9163e0af45584aa7818a2a9a801cce70d793ffe1268f53049537be18d8ddc95ef2bdc6f78b049ffb0af47944fed807e00ec1264feb810202727f1cfe3163e0e745884fe387360e7c5894f538aee15f47a94fdf828613f27c3c10f05c12abe06a80c7154d04de09b8f868e631cc455982b7155d1cc615c82bb15f50c566d187310629065e06f81969fbb2b94573839915c503be32580ef0d5d3f5622580aa9fa70d141c64af783e207ac57b4f718b72281a548c0cb01a62a427a5c6dd0db21ba43798f709e831bcc0854f15928616e44a04eed803601840554ebb85a6377205dc08701753a7607684ec9cdf01cc03883249c7b)))) (q (q (ReplayFast.packedGroup 6 0x1ab23d0cdb90f412656185867714c126361ba837d14552616020803d179d06e62ca81b88e3b0b2c3284605880611fa1f2c5370a150a7e82f896a815b02b414f83e50c0a24741ab88f287cb23cc05682c312da0df4056829f0c0a3ecc1618cff1dfe0f92302c2a9228a15f42fa8f5106890f9613189e7229229d438e8a0a853f0f94801829e87cb02b467f82630cb226544d789850a2a39343dc8ce707ca26c42f3c67722590f9616180ac853f02b41318659053e19dc1f2858b8a3e344a1f2ccff06fa0aa485c89d9175244e44f2429f815a0b0c4b640ad925e445c85685e1015a098c14f898d132a4514769857b228e26aa1d5c03f007a0b9214fc0ad041e42b41bb85e10d6e098c32c83ab0c0a162c1f2838d015a196413190ad06ee17841d5861b053d0f9685685e106ee02b433b8b2907ca45144de89ff0c22343c6b7814b0f9634142f3458b8c1e104432243e5a15a17841bb80ad04c62ca48a283e5140a0ef465590431f82064c7b88cae87cb3b4c2c543ab8cee27e433882a11da6194452285790bfe291c7368d86815b3d240568263142a28a428a913e815b42b47a483770cee098c32c80ad132a26bc89586011b123a044d6860f03260f844cf40ada15a3d2435b837719620e3432c82630cee0ddc4e686050bc2281c52d83bd1966410c7e083cf079a32d465f807507ca100c20280270756012c2e185b9015a32dc65c83d716d213843a98f9894b729cc89c8d890c1e28265388d9714b5281e76991071412362450349cd949244e430886090c1e27345238d9714694526525867105423b4c3288a750af6451e1de83cd1655451633886f88c4714e43115143a086324a89fc51f197544c608b84d0a25b0dec5125003a00623ca778c2831de11b2e2e58ee6853f34bc89386af196619c41de8a04853b0a7c14e86cb0e1a06ba895c9af130a180479e51279f820f3c88cc4030c613d268988f48a0070d6c4b54eff8cee24741858efe9e23400c3d44a258c2235ba4ecc61113b1098e856837d0836098c28d8509144a044c2828521215a19dc32c86bd0f9a1dec78886b30672332c5ed84bb22321a127d9c5770cde346278dc2a9070a36643d28d729e2342b42c58a25a256098a2c5c92f0bc22472131d0ad0cee106c32c82630b160df45128f1b1e22143473dc9091f6639ea788c37d1a26397c4b5891d121225347888359016a0ce45d44f1b8cee1964284850b0a1a148435e87cb0da239ee4b58f1b12392896856841b04c6162c1be8ed30cee106c5128e7b0a1a264648489911f6718447d987b89cf719dc20d85050a421af43e586d10f9a1dec6899005029625ac4028965129a242478887c71f9242dc1cd86151cc6259a512c5090a16143429086bd0f961b444c8c96b1d3625922c5cd99070a0df459f42638cfa44940c890ad06fa2644769836b04c60e346589127125d098e1b585770836186c6a385f9227e44b4131863319ca399477a82e919722f642c584bd19652646892837d0cfa064433b841b0cb226441c68c37184a28940a5892f069e39ec4b24f119a26397c5d6894d016a2422512c6770a12142c2868521125e1af41a78f109323064420d861b228a28940a589910a421414286892f06da450c88b87b9166a34942fc820b06612896284850b0a1a148435e87cb0da2450c51251458c36351c14785791c8618cc31b84a305a9450e0c8836d222e30c43518c24a15b44944b645e78bc2179a6a3c61b1a8d264635e87cb1a0a1b444c88e8d1d5228a24c8c9af13220d3c6814eff837a23cc530c3570f6d1c76185835720d20a0c38e45e186ee19dc34c85e08e8b1cdc3e68fda8bcf3aa44c645e186160a6c1a58745096e179c2f0474586960c2c1bb87370e8a1f3477f83a502b63be24f2ca61016a27924ecc60f13b11ebe85687aea2832ea40b28c30a27f44fc5048357135d44fe1ac835b131944b68968cb1042a0da26ccc61b1b3144f665c913b996612f45ec51398c060d6c7404ed18c363b4289bc40509f944d60fc8296a0ff41fc5f15133823a42a2898c34f069a26ba897c60f1d0144b659f85f8829f05440a78d72a25719c4725512989460f2a893c34b1239449630b86c2a24732f45d481771801029e24e80a6a207440c1a35121867a17e288fc375066140160378041007601a48028f20a23b127420b8450a237100c1e74a2594523a6c51251198616247288bc34d11e544561c48cfca22710141e74595808200fc2cc41b983721652888c4071f8d399671e8e6483b742fc0ed8d7884ef087430d828f1c5e387c1c28efd04ee05440a781db1ae635e4768510f894a145c886c41b08a5442e28a8948a2131a0425c85849f9f35741de8fcea20f172c7c240a7882e186423f8d011b8a029c2284f518c9615dc7a840a7814a029c05b51058dea1da2881c21906dd0a9e1538650a20313c42684ff3829e3fca12fc3bd20f10116024804504bd43fe02880530b6937ae6f58492a1fb145449441818296060287dc0ed020943e61b98211066143de2ff8584a1eb15d4305877ca1e70dc485d50f18c4e10842fc50ef83be0bea876cf8512f543ae0ef82fea1d3189c23f4bd3838e0c1417d40118e26004225bc659096d2f4620283c6979f2f445e78bd2a1cf17dc12650df807e00ec12746258c4a0e2c36445958e0a437c2ca50e5869a23ea871c0270056) (q (ReplayFast.packedGroup 6 0x45741ee86730c42270c4e789910ca6192c4ed8d311281276e74688f48f7b0e1467f82d10f79273e4e188470cee0f74329864d0f7e1dec1c290ba93870f7442386770ca619344e18521139e1efc3dc877b19ce43cc35e49cfa2ba19cc4c889cf1f9a285a4e7d15d108e26444e185210ce6194c1bb834f0d46340c286814b0e8e25024e1c67307ba211c4e18e1122ba26443398940938719dc329864d0f7e1ee43bd8ce721760dc46b7860f1b2e253a4b7c187069e3a820dbc33f1b6e3ffc0db8d788f7b193487743dd87ba457433987bd015a211c33b912d0f961b443d7c9910f5d211e339912512e91ef68928e9e8f5f3f344a043dd87ba19cc48543dd9b02458c4e180ad07ba1ebc8ae8673070a0dc4498896f1b0e1f2c68286d113221ef44a0814b108b145c3a347af87ba4574339864d06fa1ebc4988e9919fa0d2442387b919ce2112423cf3111e91ebe8ae8673108a1f2c36887af1322192c4a08d4711e921166c3896e8b4f1ee4673864687bb19cc4e180ad13d219cc8ae91610a42211c42286531c22273c30085151322362c3e083710f2a42bc26c84d1099e0f442d381c705ae14a44ed42d78c9a127c30c8d5f1a1e0f7404780f902a600bc157822105ae069a857d1610a4238444e789910f7e1dec3e087950a2a194c3008d8b06e219dc3268685060a14a44ed849f0842186423f83d1215e169a8b0cdb30f961b444c88fcd139d270e4e18e9f9d3e45848b1c67312e945868ae84db0cf2144488ac5271d493a7e339896e9387136c8ae853d0ce619c488a86171d3e1b1c4e1852522be276a74fc4db0a423fd44e1c511070e270c1a781871d3e3d3a88ac4db22ba14443128521222a3c1e78387c2a22b457433986530c9a1a8c1a4834f222a24c28afcd13014f147c0538a14a16f42dc28f4caf870a0df4657515d8ce219cc4b9515b8a3239c28acc6691f7d3a960c3837d1d493a46288865f09b619dc7485157811e3942690c1870a4a34828aac4210a7214128a9c0f5011e054a611c37d18463be28a8c5291b2940fe205903ea29f2f040ae8c08a29b0c2c32d8682a29719dc35c514999ce44b28a3c41b07c945161be8938a27f090c84b512f8cd21ab2895cc8b179612f46424c3b9876313425e8bc6821b04fc0865117872e3262880c6f70211439620b849d089d01c601180710221438624e86190c613a9e10e8ea6a1733d1c6fd8e9a946b186c10a828f146a09e2522c29314893b3e1a790e49c4f127c7134a49885a2922331c6631d9d169e33d85a69323197c4c850ad8a5644026aec6631ab93e560268f948f131e24731508f82563e5a82fc52f0a3214142f78fc49f1f10242574d29894a114c22b8f8f0832412469450058836146c2825003894a18da232c60b08c93f6e3388e769f0f3e1c74d4f99877a3e627dec52512ad3ede2e585969f0f16e47c34fb38a5610846898fef0abe3a4a7ccc48d20f117ae2b982110c2617f475c84110bd53e1e7338dc89ee308441964e79869e39e43514f57869e26027a8ce631c0e25727a4c34b12353bfe1a582be9d0b0d2c4924e7b87620f2267ac61b19e939b630c84829cbb122c31a4ccb8b72332a72dc6010bf62502525c5730bfa292a67cc4210a5a142a525c69b0c2208443be473794961cda669c77b0e89332e32b85fd0b0d32be6128e8693bf148c67c4333864e0d9a11bc3e109ad084e30889de835f17bc319419b846e17e2008c5730cb21f3c3e687cb1c0219246828d5d1d9e12cc25883330b86066c0d782130021277e30789de995714a466a4bab894a18e21edc3db0b6129ce72f8a7296530b7409b84d094e702d42948baa94e3146c35949ab93561b0a530c51f0a0906e633981b881ff03fc16e4a5b8c2a172c2d84a47803a291a525c72d057d2926020803b223a4012523c06302210ed61ee83b4948b08048478fbc946b40dc1244a2b9eba42742294a298cb2397250ac49d1f0d28260449046940f0dfc30882111ead281604b81528f430d543d08e5a814f344c29a80a70a3d27fe2f8824a93f3339c6928fda8c8f183c32347658b721d924eccee71d0a3fba2d3c6090b4d23761aa820f0c0623724c6c41b20d51ebe1aa8f308e0f0d4c3d7426381b202e2056c9d9131a1c1c05683630432098c15483451ffe06a467f86591f6627fc4fc893e93ff276433b896c93f325b44848965225a2cdc767498d93b21c1c4c682630cb2147c14f896d0cee27e41be8e7a93f30e141be8cca93b30b0c383c707125d264628a8e4c8e0f26444c6891d0bc225b2155c2ab0e0d264635b90ac931b02b44f289f9015a098c4c6835f1d3233fc1b8896d0cee0a7c7698990931b26344ec892e931b098c28f8d13140a27e432c8a0704c60a7c28f898d20ce332c1e6838d19a60ef44ff4a07949629145248a15146a19dc2fd8377225d2816131851f015a419c87049ff8cb229cc53a85150c0219dc7668d8b0a5228224fcc0ad04c6279428f906b0bde1b0a4f2c0ef228927661a7896a939b32e465f867f192926b670586c3067226ae2f783e4815b23cc05689ab06de0d9c1618fb312da19dc77f891d12ca3edc2dc85b7135926f685190d10c6d26ae05689ab06c2098c28f86590586344c4b6867712d623cc4a6905f0c060df42948ecc935b3e144b349ab815a0db413191451da615ec1e68b41127e0ef44b2499f8ce2) (ReplayFast.packedGroup 6 0xf740538181002202cc05686771df20d343e78e0104f216dc2dc89b50c2a381c7c285b1038e261c1e883e108d2268a13ccd5d1f9a2662008c34f0692029c1ee86710c960ddc77c87cf0f2a004414782150c36092c7d28279038e077c3b289788023029c338834f06ee3be40598181015a0f74159891100223f344a34011842218443e787251c0228a46ae801112f216dc4aa849f0b8d00463e78e010cc600dc0d485fd044a0d2433b86990ae6183c2088a4b0efa082c194832b048e0044147884c8303029c33b83dd070206041c48381069e06060c0892c87131f1c3dc8ce707110ac630a81b6830319c44b0896f01660f7405388850f961b443e383490f9e38042868653030210a43fe88011d1a0ac44788e99062a06dc30a81a9199625720c0c37d127a143405386770d7a1f343bd87470296106c1ee80a70f8e19dc329864b12b23444746894b11e23b446a881bd0c2a3f244ae839b1cc502ce053867707ba194c32581810dbe02cc286842b0a260df435e87cb0fa21b4438587c706921ff4400893d030e3a34158841b11e2052c6cc878302fa06f405a894a88571b7c1c040b3830214f4338896f195e029c0c086df12de19c44f08edf0fa61b543e886d30f9e1c9470083830c2222c445a867707ba15cc32981871d4a153c27184e50e26435c4d385ff041a36fc1418cf3016a02cc1d4867f0622161421584948e2719c429e80a70dbe25bc4f08383030e19dc0a58fc90e2629624b7c0a70cee0f7432985fb06fa3b3236fc0a70cee136c75281810a1e144428680a70a7a19dc33889470e8e30940c8814b06fa30dc1c2871312223f244aa45b387a211a20c0c3dd110a06042d987cb0da21f1c1a7892c8b6706041c0c67112c1060644287cb0da21f341ee875d0302029c1ee877b0cee37242dc85b70ce209847c2891084c319c44bc41818ce2029c44287cd07ba1f2c368875d0cee1dec26d8dc90b6e16e446183810ca61a1418287d10e161f3c3b187250c9a184410886df016a3ae413081c712de16cc5288ea505fe106c0c0496f860a029c33b864d0bde3a9417f81818a1a045c0c085088dbf0f7405388850f9a1dec33b8dc90b721f2c368875d0ce21b7c30a861914c51b7e05383dd110a1f343bd86771b9216e43e586d10eba19c44bc8671014e22143e683dd0f961b443ae86770ef6136c6e485b70b72230c10882510702194c34285b30b62071c36f86b7071a3e9c2638cc8918719dc49986150b6616c47c281c707a2271c77384691441221680080a687130ddc35e40a79186285c1ee80a7110a1f1c3dc8ce70cda0e246d9896f0f7a25da4b7c88512de0e241ee8a17014e1f1c3dc8ce71b66230c33689331b2e1eac50f4389814e149c1c4496f8712029c2938a1707ba029c44287c70f72349467388a09187285c1ee8389014e22143e387b91a4a339c33688f90a4e230a47cc5271141230e49a8edf037922861bb821e9113149c76f4885942e0d6c4428a170712029c1ee85fb0cda192c47c895f0f063eac5f08952910b19b450b834f12691d762fd8faa8c471d747cc45e586fe1afa29cc50b0aae142226ec40f0a150f961f082371d263c3408f84228713029c336838912d2285c336895f0a2a285c1ee8e9b0f72339c2fd866d0ca60df43d58d8b12a63ecc4bb43898cda33f44b443158432271210fc6bf0d7a17947a140a78cda25fc7ec866d12d219b44af80a706ea285c1a783dd0f8e1f1436a8187074e0a0428887b91a4a1f043ad86170cda0acc329864b1fea0c540a590f9223e082c6a285f9043e0e2c4e9431586ea0d3c3e387c50daa061c1d283a703e60a0428887c30da61f043ad86171a1e451c1f2821f110a222451c85250a9e25bc247849109ba0c5210fc40f0bf60ef44ec843b0b6e3972053cfd90ce619b4338864b043e230c0538a1f22aa14e42108a150ce219cc8af40a79fb219cc33686711342273c450862322aa14e41c480a69143185c450889f1fea42dc83549cf8842254a4d0cfd9142e19b432690d71df627742108a57134214444e749dd8a12142c2868539139e2682461cfd90c2e19b433888c31182297c513862322aa14e421090b70a15087e7ec866d043e25a24e2d0d706be3ffa10fc9e90c2e0f7450b85fb0cda192c2888e9b0f821ee43e1875b0e121b4c7cc89dd143235146c889c5043e14940c3854d09b214dc8a38e5109a136466db8a1893bb0f7450b85fb0a223a6c3e0875b1f321f0c36987b90e1236444ee4db78a4a061c1bc80b502fa052c8a34d918a4a061c1bc80b50a9a05fc26c85372261277630b866d13ba360c4e949dd8c2e192c29b8e251fe9273e52f89cf13b9285628f8ed114291c4e33986710a6a457a0e8c7150e2607426afc6990c1e10443be87390f9e3b941964d038322147c6284cfd9f9a251250bc66d0ce225f24f4c66d12bd276e28f915493b314546ae8dfb0d4d273e0c38d9087bb19cc1ee866d12e1242e1a790f91b724052423c14b0e8d0f7633983dd12b51ebe3df877b0f821e5433c86530c9a168c5e986828bbb186c6a243dda2ba211c1ee80ad0f5e3eac2ee8f4f0a4e19dc26d86531d221ae43e6877b1ff51ebe32988470cee45741ee80ad09b61efc3bd86850f72339c29386771d220e5435e43dd8f5e1ee467383dd108e19dc339912d1215270e32989d88f5f19cc3d7915c87bb))) (q (q (ReplayFast.packedGroup 6 0x444bd838b05a20c540e985b704be00447738956871700444b143898c6218cc07484ae8327064c2a7432b990a160c62d4315814e0f7400885b912f616dc81386731b8a106c2db86151c0e16bc18a863508a2077c636823b22690c5616880110916129424e896307ba17ec00880a7015a02c42888fab0f861b4c16ccfbd0a950b4600886711301097e28a841107ba0ef421485fb0022029c3398e9b0f821efc700875b0ede198c21e825f1f3206a406780ad062a0b446e283b3079a0f3c6da8fba85a30f743318037014e35742e185c100220ef4159865319660b4416c8c9f17ba3f3c18984b3103e390218ac34f06b623f418a893884c3399c80a41d38022252430e80a703a609840e98533147d074e336838b03a6284c1ee83890bf6029c2b98537065628cc34b834f202a1ee431289cb12160844309814b09ba1e6a1c5c66d07161484292832b12750e2e1c48511014e136c1ee8f070eb90e26053866d0ce2290429980ad01621d241c58187071214dc4ea89db147602d421590211d6202f45c9442b98923c3c5dd43898a4214941958a3a84c33f1405641d380221c5c4a441938f763a6a008c37d0712029c0c983dd0bf6004429081d30a4e02b4708865308560984688850d1b16250a130c42b0712029c008852103a6149c0568e110a52098451b442b8712029c008852103a6149c0568e110a5224ec00885210cda0caa1c4c0a703260f742fd81d30022149c29485210cee19b432983bd0a2a26443e087bf0f7238043ad876f0ef6339c6ae8663145217042e1803708560e241be8d6f0bc610f421d80cf1bfa0cac40643898ca6029c33b81d303260f741de851513221efc3b7877b08561f0470086631aba170c2e087b919ce1d6c2fd80110a4e14a41c48037087a10ec06787f71bf910ae2708685025a13121c4c5e31fc9064e338866d0022148429483dd014e074c1c4837d0326255419589788713004429080a703a6149c0568e110a5219b43388a3b065629441be82608327064c6c3432b9f663b9c11b91331fdd09860088521014e0f742dc86770ca60982158c3710f5d09e66fd899083a709e40e9895884f3149c00841d383a60044294894a84c335d46c383d10f9a133c3bd8e8283a7074c1be83dd0bf6004429086531a2210842868d8b093e3a4c4ae41d383a6029c008852107ba19c4294837d14b234442108fb30c4e29b42dc8d7507a23a520e9c0a70022148433b83dd0ce22784896837b0f9a1dec2948a590842138c24f861908fe29b41e885b91ae9064e59b8a28830319dc1a783888167143c4a340b189b602b2008c88503a61f3c70080a701660604056801103260f743388fcd0a56098451480b106fa27b41c28ccc84c300440c9867114a202c4195838513a9074e05380b3030202b43e78e010c2a3f341ee867303a60ef46ae85b70b6237142958cd483a700440c9867101621ef44ea40118326004405381810cee0f7433881d306fa286c21586bc816302c41af80b11d320dc43e6877b014e02cc0c080ad08d2192c0c087cf1c02064c1ee867104c234c430a897884c308647f690d71d3227140d4866311220ac452840b18326029c0598181015a19dc1ee8671016209e42db85b9136a3ecc13089a284f31f3c700827881630f742b980a70cee0e0c2ff8cf3081e18440c980b3030202b4338820d0f9e1c941418dbf1d7e02c4713895488d3029c33b83dd0ca616e46ba868107a213647dd442b8f9e38045148d5d0b6e230a1c0c5fb0cee16e46d987cf0f9a1f2c700877b0da20cc68848e9a832706040c980a707ba17ec33b86530b7236cc19587cf0f9a0dc4700877b22123b320c9c37d014e02cc0c080ad03260f742fd86770ca63b3428a8fcd12850cae6d983810f99098630a8e070b62071c2d94193814e0f742fd8011030219dc32981930f7a3e142db81b71d9a1af43e787cd1c021dec88441b78d6e45120c9c0a707ba02cc0c080ad0ca6064c0e981bd0bf619dc308837b1ff244e476683490a1a14543f887f311da18547f081b71d31074e05380b303023f340564193814e0f742fd80110166060405686770ca6064c1be8ecd0a2a3f344e041938d6e0e3405383dd0bf600440598181015a19dc329837b1d9a143428a8d111f9a28442958a731fc10046053867707ba00441c480a70cee060433880b3015a0cac35b832706620e3413081930ea20f747c285b71aba077c128877b0ca619343418681060a0c4418984df21d63f3408e84cd111a223c44580530b36174c6f68d4101821b6c36e87150ed2074c24c8c7a84c309840538181016602b4195877b0ca619dc1ee85b90d0213643c986090b420f447dd43318ce2029c0598181015a0044195875106ee0f743398331070214ac7e68cad14a20b441de8d5d192e330433f83cf080a331a1c0c77b0f26029c1ee864d0eca2f4c7314331814e19dc338837707021b043e58d0501660604056801106561dec1ee842b08d2177c2fe8331029621144a34469814e19c41ee80b3030202b400883770ce612540a58cf908d1138e29889c2892b0c9c68f8fcd0a56275460e83bd21c60f346604469829625542b988451222251c1088d5e8857029c33b86530c9a42ea1c0c0a706561dec30480a70cee19c4329864d070242ec4bc43818c222442195c3770f9a3be2194c4211c4d00461a783770ce2) (ReplayFast.packedGroup 6 0x19cc2ed8407081a102c574845107422bb43a4c433148519ce18f8fa884c317b4148868701ba18da101c1bb0f0a15dc2bc857d04060894130807500e607043a482d506360dbc3398a8315ce08b456f46738bda19cc07386368e9317b4579867301ce18d2130c225193609841b782cd1a861cc65418ae304522b7a130cd4315062b9c1158ae2840709841a4820284c306ec2fa8af511fa19e41254203837617d42bb857d04c219e41018ddd04020704166824a8cf3051464e4203837617b42fa864f0492080c685834503220bbc3958d5715822a8c0bb8b3084c306ec3c285f50aee15f45798ae70412080c1af85bb04c2070c124426183760c7c3c28af3041217b42f982950c5e000c2d98d41009a21442418a9f016a228a101c1bb060a1e142bb857906de26cc4db89bb063617ec32e89b90cf2098434141bb840606ec72146e395762a740ae8aca8db307f40f042df958e055456d41bb83761dbc36c864b0c9e0b7c6958731124d1b663b781bb0f0a0d2436c82430dc60d7c69589270be615dc2bd8fad0c5e26043a48949209211423a4c57712ea17ec33089d912c51cce20684688dc71b640dd87488db31dbc0dd864f0c9632841b7459d8aee26ec5078a31069a1ccc57d420384061dbc1e0c13919390e6603a818c8407378c2f6864f0c6e039c1018da505fd080e2f686330c6e102c2bb85790c96080c0fe81470d26176a101c5ed0aee15e431b86330816039c0fe8fa90bb506ee0dd8f530b3a1ec20ddc7bd03521e1432785770afa192c0dd82e1040607fc0e0828f052a33b417d838d1d9609f44c089751e8e1d443df839907822bca1ccc7c707360f04592420383761ef43c283990406207c36c4399964a2c641cc8b32837717b42bb857d0cca06ec1988632837719943de87850376207c37181bb0cca17b42348847881618da40fc7b1219611a23dec7bd0c961a4401f8de30bda15dc2be864b0bae1764198828b0c6e01f46a6876e8f7b1fdc3de880d8aca3ed23fbc64b0d251ef632586910c5e390a3c2c64b0b6e1e1434886c08f6715dc2be803f03fe37540e047498c9e0a3c149824319da1d2417d47b18bda18ca3c2c5b70bda1e1431947a7830e25b23c2c7850d8315dc2bc86c08f0b0a04182878506361ec400187a68f63193c2bb886911ae1e941ac83710f5f38ac3e347a78b6e1e4e2f686311bc203a466747858b6e17b42bb85790c9629dc47288e314f216e453d86310c6630d43488de101d237ca3b7c64f0af215f417e87a71eb11d965618ade8e9317d479582488e8b17d4124828f052633b239bc8fd035a25d2399ca77035a26ea397c1ad16091cb62bb89748e2f2c1c58e822915311c4e2bb857b20911b8e7458af28dbf037c13e46d99fc63f72332c5770afa08fc0ff81c08c832cd4593839b15e90afe2b08190841f0a6c332820f035a388c39782be898b002485944c382c605645548adb096303e457c43c18af217b42f985771226176c03a840b080239ac2418957016a2aaa186c77b0ede130c262864109620f0434286e3061a1b6233fc67f12d117462bb857b15e61a3482483a087b717441ed46d7881611a2360c97f12ea16e44bd46978be218ca343c61b1c6519fe0568a6a8ce7039464d467188123742336c0ad12d1198e6288ce10a9233721a1d103068518ee1b78cfe8c4702b4452460d86ba072a305c5470a8a33622f1d1490f51171e05886848b870aac32845b38bae176403e45b18c32014c02684171b51169633c8d088b43183c8a5459b82ba30fc22e8c408b0b173c2d84571807e40d2299c20d1b7d13963348d1887070e0c7e444e3873a0e5c65843ff80a60ffa270c48d0a26337226fd0170dae41a21eec61107b913763968744854f00442f98427054d12ce33d86c0892b15cc2fd8d7d0f8d11a62bc85770bb510f6107835506ee0f7639983dd0c7a3d521eecd6f0c761cca1c5c29b1dc20d4c33087368663080c0e04315811a02a216ccc0102ba2ea216bc089005d0b467ab893884bf004401f803d05c5074e5d28bff02ba30ba053c6170c61004689280110715022e2fe8d5d0a1e188a008c25f07ba0b4413c83dd05a217ec045825f0022029c32981d314a619e416c80ad05ae1e1c3d487b906610b6633c85111f0d0b5e3c280a70022022c0e98a530cf2225444983dd05a2097c33886530c9614ac8858e9b0f821efc700877b1e8e1a040d484d91f7613441e885a10b4a182c30681c7147a275c16b8421070a10f4768836c81ff357470087b109b6143c6e486410ae1022e00886711302029c23483b7085602c405683dd062a17dc12f80110ca617ec07f85111f561f0c369808b0916127416c446984be029c1ee86531f9a02b416885fb1e8a3eaa045c44f0116114221ec0a70ca61a0434184d9060a2ca218ac3150c96421412f8011014e0f7433886531a8a185430d8fcd015a02c407f8a6914f227cc2928679016a1a043d487b30e121b4c0c38379087715340be850d108d03fe05880ad0bf63eac28887c10f7e38043b7877b1e8e372434381a90c820c1407f84c2862b0b441a4825f07ba194c2fd87c70f8238042c283b7062a10ae252841b0a2e113a18ac3dd04be0d243e387c30da61efc3bd864b210a004405380ad016214446e486791a8a185453285251ca9022e2f8808b015242aa13cc2791ab9097e1ee80a70b72)) (q (ReplayFast.packedGroup 6 0x17cc18f82790c623784074902920560a5c107881d1e35083e18f80750bda18c46f085770c9630d40748dd305a20c6c18282810d5e0d2418b879310ee083c433431790d2083c43c4279837602bc18d8ef500ea06ec2eb828d0c5e03bc3258c35063e0c5c3468278862f038416fd0291a690b4603a80ef11f902be03a81bb0bda18cc31b857d0aee03bc3258c3503821ab41688e77095a3e440578693063e1c5c41a88370b650b4603a81bb0bda18cc2db86370aee03bc32586af05a2039c06e8e4306360d9c343873505a726c453a8a0b0e3e279a168c1bb00ea17b431985d70c9630d407781911c860c6c18f9029205634d473082d1118e23242d942d180ea17b43198e430c9616dc2be857701de30d40e08ab9030e174439889a884c310340e641bb80ea192c7df81910376091e2f686330c6e390c101c2090dad06ee36081bb0c5e2d5a0ddc5ed037618c40e6c20708d106ee0c885ed0c6210342ce418b96022a142198afe81570c2c702407580ea1e145ab407580ea080c0e681bb0aee15e410485db05be103405583af14dd02ae47288af1e7e193c2fa834505a22cd203ac20311ca07340dd85ed00ea19cc070818a80eb080c0dd831b141e37bc0e687850bda01d479282d3166501d610181bb0636283c18f831d11ca07343c285ed115e091c80d8261004618d403a80e3205501d603a84a30155091e2fa864f16660d141a58a30840706ec3c281cd04062c7c2bb8579062e08242ed8f3f00ce091c59a43178bda0c5c1028632862f3cfc5998821048f17d432788af068a0b42101c1bb0406091c16f83170bda446218bc28d04050b7e2bb857904120e2a123c203039a06ec2bb857b063a0c6c18f8d2d05aa0984824824685ab17b431b42d38c6609860708243227e0b541b442038406091c0e681bb0f620384121913f19363bf41b64247839a1e142f6864f0aee15f43258b3306b2249c1728f270c65080e0e681bb0bda17d412382611a16080c17785d70d1a0b7c169863685bf1a3418f8209007603846a084d284c3091c0dd81cd0bda09842eb868d05a618dc0708243227e0b5677e8c9a85a706ec0e6803b01c6333c1d788ba84c3091c0dd8209039a17b42bb85790b76176c36b835f00ea418c77e8c9b0c6d091e0dd8209039a17b412382610dae372c31b4261848e06ec18d836a848f06ec0e682030bae091c07084c2848f06ec6f781cd007617b42fa82470c6e1cbc0718b13199e0b7c1418e2f10a1080e10485ed0c9e15dc2be864b0b761b5c1728f270c6d07360dd85790406098416a8317039a0b4c18c904d0cfd0c6618c81bb0406098416a81cd059a06a418287850af22ccc1a7872d1266102c517467f8aee15e433f85da863315f42bb81bb0406098416a8317039a07041668ed50f0a15e451889f306e61b8482683188dc30e3459e4319840615f42bb81bb04c20b5418b81cd03820b342fa824b063223943d982d30cff1b5c2068278839b06ec101826105aa0c5c3c285f30aee15e40e6867f1e7e1b842ed86d7080e114439b89bb146229541a6874595162cac2198b2c8e6f2cd4397c34f06b6264a370ca97160a2ccc11689bb069e264a33fc1cd0406098416a864f0c9638821c5c4070bb509e62f9845116962a645a083af0e9107360dd820304c20b5418b87850be617d42bb857904920a3c0e685db080e18bc228838b04f20dcc1c68b3e8b3b3f5c33f43af875e2ae213cc9f313d6275c13c89e2871728c45168a1d04f2288a0e6c5f504920a3c101826105aa06ec3a2822505661e145828b0f15ee3ca40cc870d0dc207341c582ef06f22cf21c5c64f071a0c0a16ac1bb0f0a17d46ee85bb1c320da416a859c84c3080c0dd87850aee37bc18e831b063e09841c5822506d216741ad8b3315f6175c3398dd3035a21a2261c1bb0d1a19cc1d0c04f00a6134a1c5c20303760c6c2fa8def04c2386416fc1bb06361e1441b8369137619cc16ac98b1665098618285f504c20b5412483691376262c59a42d58aee0a4414a89891376263c4c983730e6e0e2a130c22506d216741ad8b34840706ec3c283a104c20b5418d84c303761e1410183a104c20b546f782df052a23f216fc5ed0bea09240c389b1095a18da16ac0750bea15dc2bc8e6f05aa2a5c16f88fd052a3ab216fc07319da2c3c18285770afa08940e08b05045208b458c80db155226044ba81bd04b21eba130c3a103760c143c285770af20b7c1128c9b0e5e1d44141826113d51d462f685770af22c6410488470bb509862ff89f313de27c41ad82608e5f06ec1128c9b0f0a15dc6f7831b063e1d44427885113d626fc2d9872e8ea306ec18f831d0f0a15dc14187511632175c6e9475183760c6c3c2871f050621a43398b18898715dc4ba81bd0e3e249a16fc1bb0bea0b7c01f806b106a0934124835f000636aa16fc8fd03760c143c285f50aee15e416f831b06be09340d4898112ea25ec4bf840b8f123d1a16fc1bb0406102c177878515620ce416f85bb063e20842d9440b83761e142fa864f0f4a3a646ee82490e8a0814181813b00fa36ac2eb84c316790e860dd85f519fe0e8447e828f06be377412443a1844a33fc1a481bb060a15e41b7831b0e5a17fc4c0897b12fe098680a8e671cc5080e0dd864f04060e1477e8cff0f4a35241308d4303761e142f985770af22bcc5418aad0412) (ReplayFast.packedGroup 6 0x24d433b8011122a194c3e6877b1fa1063e0c5892b224a24e407f892f1b7a24cc293818e831703fc49791251272148c329864b031606dc49981cf126a19a43358937125a24c473e85110eba24a43e1841b0c2a173c2c286d30bf21e742a5848b0c6a1144636823b1d2d073e0c580ff125e449449c85230022245433b85a10f9a1dec67741b781fe24bc89289390a46004448a87e90fda194c33d818f126a16843e687cb0fa21dec36886d30d0a1a0418785b90b7e24c43378937125a14447488e7d1e9e152c06982b90619063e892893901fe24bc334866b126e24b44988db31ad61d720c5c0ff125e449449c8523031624d4334866b126e24b4498875d0f72339c0db8d94831703fc058892c81ff14ac0c5893501fe19dc00889150616194c0e7893706b224b40fc87bf0ef61a0c2db818e83f33b747e690fc831f062c49a80ff039e24dc0c78931125a004448a835906d619dc34c830b0fde1fac329868509b2133c2688d2b03f224cc2ba82911c7a39bc09d807d0402165c7e6904285232f3425d84bd1dba324c3df8591096e0ad462e41f99a5624b470382f1179a12f47e69142839f062c49a80ff0cee004448a830b0ca619bc07e892d1262073c3428e630d06136449985b7099e13446e28d2b1c0e0bc45e741cf8f52339c72487ab1255063e008891506b219dc185865321021f1c49987bf0f721dec6738683225a16dc7c2890083170044334836b031e24ac2968011122a19a449b8359125a00440c5418f8cd624c400889150cd224dc1ac8fd912722f843e3418b89e2133c2688cb90f3a34ac89d40ff9fb224e207ec51901fe19a449a892d0cde24c4329892f01fa16e44998ee70c2a0f6c28d838881ff19a433785b7126a24b4498865301fa146405640fd81fe146c49440878be6021c07e818b0aba158c282418b8322021a07ec087039e062c07e80c11a85062e06085bd076e17cc2278f630a11046e121836e81fb1dbc0c58087039e030432781f908e203f4148818f09fe051c08d42918ac209a62ab84d083f32abc55080c91629062e04386df039d021e0e780750c9e15dc2be818b010e062c0e785f303f201d40e786e11595062e0e780750b7a0edc2bb85790afa130c57683d504d211c40288053153e031c5718f270c5e062c14888cc87ab01d42618aed039e15dc2be80f507aa2a7c0638ae31e4e1c321eac075039e130c1ea8aec8e1b16f48498af1155a12fc1db85770c5e062c4ad44c380ea030406480d5153e2b8c26187508dc311c416941f980463f54284408795da032406a8a9f15c6021c23890191e4e03f411286e100ea2b7c0fc8ae10332015406082b30e1a3ca2370cef50edd11c601d857d0af61b820e7c471039e0e2e1c584d2839f073c54c80cd019e01d40608aed162a34cc3b74471839e03046dd807515e9073e54c80c3019e01d40e78b4b0aca156454f871509ad073e54c80cf09a6134429881cf16950e2e1fe8470863f04fc80740758196031403a8a9114fa0c7c53f838b02aa2a021c5d09d02c22a5218fc0cb00ea0c7c548862f152e031453e81f9150e1c54547859f0e3e0134258838a8e3f16f42bb8579007e232c2c18a848717032c03a831f018a29f45488a8102b22a3413690b102b62a5203ac31f01a6030403a87650716021c5968f3307222ce2386cf9b0e1901d6062807515551c5623a81ce80eb01d41ead0930be642742824075810e0c7c03a8dae839f15e42bd907280eb021c18f862f08ee1c7c03a815b15b501d62be831f0aee3c9c043845908ee11d438f80c102b607e42de85ed0bea193c2bc8acf159a2b5c1ea81991e66167c3ab86c9068e2b54499871500ea0dfc0e7471f863e030456c8159016e09b459d431f81a20c7c3c480d3162a1c7c0b08f5d08ee2c5a38fcabf0e3e0b04568815b162d131637386f3098a027a3dec0cb1eee3c0481747b387d2368a3d8c3ed1b451dc606d84c28093012417887708f2703b47cb427b8ed212620fdc5ed0bea15e42be81fb03c2353c17680e904f51b0602786c08f1f0fd42498dd909cd1e2606880cb15110126025804916191e160988b208ecb034c553475183f2193c18141cd8bda073431b47498bda18c2389c6eb013916f65a085ed0e2616f4318473781ce0632398c3eb21311cbe2fd865d1b111cb62f985048e3f013c07c82688dc3013476446d78896147a360c0f31ae519fe2bb85791e29083e325820f0d5d19ce22590a28ba3008c3a542d789ce02c427542698afa15ec01d82d683f307e41348cec8b770204066809c8b3b17f43c743d388b20f4a261c26d1cd5102e06f8d428717021c054431f818a0344550431983fa1b5a169c2d302aa055c54d431780ee0632169cabd02d22a7a168c1471ac10a465758ae10b3e2bca13cc963130214444b6420f859e3bd20ddcb571682160c583418b8eca2bca057cab91d3a2b7203ac57d0aee01d407781bb0c9630d40e085ed0be6193c057820f1bc61dbc73486910d2604f4265828d0c5e09e42d98c6d01c2036c1488483194201d4734828d0c9615f42bb80ef186a07044ba864b0d2216dc349857705a2062c4fe8a0109e2280c04582d285a3192c34885b70d26266c4d284f11352022c4d8418b8e3e06b40c589d684f317cc32785770076097c46a883510ce3c840d6818b1125083e057807501de06ec3258c350bda))))) (q (q (q (ReplayFast.packedGroup 6 0x643088a251d021f2c2fd86010da23b747a7850d0cda10b443588810bc206e442a438f87020aa408183b9056a097c1af8349060a12d43dc87c519ce1b541c7884b10620dec757438f8cee040c896838f0f5620fa1dcc03b00820ee41bd84b70f821ee47008ce7144a361c33b88d90f56227c88e8ee70d96221c2db8d5d119d12de32f803b007e3a3425a834906b2209410c824c896b264476e8f4f0a1a19b421687f0877301b403583250206212c41c867706160d641c7883f0f561f343e5877b0da233bc76e84d90a1a26121c7c6770cbe040c01d8041223a20f430089910f7e1dec34185b71dce38a442443818d3a000a05bc0b70cf644b205bc013020601a405b8edf0a4e14a41c088bf065222721c0c2670b9e36f444c90ad09e20bc434a4355807e01047db43338082164c13388ca861f349467388f8839f357442a418190660c344164103830238540818e1f0fb104666e786be82070c3c035806900da01bc2ff833306ae06b40e78103102e06045cb806d00d601a403781cf0aea34343dc8ce71b66202a081c7fd030215d401e803f008219a46338bc9160e31bc1dd83b9097a040c0808c6b098e13243288c6917ee0a6408c838f10850cce035806900da01bc0e5430f900e06040208592852301042c988d283030604199830f06aa1efc3bd84b70985060619981810aea0a44187865500d601a401d804100da01bc0e7835507021f043dc8e0119ce168425a85b71f0a227488e8883077a16f467d83d510bd12d62ba8291061e01b4035806900de073c33b83550f72339c35e83710f7e1dec3e08e01066619541c085730302089434e869921ee1a0c3408305096a12e432482992176097c38a435585220604301830f0caa1a841a48cff056a0d52199c1810aea0a4418786550cee01ac034806d00de3a343df87b90ef6339c0e78db30b420ccc2db86830616172c4658d971135172e01f8041220e1c1442f4333807e01047c285971195060670f857505220c3c32a867700d601a401f804100da01bc0c0882d0b2e1c142db85cb104a20bc18586830f52073c1c741819c3e0ccc2ba8291061e19540358069002601b403781cf03020e0441781df104e15e4707821d21e202e2199ce1f10550c3e14888ad0cbe15d4035806900da01bc70f883106b63a343dc8ce71a4a073c187821d114221ca187c575052222b432f8e1f10623a343dc8ce71b6623642bc88e721e2227a148c30f0f3a1d9418783330f3a1d4414888290eae1e723a8c79d061a0ccc3cd87e90fd615d42f0875111511fa670f88248f371e741868333061e0ad41b08365104e20ac414879b10591e761998e1f10650cce2ba833311be22cc112879d10ea17842a588648f3b15d419988df116601ac034804100da01bc3ce88650546073c1c2825f060a1fb43f4837d19851fb601e837d17b51fa633b8659097a338a3cec333044a0acc31d4333861e1e24408806d00d60ccc1598325035a00fc1858c5e86670ccc3b2c8870eaf00ec020876486670ccc15a88550eae33fc42947578aea19dc035806900da01bc1bb81cf0d7a1f2c6828ea9029638d2199c6570aea19dc035806900da01bc199885506c221ac1bb81cf05421af412f87cd060a1dec3418e630ead0cce035806900da01bc19987e903960d8400886570aea19dc01d804105421e7412f83050d0a447473b87a910da188c67386f88fd3215c1b0886e8667089419987510f370a8412f83050aea0ddc3cd479d9fb602c23cdc06d00d601a403781cf0cae15d433b86bd0f9a1dec34280b10a3a10b23c4c30d100d1d9620d851b08a91d5e2db8f8511050c3e40b830f0ff9130e32b85750cee130a3a8c6570aea19dc036806b00d201bc0e784b706ee1af43e6877b09871a0c73185b709850c3e036806b00d201bc1868807077a16f418783d503950c3e1868807007e010470f830f0fb10d5668686a106aa214a238c30508e11c7e0238e568e2b236c417885f035a42e2386c9df1a2e168237cc5230b4108ae1158c588dc32e545fa816918211b7e0c38c2e8c6b0d3c74245bf981e3c245f9459180d600f4020806f17aa327c65384bf097a3294651855309f915d66c0881c8a970db415a452d90e20c3443a44c39f0a22aa25bc3050616215c238c2a104bd0a461b1829087f715cc3cd871b1c450eae1f184d6861f06b463341cf839e01f418783ab0a521fd21eac0110df10c3e0e7807d0a42189440e81cf00fa0f547248817039e01f4187902b20520f547e68d971a1e054c3f88cff0692197c3008e2910150f6e1de8cfa87ab0eac293880287571484312881c861f073c03e85210c4a22e40e7807d061e149c452430f839e01f42908625061e22e42948896861f148431281cf00fa0c3c814902b11723f346cb887b1c9222ac0a988b319fe18041a483ab115a195471443ab9f9a21ec3008e1510ae1984714430f917214a46878896861b19bc2ca42b580220a841d54291842a3fb20fcc051009a17dc2f7827e839f014c027852109ad06de82b845d1bd5063e1fd8e7a83170df41ba89c881ef3c5c00880f681ff19b44ac40fd81fa03fc49791250a4e24e207ec18b1256063c49b80fd1a25063e0c5892b01fe24bc329818f0f9606dc36885b71c9e4384494418fa24a24e40c789350cee062c49586b91b6618444998d97120106de8928939031e) (q (ReplayFast.packedGroup 6 0xe0018031806201b405b82b500d606e4192803d007e216c02f80448063040c034806d030202dc0558e0d01de185c6ce80930a4202140dc81c700d601bc27e82b5064a0894186803d007600c4020885d10c21f5c42b84db0b2233445ef8b6b177a0c4418983bb01863d2a0e7cc8116ca08b462d4181830202dc042806b00d201b40dc82b5064a065467283570fc5060605b803b007e093c3ec40b7816e06020e3c623118106060c083610fd502de3ab80b7015506060558181038e07440e78757016f14ec05b41cf80de0c3403685db00d60c9434e852d10e6214c499830b039d0746055861d0d85073e2dc8ca8838f01b40358181064a02ac08180170d8a0aa41c3861d1fd106060c081b181560e1c70580aa830302ac7f8853b0fd602de34d8085061a040c3ee880710061fd42f587f08157004c40e40858026417c40e405f807a00fc15b82b91791011601e803f18be0af45ea40158536281a009c05f046a005405580130cee011443282b5069211c43db4045861a201c055806b00d201b4037804506920ad40e54045846a0dec308805f002619dc89687cf0e4a14cc2b985ff19e60214106828304b61f4c36a87210cfa02ac11281031c1a0e9c1198231018a00fc020806d00de3214195842f1922027c0e886ec8027204400a823501560dec02f820d0c220a0c009912d0f9e1c9412d80b7008a14cc11281031c1a00f401d8031007e01040dc834918b62f2c6428b6516361edc0f7822f018601fc0968cf3085e027c37486f50e1e1b7408583bb0361004e0558015002602de70e88de802719ec055805f044a040c009875f1c2a217a009c30d015608d41bd805f041a089430881030026005c46788d910c217fc2bc8615056a0d841a488730446433432240ab80be08940818e0d046a0a0c1bd820d0c22005434c803f06ae2654055867b016e0c340c088cf11b217fc26f81ad0af218541fd887318aa315c20783370bf1060618682250206383401f875f18b606b446540b791be236c148826720d2071c38d87231c0502ae11a805f132a005489687cf0e4241a43c4829111bd017e05b80ab00be3fb410c87ea80bf02dc00a8235039e0ad40818181104a20c432b86771c1a017a055c7d9016e437c140823506fe184400a81cf01560ad412e88610cee44b43e787251ad2071c0358dab064e1adc08186af0c9a37a212ec281046a0dfc05b81cf0c220a6c702834b202e0c2c50387390e7a19ec39287d311b209746b486bf038e381c6c2862f113e117c65b40ab9066237c86f82811fda0ad410c8865015621d20e7c0b7000606e633486ae816f02dc00a8816816f02dc3ec81b906c60d2411a81cf05020a7443988530cee0c2c1bd8dcf14490a7611a82a30fc5073e18682350c2200ec01f82491c12082c2db829d06fe1aec3c382b110ba1d5c0e78856856308d4151c29b140e19dc408429d846a0054439852d10a619dc32b830b0bc61a0a0dcc7d906c61fac03787d90cd244bc0dc80b7061a0d2401d803f0562092434b85b70eae08d41bf861104221aec3c3801700da040c0f082a3053a19ec19988831aba22aa14ec23506fe184410886450d761e1c0188a25140e1f3c31e829b0f2a21543eb885d10be105420985870b46072414e42b180de19a489781b901de0d2411c8281046a08441bf830d0c221d5c1518645081e17e4315823506fe18441088f5b0b023792151c01700da040c0f0823505460a6c503867b066617f444142a390aa17f442e41b98c2a173c3cb82670b0a18a411c868f0b5e157c23584410711017e185912d0f9a1dec02f40b7869208d4308801502060d941b08e0d030238c441382110d761ea41508e1504be20c418286770cae017e3418e630b6e1e344174019869e0dfc0dc40158032180400a8103007e010402f82a3077202dc2c9859706aa215c4568841105616642db88ab06ba343433b861105623a0205bc0b7046b040c3ee40b780be005441582a3002a22a4035806900da01bc306820d0c22006434c806b00d201b403787c7092a1f0470080b7085e33ec0e540b78f8e1f043908019041a180400a8235035a215a02fc03d007e017c00880b706be347205bc05f00823aac00c8601020602dc1c0883b10e218441bd865d1d0219dc70a8872870300643008015020638c40dc8840816f0d2415a405f8032180400a805f07020ee405b834f1e7902de05b83491fda08641ac8852816f00541dc83810c22017c00c86010d423a043dc867719ce02dc40843b98cc2215a1c0c0150206210202fc0150701006600a805f054621ec41580190703040c1bd8840803300fc02080190bf6215c33088a90b26165c1aa88ad0b6e22ac33b86cc8033215c01d803f0cc20e0400c87cb0da21a7c350850d0692439c52443818d3a19dc1c0438f8c2a16121c0c00311590a8e02f8015007e0104382882b056a0d241af82a30bf622a2151c103108222a457e886e837308441ee405f802a017c008859511521974081884106b60a0c1bd88dd0f5e21bc18282a304bd017e00a81031082215c3308e8d0f72017c67380b680bf040c42b8d0d0f72339c45685e710810066081803b008228946b7883d0c1e447441f4015871e0e04408801500320ad200ac05f002a0d641a7885280bf040c41d85e11071006608183490fba005633b81031c62197c02f80150026) (ReplayFast.packedGroup 6 0x9322a7c23b0bf1152e2fa824a88c3310c5c8846118791246095879282eb346c0d1854a82df12442df816f16fe05d45f2454b8afa1942299cba3182e05a45fe452d98562e8c0ae8bfc89db30ac0aa8bfc85c70b8c5d68c3702ba300a270cb1d0ca112460b7849102c6057c5b844df82ba05845d040d7809a035c03e44c597122fbc0bb8c288987151c64444b982da323a25bc7c70cba3d1225ac28119ca0e7478944b38966151c2a48cde8967336c2a28cd68963012c3d844a78862404a24ec24121b1125663981e718f902ae7c680aa869b3c8c48a834d11d112465f58c0f02ba2e120b7c49102de05640b58b72892316fc0ab815516f107e60c3891c801313b425e8009001e07e2243cba308ba321a114c1ef03e6316a0e7c1cf16c208a2241c4f11c2d10563308dc2836b051407380f68367004438e4129825213aa084c04d0829027609380eb0572042202ac22f0dee1bac38881b503660154005809c800310c41f780cf09261da43b3874d0dce000481143138be617b4241426b806a3d2a0cdc19f04d60144203858f1aaa066c189901e86032e04605815d17cd08b62c78fc28457013c0288300831f063c30283ce844f2d9c1158227045a2d8a115c22b16bd11fe02380eb1cad11f6116858311e911d62c183f31e6d09c61388d7f0bf10a96207869483830a940e0447180220c6c348432d85360d2c19642a7884a0a9a235c54f0f761a92150c2a10636068213fc6590b8d077e310821d070a077c77e8d97217e023c13f42cd859a06fa234c08d20a9110601980cd1b450d4e291870c833b0d4c0ce43fd8a6a07720e3c0d30d0a1a040e38dd683f34104219873e832b087477e838503f206521f2c5770cd61942199c3fd08ea421a11bcdbd172e084a0fec609096507660ec85d31c0d07767738d8503fa07741f0861f21fe0f942678237023e04f41998415091110de2788e2c885f1754762442d8112054a211c34f06ee35bc3e58d050da21a8c31e8cf6883b148426041fb9ffa0af438886f7045d000e00181fa882f000c3604415800619c2209c0030961103e00185b2854f000c15343ff80060ffa206c0030b85100600190bc87cb000c1f243fb800635da155c00305550f760018ff287af000c86343c98006129a1e1c0031bd90eee0018dde8773000c8414393800637321c0c0030b510d960018c1486bf000c71c435d8006333a1aac0031ac50cde00187a28667000c211432b800635e2189c00308390c460018d4e805f000c017407d800601f2114cb690452318a186c33906d50b96278856685c737fc0ba816317e90b86094845d0f1d076e02581da8593032c26242b780961cc215ac139201d02ce28880b2845f048c11742b181ba121a151c0111d450a7600882e4852300441704267802219d212fc5371dad016e008805a84bb192c164425b819640c211ac29b1dfd08ce01c8e72846300447dc4207800610341038de6845f03ac082422380221632106c241212d076e06987b283ab075461b8c5302f62e520eac1d5199a058c5e041d582ce05945d641d1853639e20e4c51b1a2506763688d0505363ebc2ef832c832b000c0a885ef0842076a0a7c003029e36b2021c04d00a6010c2108e6c820320643f98eb71025010e41081010fe6106c021802100ce0f2c2274185897e03ac0918f9c820320143fc85230c1e010c34c805300a2008402680670852123420883c9020206146fa8bb317362a945d787610ec610dc1d683e719e21f3c0ce88891b660f5c38c81d4830b12340808429009e061460284391dda2d6a0c2c48d020210a4031806102ba3bb40c28439032a30e20c2c06300c206545ae4101809a013c11140438ff2074440280430a222002021c20d100a3b4c026804f0446018c030806500ce072c3f9806300c2007400d910d022234d43a3814b091e12442bb805300a2010c026804f0faa200452d8d47101e1f7c33d80b507062dec5ce8b6d030a07240808e568447301c5db806300c2014c0ca859a841b0744270880483a33b4c0e886b5103107460e88e7111c2007c03285d5002e18e411f81be83a319f40318053009e019c27e84d2838f04cc09886848363000c8708be3040e127430c84171a0211fc83f80db08023504325846909ee353426841a180220b8a0c0c0d91a65040e68a847d20f5001e1f884b9000d02466bf80bd0172024430d85f881ef000c81f40b786b20d6c47440ab875a0f9c1e140a58616042a042cd2708d901be18e82fa80db050c07b406b8006053c328406981ce09f202fc05f186e0e4c617405f873e445a022c21b014a0922020c0371e0900fe7e68f62807b093c12581a1038500ee001807d1b9a081c3484031800603a42d48dcd0d21005e2ea909e8027000c0278df88007040c3ee800303621faa001c003002600c40208eab06e6084440380130542097c18280170caa0d3c3e387af0f7e1ee4140877b1a4a0cb432186830b6e3822001c003102100c60d880130062152a00bc031102d004e3f18013103a000c081806d00d60c9401d803d10960d6400b88cf0f8e1ee46929017058621ca00bc1031096198400b803f008201b41aa8599115a078432682fb06e20e1c7ec887312d21444383403d9fb2071c185806b00d2065436f403b80da01ac0018325006201a403788df061622cc7ec88c5032a13f405881871859))) (q (ReplayFast.packedGroup 6 0x31fc5d3825518e90cf63448650867712741208025214d0cc62718c810722320a191c6950d2619ac7e0407b879e0f3403d900c838309040e0432181d2434c2a78e971f010c161bf8d3c85ef038c7b142f389663114627854318950b4e67f81bc85a3180c2fd42cb8caa3ba2153cb53169e151457a42a18a1e136c1a9429587360e447888684846f08dc331428d8c0610f213cc91d085e259212bc323064108e60f88474842f085c01742378c1631342a18c468427175c31041fd869e24ba0e6c5ed039a18c20d7c67706ee0a6c6698cee81230374048414f97d22e0c0ae8c0c80d7186424440458812422201dc4f509ee011401d806b1dae14d489780611b76013c28d84ff03f902ce45388bd077a21fa035c03b008a3ec4022803b032203bc2f6864b0a3601ac31982570c6101ae2f689bd0be6193c2bb857d0c9613dc27a868d0bb20cc4059806b1ede04dc56e8ac902aa2bd2035c1a106ce01ac1af850a80770114327803b1b5a053c00d801d02a60ce43d2414f89ea13dc01d8045029e06bc0c885ed0c661a34721403b808a064401d804f009a3b5c27f82d28077147c02284f5051a13dc2f9864b042631b401d42138bda18cc31b84a91f5107f62f6864b0712176416980b38b06042431b406d8e7a41c2022c06d09ca01b402284f709ea0a8c059806104be3b5c0fe8535008612bc3168747067a35120fec4f509ee011403682a30166006c05480210a3e0dbc20d8239047e34c423680171cb23e7a059c08906dd01b603684f50c3e14ec33480b280db011427b84f50c3e19a4897858305a201b4149828f052a02241c69029009e0cec0b7406d808a187c334806d0ca20b2c15041b382a605ba0d7c36d01130a4c14a807c808b01144d68088808b022402286690a7613d4059c53713563a3c30690e307550116044853704be011453082a706d502260448959035e19a468c81af011202cc11b8962835f022426c861f12b20a8c1a4836f0f06258c293837d030e06bc0d9894b030e149c0d1893c83670d2420d8d310c0e1afc3e587d10da21b4c3e3854d0a1a43041f2895a835f061c1be852714b206bc3d58d470fa22784369870b016a10ea0d7c1870a4e296452087ab091a41ba0d1c6010a2612342354089811219a468c81b3011219a40d7865105321e5c27b83490166084c0d1837d125e25344b389090a523dc468381fc836702243348d1903660224059823786fa061c74342138c3618cc31b868d0bb204246e3827505ee10620d9c0890cd234640d141af8c32343c04b833a8347022405987a71d0e0dd449c40b38cd21944725838d05e60f5461a861b06ce40f40d18a34811302240d9858b016625ac1be82130f72339c3d58d8714ba0e3c2e784c7035e2982109c991127d06ce044834908362f8c059861f12d625343d587cb0da23b743e3850d12ca43041f240b3811225b2022c41b0a160dac1b680110366011419d408989b209e4044858b0a4e0df40c3830501661dfc67387ab1b661afc11b8a6281671364059854c811309e426c841b17c6149c1be8187060a02246cc819104261afc3e886d30a9a1544286848b09821d1c4aa84c7067228ac6194089830e0df429383490c860222182c18706fa149c311408988360d2426c87410efe0e942a68551060a1434245874708a6401c04485c28c87339c18787ab144109e60c3864304f2340a321c187069213645f1827913023b743e186d31f7a153231ec5ef0c6d188e288854d0da63bba1b9c3731ee10c86190807c8bf717ec47a46218baa424420742cb83fe0b2a2c1c04d0b05187e1ea836a84af13dc018425398f2094c12b8b9e88330aa420c461d92d202b451f42a185420d9a19dcf7502a60cec328460d899240ec36345cb89fe16ce2e585b28c0b255c293894c8b97172c8a745ff9ee61bc437e85ea836f0fa40db44b78bf612da094c3eb025103ee0918fa0811303ec0444313862612122f5c1231ef5179e346904a883f13c47dd42cd84020b32209c04d08250ed620f83b483a319840e84031881200c20dbc0cf036d0f760a883dc8bc7320c60b8173191d177e6138bf902ba2e7a11ecdc1191d062e1bc818a811b023411e435f89920d7a2e9c37522890e5619c85c280bf017c1ca8c82890b17cc2f684848833356c1b3423d847a34d20e2ce71080a106488941c183fe07040e241a5804a069469d459b8b3630445fa816d18a5166e2cd815502b630222e5c16502c22df22e3c64d05fd170e1b6836b048a06822dfc0c901aa2e8a2d9cbf518a605dc5ca45af9746323c0bd8c828b5309c404945a3819a033c64444df8d5a0daa262c4c509be43545fd459b97da05846104599817a161216cc2d91861165e5fe815f190516561398e5e88af03140658b588113022419d81528833115c738845308320f2a1adcecf11d60d6c49b423d847a17e21cacc2b072a31f2169c2d30dc5164e33486b084db09b468a44b5896a3394615839b18f91646070803a82d716446088bf502d630da2c8c591183e057c5f6459182b239d22c3cc8d179612fc64245858dc216145c3815d17d916160ab815516f90c06180858502ae05545ba4585971205a45f7458381b600ea276c4ed182d0b2e1658e7e86d30acc1b445818be6113a2bac5f308a907060e0829085bb02dc47d8357124907060e082dc8627131c189424d8bea) (q (ReplayFast.packedGroup 6 0xc400190211d7a039457980991692344c7c74099800616f421885470c3901d60188af100ea012404380030b7a0edc8108ebd01de042403e84090b02021c00185790aee00c475e80e516a215245a385bd013219fc1de848d0866253c1458a92821316f401880e516a20fcc01c81210286052409e8ab516462b1407581f50e3d026600185bd0aee02644a240ef809202bc043800300623af407280b316a103960018732816715dc2bc879e815f000c4af40ad8cfe000c4a24099877a25c2024c031010e000c2bc857700920a9c2a44049809200c4043800315e603bc07f40498062021c00185bd076e15e42bd80990852160425190e50c5e080c18c83e3054e0c740248969015a2d141d6823300ea363c57740998062021c7d882a7053e00c45a94087806217cc6cf40318062018c0338003010e13f41d08030810f00c476b80030062019c2aa81cc806300c40c8803100061cd407f4049841e2c240f98b0a806300c42af8555009218bc7099074809300c42b18003048d00c62f68031000601241308630809317b47c880318a3215e42bd80090aae02bc0188139016601242098485099e0e641f14049882e04e42f985f51f460262018c0090166422c05780b3006217d432783450092021c018c00300620b52059c0af0012155c2f985390cb202cc024864f0a962ac40728d43052102ce327836b05aa03943328d43034102be05980af001102ce1348008815f04e469b40878a96093475d876e80930d6c59a40318ede081479f40098a5615b2001c0310012000a018c3a100060124004c80d001202bc0438030815f002415f8002810f000c2ad872c809338dc00180090c9606d434940318322000a004c64b0d26190c001c003059a1902001c5f5059a193c0048003200e0d1475d864b0d5e1a342de83b70aee2cd40dd81ac80070c6c1668009059e08140a485bd076e17cc7a98003006231b42c08409015e072a018c2cf1ea60b34004868d006243440a0403180060b3c7a982cd0c96002435782050d1a052433e85bd0aee093407083ff00920a7420480310212004c57a8087062602cc1af8238862715642d941418b7a15dc59a8b57153211f458340af966a2ae415e8b06800702bc167800902923d4c16682050d1a16f41db85f318da0c4c2288ab10812000c08482971c1e0502189c0090d1a17b422586308283192c35785bd076e15dc59a8ab9160e06ec4fa82bd141902be1678f53059a192c00486af029217cc28f814109f2154c2af85910a161964558834d015d0b3e1668af50c96193c59a839d09c108e62de803916062ad411c8b50828316f42bb8140859b002401dc4f100750a76004868d0e91083e0f481e71621002600487f6835b25cc1a7893080132c7c00440ef96a215145a6400981de002415381ac841b019c03084ae81df083407781b8841b0a7410680090c961a3c317851f09fe19b2106c20d054e192c10786af01df03bc004829d0cc615f432582cd0d1e18bc167420f8012147c214829d0cc617d4327820f068a0c4c1ad854b0c5e38da189c5bd15ce2cbc5598ad3151612f43de420f80120a74331864b0d1e18bc107429d9fae083600481ad8b7a0edc1d7895880131fdc00481ad02760e2a0d6c64b0d1e08241d083c28283202440083bd0fe5002632580090d2502be12685bd076e17cc22885770e8a2bec4a08917035a23b2004c6450a7a00242f680af0282083431b4141828214f4327829d062502be33e853d0b7a02bc5a7431d8cba1e14577420f863a0c6c1b241418c961a4c16a8671041e115c0a040098b7a2d3c1f8867d0b7a2d3c5a58ab900122a62338ceeb05aa14f433283138cfa16f401c83b70aee2d3c1d78af5160e2ae41f8812f12361ffc4ad80750356376a167c5bd076e0ebc38b88f0851740dc18941418c961a3c10482cf1cc200740a0836506de18bc1458fa88cdb2f8c83a428b8bda0a2a331c6d701de19ca32ec13502662b9232cc5f30afa15ec0a883b886cb0d941b74649848a0b3222bc5ed01520384121801b1dc6115a322ceeb1de9190e0a285ed193a18da2a4c86312d1043e00e8063021d12566628549199110be217849480bf39bc02f415d978a05745b7462393fe093c75a8d6d0385053e0a78623171605a45f8462382ae05545bb430386060bf22a1ccbb1972150c65b4071817e01c405e4621804a06fa22ad12908a9187e33b8fcb0d0907860f584b0833f067c0f0460d89e23b62305c669037200ec34945fb9a563c5c268425384a6320c6388259174511a6071846889ef04d40968bd689eb03c438f41a589ee13d403e419f833e06922e3c3f50b55170e09f8d588b3b19dc185829b06ee27e47c4458399d2160a115c06500c60c94115437f8c1e3c72036c37f00da3dc2035c04d00a601aa1c9c4f90725162e147861b2005160e1bd8da6891319a424442578022095a271c2ef0969063e1d9818e84af095c34944b3877a186c1478cf50c6e16dc245859c893b16846b58f0286074314181448989be164a23ac61b051e18da235c37711a21afa22bc25706dd0c166838304847304ac11c44558836115221ec0e104820b7a21dc5ef0c6110be0f481f318e1106622b80c317290f36201908c810702040418b58875735fc316907c86bf0d7c45b835f0a1e22421c8c5cf0db10e262e3869286bf1444289887c86a7) (ReplayFast.packedGroup 6 0x1574152835c80df18e425584ad06b9005e21b8fd909e2005c2db85cf0bb2175c03780a7083e14ac856808907a21ed41f180e1029603e4013802d0a1a146408e904704c6054c0c1813904ca03bc64e82a90ca61a2434386d905f60c3431180e5016e0b4435387c10e421e5408d87ad0285046e4e8899713f641a452640e594aa294451d89d50cf60e0a070c4f10bae1764172856907761342053c017086e175c1e7806f0bb2173c2db8fd909e2107c29590ad0f6a03e404483e3004e00b485a81530a32047409b8265077604e48368a09038603bc64e868705521a2470d839105f60c3412580a701c2073c47a8d5d0f0e339c47e87ab11dd03860e789a90a522672053c2271046269c4c180b706a50226856806f093e120c194813901b2103a037c4f10741008603180610319005e01080170baa145c6944021894a008427880088043005c2eb85d9094a18a483b80df00de008431e808906aa01f41ae8257067a04e407282fd0712067c1ca85388113145c00b806300de008480180df094a084c867406f81be162c0ef4021802e18ac06f85d9052e106c1894017894a2eac21d85171b36113c00b806700420f2c044866b2149005e252843b0a2e366c83b8bab002e11c408d80e10c62186c2f880a703fe1934149829720ca44d47e9806e85272eac252843b0a2e366c070801705260d546a1869483ff1a3c1c986908113018c03280670879005e5d584a50876145c6cd844f0ade13ec27c808900ca008472c843d002d02265d584a50a2e15bc27d84f9011210ec6cd844f01c20d540ff909f0796009c1a0430f8976139a15fc0eb097e041a152c04f09a908f632686c70472029210fc03b1dd5077673b851d094a400c3378d29219e18e430a9049080e009c2ed80731a69074673b8d710a3a400c33782bf1a5106f60e88909120206f4488834f03ba1ee47fb41dd920206f4488834f224a244c1bb81d11212339c6928d871142243429183fd120906f60d688ff224a244c48089070bc2243c33481d112120ddc1a5829b03760ab410f850d0a36240c11e814b09fe0cbc39e87d3037a361c35f890d0a46077448241bd837a181c16a423da24a244c0e889091202343c482830f0efe348210fd1251226240448385e1225e243a0e8c53d035a242447f89010d560d3c39d89070a563f3448186010a2a1aa43dc8ce71a4a074448985e106ee362410f890f121a13c47f78fe683a31aac7e689030a2a14ac48086c713560dc40a581d08437196c185861e842f086c10b41958c36065467f835b1df906be2a9811c8287275c4fe8a4f20d2266a08cc61106f604620a0c475052235fc6e3411d8a32047400485551b39047608e80090aaa122c4c0851712c2251c24f89550a5210441be814112fa19dc6668467016a050c1c289108283255429484ad09560d7434a862f0479047600484a50aaa1434152811d035e0502152c4a5093e122c4ab894912c61804208865f1c9a1f043ad876320f20edc0d68fbb036a17ec1e883df1876208c4bd816508c9068687181a0823b002425684ab215a0d7408e82a4836b127c25584cf09a20f8c08e81b4858f004434982c703750d9606e8e5285930b243ba40038006352a1afc00308d10d6e0019120867b000c2e1432180063ce218ec00306790c6e00183aa8633000c2ee431580060c82189c0030a9d0ba60018d8c85c3000c27242d580062812046c00301190b3e00185a884e3000c138419b8006066a166c0031ed9040e0018102810b000c04242cb80063a9a048c00301210b1600190d2857f000c18a42a7800641f2151c00308190a7e0018d98853b000c6a340978006025a148c0031da10a2e001878284d3000c842426580060a8a130c00308dd09360018264848f000c7ba423980060ba2119c00308d9083e0018f6a8407000c7d240938006024a0efc0030f91073600185f88377000c32841b583b20f0a0d7d0431f7506b600183d4834310942854175884243a20a1c00312fa24dc1ea85e1124905060a181750342251449d837d0a52127416583591cb605047558916834318044c887b919ce000c0c28677225a197c1be87ab1b1624144a881df12560f542f08918830b1eac4a941758006050c32f84210c320ff40ba8945128619dc1be86091b16108c0a08d51125105d6687814b07fa108432f860102ea0df433b800313221ee4673912d0c02197c6c5890d1da223dc3d08d99126505d61628976828724f44af837d0c0219dc32a8d8b02860ff44ae4143927a252c3238d6b1c990506301860111d904f613b863a8213033c3c74071826e01c42c240ef80063462072c64d0d2502ce7a4892c815f0fdc24c40ad86961672036c61100d90296306860a8133026c20c4087869606ba022c559008901d621f83cc809304ac052403181920b82001c087032200c40318067010e000c27e83a080632bd401885bd076e02642c080490812021c0018fdf00ea16dc01885bd076e02642c0857501c601242048087000617d432785770c963af427e8149027a02b414881751b5a1dbc81640ad813201d401885bd076e16dc2ba85ed1b5a44fc3194075806216f41db80990b020124204842900ea021c0018fdf000616f475e84fd01ca04f455b8ac702c206145aa84c71685026604380750132000c2bb85790a9202b428780b3015d026603a8049010e)))) (q (q (ReplayFast.packedGroup 6 0x2ff4095806e806300c42ad85e3001a2ff417a8055001a2ff40dd80111a562f2c09682ef18f900c602a8031001a2ff403b8c2b21162f2c097812d191631f426482ef1a2241b42d7407780ee0156044805519161594644855b191e00345fe84cb190e116c1f4804b0062323429e8097182e422c5e580351a2241b42df85af05de0be4217808f00b9025e0a5800d17fa015464584cb190e13bc2ad8c8f0aca32240188c8d0a7a178c0b882f5174606ec06c80111a562f2c2538c850eaa2d947ae90a10902416a02ac00d17fa015409b8bca80ab00c464684bb09b2015479d8c170112026c2ae8531012e322483685be813700c42b380e7001a36945fe4097801a2ff40188c8d0a7a15742668531191241b4243878f011f10a421a809680ab01540068bfd007a30ac09c873680ab1bec3b68031191a14f464483f5061d00c60188c8b0ac20222018c00d17fa013c26c811d0ac632242ab813900aa422c0188b650b463e8c5e5812f006a0fd464784d9001a2ff429e82db1746117c2d782ef05f210bc82e85c700ba38fc8958429222101560068bfd009e136408e8557182e323c0068bfd027205c47d18ba280633f34504400d8112003460b80310aae12e2018c031007301545e54031991a003460b8039097600c46454039801a305c078808f191214f401c8c8b07ea37c201cc00d182e00c62ad84b8801b00348458bca801b00c4646808f191200345d18039024603ac04e400d8072023c644853d01b2080c395906d16ca116413e85a31796048c075800d190e0fa404d8c8d0aae05d204dc43509264414083400d840641b423d800d190a023c0188453208500e60068c85011e422c5e58031191a12ec645855b080a00e4101872b20da189c86e905a807300c48458bcb191a12ec645855b0072323a018c00d190a023c29e85570ac2323c6458031007305dc5d14031a1162f2c64480d904061cac8368b650c4e11642d180310852432482d403187ea03ac0918f79092500361db908b001a44ac2b08586801b422c5e580eb0246023c644809b0a7a029c006820316ca168c0008c8d0ac21e3c645400d811e32248458bcb024603ac053809b07de00e4023853d0b7e124c02e87690ece078c37a874d01f60f141df82b30356003462d80a10061029e22c906d1746117c6478557191a027604e803196ca00c469b409d9ed2416204dc4290866025a047c53d01ce15942b18c8b191a023c64283f10135025e5048b64811f157464785651916158c646853d013a0ec40538bcb02da023c60b83f9192211cc04b817705622e8a053c55d191e422c0b68c16813b039c29e85651916158c6468c8707d6026e047827d1795023e25d80eb1be1015602a803d1856422c60b811702da14cc64785310ba2098a044c03d1855015609b8bfc809305242a9868d215100f60c1809d17fa058464784ed09fe061c04d8b6503060274276852d01ca2ff40b08c8f213a322405b808f014e011c03b8c8d086a00f436e827a807b02745fe8077030613b42cb852d008e0584647808f014e012404d8c8d00aa2d9405c909d02423244203803d0672438c2818453078d00f604e8597030614b40248bfd00ee13b40238161191e023c0538187013601545e580eb16ca42746448435016e00f404486f7216501565b2909d191210d405b80f51a921e2c62d805501463e4c0e7405583ca038201ec12119222f2c0758b65007a041437b8089085210cc0928c8518b6073c20383cf0afe0152092c42908663d34642403d83c600f4648812183d603861768c70807b32045e582bd18b60acc2f3912b0b1e00f411640b98a1a2f2c0c1809d0a5a2ff40b08c8f09da427464480b700ee32142c382bf0dee1bac3a7825a813702740c182030a5901260c1809d0a5a038404e8bfd02c2323c0c1852d09da039405c84b50b2e0ce48a98bcb01d613fc6468c7d213a322405b808f014e011c03b809b086a04840248da3211e028c64586f70b0e089411781c506d1048621783070b2a407481c40b983060274276852d17fa0584647909d098602e2072c03301c3080c5b240b787ea0fa464584c7190d027604e8c8f02ca056c0b38ba3182e320c07c82ef016d02760c3809d191613346438137179600d409083eb0096013c03b818301c216ac82e84bb01ca02c2090c0d3019603146448b6505822e8a070c0e118fa10bc0fa82291922046e111820e81cb047464640e182760b3417882eb002231c40f58c91063a40ca048c4770121012663e803500ee368c37b84ff191a12ec0248dda817313fc646409d89920272053c0c101a602e423b8c88813b027464180a7191e056c60b80f9191e05945d1815b182e02de04781831a7212d2053c09d05de320a04ec1670992323a03bc131024a04ac63e8bfd00df2f2c07982eb04ba06ea018c13917fa2e8c0188c890aba05dc647403180f201dc29e813917fa051c645813f1796051409080df174601bc6438177191e14cc2ab8a09191a10a4018406f99162f2c03784bb225632342268f5e80df0fd42df8c7d17fa01bc62d809d014e10a47b18532813b03ec04e82b3190234fc1228620814f0fd437b80898ed61262037c0eb1efe0aec8804031897600c200bc4f1002e0e8434a806f011213c400b83a10d2a0814856813b07860022044c4f1002e1a5433c84f1002e1a5431c84ab095a) (q (ReplayFast.packedGroup 6 0x30040a48bd9006e10140518c31008a04a40f181ed0042320406d82d882533004066c12308fd028e65d812301d6011c0a481a90ab6013427e800d032e164c0f68b69049e073c06680a31f2e145428789ae808b034c06580c5196e2da45d484490089042e22c845d20da2ea2074c3eb07e232d41d88cb2816f0eb41f383be80db08140094005806a12ec1878df10eea1de400286f31b460c1c0854013880603a40094059824600d402383eb20b9006602c806d125e44944b6801911e602dc146894d0c120ff44b34019a24a25b4036892f06ea01640fe8019037a085414e82e9127e253430091510c1e14a43e5863f0da206744b487c704f101b600c81bd00da1084165406d929a00640de861b1b0600640de821d063224fc02c896d06fa45443e586d11322256200cc0ff003224bc154806d07ca2592036c059025224741ac806d12da0de43e3872f0f72259c673838f22a20f844a6412980320994497406d80320b0c4974019a24a084402c834f06f225b430880190d7618043dc893f035a04a448e86a30536143420e806c825319840d6891c824f02d40de412592be143c6904121859a134a08ec30903120e9203ac6b70ba5016603a896a8017011c0f782bb04d608bc02c86f700161c4a08acf17022a002208bc1bd0b6e43b2088c1d7034d021e19080870c6d014e0a8805281330c1404c410f83e21242083c6771df23cb413f4105852a1532056c1391c89021e06e82ce802b195c33b837706960a6c18580ad010e0d4400a89f9020a04cc3a087a903560e8c8a680d10b820a22082c29b06ee0d2c26e82348203198430083591d01026630885e48037006c04c40fb8036085a07bc01b036903d600d811c81e7006c0d240e58036081a070c01b01ed02e600d82a280fb006c200406b80360fea033c01b0555019600d83dc80c7006c1e4406180360f0a029c01b0771014600d8f2e809f006c1c0404d80360cda021c01b065500be00d802e8043006c03e401f9a461ae200ec6772229006e0318061031a019c00d801f0372206200dc021003e2064030804d009e0194409801b0fde0e141c381bd104200743ed8053052e0a0c4ca84c50fce13fc7c1401d80361fbc1548067003e2064026804f04320d142e5806300a2013c032826f064a0bfa00dc3271026019c00f8819003a006c0a98edb0085019e010801d003634e405c40538fb60184026804f00ca06f414b82830601010e33e806300c20134027806500ce072c192830b029d00860318061031a008400e801b009a013c0d94021803e2064026804f004205bc0218f83225e08aa021c01f10320184029804d00ce140427f85190a3601ac40287f30ff212bc0c3848d08c1007e76b802100a6014400f80e1101d007e12f88210a562014290869d009a013c6d987cb0da2007c0b78371008616c43f981010a26105477987e706920d3c78c87ee8087201412f88210c1219ec021850d01ca108c3f740e584be208428685211b661f2c36888010cbe3d3c76383491b421f6a021c7470085007e29588050a42097c4108db30f961b4400e801b009a054c28180e50ff20a7c00f81bc81cb0a2c2d887db0fe6144c3c840e18c2a16d205cc04d009e161200fc0b5003d02de307828c814f18d405340ab8a4e3c7a053c93701430d641a78914813b08e4349409b88420ca430c82a7182502662ab81ae812f18540e8408f985e30640ad8ca68113125461b4043841a010a03ac0ff0cd2022403a850d0d62087c26f408985c203fa03ac0ff0cd2392c4ac8075037224bc0dd8299127e25b41be834900761a3c16385b7123a0d9c3338089065a0dcc2f489091c5a12cc4b240898e7238046ae8e2d12c901d607f806f8cd206ec29b823c80ab0d6c16a403d8156041a00fc06300ce0194030806f05be01d45d2801d003e2ea401e89e510320d3c3f7840b172a0e740068241046100f600f8ba900c6019c032806100de0b7c1128051173e013c5be801d02222dbc01e81fb173100f6031806700ca018403782df003e01d45d28ba9048200341ce8096803f018c033806500c201bc16f822500ea2e940288b9f009e2df400e801f203619241218b6f1732003401a81e50332022415983251a862e5440080d100aa00f2044c22f1ec21e62037cb5900ea2e940308d4300c6007404482b302222dbc0328075174a0c940198b9501322004037803d8ef200f2037c04f16fa048c03a8ba500a62ed40288b9f003e07845e180550d1a07945de8b99097a023a02ac051173e014c5da804f16fa048c0f08bc300ea2e9416d8da303b60f9c1f58bb917622ef402a806e807b2e5433e8075174a014c5da804f16fa061c1718129007a2ef2044c089021e2dba044c04f01122df204bcd43172901d60278b7d00ea043c5b780898bd61bfc379822e80eb018c00e801f00ca0acc03a8b99037e02241228ba9057216b2044c0650566007c03a8b99037e01440278b9f03d22df40938053176a0b6c5ac803301122dbc2f582b90e062ea411f800d019a110425883e71786023e84d8bb080eb0acc03a40898566291a03bc0eb211d01d6031801d10b101be5df84bb177a052434690a900ea367a02ac1490d1a157c854403d8d1608e2006c03d001a30aa01cc91d0a4e249a006c00d032100c6079874a801b01540068c8b025e00e2006c055006230ac0988c7d001a) (ReplayFast.packedGroup 6 0x318c0e7800a8083079c0f98c7705da325201fc191186200f60c38018806f0014600909d20da1cac23c8cbd04e205e465840339862001460082d902c2427465e4023806600dc0198023196e039c09f8005180205b48298cbc804700cc0028c01007a306c01180d9007d008e0118033027e01046b3803d0a0d010609f904e8047008c0028c01007a306c019831f0199008e0208cb907ea2da40678cbb086a122c2a1803d183640bc37787590926116460d8033000a30043a5802302d2098c5d44041807a306c0028c01040600fe0b48ba8807b422c0194037a116306a019c03d006e32e40198c31007e13fc65d8545003100fe01b80f5000a00cc01b856f213a0b6201ecc1b186200140aa8c00806f30c40028c01200e055460d4033800a30046188161197900c60698031196d001e065804916d100160038c31000a32f48a0816702b632c460d877109c500c606880cb018a00c46408b691752126c051403181a2032c0628c8116d22ea481b80bb08860932003c031000a32f401e8c1b000e2da41018036800f00cc65c8007196e0fd40028cbd0a7e2f6401e8c1b01da37c489e80cf008240bc2149043196a116c01f8769092d0106374803f806632e40038cb707ea001465e853f17b204bc3bb84eb007a306c37a90fb02e632c4177830b192900f60198005000e32e45ec812f006a32dc1fa8cbd0a7e04e401f8b69019e010416d8ba9007a05ec3748cb10eee1b7417784e7002644f2020c72b19fe455a01ec007196e033c0198cb9025e00d41fa8005197a14fc16d8ba900fe05ec82b9041196210a465982ef0026417488889cc800f02b40198cb9027200142b18cbb007a306c8458bd9007e00d409784bb16d2001c49e84391966100c7e340078ac632ec29e842900c6126c25081e320da0b6c5d4905701861ba400385ab19660fe41f580e9079632fc65a85cd07c500f600285630296141a01bc171175100ce0c88565196e158429e8139000a32f427784cb196a0fa422d8033009a003406a803701be0144188820918ee32fc2cf84971d120f62019c005197a064429e85610aca32dc2658cb5006e00cc6588139007e05cc60d4033992a132c65a819109de158465d8565196e14f409c8005197a04dc5ec812d006e00fc0288033183500de65d875516d100ce0f18073026e2f6401a8005197a116c253875519662da401980d50192320479a8ba880670fa402586cf00ba1d4c214904517a100162648005006600dc5b480cf196e157405640378066001409c804100da080c2ae8ba9019232da019ccb900662da409b8005008232ec5ec84bb016e306c5ec80ed006e325409a84cd196a012c1f58f9703e607bc0098c8118c632cc0e0857f007900ce01984cd196900ce05b8c1b010200cc01b8c95197204d4002804b07d6038415b8da30db61ba437b87271fd6027c112842901c604dc5ec913d1e76404487d8cbb18c60acc2ab8f4d00f607dc0588cbf0afe31dc2cf85c481c700dc64a8cb9026a0fac019804b01c2368c37b80b718363d9409b8bd881c300dc08d8c94816f001409c803f16d2422c2668cb517b200dc64a84c909ee32e48288cbb097601b429e855d196e10d4085810880db00647228542807f037c01f81968083037c15a4037806e2ea4002813905de32c41788c7704b206f464e8274806f001409c8fa2802732540f78036801f12ec0988cba800b30c409484c9099a32e465a813300960fac09b8bd9006a003c64a801316d201b41cf8005190232ec05b80410b56139c3ba83071e810106020913c806f00dc63140b797b232e41f58429016e44f42238445196e06dc5d4824d020502de09982c909cd01b665c83eb009630c40998e3b0a8a32ec25a831b00da2ea4214844720ae32cc89e86e90e9a02da036cc9517b200d465c862f197e27340fa86db09d21c9c89e911b0afe1722009c00f026e132465c84cd196a30c409480131c7615141608cbb1752424c0ab8c1a802732545ec8cb907d630c409980051976004c89e844d00830c8c07a80fe802737c407684ff1835003e09b8bd9099232e42668cb507d630c4099801300da010460d82ef196213fc65d84bb061e058c6f887731752003c3a983d31eb9010603682cd002604dc5ec84c91972133465a83eb009630c40998129201603b465d8df1227a113407a801105ae03fc3bc86890cd632fc03d804118c501b61668011002604dc2648cb9099a32d41f5804b186204a471d85451976112c8498c1b00da00341cb814480db04ec07180e1197e2f64036833b227a043c63140138992004c71d8143025605161778cb0828730c4177909d1962058c5d44013986204a426484cd196a012c65c83eb026e004c098c0f5003104ae61881591835004e5b48bd9006a30c465c81331976151425d8df10b56006481281e30ade0bbc6598013066104a606980cb018a32dc5b482c11751046e0f481f503de31dc65f811b18c503ce5ec853d0ac6402465d40db88ee03360b68cbc81473c2c11d8261051e02ea024c0d301a2031465b8c81175240dc80c84430476098412680ba806f32540f481f303ea31dc6408cbf18c2066a010c405006e13240104037806e156465b804587d2131c65a4037829213f4263868d196a0fb465f402198022f640108149006e154c0249137197e07c406680c1008a03cc7598c308043))) (q (q (ReplayFast.packedGroup 6 0x6e41b3803901f5012e29d8421000e00f40c882b3008230dc00a804985220e32023c007008b00f46c94041806a00fe1be837513ed00d6017837d06ea28ba017c67d000e03fc892802f006a0acc0038191061630bc00381910cfa001c4b18e650162313201ac30b007e149c1be8035000e041c830403f8a4e00bc1be8035000e041c80087cd0ef619dc01f87d30daa0ea4140914d0b6e0d24159872901de19bc4ad82e71ea100fe15980b2806b149c611802f800e00f2013c08f05de166a003d05f000d00561b3834d0001003e1ab801e800f003c29585190a0a001c8ad899f002a17bc01a90b50d5a009c2b484270bee1934279806103b2349c26b811f022200ba013c5190a0a001c85a856501ed001e2b585670c7a10ec0a38006802b14644cf801f22b614647e680150a321ab468886b306c60d24897802706fa251407e897112a615cc2fe85290082357a013c5e101f900563598363225e1ab44cf891b12b61fec3ff895f002a03f2007d15b12ea14644cf801f0d66026c4b18957001e24e41b188fd004e25241ed87870e463bc40ca81bc804f456488780271089003e28c899f22b2258c04d89570d66456c4ba801f064e0dd41b38041007e252414e910f108a025c1c6800f085901061058211037a050423a828f19ea186c04384ab06be09246d88d52807f10442fe869b0ae60cb439c8e010efa43d46ae8613022d00e6123850a806f397c5c78339171900d67e18df70c6500ce6bf80dd053e00a2018c379037900b613a8253037900ae280805480430e6c000401f8016344c2868021003200cc00e8655224a249c33b800b08b21f843f283fd1242182401580391b66007c3c087cd0f9615343bd86d11d6e071a015c021003200cc26d891a8043026c005401d924a0074724800a803b00cc89289270042246c00c84db0a1a0072010cd13001700b4492800b124644bc28c802a8017002c48b8919224a249c01080190542246a010c00b122e00b449285190d5a246c337891f004214ac1d983bd123244946558926804300b449285191b3d002e01689250016006483b89230a36106c48c86ad200a1424010891a801700b4492851b001644bc491400ba24a249c33b853d005a249428d841b12321d1c0a5800b053e00dc0de400ba24a249c01689250a36419c3a384c11232002c01a402d923200fc7e68019224a249c01689230df2148c018891a805b3f34016403f807e00ce0198922807f449449389190cee169c48b8991123500ce00b802d8056246c892802d1232344c29a81b10a3d00b64928019124e148c01987aa805719a40dc803b0d1e16dc716891f1236006401589190116392c48b402b837200ec71686691fe2186489384211a1e0ed40e6835b048e03ec1b3402189fe008401f8924804f425c0ee40218836010449386770cde247c27f867d0a4216843e6800b004e00ac01680210d66366c833836301520772010c77b003202c46e480210b6e24841eb9026808313fc835403f883600fc8358926807f246c29085a11f9a00c400c400b8cde247c2bf867d09fe148420d891b04ce002c01f84a90082249c30b808d14e100fe2bf803f0016106c2278dc520920f2c8138079124216e47e6819705e60062020c48b094a006405886f90fa21b4c0fc8550807f002c0a5841b1cb210ac22790c3131a0a7449381bd0cee00de0fc8382806b052c29080650376245414c80670132025418c81bc80671f2c368875d1e9e247c01889230cd603bc05040318f961b447a785110cbe1f44369853d0cee02c40824029817a1864049402386fa02aa010c6570b49004e0218052801f0ab401480f90605002e22a910c800f03940278566800b01cc18b4001801600040038c308003002c06080011752032406180c7196e2da4640862d058a110c18a40018406002c5b48057019e32dc0008cb9004600146008bd901d603cc0c8400b801e001416c8f8b0015003e0008cb90016003c65e853f196e150461880051802004c06d80371835004e0028c0120da05b460d400f801614f40008091032238ea005c00119720014600802317b2002c3808f7c8017000465c800f196a008c5ec800b097632ec0028c010ed2004c618815518360b640af8cb10ee20034020805901ea02c2009c0011972008c5ec800b097632ec0098cb70ac60062009c0130042306a009c00f196a000465c802317b2002c25d8cbb227a001460080310aae02c402c8169002606045d44031800a03346004021800232e40078cb507d6042c24b400f800232e40118bd9001612ec65d913d000a30048218429088e113465b8b6907ea003c00c8557197a05b460d80210dd21da482b8493175211648364021800a30040118f6717b1003e0118001001632e40078bd88017001460080230bfe2f62000c03f000230c4018853d000a30040118bd9024600d402382d902aa057c0b08c1b196232f401987710aa632dc0068cbb0082002c1cf86dd1b4601dc64a87690dee12fc0a4822f19660acc20280210bce318c65f8201015e035c21a8b688017000461880051802055460d8033196e05840228cbc800300fc29e80051802008c5ec8123006a011c0a385650ab6158465b8cbd1976448c0b6817901b2306c658872b040641b43b8827316d211640068c77019e10d400081e700ba32cc1f483f7196a32fc7ca8571192a) (ReplayFast.packedGroup 5 0x415c8021178d01166178ba518e6059405a825512ae015c005402d83a60ae4029400584320aa41a38265000a01141288e6b212a1cac02f400584ca08641548347000a012c0de83790a560132002c2a903aa436c8658005005a0de4022c04b037900b60ea810d003e33345d68bdb193205dc15d8c0318ca0f041dd802d0c7216340dd401584ca086430b8045070e000c364400780b2127c1b285b305c6129400a805d067e0004281800705ee08cc125401580b2127c1b282e30b660054281852f0091017624f805d06720d94171405d893e16140258e4680b315bc2f381490c72005c6d54045870e0aa402240578026046202ac3ef07ee12da013c0271cbe16cc1778c2f194e05945d240298052177a029c15d178d00fe029803e803b0074009800080a7099400e401386b2004a028c5831dbd013e0d6802e809b064401e8c36808f00740038000805f011c01780008023004400c4007800e0b72025c0070279011e00380a6808b001c1a14043800e3092020c007102900fe003836c8077001c47d4039800e251a01ac007130100be003836a8057001c28f401d800e0dba009c1ad003d002e4aa8007806a00ac0038191001619a40dd912f0372029427f8335059a05aa005c03505861a740d6801d005e004c4a980350096001c01e8191001625fc0c28c370fa21b4c01c8125128900e628d8747067229c201ac69d035a0074017802b0a42012c003803d0322004c01a848912be254c49a829b069614dc4bf860f18a211ac287814b0e8e251201ac0390916143434e81ad003a00bc01585210096001c01e800b002614dc01d803512a500ee01580070a3600e427f81910cd206e4052803b059a048404e833302dd00e628d869d035a0074017804b000e00f40c8800b002600e433481b900760274044403992a63bdc4a2402b8096004c01580470a4a149c0378956806b0dfc4bf402b800e011402580130a4a149c015912514cd00ae02585270a4a06b4009802f224a2802008c5250c09002e0088039035a0104334804d0016062c14883668023002c34e836105c200d400e400b80160044015803f09fe1ac201fc00b06e23b0c03a8375127200e66c080308017004c0dc800b006b00bc1be80311b0225fa015c371005600d403582af00860a7c0184035805606e46ce80348057001c01583710d8e062c009807d1cbe06440ea402b8c4a06540158035806a06b401f402b86e219a436382e10316013401c85050a16186c015404d884e109405c404b800e0062009c69d002606b400e40138a6a108430c81cd0392012c110846300260d6c697818f0769012e2108619039a0acc0d0804b0cd2)) (q (ReplayFast.packedGroup 4 0x3c43a381f3050e1c7c286848f0045000e0a5850302fa0a7c09340018006013c132801f002e006400980010552012c1f281bd11121f2c36885890f8e256a000c1ad003a44940278001000e005c0278277006206f410c80130032064401e82e912ae004405a81a3006e1d1c4a440078a1a013c13b8031037a206c10c8001003e004c00b8019007a3b043dc87c505521c2436a802b07ca0e9c08e826912ea0a1414389570022064c05a805502fa13d40bf4005802e000e0d6802f008e0006154821900020d141a48005070a06f400a8265003e0a2c1b88003016a255c4a9800b0c2219dc3a1810104360c2c1d2893b09b2060c01e84a50011000e154821900020d14132801f051600141c28327000e01c40018e6f05de1662001c2a904320d141c283270006080c13680bf00660924012863900b603ba001c003170d001e00f90db1e1e06445c3800300d20452001c22519d62dbc5cc80ed048a08fc5ac8083001a16ec372814c800300141c281bd04ca007c14583391cbe000c86d810d0002001c05a8b6f05722e92003c0130015000e1328113000a0a2c1c28e5f067206f400a8265003e08640008021004e000c30a802d1cde0bb400384ff05de29146b280290032134c11b8085001a095401e8b94800f006c1778006805b00b417c80448043) (ReplayFast.packedGroup 2 0x5009e09940009125006a006429380030076010c01f800f00a20b4a001c04f0002449401a828b0016001400c85230c1e08640208265003e010c0c8837d0f561f3c3e887d30ec61c2c36a8c53000609dc0de8d7b016a3ae41a4817d02fe00e408e83a5074e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24980 : (runProg 6 (evenMask 217) (s24980,get4 s24980 0) p24980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h107 h109 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have good : Claims4 f s24980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1010 68),Z5372,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R (R Z7256 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u1 Z180 1),Z4490,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z5966,Z1182,Z1182⟩,⟨Z2025,(R (R Z7651 u64 64) u128 128),Z2025,Z2025⟩,(R Z3073 u64 64)⟩,⟨⟨Z450,(R (R Z4770 u14 14) u78 78),Z450,Z450⟩,⟨(R (R u91 Z1392 91) u123 123),Z6378,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R u109 Z2330 109),Z3425⟩,⟨⟨(R u15 Z731 15),(R (R Z4903 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u15 Z1569 15),Z6920,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2573,Z3759⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4048 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),Z5540,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R Z7396 u64 64) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u117 Z2845 117)⟩,⟨⟨Z251,Z4544,Z251,Z251⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6054,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2067,Z7723,Z2067,Z2067⟩,(R Z3180 u64 64)⟩,⟨⟨Z546,(R (R Z4794 u14 14) u78 78),Z546,Z546⟩,⟨Z1435,Z6514,Z1435,Z1435⟩,Z2401,Z3531⟩,⟨⟨(R u65 Z843 65),Z5145,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1627 32),Z6979,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2634,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,(R Z5670 u106 106),Z1114,Z1114⟩,⟨Z1952,Z7475,Z1952,Z1952⟩,(R u57 Z2921 57)⟩,⟨⟨Z334,Z4662,Z334,Z334⟩,⟨Z1311,Z6194,Z1311,Z1311⟩,⟨Z2157,Z7773,Z2157,Z2157⟩,Z3237⟩,⟨⟨(R u68 Z586 68),(R (R Z4843 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1495 u125 125),(R (R Z6626 u64 64) u128 128),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2461,Z3614⟩,⟨⟨Z913,Z5223,Z913,Z913⟩,⟨Z1735,(R (R Z7035 u64 64) u128 128),Z1735,Z1735⟩,Z2680,Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4302,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,Z5736,Z1155,Z1155⟩,⟨Z1995,Z7528,Z1995,Z1995⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z372 68),Z4724,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z6298,Z1337,Z1337⟩,⟨Z2258,(R (R Z7845 u64 64) u128 128),Z2258,Z2258⟩,Z3357⟩,⟨⟨(R u15 Z712 15),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1533,(R (R Z6805 u64 64) u128 128),Z1533,Z1533⟩,Z2493,Z3682⟩,⟨⟨Z966,(R Z5275 u106 106),Z966,Z966⟩,⟨(R u107 Z1808 107),(R (R Z7171 u64 64) u128 128),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u53 Z2726 53),(R (R Z3985 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4028 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),Z5401,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R (R Z7291 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z206 65),Z4503,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1205 u56 56),Z5982,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2029,(R (R Z7677 u64 64) u128 128),Z2029,Z2029⟩,Z3093⟩,⟨⟨Z464,(R (R Z4777 u14 14) u78 78),Z464,Z464⟩,⟨(R u32 Z1406 32),Z6402,(R u32 Z1406 32),(R u32 Z1406 32)⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3460⟩,⟨⟨(R u32 Z777 32),Z5072,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1594,Z6934,Z1594,Z1594⟩,Z2585,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,Z5570,Z1088,Z1088⟩,⟨Z1924,Z7431,Z1924,Z1924⟩,(R u120 Z2891 120)⟩,⟨⟨(R Z275 u78 78),(R Z4566 u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6094,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2072 120),(R (R Z7732 u64 64) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4814 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1452,Z6534,Z1452,Z1452⟩,(R u15 Z2421 15),Z3563⟩,⟨⟨Z864,(R Z5156 u106 106),Z864,Z864⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z7000 u64 64) u128 128),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2645,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4234,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1125 u118 118),Z5691,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1963,Z7480,Z1963,Z1963⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z341 4),Z4672,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,(R (R Z6230 u64 64) u128 128),Z1317,Z1317⟩,⟨(R u107 Z2222 107),(R (R Z7790 u64 64) u128 128),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u68 Z592 68),(R (R Z4848 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,Z6666,Z1500,Z1500⟩,Z2472,Z3620⟩,⟨⟨Z924,Z5234,Z924,Z924⟩,⟨Z1761,(R (R Z7094 u64 64) u128 128),Z1761,Z1761⟩,(R Z2692 u56 56),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4312,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1161,Z5752,Z1161,Z1161⟩,⟨Z2003,(R (R Z7551 u64 64) u128 128),Z2003,Z2003⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4752 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1368 91),Z6318,(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R Z2266 u43 43),Z3375⟩,⟨⟨(R u15 Z716 15),(R (R Z4886 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1548 u96 96),(R (R Z6847 u64 64) u128 128),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R Z2503 u128 128),Z3691⟩,⟨⟨(R u4 Z978 4),Z5298,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z7177,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2735 53),(R (R Z3993 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4038 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1038 53),Z5521,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),(R (R Z7306 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u65 Z213 65),Z4508,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u120 Z1218 120),Z6006,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2039,(R (R Z7687 u64 64) u128 128),Z2039,Z2039⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R Z490 u106 106),(R (R Z4782 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1412 32),Z6450,(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2360,Z3493⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5108,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1609 32),Z6940,(R u32 Z1609 32),(R u32 Z1609 32)⟩,Z2606,Z3784⟩⟩,⟨⟨⟨Z35,Z4178,Z35,Z35⟩,⟨Z1098,Z5586,Z1098,Z1098⟩,⟨Z1935,(R (R Z7452 u64 64) u128 128),Z1935,Z1935⟩,(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z281,(R Z4581 u106 106),Z281,Z281⟩,⟨(R u121 Z1280 121),Z6126,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),(R (R Z7740 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4820 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,Z6558,Z1471,Z1471⟩,(R u107 Z2432 107),Z3585⟩,⟨⟨Z888,Z5177,Z888,Z888⟩,⟨(R u65 Z1689 65),(R (R Z7015 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2660 u123 123),Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4252,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,Z5700,Z1129,Z1129⟩,⟨(R Z1973 u118 118),(R (R Z7485 u64 64) u128 128),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125)⟩,⟨⟨(R u4 Z351 4),Z4683,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1327,Z6246,Z1327,Z1327⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u123 123),(R (R Z7811 u64 64) u128 128),(R (R u107 (R Z2238 u105 105) 107) u123 123),(R (R u107 (R Z2238 u105 105) 107) u123 123)⟩,Z3331⟩,⟨⟨(R u109 Z645 109),(R (R Z4854 u14 14) u78 78),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1505,Z6694,Z1505,Z1505⟩,(R Z2479 u64 64),Z3641⟩,⟨⟨(R Z941 u27 27),Z5253,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,Z7123,Z1765,Z1765⟩,(R u120 Z2698 120),Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4398,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1169,Z5838,Z1169,Z1169⟩,⟨Z2008,(R (R Z7577 u64 64) u128 128),Z2008,Z2008⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),Z6334,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u107 Z2274 107),Z3412⟩,⟨⟨(R u15 Z720 15),(R (R Z4891 u14 14) u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1553,Z6901,Z1553,Z1553⟩,Z2507,Z3713⟩,⟨⟨(R u4 Z986 4),Z5311,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z7191,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2745 117),(R (R Z4002 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4044 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1058 117),Z5529,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R (R Z7352 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨Z225,Z4526,Z225,Z225⟩,⟨Z1235,(R (R Z6026 u64 64) u128 128),Z1235,Z1235⟩,⟨(R Z2056 u56 56),(R (R Z7704 u64 64) u128 128),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z4788 u14 14) u78 78),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1423 91),Z6486,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u109 Z2377 109),Z3506⟩,⟨⟨(R u1 Z814 1),Z5136,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1617 32),(R (R Z6958 u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2611 u118 118),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4190,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,Z5660,Z1104,Z1104⟩,⟨Z1942,Z7462,Z1942,Z1942⟩,(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨(R Z329 u79 79),(R Z4586 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1300,(R (R Z6166 u64 64) u128 128),Z1300,Z1300⟩,⟨Z2147,(R (R Z7762 u64 64) u128 128),Z2147,Z2147⟩,(R Z3232 u64 64)⟩,⟨⟨(R u68 Z577 68),(R (R Z4825 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z6578,Z1476,Z1476⟩,(R u109 Z2441 109),Z3594⟩,⟨⟨Z899,Z5191,Z899,Z899⟩,⟨Z1720,(R (R Z7026 u64 64) u128 128),Z1720,Z1720⟩,Z2668,Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4275 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1146,(R Z5715 u106 106),Z1146,Z1146⟩,⟨Z1977,Z7509,Z1977,Z1977⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z365 68),Z4698,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1333,Z6282,Z1333,Z1333⟩,⟨Z2242,(R (R Z7836 u64 64) u128 128),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1513 32),(R (R Z6730 u64 64) u128 128),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2485,Z3651⟩,⟨⟨(R u91 Z952 91),Z5261,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1790 u43 43),(R (R Z7136 u64 64) u128 128),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u120 Z2710 120),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4420,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z5868,Z1178,Z1178⟩,⟨Z2013,(R (R Z7604 u64 64) u128 128),Z2013,Z2013⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4765 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z6358,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2285,Z3418⟩,⟨⟨(R u15 Z724 15),(R (R Z4896 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6908,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3729⟩,⟨⟨(R u68 Z1002 68),Z5356,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R (R Z7226 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R Z4008 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4022 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z5381 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R (R Z7264 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u1 Z186 1),Z4494,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1184 32),Z5970,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2026,(R (R Z7659 u64 64) u128 128),Z2026,Z2026⟩,(R Z3074 u64 64)⟩,⟨⟨Z456,(R (R Z4772 u14 14) u78 78),Z456,Z456⟩,⟨(R (R u91 Z1393 91) u123 123),Z6386,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R u109 Z2336 109),Z3427⟩,⟨⟨Z758,(R Z5063 u106 106),Z758,Z758⟩,⟨(R u15 Z1573 15),Z6921,(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2576,Z3762⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5550 u106 106),Z1070,Z1070⟩,⟨(R u117 Z1913 117),Z7401,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z254 u14 14),Z4552,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1268 121),Z6062,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2068 120),(R (R Z7726 u64 64) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R Z4796 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1436,Z6518,Z1436,Z1436⟩,Z2409,Z3536⟩,⟨⟨(R u65 Z845 65),Z5146,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z6981 u64 64) u128 128),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,Z2635,Z3830⟩⟩,⟨⟨⟨Z88,Z4226,Z88,Z88⟩,⟨Z1116,(R Z5671 u106 106),Z1116,Z1116⟩,⟨Z1954,Z7476,Z1954,Z1954⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z335 4),Z4664,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1313,Z6206,Z1313,Z1313⟩,⟨Z2159,(R (R Z7775 u64 64) u128 128),Z2159,Z2159⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z587 68),(R (R Z4844 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1496 u125 125),Z6646,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2465,Z3615⟩,⟨⟨Z914,Z5229,Z914,Z914⟩,⟨Z1736,(R (R Z7036 u64 64) u128 128),Z1736,Z1736⟩,Z2681,Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4303,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1157,Z5745,Z1157,Z1157⟩,⟨Z1998,(R (R Z7530 u64 64) u128 128),Z1998,Z1998⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z373 68),Z4730,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z6302,Z1338,Z1338⟩,⟨Z2259,(R (R Z7847 u64 64) u128 128),Z2259,Z2259⟩,Z3359⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1535,Z6826,Z1535,Z1535⟩,Z2495,Z3684⟩,⟨⟨Z970,(R Z5276 u106 106),Z970,Z970⟩,⟨Z1814,(R (R Z7172 u64 64) u128 128),Z1814,Z1814⟩,(R u53 Z2728 53),(R (R Z3986 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4030 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5402,Z1023,Z1023⟩,⟨(R u68 Z1863 68),Z7295,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z207 65),Z4505,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1209,Z5990,Z1209,Z1209⟩,⟨Z2030,(R (R Z7681 u64 64) u128 128),Z2030,Z2030⟩,Z3094⟩,⟨⟨(R Z466 u14 14),(R (R Z4778 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u32 Z1407 32),Z6406,(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3465⟩,⟨⟨(R u32 Z778 32),Z5074,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u91 Z1597 91),Z6935,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2600,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,Z5571,Z1090,Z1090⟩,⟨Z1925,(R (R Z7433 u64 64) u128 128),Z1925,Z1925⟩,(R u120 Z2892 120)⟩,⟨⟨(R Z276 u78 78),(R Z4570 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z6098 u64 64) u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2073 120),Z7733,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3203⟩,⟨⟨(R u4 Z557 4),(R (R Z4815 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1455,Z6538,Z1455,Z1455⟩,(R u109 (R u107 Z2428 107) 109),Z3564⟩,⟨⟨Z879,Z5172,Z879,Z879⟩,⟨Z1659,Z7006,Z1659,Z1659⟩,Z2646,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4242,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1126 u118 118),Z5692,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1965,Z7481,Z1965,Z1965⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z345 4),Z4674,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1319,Z6234,Z1319,Z1319⟩,⟨(R u107 Z2224 107),(R (R Z7793 u64 64) u128 128),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3317⟩,⟨⟨Z599,(R (R (R Z4849 u14 14) u78 78) u106 106),Z599,Z599⟩,⟨(R u32 Z1501 32),(R (R Z6670 u64 64) u128 128),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R Z2475 u64 64),Z3633⟩,⟨⟨Z930,(R Z5248 u106 106),Z930,Z930⟩,⟨(R Z1762 u106 106),(R (R Z7117 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u120 Z2693 120),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4374,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1162,(R Z5773 u106 106),Z1162,Z1162⟩,⟨Z2004,(R (R Z7560 u64 64) u128 128),Z2004,Z2004⟩,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4754 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1370 91),Z6322,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2267 u43 43),Z3376⟩,⟨⟨(R u15 Z717 15),(R (R Z4887 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6877 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R Z2504 u128 128),Z3692⟩,⟨⟨(R u4 Z980 4),Z5302,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z7179,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2736 53),(R (R Z3994 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4040 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),(R Z5522 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1877 53),Z7310,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u65 Z214 65),Z4510,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u120 Z1221 120),Z6014,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2052,Z7689,Z2052,Z2052⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4783 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u32 Z1413 32),Z6454,(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2362,Z3495⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5114,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1611 32),Z6943,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2607 u118 118),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4182,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z5653 u106 106),Z1100,Z1100⟩,⟨Z1937,Z7454,Z1937,Z1937⟩,(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨(R u15 Z289 15),(R Z4582 u106 106),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1288,Z6130,Z1288,Z1288⟩,⟨(R u57 Z2093 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4821 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,Z6562,Z1473,Z1473⟩,(R u107 Z2433 107),Z3589⟩,⟨⟨Z889,Z5182,Z889,Z889⟩,⟨(R u65 Z1692 65),Z7016,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2661 u123 123),Z3863⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4258,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z5701,Z1134,Z1134⟩,⟨(R Z1974 u118 118),(R (R Z7487 u64 64) u128 128),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2946⟩,⟨⟨(R u4 Z352 4),Z4686,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1328,Z6254,Z1328,Z1328⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u123 123),(R (R Z7814 u64 64) u128 128),(R (R u107 (R Z2239 u105 105) 107) u123 123),(R (R u107 (R Z2239 u105 105) 107) u123 123)⟩,Z3337⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4856 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1507,(R (R Z6698 u64 64) u128 128),Z1507,Z1507⟩,Z2481,Z3642⟩,⟨⟨(R Z942 u27 27),Z5255,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1787 u43 43),Z7124,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u120 Z2699 120),Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4410,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1172,Z5841,Z1172,Z1172⟩,⟨Z2009,(R (R Z7587 u64 64) u128 128),Z2009,Z2009⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4761 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1378 91),Z6342,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u107 Z2275 107),Z3413⟩,⟨⟨(R u15 Z721 15),(R (R Z4892 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 Z1555 32),Z6902,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3725⟩,⟨⟨(R u4 Z987 4),Z5312,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z7193,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2747 117),(R (R Z4004 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4045 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5530,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z7361 u64 64) u128 128),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨Z228,Z4530,Z228,Z228⟩,⟨(R u57 Z1242 57),Z6034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z7707,Z2058,Z2058⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u91 Z1424 91),(R (R Z6489 u64 64) u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u109 Z2382 109),Z3527⟩,⟨⟨(R u1 Z817 1),Z5137,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1618 32),Z6965,(R u32 Z1618 32),(R u32 Z1618 32)⟩,Z2613,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4198,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,Z5661,Z1105,Z1105⟩,⟨Z1945,(R (R Z7467 u64 64) u128 128),Z1945,Z1945⟩,(R u57 Z2914 57)⟩,⟨⟨Z330,(R Z4588 u106 106),Z330,Z330⟩,⟨Z1302,Z6170,Z1302,Z1302⟩,⟨Z2149,(R (R Z7765 u64 64) u128 128),Z2149,Z2149⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R Z4838 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z6590,Z1479,Z1479⟩,(R u107 Z2444 107),Z3595⟩,⟨⟨Z901,Z5192,Z901,Z901⟩,⟨Z1726,Z7028,Z1726,Z1726⟩,Z2669,Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4286,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1151,Z5732,Z1151,Z1151⟩,⟨Z1982,(R (R Z7511 u64 64) u128 128),Z1982,Z1982⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z366 68),Z4702,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,Z6286,Z1334,Z1334⟩,⟨Z2254,Z7838,Z2254,Z2254⟩,Z3352⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 Z1515 32),Z6758,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2487,Z3675⟩,⟨⟨(R u91 Z954 91),Z5262,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u107 Z1799 107),(R (R Z7144 u64 64) u128 128),(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2716,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4474 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,Z5872,Z1179,Z1179⟩,⟨Z2016,Z7620,Z2016,Z2016⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4766 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6362,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2287,Z3420⟩,⟨⟨(R u15 Z725 15),(R (R Z4897 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1562 32),Z6913,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3732⟩,⟨⟨(R u68 Z1004 68),Z5358,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z7235,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53),(R (R (R Z4009 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4024 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z5397,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z7266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u1 Z188 1),Z4501,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u32 Z1187 32),Z5974,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2027,(R (R Z7666 u64 64) u128 128),Z2027,Z2027⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z461 u14 14),(R (R Z4773 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1394,Z6394,Z1394,Z1394⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3430⟩,⟨⟨(R u15 Z765 15),Z5066,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u91 Z1590 91),Z6923,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2581,Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z5566,Z1076,Z1076⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z7410 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u117 Z2847 117)⟩,⟨⟨Z264,(R Z4562 u106 106),Z264,Z264⟩,⟨(R u121 Z1270 121),Z6077,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2070 120),(R (R Z7729 u64 64) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z4797 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1446 u96 96),Z6526,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u15 Z2410 15),Z3540⟩,⟨⟨(R u65 Z849 65),Z5147,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z6991 u64 64) u128 128),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,Z2637,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4230,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5687,Z1119,Z1119⟩,⟨Z1955,Z7477,Z1955,Z1955⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z339 4),Z4666,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1314,Z6218,Z1314,Z1314⟩,⟨Z2162,(R (R Z7786 u64 64) u128 128),Z2162,Z2162⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z589 68),(R (R Z4846 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u125 125),(R (R Z6650 u64 64) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2467,Z3616⟩,⟨⟨Z916,Z5232,Z916,Z916⟩,⟨Z1738,(R (R Z7052 u64 64) u128 128),Z1738,Z1738⟩,Z2690,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4306,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,Z5746,Z1158,Z1158⟩,⟨Z2000,(R (R Z7538 u64 64) u128 128),Z2000,Z2000⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z377 68),Z4732,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,Z6306,Z1339,Z1339⟩,Z2261,Z3372⟩,⟨⟨(R u15 Z714 15),(R (R Z4883 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1544,(R (R Z6828 u64 64) u128 128),Z1544,Z1544⟩,Z2498,Z3686⟩,⟨⟨(R u4 Z973 4),Z5296,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z7173,Z1818,Z1818⟩,(R u53 Z2729 53),(R (R Z3987 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4031 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),Z5406,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),Z7296,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z208 65),Z4506,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1211,Z5994,Z1211,Z1211⟩,⟨Z2032,(R (R Z7684 u64 64) u128 128),Z2032,Z2032⟩,Z3098⟩,⟨⟨(R Z487 u78 78),(R (R Z4779 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1409,Z6422,Z1409,Z1409⟩,Z2348,Z3488⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5081,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6936,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2601,Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4166,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5576,Z1093,Z1093⟩,⟨Z1929,Z7439,Z1929,Z1929⟩,(R u120 Z2895 120)⟩,⟨⟨Z277,(R Z4578 u106 106),Z277,Z277⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6110,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u120 Z2076 120),Z7738,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R (R Z3205 u118 118) u125 125) u128 128)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z6546,Z1469,Z1469⟩,(R u109 Z2429 109),Z3566⟩,⟨⟨Z882,Z5173,Z882,Z882⟩,⟨(R u1 Z1663 1),(R (R Z7008 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2649,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4247,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1127 u118 118),Z5693,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1968,(R (R Z7482 u64 64) u128 128),Z1968,Z1968⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z346 4),Z4676,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,Z6238,Z1325,Z1325⟩,⟨(R u107 Z2233 107),(R (R Z7795 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3319⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R (R Z4852 u14 14) u78 78),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨(R u32 Z1502 32),Z6682,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z2477 u64 64),Z3635⟩,⟨⟨(R Z938 u27 27),Z5251,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1763 u106 106),Z7118,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2696,Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4378,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,(R Z5781 u106 106),Z1163,Z1163⟩,⟨Z2005,(R (R Z7563 u64 64) u128 128),Z2005,Z2005⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4756 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1372 91),Z6326,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2268,Z3378⟩,⟨⟨(R u15 Z718 15),(R (R Z4888 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6897,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R Z2505 u128 128),Z3696⟩,⟨⟨(R u4 Z982 4),Z5305,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R (R Z7187 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2742 117),(R (R Z3995 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4041 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1053 117),Z5525,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1881 53),(R (R Z7319 u64 64) u128 128),(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u65 Z218 65),Z4512,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u120 Z1224 120),Z6018,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2053 u56 56),(R (R Z7696 u64 64) u128 128),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4785 u14 14) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1418 u27 27),Z6470,(R Z1418 u27 27),(R Z1418 u27 27)⟩,Z2365,Z3498⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5131,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1612 32),(R (R Z6945 u64 64) u128 128),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2608 u118 118),Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4186,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,Z5656,Z1101,Z1101⟩,⟨Z1939,Z7455,Z1939,Z1939⟩,(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨(R u15 Z301 15),(R Z4583 u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1296,Z6154,Z1296,Z1296⟩,⟨Z2138,(R (R Z7753 u64 64) u128 128),Z2138,Z2138⟩,(R (R Z3209 u118 118) u125 125)⟩,⟨⟨(R u4 Z566 4),(R (R Z4823 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R (R Z6566 u64 64) u128 128),Z1474,Z1474⟩,(R u109 (R u107 Z2438 107) 109),Z3591⟩,⟨⟨Z890,Z5185,Z890,Z890⟩,⟨(R Z1706 u105 105),(R (R Z7021 u64 64) u128 128),(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R Z2665 u123 123),Z3866⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4266,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,Z5707,Z1135,Z1135⟩,⟨(R Z1975 u118 118),Z7502,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z353 4),Z4690,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1330,Z6258,Z1330,Z1330⟩,⟨(R (R u107 Z2240 107) u123 123),(R (R Z7816 u64 64) u128 128),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,Z3339⟩,⟨⟨(R u15 Z706 15),(R (R Z4857 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1509,Z6702,Z1509,Z1509⟩,Z2482,Z3645⟩,⟨⟨(R Z943 u27 27),Z5256,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1788,(R (R Z7127 u64 64) u128 128),Z1788,Z1788⟩,(R u120 Z2703 120),(R (R Z3894 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4414,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,Z5842,Z1176,Z1176⟩,⟨Z2010,Z7594,Z2010,Z2010⟩,(R Z2998 u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R Z4762 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1379 91),(R (R Z6346 u64 64) u128 128),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u107 Z2276 107),Z3415⟩,⟨⟨(R u15 Z722 15),(R (R Z4893 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6905,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3726⟩,⟨⟨(R u4 Z990 4),Z5334,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),(R (R Z7201 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2748 117),(R (R Z4006 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4046 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),Z5531,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z7367,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2843 117)⟩,⟨⟨(R Z249 u14 14),Z4534,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1253 57),Z6038,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2059 120),Z7708,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3158⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z4792 u14 14) u78 78),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u91 Z1429 91),(R (R Z6490 u64 64) u128 128),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2388,Z3528⟩,⟨⟨(R u1 Z823 1),(R Z5138 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1620 32),Z6967,(R u32 Z1620 32),(R u32 Z1620 32)⟩,Z2622,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4206,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1110,Z5662,Z1110,Z1110⟩,⟨Z1949,Z7468,Z1949,Z1949⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z332 u79 79),Z4652,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1305,Z6174,Z1305,Z1305⟩,⟨Z2151,(R (R Z7767 u64 64) u128 128),Z2151,Z2151⟩,(R Z3234 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,Z6594,Z1481,Z1481⟩,Z2454,Z3596⟩,⟨⟨Z908,Z5201,Z908,Z908⟩,⟨Z1729,(R (R Z7030 u64 64) u128 128),Z1729,Z1729⟩,Z2670,Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4290,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1153,Z5733,Z1153,Z1153⟩,⟨Z1984,Z7512,Z1984,Z1984⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z367 68),Z4706,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,(R (R Z6290 u64 64) u128 128),Z1335,Z1335⟩,⟨Z2255,(R (R Z7839 u64 64) u128 128),Z2255,Z2255⟩,Z3353⟩,⟨⟨(R u15 Z710 15),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1518,Z6787,Z1518,Z1518⟩,Z2489,Z3677⟩,⟨⟨(R u91 Z958 91),Z5265,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u107 Z1802 107),(R (R Z7151 u64 64) u128 128),(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u53 Z2721 53),(R (R Z3982 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4476 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z5954,Z1180,Z1180⟩,⟨Z2023,(R (R Z7642 u64 64) u128 128),Z2023,Z2023⟩,Z3052⟩,⟨⟨(R Z436 u105 105),(R (R Z4767 u14 14) u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6366,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R Z2294 u106 106),Z3422⟩,⟨⟨(R u15 Z729 15),(R (R Z4901 u14 14) u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z6916 u64 64) u128 128),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3756⟩,⟨⟨(R u68 Z1006 68),Z5362,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),(R (R Z7237 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53),(R (R (R Z4010 u14 14) u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4026 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),Z5398,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),Z7279,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2806⟩,⟨⟨(R u65 Z202 65),Z4502,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1190 32),Z5978,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2028,(R (R Z7672 u64 64) u128 128),Z2028,Z2028⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4774 u14 14) u78 78) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 Z1405 32),(R (R Z6398 u64 64) u128 128),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3441⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5071,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u91 Z1592 91),(R (R Z6931 u64 64) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2582,Z3775⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4134,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,Z5569,Z1087,Z1087⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z7422 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u117 Z2848 117)⟩,⟨⟨Z270,(R Z4564 u106 106),Z270,Z270⟩,⟨(R u121 Z1271 121),Z6078,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R (R Z7731 u64 64) u128 128),Z2071,Z2071⟩,Z3183⟩,⟨⟨(R u4 Z554 4),(R (R Z4798 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R (R Z6530 u64 64) u128 128),Z1447,Z1447⟩,(R u15 Z2411 15),Z3550⟩,⟨⟨Z859,(R Z5155 u106 106),Z859,Z859⟩,⟨(R (R u32 Z1630 32) u64 64),Z6998,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2639,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4232,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1124 u118 118),Z5688,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1961,(R (R Z7478 u64 64) u128 128),Z1961,Z1961⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z340 4),Z4670,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,Z6226,Z1315,Z1315⟩,⟨(R u107 Z2220 107),Z7788,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z4847 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u125 125),Z6658,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2469,Z3619⟩,⟨⟨Z917,Z5233,Z917,Z917⟩,⟨(R Z1760 u106 106),(R (R Z7081 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2691 u56 56),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4310,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1160,Z5751,Z1160,Z1160⟩,⟨Z2001,(R (R Z7545 u64 64) u128 128),Z2001,Z2001⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4751 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,Z6310,Z1340,Z1340⟩,(R Z2264 u43 43),Z3373⟩,⟨⟨(R u15 Z715 15),(R (R Z4884 u14 14) u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6845,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R Z2501 u128 128),Z3690⟩,⟨⟨(R u4 Z976 4),Z5297,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z7176,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2732 53),(R (R Z3988 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4032 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1032 53),Z5417,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z7298,Z1871,Z1871⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z212 65),Z4507,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1212 120),Z6002,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2035,(R (R Z7686 u64 64) u128 128),Z2035,Z2035⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4781 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1410,Z6442,Z1410,Z1410⟩,Z2359,Z3491⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5087,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1607 32),Z6937,(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2602,Z3782⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4170,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5585,Z1095,Z1095⟩,⟨Z1931,(R (R Z7443 u64 64) u128 128),Z1931,Z1931⟩,(R u120 Z2904 120)⟩,⟨⟨(R Z280 u78 78),(R Z4579 u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1279 121),Z6114,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z7739,Z2078,Z2078⟩,(R (R (R Z3206 u118 118) u125 125) u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4819 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,Z6550,Z1470,Z1470⟩,(R u109 Z2430 109),Z3568⟩,⟨⟨Z885,Z5176,Z885,Z885⟩,⟨(R u1 Z1677 1),Z7010,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2658,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4250,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1128 u118 118),Z5697,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1971 u118 118),Z7484,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z347 4),Z4682,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,Z6242,Z1326,Z1326⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R Z7796 u64 64) u128 128),(R (R u107 (R Z2236 u105 105) 107) u123 123),(R (R u107 (R Z2236 u105 105) 107) u123 123)⟩,Z3325⟩,⟨⟨(R u109 Z644 109),(R (R Z4853 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1504 32),(R (R Z6686 u64 64) u128 128),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2478 u64 64),Z3637⟩,⟨⟨Z940,Z5252,Z940,Z940⟩,⟨(R Z1764 u106 106),Z7120,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u120 Z2697 120),Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4382 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z5788 u106 106),Z1165,Z1165⟩,⟨Z2007,(R (R Z7565 u64 64) u128 128),Z2007,Z2007⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z4757 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1373 91),Z6330,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u107 Z2273 107),Z3380⟩,⟨⟨(R u15 Z719 15),(R (R Z4889 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6900 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R Z2506 u128 128),Z3710⟩,⟨⟨(R u4 Z984 4),Z5306,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z7190,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2744 117),(R (R Z3996 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4042 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1056 117),Z5526,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R (R Z7342 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u65 Z219 65),(R Z4514 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1229 u96 96),Z6022,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u56 56),Z7702,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z493,(R (R Z4787 u14 14) u78 78),Z493,Z493⟩,⟨(R u91 Z1422 91),Z6482,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u109 Z2376 109),Z3505⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5133,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1614 32),Z6949,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2609 u118 118),Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4188,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,Z5658,Z1103,Z1103⟩,⟨Z1941,(R (R Z7460 u64 64) u128 128),Z1941,Z1941⟩,(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨(R Z328 u79 79),(R Z4584 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1299,Z6162,Z1299,Z1299⟩,⟨Z2140,(R (R Z7758 u64 64) u128 128),Z2140,Z2140⟩,Z3211⟩,⟨⟨(R u68 Z574 68),(R (R Z4824 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z6570,Z1475,Z1475⟩,(R u109 (R u107 Z2439 107) 109),Z3593⟩,⟨⟨Z895,Z5186,Z895,Z895⟩,⟨Z1712,Z7023,Z1712,Z1712⟩,Z2666,Z3868⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4274 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R Z5714 u106 106),Z1137,Z1137⟩,⟨(R Z1976 u118 118),Z7503,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z361 68),Z4692,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1332,Z6266,Z1332,Z1332⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u123 123),Z7835,(R (R u107 (R Z2241 u105 105) 107) u123 123),(R (R u107 (R Z2241 u105 105) 107) u123 123)⟩,Z3341⟩,⟨⟨(R u15 Z707 15),(R (R Z4858 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1511 32),(R (R Z6710 u64 64) u128 128),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2484,Z3649⟩,⟨⟨(R u91 Z945 91),Z5257,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1789 u43 43),Z7132,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u120 Z2709 120),Z3911⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4418,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,Z5862,Z1177,Z1177⟩,⟨Z2012,(R (R Z7596 u64 64) u128 128),Z2012,Z2012⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4763 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1381 91),Z6350,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u107 Z2278 107),Z3417⟩,⟨⟨(R u15 Z723 15),(R (R Z4895 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1557 32),Z6906,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3727⟩,⟨⟨(R u68 Z999 68),Z5339,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),(R (R Z7214 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2751 117),(R (R Z4007 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4047 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),Z5539,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R (R Z7369 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z250 u14 14),Z4542,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1254 57),Z6042,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2064 120),(R (R Z7711 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z4793 u14 14) u78 78),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1430 91),Z6494,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2400 u78 78) u106 106),Z3530⟩,⟨⟨(R u65 Z840 65),Z5141,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1623 32),(R (R Z6970 u64 64) u128 128),(R u32 Z1623 32),(R u32 Z1623 32)⟩,Z2623,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4210,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,(R Z5665 u106 106),Z1113,Z1113⟩,⟨Z1951,Z7470,Z1951,Z1951⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z333 u79 79),Z4654,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1310,Z6186,Z1310,Z1310⟩,⟨Z2154,(R (R Z7768 u64 64) u128 128),Z2154,Z2154⟩,(R Z3235 u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z4842 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,(R (R Z6598 u64 64) u128 128),Z1487,Z1487⟩,Z2459,Z3613⟩,⟨⟨Z911,Z5207,Z911,Z911⟩,⟨Z1734,(R (R Z7033 u64 64) u128 128),Z1734,Z1734⟩,Z2674,Z3876⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4294,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1154,Z5735,Z1154,Z1154⟩,⟨Z1986,(R (R Z7521 u64 64) u128 128),Z1986,Z1986⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z371 68),Z4722,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z6294,Z1336,Z1336⟩,⟨Z2256,Z7844,Z2256,Z2256⟩,Z3355⟩,⟨⟨(R u15 Z711 15),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1531,Z6803,Z1531,Z1531⟩,Z2491,Z3680⟩,⟨⟨(R u91 Z961 91),Z5266,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u107 Z1805 107),(R (R Z7166 u64 64) u128 128),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u53 Z2725 53),(R (R Z3984 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4488,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5962,Z1181,Z1181⟩,⟨Z2024,Z7649,Z2024,Z2024⟩,Z3072⟩,⟨⟨Z440,(R (R Z4768 u14 14) u78 78),Z440,Z440⟩,⟨(R (R u91 Z1391 91) u123 123),Z6370,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u109 Z2325 109),Z3424⟩,⟨⟨(R u15 Z730 15),(R (R Z4902 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1568,Z6917,Z1568,Z1568⟩,Z2560,Z3758⟩,⟨⟨(R u68 Z1008 68),Z5366,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R (R Z7247 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2760 53),(R (R (R Z4011 u14 14) u78 78) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24980 ok24980)
