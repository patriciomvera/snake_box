import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s31592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1035922479140945964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687948871) (lf 1022425977802244128) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 8560262110191096102934) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130303739076749) (lf 981886981401952314) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 1022435876628267088) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584194605) (lf 8191210140623480274976) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161207443) (lf 1080958476085460999) (lf 14161207443) (lf 14161207443)) (node (lf 846777896962130068) (lf 138552827412566) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 135804250415255) (lf 7010456380421731205134) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023603) (lf 855785090444673080) (lf 2023603) (lf 2023603))) (node (node (lf 12684894349) (lf 15301640199) (lf 12684894349) (lf 12684894349)) (node (lf 1548461) (lf 1022401787338113038) (lf 1548461) (lf 1548461)) (node (lf 52232909938767) (lf 7010483405318030360596) (lf 52232909938767) (lf 52232909938767)) (lf 17114783935))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 9371954890327439704108) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 1022413883576811558) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 7010591495007622332442) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887652990688889487364) (lf 3408241) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819194023) (lf 126457528238156) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 5903633720499123699724) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 972865486616985632) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782145171) (lf 1026920779659116598) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 131956697071716) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769417) (lf 720654011879129102) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 972880879779774524) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375612431) (lf 17046741118) (lf 6375612431) (lf 6375612431)) (node (lf 140200551866551) (lf 1044959917650018318) (lf 140200551866551) (lf 140200551866551)) (node (lf 139653010940122) (lf 7674539171474529533974) (lf 139653010940122) (lf 139653010940122)) (lf 3326211))) (node (node (node (lf 1351813) (lf 3457359) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 12214796342) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 124806381666352) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 6494001599448057430048) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 7583703081) (lf 15033172046) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353681) (lf 8191093036038052151308) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 8191246172719034187814) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 112159246368844) (lf 5973155865) (lf 5973155865)) (node (lf 8120639543) (lf 9298140915524447191126) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 7010591488410552565774) (lf 51133398278171) (lf 51133398278171)) (node (lf 66527500640313) (lf 7674737355146901635140) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270361) (lf 119855828107354) (lf 270361) (lf 270361)) (node (lf 1441185969645944864) (lf 1022420479572934678) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 12986944728738600452128) (lf 8560009908611962896406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162383))) (node (node (node (lf 335897) (lf 3391835) (lf 335897) (lf 335897)) (node (lf 33538124898341) (lf 1008908577555464250) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 1044959920737026108) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958125) (lf 7305739403486046912544) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 1105925) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 1144034160575987790) (lf 1466515) (lf 1466515)) (node (lf 981902380672499858) (lf 5903633721598635327502) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958547) (lf 855780692398161968) (lf 958547) (lf 958547))) (node (node (lf 6107127819) (lf 131950455947342) (lf 6107127819) (lf 6107127819)) (node (lf 105015911276699) (lf 1022405085738827788) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725987057755) (lf 891790797719519246) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 8560289163674697580624) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10773096719422698307588) (lf 1144052852877934716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 97926681079912863791333380) (lf 1022424877887946778) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 846759199492243478) (lf 1876195) (lf 1876195)) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3178809) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 119858310889516) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044291) (lf 1022439171941974048) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 6493974574551758274586) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3359079) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1026922977675739194) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 124809066020952) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501005) (lf 882793494069411872) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 1135001673158066220) (lf 1220629) (lf 1220629)) (node (lf 1098981675118133396) (lf 126458467762266) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 135804653068439) (lf 7969687072256372719630) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859795) (lf 8560226100085774745656) (lf 1859795) (lf 1859795))) (node (node (lf 103364831690900) (lf 16107044869) (lf 103364831690900) (lf 103364831690900)) (node (lf 1564735) (lf 1130494775464869902) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 8191075026037589147668) (lf 6376087631) (lf 6376087631)) (lf 9408965512754617893054))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 102266795671606) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1022425978204897318) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 7969849208440028119066) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797121270329483268) (lf 3359091) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040386703) (lf 139651667968076) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412305) (lf 675616916093714444) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735143) (lf 1044923081460252704) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870386017198214) (lf 1135007170716205110) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802102669479) (lf 131956831289446) (lf 135802102669479) (lf 135802102669479)) (node (lf 103972048137830297584074776) (lf 6789149494732342476814) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 8191237178713918963774) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375563287) (lf 1008923973335646294) (lf 6375563287) (lf 6375563287)) (node (lf 4228358201) (lf 1022413882368851988) (lf 4228358201) (lf 4228358201)) (node (lf 53332690051161) (lf 8559982887014198624278) (lf 53332690051161) (lf 53332690051161)) (lf 3383707))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 1417387) (lf 8855473083357955145782) (lf 1417387) (lf 1417387)) (node (lf 6107553867) (lf 1022424879901212728) (lf 6107553867) (lf 6107553867)) (node (lf 909421) (lf 7969741125347505913888) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 3416479) (lf 2214731791) (lf 2214731791)) (node (lf 16174686381) (lf 983118) (lf 16174686381) (lf 16174686381)) (node (lf 1080987069898653840) (lf 8560081960708442816524) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194321) (lf 7674674293757002055728) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 981896878013235276) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289750265880) (lf 9298167939321234718810) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 7010609502809062080526) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 13872496543862660726840) (lf 8560262135479863541828) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15100813457) (lf 1135030260460388448) (lf 15100813457) (lf 15100813457)) (node (lf 5570601027) (lf 1022431474689376278) (lf 5570601027) (lf 5570601027)) (node (lf 123710025179297) (lf 8191102048734865047574) (lf 123710025179297) (lf 123710025179297)) (lf 3195157))) (node (node (node (lf 1384583) (lf 3539291) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 117660227125306) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458639373) (lf 1044959920871243838) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958115) (lf 8191183119025716002848) (lf 1958115) (lf 1958115))) (node (node (lf 11879587985) (lf 139646903238663) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 125352379449422) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 6936651389728249266190) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 8191291214212866113584) (lf 974899) (lf 974899))) (node (node (lf 12550627467) (lf 14362386518) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 1022418279878557708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1567320846489067610) (lf 8191291195521168441358) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 14020088513050675216444)) (node (node (lf 11342749859) (lf 7896044227642150830124) (lf 11342749859) (lf 11342749859)) (node (lf 125907840311491) (lf 124804905271322) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 855766398747000854) (lf 1876069) (lf 1876069)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 131952938975276) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575462789254) (lf 1022413883442593828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108608413863) (lf 7305631313796454940698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3506535) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 1144016568390189114) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465414) (lf 138003608223836) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980517101) (lf 7969885240535582031904) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220755) (lf 837769595174993974) (lf 1220755) (lf 1220755)) (node (lf 31339772698647) (lf 139652607492186) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 6493974567954688507918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 7674701321951836094524) (lf 2007157) (lf 2007157))) (node (node (lf 2214813719) (lf 1089656) (lf 2214813719) (lf 2214813719)) (node (lf 516151) (lf 1022421578547707918) (lf 516151) (lf 516151)) (node (lf 8523604055) (lf 8191210134026410508308) (lf 8523604055) (lf 8523604055)) (lf 16980517089))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 12214452278) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 1044959919260631078) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 8191291202118238208026) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11611021453) (lf 3252619) (lf 11611021453) (lf 11611021453)) (node (lf 1071953479747289230) (lf 8486529206778466173004) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553901283135817486237712) (lf 6936696424625011425292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114734831) (lf 7010591500505180471332) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 12482723847) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 16107110512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 7674593210272011567118) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986667575) (lf 936853182272372798) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228046863) (lf 117656804851798) (lf 4228046863) (lf 4228046863)) (node (lf 4228325409) (lf 1022431474555158548) (lf 4228325409) (lf 4228325409)) (node (lf 53332690018337) (lf 6936696430122569564182) (lf 53332690018337) (lf 53332690018337)) (lf 3260681))) (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (node (lf 1400995) (lf 8043699252721969889338) (lf 1400995) (lf 1400995)) (node (lf 14698504387) (lf 1044959920468590648) (lf 14698504387) (lf 14698504387)) (node (lf 892971) (lf 7010555469509138186272) (lf 892971) (lf 892971))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 1080981565829988430) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107619411) (lf 8191246158425383026700) (lf 6107619411) (lf 6107619411)) (node (lf 16175177905) (lf 8560118009296671146032) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563877013) (lf 1089614) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 8486529217773582450784) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 7969849201842958352398) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007707) (lf 8191327255104513048646) (lf 1007707) (lf 1007707))) (node (node (lf 3422871587) (lf 1144039658738401380) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1130525562327777302) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 7305703369191469744150) (lf 15101272273) (lf 15101272273)) (lf 3326229))) (node (node (node (lf 1384581) (lf 3318163) (lf 1384581) (lf 1384581)) (node (lf 97318390292645) (lf 126456320278586) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 124807723843652) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859755) (lf 7969840204539308245024) (lf 1859755) (lf 1859755))) (node (node (lf 1543675923) (lf 11543085063) (lf 1543675923) (lf 1543675923)) (node (lf 12685041813) (lf 138546787582030) (lf 12685041813) (lf 12685041813)) (node (lf 103367511432038939215151126) (lf 7674521152677973508110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 1044931877553274928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797013) (lf 14630469639) (lf 10805797013) (lf 10805797013)) (node (lf 8389107771) (lf 1022425976460066828) (lf 8389107771) (lf 8389107771)) (node (lf 53332690034767) (lf 8560289127390813863950) (lf 53332690034767) (lf 53332690034767)) (lf 1139548161054703804)) (node (node (lf 11611218085) (lf 112161729380396) (lf 11611218085) (lf 11611218085)) (node (lf 1026930679425286276) (lf 1022408385615937568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280612) (lf 882787996511272982) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 8855401020266358947884) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 1022425978070679588) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 8191075029336124031002) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476885643) (lf 3391851) (lf 11476885643) (lf 11476885643)) (node (lf 16040468647) (lf 117661435084876) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929432590) (lf 5903597691702104670220) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676941) (lf 7969930276531855818784) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838921751) (lf 12214919222) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 15033368672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 7231844330904412749838) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 8191237177614407335996) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214780943) (lf 16912523388) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 1022431474152505358) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 6493947550754970746902) (lf 140202833862871) (lf 140202833862871)) (lf 16913400032))) (node (node (node (lf 303109) (lf 3293511) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 123157516910646) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1022424879364341808) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404873) (lf 6493992592248802672672) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1035940072535146572) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 720652912367501324) (lf 132505178579145) (lf 132505178579145)) (node (lf 2089199) (lf 6789194543922755797030) (lf 2089199) (lf 2089199))) (node (node (lf 3825410069) (lf 1008908580172857402) (lf 3825410069) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 17046683768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 6789194530728616263694) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 8560262132181328658494) (lf 16577781975) (lf 16577781975))) (node (node (lf 10551960982613844508694) (lf 1026940570734198874) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 4094042145) (lf 1022401787874983958) (lf 4094042145) (lf 4094042145)) (node (lf 53332555735073) (lf 7674566193072293806102) (lf 53332555735073) (lf 53332555735073)) (lf 3244301))) (node (node (node (lf 335879) (lf 3277145) (lf 335879) (lf 335879)) (node (lf 12550758539) (lf 918836586618650682) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921925) (lf 1022425979681292348) (lf 44535388921925) (lf 44535388921925)) (node (lf 811083) (lf 8191147090228696973344) (lf 811083) (lf 811083))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1008926169741606990) (lf 3959840787) (lf 3959840787)) (node (lf 14430134467) (lf 7010429358823966933006) (lf 14430134467) (lf 14430134467)) (node (lf 132506789224625) (lf 8191201142220318539824) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 123154362794062) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178124558541550600218) (lf 1022395190134030348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331803290) (lf 7305793436785970806798) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056411) (lf 972891874896052304) (lf 2056411) (lf 2056411))) (node (node (lf 8338730055520019054755) (lf 1135039056553410672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1022413882771505178) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 8191183113528157863958) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326231))) (node (node (node (lf 1646737) (lf 3473761) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 139650460008506) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 1022435875957178438) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 7305766425083811184672) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 1008900883591462956) (lf 10134659219) (lf 10134659219)) (node (lf 12416491669) (lf 125358687682646) (lf 12416491669) (lf 12416491669)) (node (lf 122610110881991) (lf 8559964868217642598414) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007251) (lf 8191201146618365050936) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 15033171975) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 1022439170599796748) (lf 1548475) (lf 1548475)) (node (lf 6510338135) (lf 7969669061156398088212) (lf 6510338135) (lf 6510338135)) (lf 14093884496544902398014)) (node (node (lf 1368103) (lf 11543363628) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 1022420480244023328) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 8191246163922941165590) (lf 128108474179749) (lf 128108474179749)) (lf 3522861))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1080958476085739564) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1022431475360464928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 999881586957320214) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 3424613) (lf 1138699) (lf 1138699)) (node (lf 130304812884109) (lf 8855446063959214129210) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062962225558880396) (lf 124808529150032) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501029) (lf 8560145022098342395936) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013756563) (lf 94566053412871) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901284) (lf 139652339056726) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 122609976631447) (lf 7231817309306648477710) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056419) (lf 8191210153817619808312) (lf 2056419) (lf 2056419))) (node (node (lf 12684796045) (lf 15301927012) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 1022405085873045518) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451415) (lf 7305631310497920057364) (lf 69825364451415) (lf 69825364451415)) (lf 17114718431))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 8855473077860397006892) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 1022420480646676518) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 828747000005984282) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797105876965343236) (lf 3441009) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 131955086458956) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434573) (lf 7010438364923710062604) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 8191327234213792120864) (lf 7584211047) (lf 7584211047))) (node (node (lf 819738705199775878) (lf 1080963975053443126) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091735) (lf 15301804132) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 8191075022739054264334) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 8191327249606954909756) (lf 8121147495) (lf 8121147495))) (node (node (lf 6375858209) (lf 17046683655) (lf 6375858209) (lf 6375858209)) (node (lf 17114325179) (lf 1022401787740766228) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940118) (lf 7969687076654419230742) (lf 139653010940118) (lf 139653010940118)) (lf 3416479))) (node (node (node (lf 1613957) (lf 3490127) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 138550679928886) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 1044959919931719728) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 6789149504627947126816) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79174434898054) (lf 3219847) (lf 79174434898054) (lf 79174434898054)) (node (lf 11216124826914660876304) (lf 15301640270) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1080987069898653896) (lf 7010555458514021908492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13577312605488510795824) (lf 8191291208715307974694) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84628054252200188107210772) (lf 13691297868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136281) (lf 9371927891819419615318) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 7305739393590442262542) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13872496543863466164312) (lf 8191246189211708604484) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 270353) (lf 1135026961925505114) (lf 270353) (lf 270353)) (node (lf 1441185969377509408) (lf 1022421579084578838) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 12986944728738332016672) (lf 8191093041535610290198) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244303))) (node (node (node (lf 79791760605869320014184452) (lf 3440987) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1026922976333381690) (lf 33538393350181) (lf 33538393350181)) (node (lf 59929625501773) (lf 1022424880303865918) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941731) (lf 7674674284960909033504) (lf 1941731) (lf 1941731))) (node (node (lf 10805715085) (lf 126452763508743) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1080987063388209230) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 6124994650483552600078) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 8191210149419573297200) (lf 958515) (lf 958515))) (node (node (lf 6107389979) (lf 9060679758) (lf 6107389979) (lf 6107389979)) (node (lf 105015911211163) (lf 1022407284762116108) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718605901) (lf 8191246159524894654478) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 999917870841036888) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88255274378863047984037892) (lf 100067101294636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 1022425977399590938) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 8191201127926667378710) (lf 1892579) (lf 1892579)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3277113) (lf 155659) (lf 155659)) (node (lf 12282306727) (lf 123156845821996) (lf 12282306727) (lf 12282306727)) (node (lf 963880284776317062) (lf 1130525562998865952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798886) (lf 6789122479731647971354) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3408231) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 9371981919621785370682) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 1022439175700070488) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389500973) (lf 8191237162221244547104) (lf 8389500973) (lf 8389500973))) (node (node (lf 1243006692703223812) (lf 1144008872278605868) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098981675520786580) (lf 131956025983066) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135804116066455) (lf 693632414114856974) (lf 135804116066455) (lf 135804116066455)) (node (lf 1859763) (lf 8191327247407931654200) (lf 1859763) (lf 1859763))) (node (node (lf 103364831690892) (lf 16107217008) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228341815) (lf 1022413881966198798) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 8560009907512451268628) (lf 8523604059) (lf 8523604059)) (lf 17114833137))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9371783759039157452854) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1022431475763118118) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 855768597770256410) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9731940491) (lf 3391859) (lf 9731940491) (lf 9731940491)) (node (lf 16040583311) (lf 8486466156383682871372) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192781) (lf 8191029985643268849676) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 8560289137286418513952) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870385950048390) (lf 102263641718842) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669463) (lf 15436021862) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987383320) (lf 7010510423617259749390) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8523800663) (lf 7969885257028256448574) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228079631) (lf 1026938371845161046) (lf 4228079631) (lf 4228079631)) (node (lf 4228358193) (lf 1022418280415428628) (lf 4228358193) (lf 4228358193)) (node (lf 53332690051153) (lf 6051252714582900473878) (lf 53332690051153) (lf 53332690051153)) (lf 3178761))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1035927977907241014) (lf 11611234467) (lf 11611234467)) (node (lf 13758980291) (lf 1022431476971077688) (lf 13758980291) (lf 13758980291)) (node (lf 893027) (lf 8191102054232423186464) (lf 893027) (lf 893027))) (node (node (lf 3288473615) (lf 3441021) (lf 3288473615) (lf 3288473615)) (node (lf 16174686377) (lf 16912449614) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898621072) (lf 7010609501709550452748) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507191877809) (lf 7969822198936891752496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563877015) (lf 1026932871938015239) (lf 14563877015) (lf 14563877015)) (node (lf 12416639145) (lf 8486529214475047567450) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825607806998102042) (lf 846754801445732366) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496542763149099064) (lf 936857580318883910) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 123156108083344) (lf 1035953267547095140) (lf 123156108083344) (lf 123156108083344)) (node (lf 97322144410151951708749891) (lf 1022435872735952918) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321425) (lf 6789194535126662774806) (lf 15101321425) (lf 15101321425)) (lf 3227925))) (node (node (node (lf 1646727) (lf 3178845) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 119859250413626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947084) (lf 1022425980218163268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958091) (lf 8560118000500578123808) (lf 1958091) (lf 1958091))) (node (node (lf 14027071633) (lf 94567060324396) (lf 14027071633) (lf 14027071633)) (node (lf 12685090995) (lf 1135032458745249870) (lf 12685090995) (lf 12685090995)) (node (lf 52232775720983) (lf 7010438366023221690382) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 972874282710007856) (lf 811091) (lf 811091))) (node (node (lf 14698111115) (lf 14362402902) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1022420478901846028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567320846489067596) (lf 8560226076996030562318) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 14020088513050138345532)) (node (node (lf 11611185315) (lf 8855274919476792344620) (lf 11611185315) (lf 11611185315)) (node (lf 125907840344261) (lf 1022439171539320858) (lf 125907840344261) (lf 125907840344261)) (node (lf 64328477483077) (lf 8191210135125922136086) (lf 64328477483077) (lf 64328477483077)) (lf 3326245)))) (node (node (node (node (lf 548883) (lf 3473723) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 11543707692) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575395639430) (lf 1022418281489170468) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143297191) (lf 7674566195271317061658) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403045515) (lf 3309929) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 9372080998813587701818) (lf 11879669903) (lf 11879669903)) (node (lf 100948774286038799349235726) (lf 127558583386204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177933) (lf 891800693324169248) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253525) (lf 837769595309211702) (lf 1253525) (lf 1253525)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 6789122473134578204686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389599349) (lf 7969849227131725791292) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214813711) (lf 983047) (lf 2214813711) (lf 2214813711)) (node (lf 8523341879) (lf 1022424877082640398) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 8191246162823429537812) (lf 8523604047) (lf 8523604047)) (lf 17047716080))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 100063611830326) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 1022418282294476848) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 8191327230915257237530) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758505101) (lf 3375481) (lf 13758505101) (lf 13758505101)) (node (lf 1071961176731369614) (lf 8855464088253328293964) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901350691461298454544) (lf 7010483400919983849484) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974511) (lf 7010609514903689986084) (lf 1974511) (lf 1974511))) (node (node (lf 3825410071) (lf 12483354682) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 138554572243056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 7969741115451901263886) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 8191291221909447508030) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375530511) (lf 1135024762902249558) (lf 6375530511) (lf 6375530511)) (node (lf 4228259873) (lf 1022435872601735188) (lf 4228259873) (lf 4228259873)) (node (lf 53332689952801) (lf 7010483406417541988374) (lf 53332689952801) (lf 53332689952801)) (lf 3293449))) (node (node (node (lf 1368199) (lf 3178841) (lf 1368199) (lf 1368199)) (node (lf 1532075) (lf 8265060181606887161914) (lf 1532075) (lf 1532075)) (node (lf 14698504331) (lf 1022421581634715708) (lf 14698504331) (lf 14698504331)) (node (lf 909411) (lf 7674638256163890004000) (lf 909411) (lf 909411))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 117655797940302) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 7969930265536739541004) (lf 6107586627) (lf 6107586627)) (node (lf 132507057660081) (lf 7010609521500759752752) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 1105998) (lf 12416458905) (lf 12416458905)) (node (lf 34638710399003) (lf 8855464099248444571744) (lf 34638710399003) (lf 34638710399003)) (node (lf 120410684874907) (lf 855762000700489742) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007675) (lf 8560262136579375169606) (lf 1007675) (lf 1007675))) (node (node (lf 11208532131) (lf 1080990363332509798) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1044959918186889238) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 7674638250666331865110) (lf 123709622460577) (lf 123709622460577)) (lf 3162391))) (node (node (node (lf 1646725) (lf 3375457) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1022439174357893188) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 846764697050382368) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 11543830572) (lf 1812111379) (lf 1812111379)) (node (lf 12685090981) (lf 139646433427534) (lf 12685090981) (lf 12685090981)) (node (lf 103367511432038389123694614) (lf 7969669057857863204878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 7010609525898806263864) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 14630838362) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860077) (lf 1022431474018287628) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 5903633724897170210836) (lf 69825498701915) (lf 69825498701915)) (lf 2089087)) (node (node (lf 15369314469) (lf 8265060173910305767468) (lf 15369314469) (lf 15369314469)) (node (lf 1026932878448541828) (lf 1022413883174158368) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 8191237156723686408214) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 981879284820557868) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 1022431475628900388) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 8560009910810986151962) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624369291) (lf 3457387) (lf 13624369291) (lf 13624369291)) (node (lf 12819243151) (lf 119860458373196) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644899552838074382) (lf 6493893502061884063756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676909) (lf 936836689597956128) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546404981246148614) (lf 981884783385329718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 138553498501216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 7305631307199385174030) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072821) (lf 7969885255928744820796) (lf 2072821) (lf 2072821))) (node (node (lf 4228128791) (lf 16912449543) (lf 4228128791) (lf 4228128791)) (node (lf 8523341883) (lf 1022435872199081998) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612375) (lf 7010456384819777716246) (lf 140202699612375) (lf 140202699612375)) (lf 3162371))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 125356540198966) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1022425978875985968) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404841) (lf 6936714450018637217824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301739535) (lf 3473785) (lf 5301739535) (lf 5301739535)) (node (lf 3288703017) (lf 9372081008709192351820) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353741) (lf 8191075021639542636556) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 8560081975002093977638) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 102263642062906) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (node (lf 123159866572952) (lf 7010555459613533536270) (lf 123159866572952) (lf 123159866572952)) (node (lf 16577781943) (lf 999903577189875774) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613844475918) (lf 1026940570868416602) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 3825606689) (lf 1022405086409916438) (lf 3825606689) (lf 3825606689)) (node (lf 53332287299617) (lf 7969714098252183502870) (lf 53332287299617) (lf 53332287299617)) (lf 3260685))) (node (node (node (lf 204817) (lf 3293529) (lf 204817) (lf 204817)) (node (lf 1417261) (lf 9298077849736501100602) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1022431477239513148) (lf 44535388921869) (lf 44535388921869)) (node (lf 811051) (lf 8560081971703559094304) (lf 811051) (lf 811051))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 1499315) (lf 1080983764853276750) (lf 1499315) (lf 1499315)) (node (lf 14430134419) (lf 8191020979543525720078) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 8560136023695180660784) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 125353386082382) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 1022398488668962828) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126020317460381850) (lf 7674728318260832927758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 8191327260602071187536) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 1144046255204073479) (lf 1351717) (lf 1351717)) (node (lf 55530505150531) (lf 1022418280818081818) (lf 55530505150531) (lf 55530505150531)) (node (lf 827491) (lf 7010609507207108591638) (lf 827491) (lf 827491)) (lf 3424537))) (node (node (node (lf 1384601) (lf 3490145) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 963872582892437562) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062963875027697860) (lf 124807858061382) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194661) (lf 7674701306558673305632) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 1026915279751708679) (lf 10403094675) (lf 10403094675)) (node (lf 16443187365) (lf 126458199326806) (lf 16443187365) (lf 16443187365)) (node (lf 122610110881943) (lf 5903651735997144842254) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007219) (lf 8560136028093227171896) (lf 2007219) (lf 2007219))) (node (node (lf 12684845197) (lf 15033491552) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 1044959917515800588) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 8191029990041315360788) (lf 69825498701903) (lf 69825498701903)) (lf 14093884496544365527102)) (node (node (lf 56627600613411) (lf 963864884029276204) (lf 56627600613411) (lf 56627600613411)) (node (lf 56630687899719) (lf 1130506871300915232) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 936831192039817238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211569))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 94566053691436) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 98531217785703672605851654) (lf 1022435873407041568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 8560289131788860375062) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3457381) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 9371954898024021098554) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027648652) (lf 1022439175163199568) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315693645) (lf 7305793446681575456800) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161240211) (lf 94567060668460) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520901268) (lf 123159932829786) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 118211661586583) (lf 7305604285601620901902) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056403) (lf 8560145035292481929272) (lf 2056403) (lf 2056403))) (node (node (lf 846764701211852940) (lf 15436128358) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 2072765) (lf 1022407284896333838) (lf 2072765) (lf 2072765)) (node (lf 6376087639) (lf 7674566191972782178324) (lf 6376087639) (lf 6376087639)) (lf 17114718399))) (node (node (node (lf 1204363) (lf 3391811) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 9372080991117006307372) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 1022421580158320678) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 7010609509406131847194) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819193999) (lf 13691191372) (lf 12819193999) (lf 12819193999)) (node (lf 44535523155985) (lf 7231799293808627335180) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523751535) (lf 8560262115688654241824) (lf 8523751535) (lf 8523751535))) (node (node (lf 963853893275631750) (lf 1080963975187660854) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505339063) (lf 138553766936676) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210438467608) (lf 8560009904213916385294) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147479) (lf 999902477678247996) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127759) (lf 17046757502) (lf 1812127759) (lf 1812127759)) (node (lf 17114325175) (lf 1022405086275698708) (lf 17114325175) (lf 17114325175)) (node (lf 139652943790294) (lf 693636812161368086) (lf 139652943790294) (lf 139652943790294)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 3959775267) (lf 139650191573046) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 1022420481854636088) (lf 6107537483) (lf 6107537483)) (node (lf 1080992019110232232) (lf 6936723457217891975200) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 11879686313) (lf 15435874382) (lf 11879686313) (lf 11879686313)) (node (lf 1008921229187940496) (lf 7674638245168773726220) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13577312604388730732592) (lf 6936804530807277813808) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10268893333) (lf 13690830855) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 8191183109130111352846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 7969930296323065118788) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 794657) (lf 1144034161180262490) (lf 794657) (lf 794657)) (node (lf 1597507) (lf 1022424877619511318) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 6789149499130388987926) (lf 123710025179345) (lf 123710025179345)) (lf 3490067))) (node (node (node (lf 1187975) (lf 3473755) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1080966172667134010) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140365) (lf 1022431477373730878) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 7969822190140798730272) (lf 1941707) (lf 1941707))) (node (node (lf 11879456909) (lf 131950455947269) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1035953265466703950) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 6493929531958414721038) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 8191246178216592326704) (lf 974947) (lf 974947))) (node (node (lf 12550627475) (lf 138547525812302) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1022408384273760268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057741) (lf 8560181040999756775438) (lf 68725987057741) (lf 68725987057741)) (lf 14020088513050675347548)) (node (node (lf 10773348921001831055364) (lf 8855256905078282829868) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953940561512800755716) (lf 1022431474957811738) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859779) (lf 7674701301061115166742) (lf 1859779) (lf 1859779)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 125355869110316) (lf 12282290339) (lf 12282290339)) (node (lf 1035937878814244998) (lf 1044959918857977888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563297027211302) (lf 7010483408616565243930) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3424615) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 9372026955618059157562) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 1044959922616074328) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315497005) (lf 8560172043696106668064) (lf 7315497005) (lf 7315497005))) (node (node (lf 151734014066692) (lf 1144008871808172039) (lf 151734014066692) (lf 151734014066692)) (node (lf 1499191) (lf 14630715482) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 8191048001141289992206) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1728691) (lf 7231979464182001549372) (lf 1728691) (lf 1728691))) (node (node (lf 103364428988556) (lf 16107233392) (lf 103364428988556) (lf 103364428988556)) (node (lf 516155) (lf 1022418280012775438) (lf 516155) (lf 516155)) (node (lf 69825364418639) (lf 7010591491709087449108) (lf 69825364418639) (lf 69825364418639)) (lf 17114833121))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 112162400469046) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1022435873809694758) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 8191210137324945391642) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11610988683) (lf 3424627) (lf 11610988683) (lf 11610988683)) (node (lf 855780697633505422) (lf 981896877006602316) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843418129) (lf 6051252709085342334988) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523735119) (lf 7010555471708161441828) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 138553901154406) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509769) (lf 7231871352502177021966) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 8191246185913173721150) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375563279) (lf 1035945571099918422) (lf 6375563279) (lf 6375563279)) (node (lf 4228358177) (lf 1022424877485293588) (lf 4228358177) (lf 4228358177)) (node (lf 53332690051105) (lf 6493974572352735019030) (lf 53332690051105) (lf 53332690051105)) (lf 3211529))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 918836583800078394) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 1022435875017654328) (lf 14698520779) (lf 14698520779)) (node (lf 1007725) (lf 6789194540624220913696) (lf 1007725) (lf 1007725))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 16174686353) (lf 17046683726) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 8191201122429109239820) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177961) (lf 828759094633889840) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805780629) (lf 1035940073541779532) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 9372026973210245202010) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 8191201123528620867598) (lf 122610245066955) (lf 122610245066955)) (node (lf 1024123) (lf 8191291226307494019142) (lf 1024123) (lf 1024123))) (node (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 124804636835862) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 6936768487716607623190) (lf 123710025113761) (lf 123710025113761)) (lf 3277077))) (node (node (node (lf 1187973) (lf 3244381) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 123157785346106) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 1022431477776384068) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 7010609512704666730528) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 11543085061) (lf 14027202705) (lf 14027202705)) (node (lf 12416606373) (lf 126451891093582) (lf 12416606373) (lf 12416606373)) (node (lf 48934106488855) (lf 7231799294908138962958) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 8191327243009885143088) (lf 811059) (lf 811059))) (node (node (lf 14698373275) (lf 14630469637) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 1022421578413490188) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 8191327224318187470862) (lf 1826911) (lf 1826911)) (lf 114852565098911132447113276)) (node (node (lf 125905692565667) (lf 9297996777246626889772) (lf 125905692565667) (lf 125905692565667)) (node (lf 918844288368394372) (lf 1044959918455324698) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731139018789) (lf 8560145016600784257046) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3506491) (lf 548899) (lf 548899)) (node (lf 8486322021408760414342) (lf 138550008840236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 1022420480512458788) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 7969714100451206758426) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3342697) (lf 11476787339) (lf 11476787339)) (node (lf 12819243175) (lf 13690847308) (lf 12819243175) (lf 12819243175)) (node (lf 100949364581849158054887438) (lf 1044959923018727518) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177901) (lf 8191246169420499304480) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 100064618463286) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 126458870415456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 6936696425724523053070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131109) (lf 855787289467928636) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228128795) (lf 1106040) (lf 4228128795) (lf 4228128795)) (node (lf 1040447) (lf 1022425976594284558) (lf 1040447) (lf 1040447)) (node (lf 123710025195735) (lf 8191291198819703324692) (lf 123710025195735) (lf 123710025195735)) (lf 17047716064))) (node (node (node (lf 106501) (lf 3227975) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 117659958689846) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 1022420481317765168) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 999883785980575770) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13758734477) (lf 3408249) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176731336846) (lf 1026932873280389196) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461164236816) (lf 7231844329804901122060) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718439) (lf 8191201135623248773156) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 963872583899070522) (lf 5972893719) (lf 5972893719)) (node (lf 9076626847213796245654) (lf 139654083887216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687640) (lf 747675609643401230) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783959) (lf 972881979291402302) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375858199) (lf 1144031962157006934) (lf 6375858199) (lf 6375858199)) (node (lf 4094107697) (lf 124804502618132) (lf 4094107697) (lf 4094107697)) (node (lf 53332555800657) (lf 7231844335302459260950) (lf 53332555800657) (lf 53332555800657)) (lf 3326217))) (node (node (node (lf 1630343) (lf 3211609) (lf 1630343) (lf 1630343)) (node (lf 1400971) (lf 8412634134196832010298) (lf 1400971) (lf 1400971)) (node (lf 981896882577490058) (lf 1130507972691607612) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909387) (lf 7969786161343779700768) (lf 909387) (lf 909387))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 3691405347) (lf 1135024762163740750) (lf 3691405347) (lf 3691405347)) (node (lf 6107586579) (lf 5534689832924518449166) (lf 6107586579) (lf 6107586579)) (node (lf 16175145169) (lf 7674692308155511570480) (lf 16175145169) (lf 16175145169))) (node (node (lf 14563942553) (lf 117656804573262) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665770) (lf 8855473106447699329120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868874) (lf 8191210130727875624974) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072827) (lf 999907975236386886) (lf 2072827) (lf 2072827))) (node (node (lf 11476967587) (lf 1080990363466727526) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1022405086678351898) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 8191147084731138834454) (lf 15101272225) (lf 15101272225)) (lf 3211543))) (node (node (node (lf 1253521) (lf 3408225) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 12483231802) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1044959921273897028) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 8191201133424225517600) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 963864887317676076) (lf 1812127763) (lf 1812127763)) (node (lf 12685090965) (lf 119861129461846) (lf 12685090965) (lf 12685090965)) (node (lf 119311441748167) (lf 675618015605342222) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056437) (lf 7674692312553558081592) (lf 2056437) (lf 2056437))) (node (node (lf 12684894363) (lf 15033171973) (lf 12684894363) (lf 12684894363)) (node (lf 8389107757) (lf 1022435872064864268) (lf 8389107757) (lf 8389107757)) (node (lf 6510338139) (lf 6789077440436839301140) (lf 6510338139) (lf 6510338139)) (lf 14093884496544902529118)) (node (node (lf 15369347237) (lf 8855355984270085161004) (lf 15369347237) (lf 15369347237)) (node (lf 1026932878649892996) (lf 1130500274231050272) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132933) (lf 7674737329858134196246) (lf 130307766132933) (lf 130307766132933)) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 9371927868729675431980) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 124805576359972) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 7010555466210603302938) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583345) (lf 123158993305676) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 8190993956846249820172) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 8191291205416773091360) (lf 16980484301) (lf 16980484301))) (node (node (lf 100615582834835) (lf 1008906381149601846) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091763) (lf 139653010145376) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426882121) (lf 7674566188674247294990) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007269) (lf 8191246184813662093372) (lf 2007269) (lf 2007269))) (node (node (lf 6375612439) (lf 16912539772) (lf 6375612439) (lf 6375612439)) (node (lf 8523341879) (lf 124804099964942) (lf 8523341879) (lf 8523341879)) (node (lf 123160269373654) (lf 7231817313704694988822) (lf 123160269373654) (lf 123160269373654)) (lf 3195139))) (node (node (node (lf 1155205) (lf 3457357) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 126456051843126) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 1022431476434206768) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 7305649331493499338784) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301723147) (lf 3506553) (lf 5301723147) (lf 5301723147)) (node (lf 3288702993) (lf 14362001486) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 8560009903114404757516) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 8560118003799113007142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 1135009369739460666) (lf 3825475609) (lf 3825475609)) (node (lf 3825655849) (lf 8855419057754612645974) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 7674638246268285353998) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1044939574134669374) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960982613441822734) (lf 1035947770123173978) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1441185969646010416) (lf 1022413882503069718) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 12986944728738600517712) (lf 720658409925640214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293453))) (node (node (node (lf 335889) (lf 3342681) (lf 335889) (lf 335889)) (node (lf 26941055131685) (lf 12482887738) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458688581) (lf 1022435875286089788) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 6936804522011184791584) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3506559) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 119854821228622) (lf 1532083) (lf 1532083)) (node (lf 14698569923) (lf 8559955861018387841038) (lf 14698569923) (lf 14698569923)) (node (lf 8892402629997261095088) (lf 7674701315354766327856) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3959644179) (lf 126452897726542) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124557991190806554) (lf 1022399588180606988) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 8191237152325639897102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 999913472794525776) (lf 2072701) (lf 2072701))) (node (node (lf 55528357404707) (lf 138547525812344) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505183301) (lf 1022420479841370138) (lf 55530505183301) (lf 55530505183301)) (node (lf 843875) (lf 7305757412386998288406) (lf 843875) (lf 843875)) (lf 3408159))) (node (node (node (lf 1646745) (lf 3514795) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 8265123232001670463546) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 1022439174492110918) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389533805) (lf 7969849211738563002400) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403111059) (lf 1035922479140667399) (lf 10403111059) (lf 10403111059)) (node (lf 16443187349) (lf 131955757547606) (lf 16443187349) (lf 16443187349)) (node (lf 135804250415303) (lf 6493947546356924235790) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023651) (lf 7674701319752812838968) (lf 2023651) (lf 2023651))) (node (node (lf 10805747853) (lf 15301640197) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 1022398488803180558) (lf 12685107373) (lf 12685107373)) (node (lf 6510338127) (lf 6493974571253223391252) (lf 6510338127) (lf 6510338127)) (lf 115457101795695841518534718)) (node (node (lf 56628540153895) (lf 1008900880974069804) (lf 56628540153895) (lf 56628540153895)) (node (lf 47834057990211) (lf 1022421579755667488) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074085041039229092) (lf 8191291199919214952470) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 10847144912192639614982) (lf 117659287601196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 124805307924512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 6051252716781923729434) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3539301) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486564) (lf 8855464078357723643962) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139599) (lf 1044959922079203408) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315693613) (lf 7674728328156437577760) (lf 7315693613) (lf 7315693613))) (node (node (lf 7748434236364146507923) (lf 1135001672419213319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476094877844) (lf 125358956118106) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 122609976533143) (lf 7674539167076483022862) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 8191291218610912624696) (lf 2056371) (lf 2056371))) (node (node (lf 87971266199692) (lf 15436144742) (lf 87971266199692) (lf 87971266199692)) (node (lf 16980091053) (lf 1022408384407977998) (lf 16980091053) (lf 16980091053)) (node (lf 69825364451407) (lf 7969714097152671875092) (lf 69825364451407) (lf 69825364451407)) (lf 17114587327))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 7527109351664846848054) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1022424878693253158) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 7674701303260138422298) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797121270128132100) (lf 3482023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819161231) (lf 138552156323916) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192783) (lf 7674521151578461880332) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 999887084515459104) (lf 7584211023) (lf 7584211023))) (node (node (lf 7896026202252887867526) (lf 100064618807350) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900403601495359512) (lf 8560027918612425900046) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147447) (lf 8560289152679581302844) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228079639) (lf 981902375571374166) (lf 4228079639) (lf 4228079639)) (node (lf 139650796044470) (lf 1022407285298987028) (lf 139650796044470) (lf 139650796044470)) (node (lf 1843297) (lf 8191048005539336503318) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 122887) (lf 3211601) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 8486529194683838267446) (lf 3959775243) (lf 3959775243)) (node (lf 5302214723) (lf 1022421581366280248) (lf 5302214723) (lf 5302214723)) (node (lf 1080992018976014504) (lf 7674593220167616217120) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1140973581) (lf 3391869) (lf 1140973581) (lf 1140973581)) (node (lf 11879686289) (lf 16107044942) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823225868432) (lf 8191147079233580695564) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175194345) (lf 7010591507102250238000) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805780631) (lf 13691314252) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 1144031961552978006) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357895706) (lf 8560117990604973473806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466033208) (lf 8191291225207982391364) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813465) (lf 1035951068658057312) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1022425977131155478) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 7674593214670058078230) (lf 15101321433) (lf 15101321433)) (lf 3178773))) (node (node (node (lf 1253511) (lf 3490139) (lf 1253511) (lf 1253511)) (node (lf 33538393350157) (lf 102262635085882) (lf 33538393350157) (lf 33538393350157)) (node (lf 59929625468997) (lf 124807321190462) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941675) (lf 828750298540867616) (lf 1941675) (lf 1941675))) (node (node (lf 14026940557) (lf 138547525812229) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1080989262411497550) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 6789077437138304417806) (lf 48934106587159) (lf 48934106587159)) (node (lf 974931) (lf 936845485690978352) (lf 974931) (lf 974931))) (node (node (lf 14698111123) (lf 139647037456462) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 1022413881831981068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1567305453124927564) (lf 936826793993306126) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 14020088513050675347516)) (node (node (lf 10773348923201055662084) (lf 102266124582956) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 125907571876035) (lf 1022435873004388378) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859747) (lf 7969849206241004863510) (lf 1859747) (lf 1859747)) (lf 3260709)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 126455380754476) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 1022408385884373028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 7231844337501482516506) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11476770955) (lf 3457383) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 1135009369001230394) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 124809468690524) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177957) (lf 7674737335355692335136) (lf 16175177957) (lf 16175177957))) (node (node (lf 151734215417860) (lf 1144008872412823596) (lf 151734215417860) (lf 151734215417860)) (node (lf 34638441930791) (lf 138553095848026) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 8559982882616152113166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056518695862450) (lf 7305766440476973973564) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364831641740) (lf 983045) (lf 103364831641740) (lf 103364831641740)) (node (lf 8523341883) (lf 1022420479036063758) (lf 8523341883) (lf 8523341883)) (node (lf 6376054863) (lf 7010609506107596963860) (lf 6376054863) (lf 6376054863)) (lf 17114734817))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 918834387595395126) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 124805710577702) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 8191246166121964421146) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758472331) (lf 3539315) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176731369638) (lf 9298140910026889052236) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 101553310987325458780586000) (lf 6493974566855176880140) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194343) (lf 8191147092427720228900) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 12483338298) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 139653412798566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 7305658328797149446158) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798679) (lf 7969930293024530235454) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375858203) (lf 1080981567373705302) (lf 6375858203) (lf 6375858203)) (node (lf 4228325425) (lf 1022425976996937748) (lf 4228325425) (lf 4228325425)) (node (lf 53332690018385) (lf 6789122477532624715798) (lf 53332690018385) (lf 53332690018385)) (lf 3227913))) (node (node (node (lf 1171591) (lf 3490135) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 112162668904506) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 124806918537272) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 6936768493214165762080) (lf 893003) (lf 893003))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 1026938369496236110) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8191210129628363997196) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 8191183127821809025072) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393365) (lf 1135019265344110668) (lf 12416393365) (lf 12416393365)) (node (lf 101717040758936) (lf 1144034160576233562) (lf 101717040758936) (lf 101717040758936)) (node (lf 122610245066907) (lf 7674701296663068655630) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040507) (lf 8560226107782356140102) (lf 1040507) (lf 1040507))) (node (node (lf 2886000675) (lf 1135032459483644004) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1022439171270885398) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 7010555464011580047382) (lf 15101321377) (lf 15101321377)) (lf 3293461))) (node (node (node (lf 1253509) (lf 3277149) (lf 1253509) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 125356808634426) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1022435875822960708) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 7674692299359418548256) (lf 1859787) (lf 1859787))) (node (node (lf 1204243) (lf 11543814188) (lf 1204243) (lf 1204243)) (node (lf 12416606357) (lf 1135033558256894030) (lf 12416606357) (lf 12416606357)) (node (lf 52232641372183) (lf 7305586271203111387150) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 999895880608481328) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 14630821978) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4094124077) (lf 1022424876948422668) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034775) (lf 999877188910809102) (lf 53332690034775) (lf 53332690034775)) (lf 16980484285)) (node (node (lf 15369281699) (lf 9371783753541599313964) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 1022407286104293408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 7674728322658879438870) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 1022424878559035428) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 720660608948895770) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3359083) (lf 13624270987) (lf 13624270987)) (node (lf 11879637135) (lf 981896874993238092) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929465358) (lf 5534662810227242549260) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484325) (lf 8560181050895361425440) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838675991) (lf 12214902838) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 7010483402019495477262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 8560145037491505184828) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375612443) (lf 16912449541) (lf 6375612443) (lf 6375612443)) (node (lf 4228341815) (lf 936826794463068174) (lf 4228341815) (lf 4228341815)) (node (lf 140202833862875) (lf 5903651740395191353366) (lf 140202833862875) (lf 140202833862875)) (lf 17047617760))) (node (node (node (lf 172037) (lf 3260743) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 119858981978166) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1130506872374657072) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404901) (lf 8560289133987883630618) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176328683662) (lf 8855473095452583051340) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085556937) (lf 7674566187574735667212) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958119) (lf 8191210142822503530532) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 16912449656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374549144) (lf 8191102044336818536462) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783927) (lf 8191327250706466537534) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858191) (lf 1008926172358901850) (lf 6375858191) (lf 6375858191)) (node (lf 4094107681) (lf 1044959918052671508) (lf 4094107681) (lf 4094107681)) (node (lf 53332555800609) (lf 7305631311597431685142) (lf 53332555800609) (lf 53332555800609)) (lf 3195149))) (node (node (node (lf 139271) (lf 3227993) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 8855355991966666555450) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1022424880169648188) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 792721501521838112) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 1144031961552699470) (lf 3959840803) (lf 3959840803)) (node (lf 14698602707) (lf 5903624714399380570126) (lf 14698602707) (lf 14698602707)) (node (lf 16175145137) (lf 7969840213335401267248) (lf 16175145137) (lf 16175145137))) (node (node (lf 14564139161) (lf 119855827861582) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 1035953266674679908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331868826) (lf 8560145012202737745934) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2089211) (lf 8560289158177139441734) (lf 2089211) (lf 2089211))) (node (node (lf 12013854883) (lf 1135033558995271782) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1022407285701640218) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 7305739397988488773654) (lf 15101206689) (lf 15101206689)) (lf 3277079))) (node (node (node (lf 1384593) (lf 3440993) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 138550948364346) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 1022431477910601798) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 8560136014899087638560) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 82814444134824463330082835) (lf 981879285827190828) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443220153) (lf 123159664394326) (lf 16443220153) (lf 16443220153)) (node (lf 119311441748119) (lf 8191029986742780477454) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007267) (lf 7969840217733447778360) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 15033475168) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 124803965747212) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 7010438369321756573716) (lf 53332690001999) (lf 53332690001999)) (lf 14093884496544902529086)) (node (node (lf 8412490009117514285188) (lf 9371864818334892130348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 1022418281220735008) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 891795195766030358) (lf 134705812644005) (lf 134705812644005)) (lf 3457325)))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 8855446056262632734764) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1044959919126413348) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 8191147086930162090010) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 16040468623) (lf 125358016593996) (lf 16040468623) (lf 16040468623)) (node (lf 44535523156041) (lf 8191020978444014092300) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484269) (lf 8560226086891635212320) (lf 16980484269) (lf 16980484269))) (node (node (lf 118209782161559) (lf 1026920779524898870) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 126459138850916) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882073) (lf 7969714093854136991758) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023543) (lf 936852082760745020) (lf 2023543) (lf 2023543))) (node (node (lf 4228128783) (lf 17046683653) (lf 4228128783) (lf 4228128783)) (node (lf 12819325111) (lf 1022439170734014478) (lf 12819325111) (lf 12819325111)) (node (lf 1144037465621479638) (lf 7305604289999667413014) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293443))) (node (node (node (lf 1220741) (lf 3408207) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 131953610063926) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 1022435874480783408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461608) (lf 8191093047033168429088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961593089371192508422) (lf 3539321) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703085) (lf 14630469710) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 7010501415318493364236) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488510992464) (lf 7010609516003201613862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 1144016568994218042) (lf 5972959257) (lf 5972959257)) (node (lf 3825655833) (lf 981902374564741206) (lf 3825655833) (lf 3825655833)) (node (lf 52233044189211) (lf 8191147080333092323342) (lf 52233044189211) (lf 52233044189211)) (node (lf 66528440164409) (lf 8560289153779092930622) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1318945) (lf 1080983766396960858) (lf 1318945) (lf 1318945)) (node (lf 1441185969646010400) (lf 1022418280549646358) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 12986944728738600517664) (lf 8191075027137100775446) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326221))) (node (node (node (lf 598033) (lf 3359067) (lf 598033) (lf 598033)) (node (lf 33538393350187) (lf 981886979388588090) (lf 33538393350187) (lf 33538393350187)) (node (lf 51132727140421) (lf 124807186972732) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176133264657432618) (lf 7010591498306157215776) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3539327) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 1135026961187029070) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 5682272792713718054926) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 7969849220534656024624) (lf 974965) (lf 974965))) (node (node (lf 3959644171) (lf 131950321729614) (lf 3959644171) (lf 3959644171)) (node (lf 105016045559963) (lf 1022401787203895308) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555817037) (lf 7674737325460087685134) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 1044949469739319376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 55528357437477) (lf 139647037456504) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953832472922519257092) (lf 1022421579353014298) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811075) (lf 7969840199041750106134) (lf 811075) (lf 811075)) (lf 3490079))) (node (node (node (lf 1646761) (lf 3375461) (lf 1646761) (lf 1646761)) (node (lf 130304007577741) (lf 8855419042361449857082) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1044959921408114758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194637) (lf 855771896305139744) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 1080958476085460997) (lf 12013723795) (lf 12013723795)) (node (lf 12684927125) (lf 14362280022) (lf 12684927125) (lf 12684927125)) (node (lf 119311441649815) (lf 6789095451536813932558) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023635) (lf 7969849224932702535736) (lf 2023635) (lf 2023635))) (node (node (lf 12684894357) (lf 15301910628) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 1022399588314824718) (lf 16980091067) (lf 16980091067)) (node (lf 8523620447) (lf 6789122476433113088020) (lf 8523620447) (lf 8523620447)) (lf 17114783967)) (node (node (lf 10846928731713944436742) (lf 1026915279751987244) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 56630151012419) (lf 1022424878290599968) (lf 56630151012419) (lf 56630151012419)) (node (lf 8707908163813707907236) (lf 8191327228716233981974) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p31592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42de14d8c68a16b0864618509ba136018a859c29305360daa858c063213602a2857c6af0c2d42b67cc881a910b229c44250ab8d5218223d7c8b10f5e018a854c4b3210f421c031508b80c6422c0f050a78e2e1a0c2ed8307060a076c1b685f10ece429644188b91195428e0a480808fa723043e948ab919222ac37847b18f62018a850c8550f93230c3e4509f884214aa84ec0630142426e3db87aca13315842b18a9ca12f2c3c58d855f154d4256260808096830c5c46c880591722012456c8b9115a1bc242bc8b110ad1f0646087c095bf0e9c1574ad595be2b545a04adf8b06163456f5093908e1ede46187b6a12303ac040508f81620a2a846c561160d26e64dd89b901012b3e2c18587159d422e3f187ac8f631ec4085889d0f9942262958fdf80c63f7c42c50878f5e22c44245085859e02023f2c8b10fc9420e7ba83bca103055c0404ad58b0e2b5283fc24306e60d6283ec6b3056541ee099814109e1205e1ac88170a9541e626b83d5081541b611081e085d31d642ac85570cd641b2173c2e905ce404240bc817104621a27cbc753073240b242fcf9710bd41de121824503c141d607481ca909b22e4426484390fa210a839c0ed01013fa64118816911f229c44748d38ea60e647f4480d91a620343bbc74f0eee1ba41aa50719f322312837c6c105720aba836c6ff0f1141ae1b88548a0d31d4c1c58fe88a931d4c1c6816320c20d5c32e8548a0cf13442b78542a0cb1d4c0b185750a8d418e46a880d20c30e347bb47a990be07143d488730b81417e46488749fdb17747f6505d8e521aa43ba505b8cde1c242ad50598802182282bc0df018541562838338a0a710dc0404f6f8eb63dbc1b48f7105ce0ba480a50518d221e5a827cfdf00c53dbe3ad867504ae09647b7504d89a213c2825c6110c85226e35287748cbf226c32f50498d660aba823c74d0e561de2809c75b0e1a0b9c17490130ab941163ad816d0ab2155c33a870d06d51e8e3d188c6a087128c3615041897612027fcc751088a1a247fc503f84a619da81ec75d0f2540a6814884ca0771d6c12983a30d720d943808788a073094c1be90378d4202d4145503591aa217a3bdc74f0ef540ce0e285c0a0631ab43bd502f918e232440e502d8e5a1de243dc74d11a6235c3d487a3118a218481647a58f4a21ea816c5470a8a193c37087648a6b03f409545318a6201f429a502b8eb60e8c3c445158e7a0ce2287c5150dfe143a814c8b911b1409e3a78765204b3fbc811c74f0e521aa43bb460d8bba1832810cf7b0ee9225e3d488970cbd407e34a82c9050d219e3d28866a03b1a242b1901b8b0e1d3c80c8765118a1ea442f88d3104140662c384490d5a1d3c36f86e10eea13242a150179192218280ac453202711440185011889e112c01844c989922182807c70f201b026c1eb81050061402e34088d30f52227c804c2bf0d81401e44688d8a00b17942f38030a0071cac2c68774a003233441ec8a710793ffe3608ffd918e23244504ffb9ee6227a7fcc8d70f46218446987a9118a158c3b286e10a853fde3528ff58e9e1dda7f9c2bf0d853fc62f087190d2e17f27f7cfe111a5223645c888c9133226432f4fed880218327f5c0b505193fa616983549fcf052c09147758e9e1dd27f2c4d70a2d3f8e42f8fe191aa23127efc89d0f610c2e1e6840c86030c0437d830a9fbb135c2ab4fdb85ba0d927ecc1230e7a04927ebc2db06653dae39d8f6a9fab10b42634fd38e021c342864e6b9cd639341158e5a9cd7089c1148e6a9fa300fc0a780809f7b18442188fbc8c27178c30986769f9f074c0fb4fcd80aa3f327e5c373101d3a367e58e8d083e3a7a742ce850832105c7434e859d1e107c7424fcd87a6102a7e5c42708463a1a7b4cf6908223f26215842d08f53f1e3ad824d0ced3ee61248fb88003003c00083de9f7b014c7de4fc580a608c40404fc38aa219da7e0c2490d423efe22686769f7b0854017840e9f7710b42654fb98d6e0ac27dbc055086202027dac27d05a13ece0b8817506113ec60be818106113ebe36b834f00fa19127d6c43b0daa19123f1c8c30fc53ea61168fa89f57054c0e54fa980a6074c10a4831918220c27d3c4b701013e963a68fa30a8e0d5c42f86e30f5223143b64fa38e9a203440a87a90f4a231443385450a8e1b84327876c8a931bbc2a44fa18e9e1cb41ce877c9f3f10ec04048a9918a1ea440688a906aa196c378464b8c96194437883551f3b22b445c88109f3701d42994f9991aa20327cbc8d510e513263d188d68987130c03c84c89f2b1284221846a9edb3db42ae4f939e1a332c2308f109f2312842e04f8f85ba0c222fdc5e10bf53e363ac844d0ab520863a786ad08921dd437385428f4f1e9c4104f8b82c60d727c4cf7310e506e608c81b89f071d3c7c4480f8e9e3e0c3d488c51f02203c3d188d71f131de43bd86df0c921d9a7c0c3570dc63e027c3c8d71f0b23244074f838e9e203446983570dd21de27c0c3590ca21d9a7bfc74f10be21843d487a3118a235c3b286490ee93df630f87449ef7197c46b8899919222627bcc7130d121d9a7bbc75102c60d627bac81b1ee723544694f718ab61c341b44f6f8ab63db626e84df00613dae2f186b7042618727b4c3d308253d9e39b87889ecb15dc2218401092118fe03a807b05a118f631e807f0c7d) (ReplayFast.packedGroup 6 0xc128a8c593072a40c2875c37d21d5453e6ff81991ad945362eb85d11d45452e0a38122a2931ae43c451338afe1ab481884a12266417a8a3c1f50d36180a8a2c37b0ee1450e0b68f6ea283113488e513f82da3e3289ec69f22770e1c3b8513986de090c1ac5137907620422dfc7791f1216fa89ac24d06c944ce0cf85c0a2630b74387512f8ed2231c2df512d84a60da2843d087096144ae43388dd0ef144a634187170ec9449e1268fdaa24b07ac1435123889a1552890c3d107d9447e30f8614a23b1a8405a8480a2371a2c1ba87669eff3dfc2a1864f0caa1d947f78774a2330e543bc51178a3616fa814d02909e144564118848a22719243ba5111910a17ba887c61f221b0fdc30a510b9fde1d9a884c3cd081516f62b290b1094216f446751078ece41c41ab51058d6a1ccc217843d0c29440e12a80c105653f6607e8fd8a203405c2a150ff87be43f640c8062a1f720dc45950f98d320fac2fd50f786760c0a87ac7a3116943ce07e90f18292048a877c23f0c8143b638a86230e8943ae126836891230de41b44843889213444458891202e210c427854b0936069427950e98f5a1f6c0ff50e785660ad41288214a1c7094c1b24f39a1c6151a752cea51c02066c79c4e499c92181c75250e583ea0c0a871cfe30ed9438608d87d30f41437e0499056a19b024c06148898abe111444450b38abe4162858c56521571a243b250a99fc61da2457c4a1115d429e389907f8d12158c8338fe30ec941de0c985c08b7b1e942de506d847a0202833c4d10ac641662228542a05b07142df4feb847a19027dac4490a853ebe07e81229f1716547c0c4d70aa93dc628d87429edb1c742fd4f69809a42a27b2c035216123563a690a6902f1d4c40b464d8eb23db2325c64d0c9523263a68f8091871cbc82c48c180aa3da245cc23b1f5d22de3ad8f709043161c41048b18ea63e2a457c6ab1ec9229e2ee90cc914b1d6c859489d8bba42aa44ac03920ed224e3a9907e91131d448334883807241b2440c6a11fd521f63a7902c80031084000487181ca3ed21acc75306b117be2ed85ee8c13177430441e38072078a0f2c03903c9078601c81e087c300ec1f043df80760f7a1f1c03b07c5029601a80a4814f00d405340a1806a0282051c035014502a601a80a88237012408d40bf808e02fa100c04b0401080e025820283ff012c0ff42078096081a087c037021d0f9601d83e483cf00e40f3420580960812086c0370219042e01b810a880b01342024407809a101a201c04d08051de63a787788c17177430543cb91920f2a42ec8c9110120de46a888890032354400482b913a20aa3f3c89d0fcd1eee44e87ba906b227441b4829916220a23e5c8b10f95208e4588834900f208c40347f990461fe207bc87d01ed213e43e884e8fbf21f43ef465f914e197a425c8a71149050e45c8142907722e445b482f9172220a40cc819105d209e40c8894904b206442e47ff9032212a3f8c81910751fb643888928fd321c43ff47db90e21fc23e2c8710fd11e76461879c8f6b230c413479b91821e6a3d9c8c10fd91bc645786f0879720941e541438fb6050a07bc7c501ed018e3da80628f5b1ecc03147ab8f5a018a3d0c7ab00c5005e3d080168f3f1e7c00b479d8f3a005a86ec1db0be5436e2c5839b02c60d5c377874f06b2197437486570efa218646b88c910c2152a818c74f20610d563a9835486bb1d4c1ae43578ea60d5a1adc75306b51d963a687648edb1d343b6476b8e9a1daa7bcc74d1ef11df63a7877c8a8f1d442a3454b8ea2152a2a1c7510a8515163a885448be3176c2f845f38bb617ca864c0552191431e02790c69fcf01447f35057809e415a857c5e3215d41e602a90789fb301447ec430b80aa0c2a29ac0510a69400e35690029fbb1d647ee4fdb8eb63f6a7e7c22d1f9d3ef61198fbc9f5b08fc7d6421580a60852207c055081d104e02a8412881b0154206440b80aa102a208c05508211e263ab87889ecf1d5c7b341f7808207da2acc7590ab1155e3ac855686d71d6c1b5455d8eb215722aac7590aa9156e3ac855a83b3179c0ec461d8bc61872092c0510249049e028812682570144095412980a204a2061c04f018502de01e80b68247014409145fd8bc217f2300c5e10c01186e2f1861a8c33178c30c46178bc6185a30ac5e30c290fbe02183ee87db010c1f643f380860fca1f8c04307e10fd602183f486cb1d6c1b243678eb60d9a1b4c75b06d117fe2f085fe8c07178430147718eaa1dc2865c04f219542e634a90b8a0b71d6482d479b8f36005a854c0d9215143662e48532a153106485450d7812e19da86ac40f0bca0f5438750d38ce2096412b870f21a3136426d8030813b19c4337809d2009433e016802508a90f5e1eb8455004a1382866c6a90c15432e07090c6a1930f4c20650c7812e030a862c04f00a60ac2861c0550a1d417e22184a1092d360e6c28cd70916360a73cce791a2e122c73d4e0f9a3236d40d28e0e9c2f385c6de81a51a4121fe7b9887e918f417c463480d8e9a2032860c7170d061d9e3a687668fef229c3fb4fe18b92072a7bacf75077d1da63a68768901b1d9c7f0880c9083229c42050bf8b061dd285ec8d10f4e0ef2812c74d204a1d9a27ac4f50e1d42ee121836f20d142e601e804105920924144509b884a426a7cecf9d0de1)) (q (ReplayFast.packedGroup 6 0x2d525a9c6230c522d4a97ec5ed17fd4bee2f085e315f6188c57c52f98dfa1c242f185e5081a144a97bc7870f2d4bb697a8c0725da301297ad2f50b7616e464452f5990616dc64052f38bc217941f852f18bc6179427c840ea5df0c445dd52ed8b6a300a96dc03f25b54bae21983f0a5d3018c40c83e4a5cf235c7c28356a5cb31441dd8c42a5c7301c62783bb18814b8610a82aea5bf039c26252dd8f661e82645cc7d191613b45e74f6989163da296dc0fb011a401296cc6b91ecd4b5e21d86d901da132a96ac7190ee14b4e0b5816700614b4635287211fe945ce38e9172a09710c48254fdf9fbe1492967c6610cce0aca41ac83510b14b3634d85faa597052c27f8126a59303ac262504b8466412a963c3cd07e120ae4158858a58b052c27f92c3885e14da960d2470245142e282850b0e1d4afe1188214a57b1a641f48602a5771a84146525f8e2a497a666cccd1d6a099476c50138da61b2c33b464d889a156212cc70d2025095e33a825704b2193295cc4d10a9545b61c9887d068245b446c52b787423d9a95ac1191c054ace3968ff4a4a3494445952b18d06188c87b4f7f8e5613447bf52afa2161dd27bfc5611efd230e2ee88c2a55b06c468a52ab828e0492954c7651fc63ed2953d11b1ffa4022952cee3075a3b6283bc4a708921a9c33e85610eca233446288cf108240d43d2849720ee151a951c59b0f114a867298e7b075e398a94fc42d08214a7608c8dbea537052409450138aba114c80950bf8e5642fa94cc44309214a5e3178742a52b0dc488352939fd2237c7fa52918b2a3f72947c3931fe94a3631086a320114a2e2ca9122a5130284943c2c30f6e1fea942c74321f61822816c57520594a0e7fa865706a94a063a2927f9076228a93ec2bf04d549ee39c861486cb0b8c1b250098d02402293cd1cb1fe949de352838f23f149d620090030b1a236c4208490a4e73f8c2a2527186820e2c85d90ad077949be3ab873724db0b6c387526b857e0ef2934c23f069d493635287210c5e49347fa5267873a06e287bc8db11b2221441d85f10e8a076c87b52658e020c0a929d25311b5498e0fa869b050d217642e88a0917b22f446c52618c5e17c492e8744a4bf18bc2f7525d90ba22d2888d1111175467e442919ea4b7055492cc0eb0395495e170811106094956147828b03d6093c018525390961b02928cf730ee9493e7fd8774a1bb0f6486e51738d3645ca8c1c75b230549367fd86bea497282c5048561142949260939247820203fc38744858d6e0aba23ec4850cca11f2911c417078e042c91183dea48b181c10052438fe21fca920c7b303fd48fe33386750901000600080a2a47b1c7430147d98fe21f6291dc3c707bd48e602680491bf148de35a87888fd31eb43f482c2a42b48543f0523587be20643df523380fe473a918c337099948be0aa81caa45b19843358480a45718fc0e552299426146c50352278d42463a912c07d0395488e40c87d0a44301fc03b84ca9fff19f47ff521f8e761adc1098616a43b199433a8286a4371a7c90cc71b0ee10cde23784770ced0cbe19b8701065d485e09d80f109da046a90ac7b3040147b606d91ec8207040c387521381e2042a005c10b0016028218fc32b063e1c3a3dec7c50f7948468dd810aa41f17e41f8520d81e6042a905c507081548263e4810aa40f480c08752058f661f82901c7c50f9d480634d867704ea17f28ffc08b01b6030a3bbcf731f321dda8fec81d10363e147b98776a3f71c2c37e8334a3f31d4c372865f1026236c3bb46e58dca1bb48fbcff523eb3e1c1aa4fff9ffe1d928f9c305061247c611b81f6a3df03a47d550538086414a8f6c08b016d47ae58a8561161147a626b8510917b20ec3a2484f909e22f28f3c4d1161d47963248ff4a3c71ba41aa51e18196032472951df81ae033468851dd843608128edc425190d47665e481991731475e0a78308985b31e46168607191947561918149069d474e8688510a3a31ca481190071139473e03e834ea39b1ca481190ed239720ec46c51c9839a07828e3c27903ed47161f8847aa38707143bd8f899f1217028dbc2e3236d47060a38128a37f069468b51bd8e261da28ddc7bb0f9946e634f8a10a36f0e7c1b551b3a09e46ca8dac7210ef146ce42c8526a2c3058c8b051b1872a469a8d7c6890ed546b607e812486d7094c1b551ab8dce19542a151a98ee616828d3c8dd119e1dec3bc86490dbe1d928d2c163071a23228d1c119062d45861b8838d22c1295e53284a114ad23261b888c8a3431c848bf519790d2219c7f488dd232d467e0ed85f0a33b10f4323519b873a21f28ccc65d06b9465e1cd877b0ef2195c374835ca32b1c8c45651938ca21db28c8c2490515463e1248676a31b058c1ad502b8d7240aa8c5c1f5061146261bc82dd2259461e1bc8fdaa30b0de41b3518385ba434c7ed518186821d1a872c71d21c945fe3b28fef0ef145f62f1917b8e721c3a8bcc08b006145de3568fa0a2eb0514091517383ea17f28b8c7390c2d0d9e16e8366a2df090c1b99068a2db20ec3a3516b832206546f3516980fe01ec29d51678e2642c28b2c4d115f9413608c87312099458e1698356a2c33e8c1ab515f8c3e17f2807c7850f02403c7e3515d9f3240d4830915b8cba152a8accfe30a8d455e0a9834ea2ab01d4266515385ba) (ReplayFast.packedGroup 6 0x4f56339941c90571084415537b81a64dea293c13b0a4d4dbe20b936e8f7b08643de516d8e4245b2900c5e12401210e2c48842a1a71d6c86950d580aa4352469c72d11a54af61c092bca78319f49ea477786de1dda93ac721278141de35692748dcb15f483b46538ca61b92959c6a5256503d609a80f4a85704e4087509180a24242a14c1392419314e19d8c52a84f087c922542584460782a11c57f233545362e5914ca1db1c8c87645df886a14da1e5c5df07954ffe07293fe8a03052c2805421870a48629e9c37b27a54df60a2937ca6d317149b45367886e4d9a964c5d32591472610c91c8a4bf19ec92f48c38d56230a905c42d2415471e11a91c6a3c303348f051df81b2477a8bbc59322ed229e39488a6913b1ca444e4871847621c2963c42b258d507e21a92f2a46f1ccc91b51478e3a451a949c42d21910c2e215830a9f9f01047e748d387324a4c4694f7b8bba3dec811541d8206506e04d816e9a8b06640ce8d4486cb0e841b253e185c24f82a0cd01105ce05941b4541786821d12a09d22708e20a228c8c2c923215026a049413282b0e0c58d5413a8120e044bd89770d061a2458992bd153950467cc8354a57b1c740fa8881257a093c125803105c20444184540f870e4b52a06d38d0c29502e2c38546a813282c345868716362c4ca03c38525a947de324865123ed501639d861ca80710f429d50559ed6084c82a508184764202a00c6b70c314ffe11a827905a14ff621d86d9047a191a280c501024d4f6e2da93daa7f71a743b840f589da03d408d53f989d216bc9fc8835906a14929fcc4e90912100a9fbc7390c354fd602481350f5d4fce7b681f6a7e3087c2f681cd03c54fbe00780bea7db095415490d6a7d7038486653e981e604ec08553e78d2a1b729f2c03b10521ebc00483dea76b039c9da4f9f847a3e7a9f1c09b013219da9f0c2df00614f7e01781f6a7bb03842625091828e42429edc41f08be20ae41583dea2631d6c898527186de49c29ecd0eb1f8e4f5e0b4816520094f5615f911b16873ff43614ad78bca178c38486fd0a1a2a2e216840c856b0ad456b858916850ad62c7858515c10ab615a866d055928ae5158f6b15154b5634b92d4a7a73f6c38d93d18cce1dc29e7c5590ab6135c2d153cd9ada13b46b152678b22499a9e3c147278e049426f8554a7970b8c87153c981ba43329e3c147278b4d4c8d6855aa787135c2cd8554a4cf466c93387df11b94f0638992ae9ea335b47ad848b1ea1484e0979212a77f141c092537ba6ea12249bd53bd82920c8c09153bba09e216429453b98f6e4e1a9dbc68f0bf94ed623a80b6a767174c0e54103820a040a9d8c465275b02149d653af80f601dc0e553ad818e028a13ac2750ced4e162449384a75707340ff53a98076107c82753a7885e02029d2c327069d4e8e2e781caa74317340e5539f88ae028a86cc607040913e6217815509f243629cec5c70a614e6e01280c2851f03840614285850a199c14747d982361f6420345278a4e482442a482b905614929ccc157069d4e5e21b83f0a72b10c4207539381ba030a9c8c157087a14da9c7c43108154e361e6842b07d94e2e23a84c4a713034c23080a2a70f021c051537b9092211c41187b726f64e1620c8402a707491c0925381885e102a9bfc45f07bd4df607c8124863b0c9418e870ea6f7003c05153798036007c04053778032007404042fb85f60bb4387537588321224257400b8f6e002a9b9c07500f214ea964c43925914dc61e783eea6df01341e390fea6db08fc32142fd85de0bf43874091811e024433b536b89f64d8a9b4c439029613ec29953678bf20fba907c437241d4d9601b87b0a6c7052c8d6536188721744266521b8e261d9a3bbc38f04861dda1c1c383243542661e883f2a12f426484b8b050aca2a6a84cd099212d4d7e149829f0ced4d76079922288df039c2378091016d1ef605387bd23914d6e218861121914d660a584fb02494d5e02590e884071f6c101535581e6428609d810b214214929a9c503020204927f3c0fd1fcd3e6e03c8f9aa6a308640e681e4a69f08fc11b85fca69b132c262934b8d26120a884c42b22113e7e0768f9ea69300ec210904e98a74d0c1d88c52a68f13b45e95345a68a30d41dd8c44a68b0edc1dc8c32a6870edc1d68c46a683024c802533f80a2014c8fd533d809e0ada99dc0c917314ce67b98778a66f1af46015335974a04ec602513b8d3e1bdc89d53338c522c7a998c06b00ce14ea997c5e10bc626544c18623130d4cb614d8b92a60317842f1932926022c7c2f093290c522c82995c4390a754ca62f1932926012ae63108ab8a65318bc3118b28a64f041c8025317a62631d420f8c86a16b4c5c85a8c1ea64b1b5c31e4bb3827e04dc5d95323864e0852990c041007a0a3298fc0cf263b021c050531b82a214ea98cc0d901962e628ebd1d7069d4c5e112821f181d4c5601d8039182d4c4e213842318d9422e0e6908aa623472c811530ba6161eaa987c0cf01ae2dca986c7af0f561ee4005c7c900154c2e3e4810ea6134bec57f5307806e00ec5d64c219842310c10d8c30984308a410f8c20a5e310bc97853058db243ba409c65f10260d6a926c67b24994c0e24484e915794c062f085e316624bfe591862116552d565528aa10c462a7a5a9c4190f552d465a98b510c5e))) (q (q (ReplayFast.packedGroup 6 0xde4a4840b1a2e61b5c05848a98682505c1de861f05721b72398cfe3225112de24084b70905192e1b8874d07160b4c398864b11521d9a80ad0152a6719bc387501585be4052a98d3e10e1d1bb632d86ed06a954be08a81f9067154b63da8846aa5717b41f0489185ba22428d1c731234554a6838911aaa4f110c32f5525834a35baa91c61f243d54860ad9138aa3f014c02a861c88f31a8c23c54f786821c9c169838b29ed54763b3951b8a922312a8cc3410e4e0b4ca7bd4f929ee0efaa8bc7350b3240aaa8ac0d50fd111ae344844508d5544e52c84a314cd54460b6944aa127424c257550f83a60cd2a86c6a30c521c8c305550b86f2450a935d11b205e49aa96ec69b0bfd0b5618b831905aa012c96e8200aa1305b4948550783860f0aa82c6290e461d12a81c56d298949ae1ba926aaa0329542518a62a9ff056c1c69138a0c3090c830479f8fb61e7a83cc2e520f153f612a8251006153ee229845127c200c40f58302a47f0e0405a923f206d53e61c59162a9ef064418b54f589ae1c3a872c38d06b1225e35588968a9340d47cc854881630e0438e914722e607d48c590e5269e10dc14280b11fa153ce0c883bea9e30e341de54ef871251a2a76c6a729cd53ae1098330a8e31cec109833484d718bc1354e77a43e51c47b548878d3a50823fcc3b5077639da135c6810be2221c41787f9114609aca74c6570d81539e25186bea9cb092481b54e3a3da061aa42c63f292941be351862f0cf643b4a4288bb03f2212c83754e183f20cec198522d816a4aec91654df8f8a1e7aa6ec61f22e5513616f944ca9b71ad43998616a9b3165ca6254d7841e185a1aec75310c621a44568fe90cb60d72a6ac43507d9205e0b188169087100442188c2879f4af41e752bb8702071c08994a4a45b1a84336922d25764c840f884bca9a73aac69281b31b815136125944ca9a3199433a828ca99f076c930485d90ba0f6423e54cd87a252faa09c249079e1a8412485e1228e07d4a0943cf8bc21a6c8a383cf297d49c615f9270a99747fc0c554c9857e0f029ead3d5020619dc12a816ea8ff51fc0b754c782de03ec0c754c58d720e947b3445b88b61b0aa61c5970c9952f691e94bd0bf953061e894bc896f12dc1f854bfa28e45cca5ec43707d952ee016816ea3171c748c54fbf8d263efa733c3b91ccd52e639c90aea96f039405b54b582ee0a32a59c68d0cbd52c60f5828c9b6b0be41424d199a3206cc6da54af9b7606cc68f4d159a2a36c40d98e74a95b0ee46a654ab81fa4ef2a54cd211b7a06cc75354a7876e35366a68de3034233a26a6c19d033235326a2cce71cd236bc0d98d1299cf35146ec81a119cd529605a818ea947382c73481a91b5d52866b98d890366335a650ccbb193206cc650512786ee449a821c6a72085527e0d08ce49b9f34ec0cc8dcea93b01dc03a834e88f318a4360425987460d9a12bc25704b20da2238c47108f219da1b5c3a306d5526e42586c2a4c319ec93054999de63b1c1dc8e5e90bb19ec317925f10ba1b021e7c3cf0ced525e1e783f2a92b08ec1a753d1a7a20da2a49c1ef006152461cf93caa91f0f3c1f6440980aa1024018548d80fe14daa45c23528f520de41b889e9daf052c092448584261212765c23d05a1399673283af07623952732cecb076639925a7c3af1dad2d1e07682d095e72d3c5798581168d52261579057056d521e01480c2a67b014c99e54858e461a8c314860b21f61d12136c68104d9520e23e848100864042a40d00924fe505aa3fc02909c151f61a78306a8f7037c16854798e421cac57f5477872a164482352b387264acaa3ac3950b161de2880d0bf09a2160c88088d6a26f1c54a2d913722c551ce8048897113d1b16317867b110a1fdc425925f04da1184362519f8c5e1c5433d925325a20ae446d919f050d51c611f84310c8d49963799264a24b092c892546f85b607ac83c546d842650cc19c8331005a51ae0a48124a8d3084c39d921f0662187c19d8744a8cf519c1c7838b1489519e53c8393145151961298fdaa8c71cb47b98f991fea195c834507984a208340ec4fcda43e3dac21890791f9a156aa30d0c1118a3e647b987170d06441c1ac86e90cae3fd2a2fc7210e5a2902a2ec6830e2e17c2a2dc62f282d405638682e1202a15728f2c7210e26207440d87a31ee647943b35445a8b2092c16f81eb03b20e9414a8209243a51142aa86f923ad5166a2a92d30aae156426f945788a600c2a2ac4dd08a21552a29c44d016a1a8424154178e4e505aa28c4450ac64564894544fa3ae0c0aa26c1eb03b1512e16e90ea9f4f12ec05a923f08fa437444044bd897a3e9aa24c67b0c5e2214425925f08be1afaa23c45108a64b4c018811103115116a22870d0aa951162ac85550df2137418181eb25a550e6a1c8766a887494c39083b52879510634a943f849a0a1aa1ec62f287722f496848138ea6204a929c6a50cf64b443179252a3731a448dc5439a0e241a2a1bc3710ece23147cc838f0e5a41a432b910aa823231432b9410a86b092434a86768cab162c0b1877b0ef2195c32a86e7102d50ce7b5938f243d50c63b38fef23354a2e26b928a9e7311142b18f38a85f1a1434389f0a85b1a1433d8aa2a5034a04360510ba2163fd284ac4bf212950762c58b0aa66718bc999523181ce48c27bdc74f1ef5) (ReplayFast.packedGroup 6 0x4d92456d4f9115a585a834c37120d122b6389952906e258541a0838b07320b4c3a98727142e55e49318aa9164e3de42ed94b911962c0c40288ad09ce0c5aa94d5292175498e12482c90702498aa5cc37106820e2c389839905a61c9c86088cb100a20ec18a941721da07e430f94b9165d5866222865eac2f40f4a7c56158e26460445a90699f0a1e8c83486510ecd19561cd865483cb08640f255838eb6560aa95c4232a555836ace94329f831d647e04fbf8eb23efa7bfc5731efd56c639495b08d3f1d5434f48b786fe05b41b486fb2c1a22da807c75b201d4ac638b92b0a1ef1c5487b54f987322ceca7c96138d225082ab4c6232ad243b2a7cc3832c25150616987531f0a22ac2a094f8a4bb4974876561387322cd49388a16ac231acc1649412898b10e4262518f8e66463ab07c49d09011db6345876cac13165c891469780fa5822301c6970c05564e38d83852b2558363328770ac1719ec93fc62f252e49fcb00560980ea131ab02c67d220d580635384a70d7d50de73e81991aa14b0605a82849fa71d5c39a870f0a2e3f4c0a592c0a373127491f50438cfe410a8c9c76923262314401881d1f3253da7cbc2c905610e661cc91b925a21c9c7fa86ad286e3e5c3c88ac69f2f46e47cb83990e4e3fd4356857f158150dea1b91b907321c9c7fa86ad159555a692e95eaa8c70b249f351b991ae3e1485d96012ad2518c96a91b90e2a28328dcd6052ad2518c3b892d511b2235c7c290bb2c0220ec506945b2371581e3b99050ac0b1c6cab45603960e516c5855601870655a2afdcb050a362bd2ab4d569286f0dc4a1b556991b220141cc872705a655a4afd55ff879a0fba8cccf85202e4662afec2c90db955a616987270732236440288d71f0a20eca31834121760c5c18a811503f20d04393830d1332267450a95fd0e221c5459281f522e64af48a3869b0c3e52fc9c6874907a2146428987012ad24992afed4170c3e0d048b995db164a43b459655fb86820c5cafcc119160157de50a9579166557d6a4e8faaabe7128494c431b8096012418d5199a332152aa93c6892a4d57c62148524abdf19ac24155ed8ea6090c340865ea52f1c5494b55eb8e2a1a142f841e3839a078aaf4c4290f5d195686d8f870ca9579e1a08316abcb092435982c9055d578e35982b0a86f1c9c3899436abc315cc85952158c52230a0f2c1cd242a07920f1c7db0f8a080487681e2a8c70db41cc946305a61c9c1a0865b100a0c5c40d83bf032253e47f488df033a46d2aefc6ad0b0e1df2aeec0d90f5550de1698399286d576e39c86b70c2d09ee138827b0ced576617c818eabaf1abc30c4f9d8d5a3e72aeac0af089e12021f4c69920220fa401855d38e721442ae8c145024d0fa61f4847aa9271a3c38e9492ab9f47dc885517b8bc645ea93dc6b724f545be07f812a8edb0dcc8b790710ed9573633582b0aa9704ac29a954aab97102430e517b89ae45eaae4c44d27f61be42aa55c791b21df2887c4430d7e443c248426f83b609baae2d2470255464e7c287a323260d52ae1c15b1f1952ce12492629f3b1d4c12184432965196632e86591f3a22c21aec39705a6058c1ae55c18c52182244dc721113556fe33a82b2ab7b1acc3ac86932aed515ea2a94570aa956ee19881f92b6556e60b584530ab956de1069488ab6b1ab42c98774ab67188c45348978bba225aad8c6a90c1956be1f9843eab5b06240c7808d02dd43ae0b690eaa18b166c1c08249059242e48629444ab570e3c40755a98cea114422993210061569e39a870e8feb1ddc3fa55a58d5a5602ad1c68d2b292a161c68395150956867328efea927180ca49559fa93a48cc26246ed9f0a1bb444c558dab1a1e22acec59b2989566e26b859b0ab9566633a855aab2f010401f8308ab2b1ab422191f8ab271dc433293c2ab231c6c828558f8d724a8e39a92a2ab1b1ac43cc540d8d523dea6e7cdcf1ca117ee35785faa0a341443b845fb8c6e50342fd42d985b20b5c3cd87e103c1465e0b1858b232e1512ac5c23b22ad562616e816d2259561e14e956c8ca71d3c3295437a3ee50da7f9c6811fe54ce699c88b2a9fb416ca7e855aab0b1cec85752838d4a19f488546f18eb21acc7e0465b9022196a329c6530de222b47f4865b91b24a0a329c65b0ca52b662c9858b15b1560e359903eab031a2c1ba910aaaff10dc97954358d6650d28c2c16d230955f622693c2aaf71d5c35c8fc0874305b41d09184aaf30e04ab75577889a3e3482d94fd89ba137ca7e8676aaeb354c6f481991cfd55ce16e957186f2557aab7c2c929c955b61c082dd049a4f6444081eb283155ae21983f4917f0d041c59181117e1e9c1df5569a69e475aaaac37b2aa9559e0cc8d38aacb0dfca48556383b655861248880aabf0e8c871555d85b6044c1a68304a31f1ad430a469f8d3e44ec8c7555b886a0fd2aacc84b10f1180e02180410c05555e0e283910785524ea4994bcaaab0e8ca3255538e6a1432aa8c1c507220efaaa7d03510e640b28c0c7272301433e04d90cf02dd1e7e0ad879eaa9b0194018554b89be3e32aa4c4bb2281551e25d95458d26550e2268480aa8305b48c4553f82da0de40c5479f871a224a223c88f0d56197c30584470f3e07faa9ec637243d46562ee9194aa7718dc8b955398e7a434a3e5c7cb109154de1be9490aa6b)) (q (ReplayFast.packedGroup 6 0x5472398cfff1f4a419c1d0922502c61cc458c85752bdb15143779160a44b55cc53350678ac22c6280ec56315493e963c786e4963f01e491248118b0e40c2372c8110dca2cc458686a5163e3e9453a901d28be1ca4b238b2aa03b29d41d0871b166e1a0c4c889950e22442c1b691429f4b2c7c3728b310d4a0e8438d8b3706e243044628f730ef6164c5644b1f872a1b92408c6e510223ffc1d086831632158480d8ac89303176c1b995ed119a4302408c6e507421c6c408838f166e2b241b8858720623fbc86048118dca1c6c3888a75166e26544c88ac922a2407446b8aa50f46446c40848378d4a1dea372c6e51591204658f8a128dcb1b9438d88110b4e1e62408c3a11ffe1a0c59c871b0e221bcc53a8b19074640ac4c095171fc615b45868aff09a24aa2372c6e507423ffc341881116721c4437b8a410d720e5c1698837161a3f04509824306e650e241bc3a10d061c440b192948dcb1b947ff881116720e8434186f9163258241d294c5161a3f8c2b6844902c60dc41c68fa48dcb0e847ff868316721c7438886fb0de62cc43728b0d074a5674a368aff16564bfc46188372c01210e39788429fff1c6c59b4b1f86ee48b2408c71b166e2ce45528811163e2c32795c15b0aad2c7e5988aa51592128c3538991132a1c4458f85651632165c7959632963f2cc425186a71322265438886f30d722c7c58c85970f123cae9e0916314252c7e85888cf0f4a3e424c0d02b0b2e1e62408cb3107421c4456485890d4e128c9e094511426056c0b1944b14e918362c2906687431c7459196370e3a592438e881113022c9ca6283a50de658dc38886fb0742591c82a8a6f15f20dc4392921b21ea51a21d0c71d1022260459394c5074a58dc58f8fff074218343558ac287431e3c5898b1f074a15842b28b07153e56741d0869315f214c45618a6f1182146c200838d1e55183638e8981164e2044b1b94c5163e1c8c3888765119a231444790352c9a07e4306964b15f21004561564b8ada1c7437d859b160e592cb27564d919620ec466871d13022c9c40886f32c6e0e94a628fff0f1e2c4c58f87230bba1d3438886fb0662579419d82f7141a1d1caaf851b14de2be4121859b0cbe593458354e1919620ec466888f0e461c4437d86f30c1653843a24fff8e3a2c7cb1b871b0e222c843cc863d25fe1a8c7f185cf1ffe3cf41d98ea893031c8438e96370e221bdc4c08a6f071e0dc4b288b072caa442c3568ac2acab19f4344868b16422a7c3788a0caca71acc7df5651ac6e1c744c08a6f2b0f0dc432a49818e42204438e96370e22591ca488b1f06ee1aa450683952b01204638e8a3b10222c1c4c08b270732550453749818e3a28ec379963710222c1c4c1897f0e221ae41a089811626165c3c4902b14de54a45069163870251124c0c71d2c6e1c444be957314dd25f68348371103a5542408c71d130625fcb1b871110222c9c1cc858b14de466c12988d71ff21e8c54f911b141a461c81c86a12b0d204638e872712fa2604b1b87110df6592cab98a6f072e0b4c8b188111fd23e64402883b11a2206c1a09181282e54a41b895e724360efc1de8135085208a433e9514a2c70e5c1b89162ac9f151cb26c4491585592e0ad816306d629bab24c67d0d121a2c5908a9f2af22832916c6a12459591e1cf949105ee53aab22c389230d590e21882390c8d590646791a4a25f07141b8912ea9d71bec37994eaa45b48b4ab6563f876a1b02b1ec6932b0558ee8f283beac7313ec29856378e3a1c6c59256038d5a161c3ba548186de195245ec721117a226a8aec6bb0f253f8e3c7871d0e363f8c8ae91e6a5ff4ccc97f51e796662cdc3178b24a2bb1c743c786f31fc658cc38886fb22ba2c2c5908b310c462ca491b859915fa4594b1b946d0c9628fa8aec71d0de63f8c30f96330e221bec8ae8b23160e4ccc2b19237231e2a7c2e58599221211f405a957328da28345379529147545763798fe30c3e58cc38886fb0c5e18845868b2b0ac648dc8c78aa50b961664884847d016a55cca368a1314ea54a45204fe3ac661bcc38e871b1fc62b2c55f8ac30d7255cc3c48a5d0ada16640b18371157a4304268915d11893f8e37991490f1e58cc8f386f30e3a1c4437d856d0b961664b0185631fc658dc33e86a72ae629a453a8a4f0e4a210c538946d14520d04a40928113ce0ae491f5637aae629ca7f1c44906e258dc590916502c643047f1854aac6f0dc4224867d0d4e1d9c46688c5109640d43609009057258d454c923f140d58d626881630a95580e38e87110df61bcc5858b0d15ea19f4ab98a6b06e2486c46688cb111e20ec4619603161251b451b51e78de61c6c5998b37161e1a9c224858922921664580872523ce210c596871b166e2c0439287110df61bccab9946d14ee290c0b1835d0a9558ce37c86f30b2e155433587888b7f07141ca85beac6310bc2074f91838a15f47c851a78abe3fe48d3877910ce1b9caf0562f8e2e1d9446385c0a11f1a54847562d872a3dd48da562b81d20b42b14c5932061589e15f9042ac4b129c7f956238e421dd2b10c56122514a3e396928eac3f1b743488794a1170864845561d886a010c02780df2101444687686232221586e09d80f30f61585e34986dd09761e52a7cc3412aa14fe620d93f8a14b51748529128a22f15b488b54b981e2) (q (ReplayFast.packedGroup 6 0x46128cfd51113e1450e2c48a94a23f54bc2a3511984a65912885c371071e442a886c623250944061c99311282d43963528721119a232c462884b10763dcc3608745075e4b42871c3932b493e9e536839914713cae31794e6837706ec795858b0b262afa795cf2b0376164c4a989512a162972795cfa7072a0e840dd856d0df20dc47959460a017162c7ffc59115e93e9e0dd871b0b262b2a7cec84b2c7d3dbe1b88a5e940b17442ea8e9c92df084caf244918e42124244aca9522ce2b022f9d44922010b660b69599112106f6872913906ae194412382d90be106ee1b58721074206ec0de849186e228120dec89506d606ec1d0868312de4464390874f0bb61c4453689e7037a0db47b78a73072a46d48bf88db110a21047d38a4f14ba1ab4a93824105920e8438886831f4e293c52e84430d2a0dac379828703b651742f9861f0c46117c53884910d5e44327b7c68311361a9431788db11ae221442587a324be517435f86c122520f6422f81db093a0ae4527921d0d4211ea44ac89506d606ec1d0872106e6281686088c51ee6281244ac1bb12de0dd40dec36b07421a0c39087110df643049579431119623143548a2910763dcc53894ef0ef106ee4b7871b14ee06ec38d83a106d60e6c50a87210bb61be43bc88db11ae3e141b78243073619541ac8b0f02b63e345658f9d154d06ee38d896f14ee0e6c1b5899713361c841d0871d0e22096c0dd8b3323ce226c33d915924a650f492688db11ae0504212822701b222147c287ad0be21f1444a83b511060b5c1aa41bb8e360dac4b78a770732290c1cd8721074206ec1098f6f165a223435495c68377092438d836b12de29dc1cc8a4328de0b2437a86f7286a1acc34a839b133a266439087110df61bcc15880b921961b748da861f11b2237441d87df0e8a0cec19a8115037a06ec0b181bf161e0e04a234f6f83f2084cad98b2c92df25bc1b5900b224e0e2488c87210ef23dbc1bb871b133a26649168b1a9edf235c80b88db110a402c38d896f07420dac7b7824d06ee449c1c490e316661a54a25815b13321bdc55386851ffe2cb43578fc702da1104587854b02ca134458082c90d2a512c37a86f70d5e4f8c1bb83a10e221bcca20912503b6102488f85f0a1c7226c352919f11b61a84a248aa6a01725bc1b5871d0e3628548718b3323ce226c352900aa1c71c6c4b78fff165a1abc1bc90e29fff0dac38d8fff11b220ec46d888f07421c443119225282e290a871c71b12de50640ad836b1ffe235c80b88d91076201446d888f072a446458d87210ee61c4437d86f90de648948718a4322da0d04a0b85190c3e42bc0fc8295062a0c64b0b86ef022a57e48a185110a96165458754198df644b28a1c99d13322a9c2229143161d3dbe38d896f1ffe236c46c88d7111e201441d90171ede290c912c36b07421c6c37d86f32922591c1cf82f72b762cb27b7c71b072a0dac88c8b1b0e420e8438886f90de6516c8b68341282e2ccc28c90ed0c3e2cb485781f9062a0c6437781152bf214442ca8acb1f6a2c3a4b7d2251ffe235c3d183790e221bec88d896f21d605b447988ef1edd25be1d0871106d63ffc46b87a321820e54a21911b11b220ec3b9871b12de50643ca496f86f22c2c504944b02ca05a434a897312de0dac1d087110dee1bcca4886b32b060b2451b91250682505c01890ed0c3e0f4c30a8b08a8330e84388836b1ffe235c3d190c1072a510c88d88d91076236c44283790d061bdc37985632a3a58dc50888f311de1a4c12994910d66560c4f194190682505c876861f29ae283ab1bc379049a22047d38041131a48b2a8ec3a106d63ffc46b87a30e22446c86083952886236441d837913e22a8ca25816502d25472a97c4491529547634a894712860dac1d087110dee1bcca4886b32b060b2451691250682505c01890ed0c3e0f4c30a8aa0a52f1c6c3ca522586d61c841d087110d060e548bf51598e42226c8e59296a2331c6c2d390478ee61e527ffc36b1f4b1c8488c4a1b86e24302502c38f0ef10dae7ff83a11f4a28143418711143650c48238a0506d60e847ff8fa5218223147b9915114cd411e1bc949114810dae1b58fa50afe3ffc1d08fa5140a43044628f991ee63efa80dc57f1f7f0e3c89f4a1b9f4a15fc1b54a059ffe0dac7d285a707421a0c38d83751f7e5504823924b1436406c50250479ffe0dac7d285a72896056c58690670ae621ec8234fbf9ffe1b961b88a7486d70e847ff86830dca1c447df836b11b6235c44287a3218244a488d836d20ce40747d38a1286d70dac53a8fa51f7e411e2c5915120ba411c8cd8a32a08f591c5764fbf961a0dacaa08a7486d70dac7df9047167144fe3bd87790cae478a823cfff06e219545864fbf96323ffc1b883a10df23e941c794612182056c4628f730aae15b42ca904720622b4a7d2cb3906d73e941b58b188e6354bc279436b8e622c347ff83a106d60dc486088cf0f4a23147cc86e50d621be437b913f1f7e0904ae190e4a27f2a942b28f911591431686292a286d744fc533873115ba05b437d836aa27f1cc47d286e50d620e847ff86830df21bdc5868b1914ea15f40e2913f2c5e128455282531f7d44fe2b2913f15491cc691287311f4a0e847ff86fb0892419c58c8a750ae20dac894815b22b148967ff8fa520ce0e84341871106e2) (ReplayFast.packedGroup 6 0x29ca24fc92f126618bc35392a713ce15048948563093e293a2a0c62f0d4e4a9c4f382490d721a0c46688cb110a212c41d945d1e561b04a2d81db149e0ae451486a105120e948ff82b2893f09243508381016a4aecab0828b03e20ae425e885c89270304249878f158d124e1d082470d060dac24983712436232c41d849f01821c44a2d8abf29b228c224fc3a1048e1a0c060836b0e22127c2c284d10926058c1b8864b243628c446283a5206a3f8c2a2449f837629741d082470d0603043888163157a0dc41c68599298a441c1698a30892706ec52e434786e6224c83890c0848f0d1c38d80c106d60e8438886f9048e58242cb878f154e50b4a628b331486516c45d884b1e562b2a123c71b0de603041a381bb14ee0e341b583a10e3a1c4437d8acb048e290c1d294c50f1e3f8c2cc91e728da18f479e4247961e29dc0b1834107161c9c3c78b330cf6516c9389261226e22ec50a81db06da212cab08f2b154d091693088b511663e1445588011162134c26a8315048e0914a6f91c8868f1c6c56583470e362c6c0dd8a77133a2664060836b07421c4437994c5148656341a08493092a458c50a449586de42ec856955087bb1bbc2a543478ada1c6c58d81bb14ee03041b583a10bb61c4437d86f3068e2c3c1ee8acb08920e340b1849314860e9482a8799165a1aec39186230d561254832854b212e1bbcafb868704860dbc409449590ca21a44478fe90c1644e40fc95e51429124e58d81c5071a2c3c224849320ca218c434903510763fa4439945b21763e44afb8aa689270d0458790970926207445a83bf28b60dbcafb449386821c9c2ed8f850a8242ec1b68a152bee533cab043dd8b3a0d1e1b5871b163606ec53b80c107421c442cd8acb0a622c041c681c50a3606f459687870e361bec3798e7d28da290c8e095f91bcd06f639284010d5644320ddd5730181047e89389f0818306ec0608aa907421c6c59d811f0df206f41c083dd068e23321eec381134a268489490c106e229e416c922d1622158458e4347910a558ca2e41bd8376285c0dd871b167606f453c83730e220dac08f834709260f745884493874206ec38d8b3b2182418c46243dd83760e8438d8b3b037a29e41b990c1118a3e640608aa90df21e7c7c641bd8e220dac0dd811f0e3606f459d4347848629e40dec37929222914a0b90f52235030606088b50f463bc2060c36b023e1c440dd80c116061c943a283a10e362cec34189a3133e1be4a0b8ef1068a291446688c5110a223c81a8f990bde0f6c3068b1105b22b3453c88c306e20e340de8b2f02b63f32060d143074206ec4d289a1023e0dac38894171de2291446688852bd6076c1a387430e961c8c19d8b2f0df61bcc83c80c128e10d1e0dd883d1de223341b5811f07422214af5871b16761a0c38885ef07ba2b3422183db03b6231481a8841282e291424f85a7228626944d086f90de614641a390ed0e8a2cbc37384931ee21442249c56d0b2a2c442b18fb4868f146427181bb1346267c1b58345068e3f7c29280bb10a620c424a856d0926125c3558406892b06ec4d289a10df21bcc286851107ee12543558b2f1ee341e4060449f83762b340dd84e3107a169c4d1899f023e0dac388849f094a3dc43a1874502820d147ef4f71888620f41d081bb0e362cec34189a51342047c1b587110e4e291477888cd118a221481a95eb0bde076c22f92851622165483c94589de306ec38d8b3b06d61c4437d90ab1ef2446c2b18371142e3bc45884f5f918a430241ec1bb163a20f42508acc9dcf1c947b8479d83ba1e7241ec3a10e2206ec38d8b3b163a42c4466883d0aca1a0c7738f9515993b9e0dd871b1676047c58e8565228646447734ef1a1d629e2773cee70dae1b6c7af4ee79dce1b547785191813e0dac08f83a10e2206ec38d8b3b163a42c446688852bd6076c15c8265142e0e041424f2b8d4e3caa8a1c1bb0e362cec1b58b3507421a0c38886f9159a1a9c79588a10f4642ac7bc856316220b64570511f88621032857c695232122fe34984bb06b3113423d411f83760e841b58359215e22fc88f811f0ac6111489488c5206a450c942c5890a8e056c0b1918914f1450e0dd8acca23f188c59750af87420dac31181bb165e187c0dd836b0df22c4416c8a79115a487c5224ae186e229e245fc8bf0d260e841b586230c3e06ec38e86f3165e1abc8578615258e4a5c25d86dd08f619d490f8295148a461c4568a78917f0e841b5862f03762cd21acc1bb0e362cea090c57d15c1047e0dd83591551030690f863b1ed610c410986af023e048404095cb059a030412a82b086b322fc54e9285149e0e84988868306d61c441ac8a9b0b2e48dc3c78aa306e2486c465883b28b60e945164359917e2a749428a4f02c64a54462903522860d641c4911ea52b4a1452783a114364c421acd285149e0e8498886830e220d6288fcfe3223d0d667cc903502c60d6432e854b0dde4a521acc16306e20d6245fd311250a0e8438d85a7149e506445f9097153644a40b188c5206a447a45fd285149e0dac98883a10d061c44a6b8a990e4a146c0e28371117e486c51687a3116a548c3a154d7a50a293c1d093110d061ad41b592a30b360e240e28371243623443d383bf06825186a628a2ca83315f454a53118e362a9a942c1bb244b55cc55451858746))))) (q (q (q (ReplayFast.packedGroup 6 0x185c1e9938e8e7f08e40fb444b889658f238dcd491cda06646ed47118462475a37dc0c106120c1411b91568deb09945b046f18d563fb22f7c76f22be1b022dec4492815148e04680308a4344ac2a344d38eb253d2264c36f06a912a635d8796893f0e6c2c9877c892747dcae794110ecd111e264915087430304020803f060d0dae0608071008200fc037947c85ef3f3c30e96430c2d091e015812a83bb39f40decd1f036236ea0ddc1191b750586025908a818306f424f84930742091c34181bb01821c4437b86f502c229b458b816306e20e34883834721821bbc1698a0b118a28e4a1a9035298a11042b6854a82c306f424f83a1048e06ec2b09129118a40d47cc81dd048e0e841b581bd0ac244a446887a7119e1e944629035119620ec46688850d0606ec38886fb0aea0bdc498892d205a0714b1785210a46127452e844925523e4425485470dce134c26a8a4f02c2111cabc89e70b7a0e44514946910e629c22dec37507820efc15d87410f561e74a2e44478376091c060836b0e220e2434986b1074a55e451489e706ea22a217bc5750ac2058caf641dda0d629ca0dec3a1048e17bc43181dd1436233c3d285bd09261c6c17b81bd157e2a6c84b8f9085ef28c4516857d05ed06f60ee85bd06d6091c2f780c1119e1e940de8a95038a1594a629117100106f646787a503790bde0e2885c837b07741b582470bde03041d087110df61bcc1d2959d28da0bdc54c8aa10a3606f217bc5651f210776431836b048e17bc24f849301820e8438d871105ee2c2c55f86b10afa0dc40e2838d2182233446588c5119e2344442883b1f321e943d383bf07820ae437887410e7e51740ed81dd14120e0496041dd87420dac12385ef10c60dc486088cd110a51740e2838d11a21e9c1df8345067616f451b8abf12da25c4341874d0182176c121834703ba05740af83a529d6111c58446f1871a07141b88693225e170c24e923f0dba492c30f824323c61d0a17bc2f701821be43c3912285ef113443185bd0bde127c249824701820dac38d86f32b1a166c29886f1147e2bf41c6851b05ed1bc6060871b09261bccac6859b0b7a0dac12385ef07421c4437d86f70de2219428d9229157a28d488d946d15f621ce31186ab29c12196431838d0dee030437884930e361bccac6859b0a62113443182470bde0bdc43185bd048e0e8437c89e32b860d1a17bc6fb0de60dc40e28f131cfa0bdc9e3833290c716f41b585ef093e06ec06083a10e221bec3798a7314d6297451486b1074a4a8c534851b037a51b4538485d8d061594250962e90270dc4b0a45bd8bde0e84123868303760dac388885d0b7a204c535485d8742091c34181bb06d61c444098a5c8b7b030435c836b048e127c0dd871110ba29cc1c883410b7a43144f38375223640bcaa845bd837615f4186836b048e124c06087110df214c4534851b023216f4527954b22461e1c6f3485d86d6091c1d086830e22204e1698371071641a42a0d107100620742a045ef8926091c0dd836b074229b458283712182232c46288d1100a3e643d385ef0c1753dc51c45ef86d6091c24986f301822b041d081bb14da0dc486088cd111e1bec1d2959d28da2bdc58a8623118515061c6872705a60d04305449f8742091c34181bb01820dac388862f0bde150442e8a6b093e204a42ec5410bde091c1b583a10c5e1a0c0dd8561225223344258813ac0229722a0c24706d617bc1d0862f0d0615042b09129119a212cb0088c51f3240d406086b90dee1bd42ba816320ca514432e8441152a1834913837313f115062f7824706d60e8431786830e22204c2a08abf1412580445188a1105e1e8c1c0945d2162076cab08a9a8a8317bc06086b9048e0dac1d0862f0d061bdc42e8fc113f215047fe960090bb21742f780c1048e0dac1d0862f09261a0c388886314362334425960128b62002431c8bb116a212c3d19601112921762f7824706d60e84317849301821c4437b87250a363b9cb0588b513f22afc3d1957b112920f645a87a31435204e2f7824706d60e84317868301821c441218373218250e446688cb109620ecb008ee710032afc518959d157918360b1918d0dde15122f7c1bb092629b412383a11436124c4008b050c1a06ec536824706d60e8431788cd10962b0434186a708921b0435f8981057217ba400c60d0926091c1b583a10c5e030438886f72af62b04505879f8d4e4a9a306c1bb092629b4123836b07422a743068ac10d4e51244668a1a8c1b124c54e824706d60e843419129119a212c7958ac08bdf127491f8a0a8a83091c50d83a0893f18bc45188a110761e8c77390b114d255f452744938742091c34181bb01820dac38886f90926127c2f78933125e29acb0485970f1e293c53984a30d4e15049e0921b13ce0db4a2296328bdf127c1b5824707421a0c06086f306e2486c46588c511a220147cc87a70a821ae42f785970f1e53143c48a3f07125462305d4f32bcd17be3c78b0a8a83232c41d88cd10960dac123849307421a0c06087110df23caca2d85412c12165ca30454186d6091c466884b074218bc34184930d4e1b0415c88cb10761c44a2d9009093e030451b8a09074a0924a7084851611127e1b5824709260e8434181bb01821c4424f83712436231481a837108920e340b1858907ba441a24fc49f0f1e) (ReplayFast.packedGroup 6 0x4f5c611c3a7056d2f0618183051f522bec5e08311184530ae6158c7698c33184600407780ee1bd491992f29f2f3e5c214842719013e5e8ed8c8c9857321c3038c2a98c32fc43038c0c9887115c1f94c35884610a46374c31982e4d446134b698bc6179c95f41fd8bc617942064077a3c6458c94b86f50cd2198c03b8157069e525403f86dd0157174429d40778dea01dc8e780aa80ef458c94b80770476310c0fe8c61077230349308faa83fb4a5c1188c31009608ec6218237183e085c63a8c8d084200ec0fe82f5176e285c15e82652c362dec0bd8bec83fb0db489d928481574a5c63a8c8d084200ec8b186bb0dea178c2f382151862012c98280ab04b62da461a836d03fa0bd41798bb7183e04ec84589a1018a02020fec04b084200ec94b833b0dea17842f1812d02a605246068bd3164e2cbc5228b3b03fa0c4ca8a90bc986b178c37a85e7042a4a5c5b486710cc631849908b3b23222b825b4c6690ce2013c7cb428d8cc619c4990866901020b3c9f3923f050d02ae9829297186a053c17a8c61007e179c2f081f70156020414689e0815700fc032919102222da405592c0986b179c2f081f7260a0cec4f78c3516754c1694b8c8d22c61bd43c89157181a324c2db8b1ca5fb29e4820ca45115a2ce24f7c70b0dee0c22485c23b168d0a361b686710cc60dd41b8890b127e27bc820828c921719c4385866306d205dc48551918ce21c2c8c852db8bc2178c21d9304a52f178c37a823f0bc2473c321525d887a500c03d880c8deb1bd4895c6632841441e21e8c14a1eb08fc8354c15847a20325b5c5e10bce441a55dcb6f08ca31b237acb3b15761bd48f18b6b067617842f190f5047e190c17a806b2082305287ac6710e160bd46308371208224fc0bb8368a08300f4338870b25b60da44f780ad022240125b5c6f506762dac61ac36d182b17842f1904096d71bd48f1833b0e1617842f186f70612076c5938b2f22562ce255dc5e70bc21bd41a58abb03ee0bcc857916295771bd487a834b23c619bc2f086630bc6497494b82f52582190c835843708fe30545128a9315760dbc5b58c5708c2316a60ac66f0cc611fc2f085e313de30545b58c5718b611844fb8265264a30d24f7c37106ea27ba960cb7b183e31841348a2506e227ba94bc70b0dee4a5c18450bba1764bca94bc36d0dea4a1619d85e10bc62cec820cb27165e2ce482090c0a4bb19c43318381051944ae92e945ca1eb0e7c3389186a08343d48764c5196c22fcc1328bee96d3179c2f2806d2a99242e146890f12164f5a510c1f705e60a2a50ecbd917b60eec5ea46f5a50a3144895933f23c6458c38586f7060e445c33786710cc600fc0c1915f25c60a2437a8a25144228742b1904113ed1bd6971866f0cc62da437a8c4316ce1b542408c3d08ca2aa237ac3bb0dea2fba628d28523c6458c9608c510dae3032628d297076e1b5c62852e5887a2032960d12b267e1c2c37b83a1060e05e40888183225e027294bc6d718c14a1689592850dee1c2c1815285a2564a1294ac07900ee2032942c70b0dee05fc1834c13988230741328b7696d330cc609826516d144ae8b185e10bce44ac11a82c903ed2e3e5c18b8d076e2e3a895c70b0dee4a1418291e30ce2178433185e7252a44ac39f529598a2310c1da8c60a50b478c8b185e10bce44341c0873f0f2a4b9460692618cd2198c2eb86dca4b7174c92d523f808219c4331828b03e2039c0404a21944228742b092e2a10b17842f38041046a42140fb51f78bc6179427f840ea3eb10cc97951e38bc22c9c2f18b2f0c462ce285ed0bd218146469eb836886671bf43858333052a47ea8c6d2fd17dd2176337866310b9457e2f385e522bd460e33186f703021dc28bdc5e10bc601e403b8640a2eb1a8c953511f8bc6179488f51638cc61e4c37b83850ee1457e969905aa2871c2c37b8306a25f1bf4385829b052e0cc2895c28b02fa445e9a28bf917ee0ed45f9510d8bc2179c13b9107846a07da875cc0d266e2fca872c32d0565431660e85ed18e142ee33785e10cc6179421990ad89020fca838c0fd268141ae21d880ca0c70304acb9182a0ab10e484a853aa00f417480395b0a08b1a2c90d50158aea151a7f6c3710ed53f8e37986f91ee13f067ae8d6f09163d527dfcf4d1d86181c3228f609f3b1cd426b8f709f2b1ab4b114f7b8d6a1ccca8f4ee780ce01ac29b4e9383323a4c2458e9a95c73aac3038e9495a31c4c33e86a50e422b4457183a907564a02571cad10e2619f4352872125a250ec7ce88da95a319f438990e5243529965328ee715a254245714f7180a2015428b495f92c2257c0184ae3966a15fc2c98ae295a33b9c59a85910b262b42532cee7151a164c5324ee79dce29ca778c05509ae1d64387917b0bca4014039840c9dcf0e8c539856d20892bee07c9174943701549d349a3829246b23e1c0630f5e1fc43e193ef0809267e35482430d1a3dea4c0c563215524c62cb9458925b064c6aa48b3a046401c45348ab885a103a450c6e30ecd1bc639786f0912b03043ac866f08a654c2439c7592a661572432c0c10eb2135c2cd8735202a566a3bec7290ef9218e340947290bb02bc241480d8bc61784321480184860dcc1c7880d10021b8c8fa48019fea1b7c406479d8cfa1d9a1adc6e306b51dbe43388dd10d23fa47df43d38c3a)) (q (ReplayFast.packedGroup 6 0x318a100cc27051a2f14097906d00c2012c3f78037062607fc0e681a7182e2f8402087d127d608043d5428d93a20a3461c49d182920184613804b006e19a433885e30bca0ae410d82b1024600944e8908500f20374070840d17fe31b4635813716a542160a480610ce219a415c82b12736048a4e8c0c5018513e69b6931687f717842f186bb0d7a18f463a428d82925254030cc2700961fbc01b86fd0cd2178433185e7061a0fec0288323029201843c484f918ea30c410f82050c0e31ac0ff81cd182e010411b81f705e644ec3c98795051a42542178c6d0dba31bc8e3813b16de034c3d544f98cd219c42f085e3264a0aba030c30d0fde17842f189d100c204dc09d8bff18de13e463590d918ea10f49b649d18646318c18687ef006e17842f3906d210a31d461889d103fe073460b8041046e07dc179912718ae4b045c980cb018e48fa960c0510bc617948388be106a629c43038c6b0a0f141c2095085a10a0524028830d00961fbc96093ab182d4b0611f85e10bce0104040906b082a31b43d580d301b248fe5b791c7187141b610d821f187241b463a5085829201442f085e300f248fc10c821b043e305c61c8c75210a43ba91fc0c500f2012c2f085e30f5630c49b68c7487f70c34613804b0fde1f5401b86fd0e161c0c2f186f7178a0ce409780f10236138c8b18c39043648ac639929723f601e406290d50f5631ac1fd91dca3f748fc8fd92bf972606645ff5297825e03c408d84e30dfa1c2c38185e30dee01f40ab90d518de485c635523fa3f62ffc0c890cd17c147ee8fd81caa457138c2f185e509d613bc637963118d547ee2e485cd18de31b421295dca2c74cb4074c19903662ffc639815301d24e8a874c23b0bc6179c10a8295064e0a5c6318bc5211706c45c949d18096087c3d548b980960124613832717891f4611b85e30fa222e463a47d1986a4c4c20e80ed143631aa100c0d318d9000e001812d027a05045ff8c6f0baa41d2001c7d10006080410e804b0bc2179c3d88b6b238e096c5b780350f561e843db87b303fe003405047b18096305c98a81cd21d1000e001830d06222bec5e242018bc2178c20a9163082a31d498b8c3501da1b6c2e884ca8007000c5ff833b10121ec41888bc5175a305c0e68139260e087402587d1068247ec3d0806321161ecc412825b0402274463a860718d648ac216842f18da31bc2dd852aa457178c2f2840f23ee138c2838c6f18e616c49dd51fb8bc2178c20a8c3122c631d2618c415186a1074312d1f718d5000e19d88090f620c445e28bad182e073409c9307043a07e402580e9257e006c00f80ef028e072c8fd810b0f8e1f343d987e7040230c43e88003209e3e7c3128c7490131c2c37b910d06091ec65d68139260e08740fc804b182e07340ff87ef0f661f8c4048c3106921f4483687a10c6231d219fc0f10f61000e07487d1067e000a8fdd06d18ea1d048bdc5d518dd41b62f085e32649000e636821d00960d24404880b0f6607fc00181cd209e305c98b8419008208d47db8c6a867f03a410e804b06220cfc95f8bc50036007c07780f9175a4c1c08587cd209e105483693168fa3087402f805b23f6305c0e6923f18724a5c8bd8bff0f6642dc0ff8bc5061a0c3c1a092bf028e318c07c80fd20ea2eb45f085a70252138ca1487d1104a14a4637829b0ba62e4c0668c6ca2f71f848fd8c1722f62e4c0668c6d250a48aa95fc30d0622452c5e2522ba52e2ffc06285d70db648aa942c25b239145ee3f0917b1012016c10e829b18c60c3c1a4517ba3f6305c8bd91c9178a0af461c928517fe4a5e1d880c9265a318a942c0c50bc2051c9428b93019a31b49fe8c750e82072c2e98c6ea50b051c83a91ff16de034c2eb8c6ca3f747ec61c923f81aa03441da8bff16de060462b51fb86761c2c2f085e70dee44348e38c5716de0c141db80d317fe31b40a685d720e945ee19d81f9022a47ec1a08c171862472412d82bd187245ec63680d316de478c0668b92a3c719bc33191db88f647b28bdc5e10bc64ff463a86230c5e1b6c5245163847a1b5c32050e5a1aa31aa85ec269239142de10e831103fd3ff633186f70ee13b2e334867121ca2b7a629c0c901aa2e2a622d34318a63112623c23320d52f0e311862116612f066238ae18322064c5bf46f58d823ff43ce407780ee0e4437a8a4495272eac1dd8ba880ef1bd403b8a4493a31b5c570407795260de403b493f8bc6179c1178214921f055483a409da2c62fda03bcbc10f262a4c5e1910d00ee1c2c37b830707422f042f086d70592243c0888179030602748f190b6921f27444f0893f121e1c5ca944bc38dea478c5e183a706f22a4a623cbbb034a2e0a612c03f0bce179404980fb00612f0e3348671055e2b7c6344bc1870a2a4a570d17b1d952b7e2f185e704660852549ca930dea01dc3858c450bc61bdc5e04a938dea178c37b80770e160c0c7d486690ce217842f38a9300d2013c0fb82b122760b243c94a938e1619c485e836915c21c2c33890bd06d21bd42f186f700ee0c0c7d4866917862a4c89d8b6b15bd2f0e85e86f70cc60dbc3b880770e160e8437b9257200a1bd42f183031f520c143388663144a02b404e828b05362bec6238c2506222f0a8b1d2ef17e142f603b870b07421bdc18280fb200a1bd42f183031f52024c37a86690ce2) (ReplayFast.packedGroup 6 0x2c6248109044e088c61c8809182d000e0308c6d0016312409c8003178a03c408587cd000e1f9c06c82011872309c199893e800f03c40248c6d0016312409c80370bc617943e387cd0fa6413c20a9317083231ac20784e302360c341888adf184d000e0308c6d0016312409c803700a20fec27c87cd0006001c5c980470f561edca14810b17c203bc29985238bce179401e85228a672dbc3e893ac800f13e43e680510016312409c8007182e0104838920d17c1001e27c87cd0a6630e40308c6d00060fec028800b189204e401b942902162f84003801120e21eac01e87e316de09940f0453380a2002c62481392852042c5f080ef20e201bc89781228007002c62480d9019a30e45c980030a6513e60308c6d0fce13e406c80cd040230e45c98533852e309a27cc06118da0fec0058c49027200dc3348663209e0134025804718d6309c5c984f9085e10c46378c75052e1d0461c86dd0d7a2cc227cc03700c231b41fd800b189204e4827804d03fa31aa1fdc415084a10643128c6e80c3002c6248139021200dc38586f7002a01845f080f3060e042c40487cd18720fec5c980470196413c1dd8bff01d6175c0e58155028e13e21fdc00b02121c2c37b8307101230e41828c490bc2179c07083bb17fe175c0e5838100f607da146c08701a20282030c00b0e16042437b83050fd2002c62483b10776318c61c82950006309a00ac5e10bc6085c115822718ea30e436c843b0c81002e1fd800b18720a345ff80d5026e1f5403080370bc2178c7d68c75045200545e28c31209e21642998c6f18e216dc58a8b130c4614aa299c061002a2f140a4932a802b00543e4921287f7169c0058c39051a2ffc06a81370faa018401b85e31f5a174463a8c6f045230d4a5c8fdf26ca2f1427183b301de0524093832318c50a360058c39051a018400a87b702ea05cc62b8b6f04ce0344299400b851a00543e4800b16de00f4046817317fe04dc08580ef01e240140288bc48017018400a87b70ff6002c5c9808507f60282005c7fb00c24b6c63a828d002a1f24027800b0126305c112883317fe04dc08580ef01e240145e2806f1862048c14b830d0f62309a419c70b0dee3eca3fdc06101da0a3406390cd17251fa60ba8bfe8a67028404293eb17250fee12d83fa851b00543db8be1051a2dbc29987e9187114ce068853326391fa63f48bff00c2054c5f080150f9241d42e993e918dd1fa65f0828d16de018400a87b7263e096c2998c3907f708ec07686db05a10a365f083fb05191f5602588b916d2309a1fdc3fb18721f54079920900291f560a9806101ce00f400a87e3027604bc6378bc508723f148488c27046e305c0c08c5704c647221fdc061007a03cc00a87c90476042c09d812f18de2f1421c9090851b2ffc5f080e9a3fe1fea030c0150fc600dc0308c27009608041468c3904361f545ff813718da0fec07487e90772096c2998c5716de19bc331847b02f647b45f087fb83262e4a3eac28d187200543f18061184e08043e487b70cde198c3ea8b6f02e62f848c18c7108f6416c9f4917b212d1f5604f85330fa202a2299c5e10bce096c13291f1182d0a3600a87e300c2309c10087b7051a2e4c3ea8b6f010a1fec5ff80a104b62dac2998c168ff70a345c9819f18c6458c0c98bc529562f823eac28d17261f540bd8be10302064c5ff47d58bce17848e3810913dd1c0e337866304fa476a146c061184e00543f18201001603a41468bff026e1c0a3e8cabb18e11c0e60b82190536318c3d8830d06262f140a494948017013c11d80150f6e17842f3804103ee471c12d8b6f00164c740978be120e22f12146c0150fc601846138c17051a2dbc299c533217a315a299cb6f002a1f8c0308c2704021edc0ba8be118e22aec9c3428da50a478a100cc6d0bc2179c06c80cd01a630e45c98b6f238e478c9428c1680c303a4636806101b2033461c8297172503a620a820080c301845b48327178a03c4097832118c622e418680370cd219c482790e10fae48ac874929718e60acc0cd8bff01ba4e8a030cb690642318c1938bc500c230e414b908a80c32da41908c630442305c17983ab18ad00563348671002a2da4193832121d22f1463182b30336069c5ff93c917c10056613828d178a04bc836803700961f443d580c500c203a400a8c6c81d3036406b8c392b162ffa00ac0e916de0a343e88bc5184e1fbc4198533087210b421d8c6f18d631d427694270c0e00542034533807a309c1468bc5025e41b401b804b0faa1f443d581090dfa1c2438587030bc61bdc2998c6f25f2435463592170626318c8b18c3901aa032c5ff8b93009e022c0b993268a67309c1468bc5025e41b401b804b0faa1f443d581570ff6138c9158c730b8a14ca3fdc15701e204bc08d831318c6458c61c80d527662ffa3e8c5e30bca105410090f518ea10742068c6a89f3105437e870b0e06178c37b87d118dd03a6613828d178a04bc836804b006e1bf438587030bc61bdc27c80e900fa055c0a98c6f17fe033c3d587d188364be487244f980f203143d5820101c203ac95f42018bc2178c27c40e9984e0a345e2812f20da012c01b80e9187203443d584150ff617842f191fb18e606a40ce8be117fe072c0ba8c5704ce0b0c35d90ef0bae4c5a074c28d178a08040748b9284030a345e2820122c6))) (q (q (ReplayFast.packedGroup 6 0x587460248338c862fbc14b8bf1039a012c60682250072010c2f085e50f561edc4198bd518864e1a419c29717e2013c8388bbb26ae1f1e189829b17f914ae60180bf16c2034c5d28c0d084e190c5f782250072013c02186690ce2198c87586dd18a20a24480852b20e22eec09785e10bca310c7b2452b92022d845d28bd5263a1ee429587ae817f2e9405f852b827620ca05fc04f0bca179c021808b006203bc5d28c03181a190c5f785e10a5603645f9829717e2073408587c70f66509c05f48b997fa2fbc14b8bf1039a03bc5d28bbb062649043e3810a8a5717942f083f3181a190c5f782250072300c21388b9209e21643d7884908ae507c60384270bc2178c60285b5096a4ccc29548b98bc2013405f4833a83e30123e5cbf7181a1d043e54643981a190c5fb822b23ea300c21385e10bce1794a0f8c0502821d043e591c716d62d8412d83f3258e034c22b8c01009a3d923e5c6690cc643ac36e8b308c8747d42f085e7046e07dc313c66f223a14ca25bc23f1fa102e68ff90ba8113000c337870b0bc2198c2f385e50dee022405c92f307e601fc2198627096e20cc88e818103ee0c22313c4fb000502e62f1830b1802122c3e540898006178404480b9017f4b1c60040b9800647d400185e10bca4e5c41980b90cde1c24338870b0bc2178c0848c7f175e190c299845702e602d40c091830ab62f8c62c83690c4e02fc5778a7106e62802313caeb13fe0dcc53140bf806e109c06680470c42189c843812f02762f1c63c81ad18fa172405f48ab8f76028205cc5e1258e31da044c00301121f2c8fa80b9106705f432140b9aafe47d4643841d07ee19a405c86711066319445588b9056e24fc19381b1179122e605c86690ce20aca455cc65189621141d78c3c908b1c2c37b880990120c1a419cbb110660a5461585e3158920ce6438047017219a433186dd187a4c641148833283e320409d87fb26ca2f2407793bc9067507c6258c870bc2178c640874115da2f0c57447fb825e52e23f1c0eb035a06945bc8b5d0b9a1f460a381ca8f8317842f187c08f9747d460147c18db23faa21bc32716d102260448c07086e000a3d8cc8909da2f3221bc49d086e190a27dcb1f25e510de337870b0bc2179c37b818102fa14cc88e91f2811319bc1fb849d0832033402380030cc6022427d864302e605f45d185332baa447497980430bc2179c2f2806b00fe10dc21a803103ee2fb45f380ef17ae04ec11293648c8719bc2f086630bca42b227dcbd509f6033424e866f0bc2198c2f2848116c20fbc0428465014610d43df8c050ffe16d425744fb8086198c2f385e50dee00540bd8bbb0ee213ec4b292d3036606c46048bfd0dfa1c243c385a10b4a171c28944fb802a2eec0bb8ba5019a179c2f2864325a613ec2b1856124261f2c25746438bc2178c035806900a625743218c6089f705ec5fc895727ae3dba044c66f0e12056c2ad808909f6158455f44fb811216d42d585a70cde1274331853309022b2c384866f02b6156c05c918309f514ce2f085e507e513ee5e08c05181202fe27d859c811317842f28c430832033404484af108a1f0405f43fb8d061c5c81241098bc24b1a074cc8b01d213a42758bc681d331e42778bca8107051c8d6401580a203f4291400380062eb40748be1002a05c45ff4015802a31cc04181a1172500560748be101062e4c00a81090b924dac5ff8199178903a600a81090b8e020c5c981ad18e5020e0418bc5009e000c5d68c250a65020e0748c6d009e000c5d6801518e204242d3803f01f20fec8028c730106022c5b78abb01a6028c3df87ff26ea31ac320c42f23ed03a600a85d1021100563208bff0fc62f8407480148a672f84320819117fd00563208bff16de033c3f1818b17c21f44637813f00062eb42f281970a6606546398bc518c6482c0a280f902464ef41968c6b05fe0c346248c27083600543d847e38fa219045ff810900062eb40058b930342172c63947d198de19045ff8c710212169c0018bad0bc6179463685d9084a035c3e88be1001605dc5c98b6f15764eb43df87ff095e122c2998c6b0a0e2f123e8c64117fe03a4084864117fe31b406b8c6f084a04fc63885a700062eb45b78abb010e028c29987b9178a215c9be84e30a491906638810900062eb433787090ce21c2c331817d02e205fc2ad848317c2315c7fe83690c822aec3e885cf18e614fc1b88a508fa32abc0b18a5a8c83175c084c003175a190407c87d102121fa401f8c7122be1f8a3f4c6fd0e12014402a851282131f4408484fb0c832f143208c7100062eb4337870902e2156c030c66f0cc61bdc03047e3807e198c802885d2842425a3ead1eb165913e627c8b188fa3000c5d6937d178a1f4482d81710c811f460018bad18e219bc33186f70fa22ffc030c17d02fe01823e8c003175a4df42998bc48c8314cc5ff406189060182312c04f22f114ce0018bad032206645f0800b172513e62f085e316a10fee07c935884031b5431e41098cc6508433786630212120c63887090aaa425a084cc7318e204245f0853f0cde1c242aa8003175a19c438586630dee05f40c18bff18ae0da43b885ad14fa0dc45a4410980062eb4084817716dd04260018bad0cde1c242aa8c710cc61bdc04f848302f201863b890968017013c61240078bc6179445540038006) (ReplayFast.packedGroup 6 0x20d600185e3180a2e6c61f85cd0a660a5c0748c89185a11a4555483380060f64405c66f0cc6120a3f2c5a701a2031c05f805b00be000c2eb8b8317e630042998297078e13b46308835080d11fe32185c901a6000c1ec866f0cc611fc5e48c77190213b40018c830f5711a454c46438bc6179420945c996ba17245b887ab0c8602fc5b085d516f22d7437e87090bc617945ba851109d64e549848b7a8c8702fc5b080c50b9a2dcc0668b59219a190c5af47e3800e1f0621692f88f5717245b885e30bca104c2e48b7116ba02fc5b0800307b21bf4337870b0cc61bdc3218b5f02ea120c5bb8771212e059c0b58ef08c87069c0d28b6d16b2189c5b980d905362d9a2e4cb5d0b9203140d481b316be43345ac45c98c86000c1e38b5d017e2d8402d8b790f822dcc06c8b670f561f8c2d385c916ee2dd422f84ed10551f8e05f870316c11f065bc80bf16c21f045ac864300b6017c3f1845716ba2d6c078922300051f8e2e68b5d16b603c41fb86fd0e124f74964843b16ea144c5bd84ed25f6149a3e0cb790c8602fc5b080c5019a032c5b98b670b9a072c3d5c70b0dee054c404464396ba02fc5b0864309de13b45bc8b750b9202fc5b0814d0e0703140e5464380060f1c5ae864316e603345ac800b16be1c0c0d48b788e0702fc5b0814d00b603140018b7727b63f845ba4643817e2d843218b5902e21f8c5af4643817e2d845ae80c500162d7c0a681a927422de205fc0cf0192190c9878b59017e2d749f5819116bd02fe0678643017e4c3c2998b7b01922d6414b8b650c4e2dc430387ab009e41c438147ab800617842f18041139617b45b14703819e190c5af8643019e02fc0648b59053606545b6464381ae190c05f800310660f643818c5b05360eb46324643817e032432187ab052a2e443e08015032a2e023e0cb9103362dfa3d5c0c90c861eac3138b95000602fc2998ba10bce17848e38b850bda2e1c30387c10476179c2f091c70cd219c438586f70db621c448591d722760adc1d287928f832e6c5d085e10bc62e343a08b568f5703243218627172a000c05f85331742179c2f091c7170a17b401e80c50bc610e43e08b7f0f562e1c30389cd21020ccc5c68311148d1f0621c80030192190c3138b95078e02fc2998ba10bce17848e38b850bda00f402f80c50bc601440a58081045e2e1c3038ae50f8220b4a95845725be131c9b4878f10722e7c03b858d080d1f063e293508f57014c49f90810665190e0459057017d189e2f185e5151514ce21d87c088070f1c20140bf98a647fc05f43f3842e08a4115822507e630ca100c5e10bc60802044cb9525e22e7a001c003283e0222291c5e10bce30848e390b487e719c42f086630bce28846084349a7721eaa191c0f326c90426850935501de148c5f64089800617842f29397000647d404440bf81aa033c5b340b989da3f7a044c08900064bd47cb89d10a6627fc4198a5b01722e6c5c28109027e00e411280630ffe2e644e886270bc21794979807908560fcc22b84b5095e1aec1688a508173022400180430bc2198c2f385e5017204fc5d98131179603e402880312baa0fca05cca5b011206fc05f85d90006274429989ff0c4e20cc05c8f9700861bf43848349064642d4112822900a62da4608915f25e60c9c03c842b05a2144c32143238006274429987e5008e02240df85d90f561edc0cc819f10162f7c5dc8787064629f68c483a69017202c00a94ab16da31949d88c669017000c4e885330e161bdc5e48bcd27622d740bd817706111f9601c87e5101605dc5eb4a5b811227fc05c8ba106922fb40cc819f17a652ac6344a518d7a2e2c2458c3a817f02e419d808925ea02fc58c4a01809a012c61447b18f6231ea4ffc0030cde178433185e507e647fc24040bf8bc2178ca048b1516261c5488840b98006274429980b9017d274603f92f28a6719bc2f085e70bca07dc88e83f2817f14cc044883313a23e5c97a81bf000602fc5d08b9b171a2e141158741007204244ff8b8f02f22e02084c04d02122e524ffd3bb09c64df457040bf811202fc4e8c13f027a313205fc533011220cc7cb80030cde178433185e5069202fc0bb90ac901700e401a8b628693064c04440bf808e2fb45ed80bf17ae08ac01c904f10160d24186819915f62ee2299c0030cde17842f38533223a4bcc03f81f7228520ce06b933a8fcb00dc01c8ba6817302e400147cb962a188c58947bd991a4d1c63f46438f1e1692044c00301720222295c5d709f71b6c3cc40bf97ce2fb43a08bda811302fc04480030dfa1c2427d85d70baa173c5cc810917362e7c2869303172902fe04480030bc217945c1939723ea30343218bef044a00e402780430bc6179c6018427017e507c602852b17e643ac3e580d90f7a1f949fa8bbb01f240140458c51106608c49914833a3922fc23dec0d91092301ca0f8c050bc217942da8c43096914ae601852b01a62d8404590568a57190c5f7829717e2073405f941f180a002c6068c03084e089401c804f0086179c2f2852b16c2022c01880f9177604d49ab830d06222fdc0a794948a572fc40258bd5181a300c2138bef044a00e42f085e5010e14ac3d587b7273e0fca295cbd5010e2fc4a0f8c0502822fdc299845705ea1ef41348bf8817f30346018427174a02fc5b080d30a5620cc09c813b17ee)) (q (ReplayFast.packedGroup 6 0xfe497899100de006c038803f07120e943c38917069e048c1a082d307421e343c7899913160dc438990690cfa15021d0c06f00da25dc0e581c5294500fe49789910d7201c4039803f122e078c1d0878b0b92262c4bf86470e2a18bc33d921f130a1c8c351906f2502092415f88ee874324bc01f891703c60e341d041e38676078a1d0c92f1332264406082db06660e841c088ee87431c4c1b880410086090c88d88cb118a20ec7cc83550dd251a43a289850c3e188c30141e385b60e8201fc99100de00fc0208071061a1c9c1a082d307160d3c7588d8d1c4218944cc83712c2a1c4c834813b2a52200c45a920d062a1f3c10c81e28c4b264403880730f1617244c5897f0c8e18bc7824611aae62682301c60112fd174e39e80c105b6134a105c20b010215b4a6289a10b2625422e4c7190c0514461c2833381820b6cacb420b8ada531419989670ada5314199820a88ff014c028870d0dfe0ce2199c333085716442c9895486670154028856d0e7a145c26b82838b16164c4ab420b80aa01442b685890b1e27144da873d1fc9029611d86d70c8e4c9473b91ce80b34eb4245909280af015c02c8caa80af015c2e4804719ee012c6e482a71bd60a5c6ea82651b860bcc1d78dd880b317240238cf7009637241538deb052e37540c085d280af1724288804719ee015c65580db01160a0c30880b680af012c6e483330416084ca62804719ee0a9c6f582971baa48e4002805700b201141d983af1b7e376406e81530c4a02047db842d085638146fe80a508fe4a1a312c04b009a23a480388e2885710b42158dfd08c237ca2e4c04b1b92011c67b82a71bd60a5c2e48dd48c23012c6e4833304265314288804d0d42243480388fc8667011c67b804b1b920a9c6f582971baa0ccc2e4c3ab1bc50cce1c0804b1b9217247d48dc3008e33dc1538deb052e3754308826504c632ac6f183330302369c0ca8dbe8c2318442e4804719ee012c6e482a70a22198491c88fd1202189448687890e6a240c7de86291c091896025804d200d18460258dc90b923ea46e1804719ee0a5c6ea85110cca001402b805917a22f3c35d94350d2647b46558265251117260258dc9008e33dc14b8dd50a22199491c8bd1179e184470285c9286a1a4c3478fcf23da370c655826511f617b46f9842b2bfd172691c804b1b921844702804719ee0a9c91b8deb052e37542e486bd1bfa038421684cb0bae174e1d98dbe8a23011c67b804b1b9248e45e88bcf0a2201e406f80e11bfa0a8c15382a91bd619dc9ad90c91c0a1b7490f923708fe172651f839d13b511fe23f86bd1ba914460238cf7009637245e88bcf27da030a23fc04b1b92011c14b8cf688d7509490194288667098c0bd8de2813b02747a3848b1e850276247848d1e81022605f87090e1617842f386f7013a02245dd817d02e6041c2358b7f019611fc5de42039882032c5ce4089817e0274044817d02ee2f545e0811108d5022604e80bf011205cc0bd820317e6032c8ff8b828407027438585e10bce1bdc8e383088113027405f87090e16041c23585110e121c2c0838203013a17842f386f70112032c199847fa38e3ec2199c1a517b10226384866f0ab6000c8c1846b00b617842f38b7d173a2e040788333238e2e2c98c85d3212e115c91181a901110cce38586f71f61080e04e870b0bc2179c37b8203238e0ccc23f8fb1017e14465e08bd488ff179c2f091c70dee1c2c0bd83088667179c04e85e1238e02fc02d805d0e121c2c235810702e60a6c45c42038e121bdc04e809f017e1c2c331820317e630145d280cb01b203c45c18c030c4e11ac3e08c01020e059c276817b0ee20cca101c09d0cde1c2438581732306156c083846b040611fc5cd84ed0a2111fe27180cd019630f461f800709da30ea101c05f08fe144406680cb187a1f04101451197162e543f1931888ff1c2404e809f00be1bf41fb85130406032c5be80f117360364199446b807a179c2f286248667016c02f80030bc2488c57c90a10a4e2c0457a855f0d0a1c543b2900108d5080e61f8ba9188203c48508b010ac22bd204ec5c901a2144432187c1000e027461d8bbd187e13b400183d90cde198c24187ab1881027623f85c9018e02fc062809d04060c3449f8fab17762e0c3e38bf08407027423f85c9018e02fc0628203052e3eac5c14203813a190c29985110f82001c23f80bf00b6017c02e80c500060ccc7d58c0517e2318460083c709da101c3ec88390022080a199c09d08fe02fc0628fab1775027632185330a221f04003847f017e0ccc49f809d0e061f945fb47038dee198c38191430a5605fc3b847e58bc630146068c610e82292a381cb6b227614aa04ec333127e027438190748f831bf438487c10a251c0e0a688448c8711fc2e480d101a602fc062870b0dee300c61e8fab0396053440445118a22172406980bf1806055423f87028a23031423f922f087211fc2e480d1017e03145f986db099511fe2e480d1018e034c05f800307b219bc33185e308fe190c28885d3000e17145dd8b8317e630046038c090a660a5c277846918c2120c555451181a602fc28846438a221bf438485c50c4e145a288c5d5180511fe2e480d3017e1bf4384847f0a26144431385cf180511fe2e480d1018e02fc001864308fe20cc41a87e51776173407487ab1799) (q (ReplayFast.packedGroup 6 0x268600c8fc48063006401840818032020205cc135017126662308ca89323270c4d989650d56275a22ac09b08a9262e00c9191122522963ab95a6812f094c3ad9489056e0abc04980970da22294385935e930b3e6c9b046f98e121bfc38286f92b8925fe0e98279238e4fcc34793fe92ef006421c907290e30684438435b8d160d6a4b7c2dd20c525a60a6907482c300e40b049518cf63caa4a1c573234d210e39395e687a719ac1e9449f8d5a127a355c6ab108524fe2c2904c857b1c5415e492f81823eca201c417080517fe06085fe92470dd4822436b885e0daa10cc219275515062cd854088971794225491f8182557248bc0c122a5244e06091309223030492b490d818249ba181c0c106050c260608308860b030418240578092015a481c59b1f39240606092b091fb030487b48fb871644da058c68f016109ae38a826a91df1ceca3648d581822352474c0c11f6121fe33295a88bf71a3c2fd483f8d0249f238ec71d297920ce38a9442857b1c84a1e40a38e2a516a007c03b26dd001623093e50f72028c002800f0579168e19390f0811f039ca5b846f05a2023c809433186720cc4080946a88cf064c67a439d8e72547a16cc89b10fe497a141c9730ac22672039c0731349081e02a804f00a233842458db680e701cc103894680e701cc141844d279e05b48a0815b073a0b621a3c19f036236e216cc99d130623cc1a38932840f25ec4a9857b0d5a01cc3a7805500a6008c027806b08ae128422183ef05b220cc82f8d691abe34c45cb8d5b107e21042d18467078e105c44c88db09c6073c8bb905d080e490c1034833894201444198835038a36e2419c4a105b2159422b857b0d5a019c0328199036240c446d88dd10821e94af985c30a3213b44ce883311d211a40e58e869067019400e8833016d23a60338065039632da419c05500a244f44b586f30df2144a16cc04f00a20b622dfccb91d361184744439d8506008c035844d0d3a47121a3c39b068d0b666fd8d6700ce019402a85be80e723bc1ce868912f6159422b82d900ce019402a804f00a201cc2508dfb1ace16fe0e58e9280e724ac2df88eb06e601cc3b545bf804652fa1cec95312f615ec16c88ef0506019c03288e90bc2135c2e9839d128e3e340ad91410b7d0e761ce839b122516fe499857b1f9623ca16cc97b050623ec2df89410af60b643fdc06700ca20ca2dfc2dd12f623bc2f0828300aa01442b286890ff615fc47e85a312aa3d54701872b09da16fa47ec0c10ba6134c48a871f073a45fc38989628ff723bc4bd8565050615ec3fd82d98b46135c16c48ef8506550447748fb850611340b693ce91df25eca0389650af61784141893d07362594033806500aa013c0e581c5104e39e42d185d3074d23a62d188338ff620cc471c1cb104d22e61bd92d4894b04fc09e8746892f110c25280bb092d22de65284651bdd0a0e2d089a5050625ea438c05500a20664422cdf9091637f241cc19f033633da41ac06700ca072a419c04f00a220ca141c06700ca072c1418953009e01443fd8827106716e46b481991bf9209e02a804f1d3a348c2458e94901316d474e47fb80aa013c7e0435b84860dcc1ad876688d70734235430781820c1a284c0dd1f550c7e0a49353063e048c0948509248d0d2601a83488fcb0f1c9bf45df82a2177a3f1c0191f3e1b6431f47d98afe07147c488368f9f1c4c58647c78cf61c9428d927e8f831a9c42588410946443a383c3a512dd0b9e00c870705ce40fa3d5c42107bd197625584a314c117fe1bd8f8e8a23006425e911c89ff398c689848b1cc10e8600c805121450dae27f92cb005a103a199c029089e57549758482857b00ec230841f21fd082e0cf81b11b59078e222855f20c9027604e8d5b1aba12246ac4073918a01c67cc8f73203501be1c982bf21064aca036c6a50d81010e2b9876f2bc101063529008806701243fd4019803226443d5803313220104465883b03c60e82020c5110f821a2c4c887130ece0db419940338f82006428889910e261c84037806d00e201cc88d88cb118a20ec7b980330416226c82e80410c3e078c3a240418082010c90f89d313961a3c2ff4033803214444c887c10e26446c46887a7119620ec40283750d161c84019836b0f8e0d041c994172302197481283bf085204fc11482bd0c6a0b54413804900c51f1e0208043123e248c347923c86d7006428889910f821c4c88d88c51ee61a94959877706d624423e0c9910a220064020804311de42e44c58ad10c3e18bc96e897e8a232664288801913221eae48b839906d624ba1d0c71500321c843a290ed0c3e0e82381c04921c10dae16e836a8cbb0e4c1a083bc8c87099c757460da0ca197430646258d123ce2308c1ad034a36fa301cd23035233822e4c2d307220dc4389919288fb38348df8db2807f15e494e403d838a0e3473c401b84a622da00cc9a10c2200fc0ad8991125e0064a628917003625dc48b8951132201bc036807100e60d041a7803d13321e2c2e4898b099625fc32384a70c5e3c2201ec9910eba1c4ca948799217223ba00dc2d30f1a1e3c4cc898b0e260e2c1b89604803325444c8806f00da00f402180730032165c2cd85510a7625dc4b4934d0a3611f44a184a11eb2334c2348f448033006c00c816e8a831cd48f4403f8c2200fa1d0d21f1309) (ReplayFast.packedGroup 6 0x340e026804b008e34ba65bcdc108ca340a4c2c5d1130931ae6358cb69a7b066c0cc8d4e984b01346124c6f98de35cc0998d7e9a1f48845a34d0389de4dea635c0d518d532de63580d901a232da67ec0292975336666c8191032e381266ccda9033a38da625c6111896336435e8cc098fb31f46294cd79a4a37040d88e82979735cc6c081b119ad11f65e5847c98b3319462c8199034237f2632cc651a39041e08389c299b3305c6874cc1998206440cb8dfc99ab36b435e8dc098cf319c6554cd39a0606646ce4ca98342337a652cca91dea0ee47644c679d1a39ac6338ca497b7394c5ed8e62868f33c41a38de4998338c40ce8da0978f48dc35c94c521cd2e6e6608b9a88fb11f45e38cfb0362365a655ccab1b092fbe61c8bee999b36640cb8dd4998b0d8455d816e99830eec6a24c57826e315a63ecc7d18b606846ea4bd78d7a2f5a61cc0d918712f5e5eb84191d2d32e61318a0c995735f435e8d8a98cf12745eb86bd18cd32a61db83bb1da91fe63fc83b71db500e601c85ed08464ba2652ce8d006636e264dc053045e020264cc49d1d1a109c20c91091d2d322ea538ce698fb339462d819b0f0e34ea63ac4ab094e250204cc09902dd31ce01b930a98e3368c0cd8e2898df04e409b812f1b5d312e6258787173531b60e690b697972f1c5e5819f0336337a635cc6b019e035c6624c6b995e034c7294c5198a234440638cae98c7318c68e4c699d920ec476e4c679ca6396c6d68427006531966dc81b31d39318e1a38e7a98b706640ce8d3e98b333c40ce8d68982352846088cd5033a336a62bc13d026235d206dc04f01b602025cdc61117352fbe8f091df1a792f665f78bd919a9314e6888dad03663962628c0cf0192326a625cbc7173531260e381c901011bd633e87130de9310e2b088c697ff04dc5ff4c3b84aa435c1584c398196347261ac6451ef60202618c1991b4130b63ab81250f02491a614c7391f51309e06a80d91d3d30960238cee9843032c0688c988173012405c4c17834206647024c11834206646bd4c05833232aa5ffc13b025e36ea5fcc131027e35e25f7c199033e35da5f3c19b19f12f8e0cc819f1bd92f862f386630e164fcc1834bdb876a39ba093c0fd024d2f660cd8cd8813302641584bd79b1600cc6e041218aea048243ec087078e21f25eac7870f292f467348e59076a39d25e7cbcf17a208a410d8ebc97a32f3c75c821f1da12f3e10e822b044e3aea576c08510f90cde19b80b685c70b8c5764b598e562d621a1c51b127d0c5e1a18317026a1d1a40bc445102d2f2e6cd8e0d033234025e3cbc7035606540d38ce0978f11f40c9819119d5184630186110322065c67b4603978e18443014bc799f6365c0d98e18978b33942458dd0914304e49b24005883e001224ac341092901be1a0806e86e70dcc121868b11420d525e0c163206a3e648ad8f76977b03042f1873b24d92ee62f0869b0ced0b9e38582e684ef08d413b82d0975f00dc9864bad81ba521c2054ba981ce10cc9c544c781da1b6421d84c6974f491c955452789da03c42934ba5818245125d1d07b077e04c409f84f08c23064c3084b9b99fa38240cc8d9883af075c10a4b99822a385c0c881991a152a0e7438469196d280e2508a0293fb12ac4fe432f80a2014c1974a5789a2281a529cccd0c87190c1318269198d190e3218cc093fb128c4fe4a4d8bda283232ec65d14ae2a0a32ec65d14a6129c5264b978e5a0c525c9c0f301e2366a5c7cda7033234325c6cf291e7e17b475b4b8b854a432c33b4b8781820b741bd93d08ebf193c370875f0a852e1616f81f69707546c7f64b8181820dec8284b7f872a1d9244ac4511129231e2e088c70ed51396392888d1076465430484e50e852df638a882f107617c43a281db06760c0a22dd49b11b50ade3528243057e0e3c1b7877704da47e444f845a81271adc129839f042646dca448093056d2dd603e915496e30f441f84b6f847608dc1424a3387263dd48cd48b18e4215cc3ba45f3888a1a9485f85f311b521f69c4846124691fd602981d315751d962b986490ef21dec43391aa8dd30b6c1814657846a0c0a324c6570ae623748da86490ef61ab457846498ae623748da88cf0ac2192232bc57311ba46d440a876510fa40c43fa877b0cae1de437488b08ecb23742b99031236a20541b6913f06fe299a1abc6ef06ad192681887790ef61b7c324876515e11fd6533949114651df6354877c84db090c35282bf0fea09b25b6c113060d2dae04880b696d310ec2664b6786ee512c12682dd23161a6c0fa94b496cb183c7d44b638ea258625b0c0b529a244725afc6a9217d2d7607384c696b710cc26346978d2e17624c5c37913152d662c88119205216447d04019803241c25abc01927ad2d4e00c919096a300648af4b4980324152432c01910c924c600c8930912b006444a4a1b8032286a58fc01924590fa600c83e884af006412b4af98032515a577c01929f92bb600c953895d70064ade4ae1803255da56fc0192ad92b1600c94fa8813006420444bd803212f21e7c019079d2aee00c9458955f0064a234aab80324252530c0192579296e00c93e094a300648404a4b80324f62523c0191f3d288600c925493ff00648e949db803243424e9c019201d274600c90d29397006480649c5803240424e1c0192009)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41d2432c90310c9006602780188e3318147df436186c2274a2f7c7190bdd240639189008693033c1a4460d8aea183202cc0d300b121be3ac8aee8ff31d64570478581822b123a5c6a115bd1d26ab38dca8417373c1058ce50336344235ac19d034233d2355ccd717c62f9a1c3c38723d90a0e141897a8c032c647d38b1c8bef10bc20645f59bf238143038dc88b7f56fc577455d9af23b3c78183b31cd111c6558847089c32bcc27085870b062b4a270cadd0b1a2cfa205cff71ff601b2163c2c70b7d0abe3308667055d0b1e2058a8281af0b1c06b80d51dd10b1e72c80d91d390b1616382c50101032606b80c91ad112061318267195911ee92786c288eb19ec3408a0c88e32ae455a4435886a3d2a233c47516b5075e0eb94d288cb19f45a1879c88ab115462943af875e314222acc5b293e375221ac48f1acd102e232845f19690f562a7947e87a74df423e43af81aa30821afc6612bdd0a06140835f032630c21afcd07032233c2093c1271b42341c0d88e26824f0d7c0938cf086bf06ac0d28de4867f035c9d4845f10de15aa178ca9b152a2a643558aa08583383c6698193032233b2150cd8d030d0a066dc8d1d034a384a094cccd1732119c70b4127834e353a080c19b033e33a204cc1991a9102366de81b11a4100de34e8480805b00b435d939d0a62169c2e885d51dce35fc6c582d1006e054404092c3220a10f49be808d02f205dc8668c7d295a319435e8c6e811b4df435d82d1024e4df435d82d10eae062c6258ca5218e030c87594c50d7215640148025050213843c080c105e21c3a01bc5311afe3b9c6c580370296020421a85d1005a049409480250202023405b82751219023601b93630a6217540c340379b160a8486685311afe1aec01b843d0c8e00b46c582a1273a0b446c28099011a1a6439986b5101a3b9c3ab902b19824e0430e80c11ae9026691b8d7f087a20349c88ee70baa17440c7835f198203049c087330d6a187491b818f06be31ac62b87571a8a31f46ba82270bea0eec61294a11d0a31ca01bc2a1273a00dc8c79105246e102ca2a83a319f900de150802d0a62362c35d8d7f05a23b9c2ea85d1273a30b404c808d02f600dc0ab80c1010243e497f8c7d18b2309ca5682c117ad00de1508099005a14c46c5808d0d7635fc16885d50ba24e740bd8757178e1e146458036813330b42988d8b1afe3b9c2ea85d10b4e4e740c7809902ae0bcc0608081086a180497f8c6f03af305c6cb8cf8813314c42ea802d1b161aec6bf82d105423b9c9ce80990f022f1a04cc18f0eae2f1c3c2835f298a03040eb8098854314c42ea939d0d76061c8ff802d1b1635fc16882a127222e6c30142a18a6217549ce86bb23fe00b46c58d7f05a21744625409981320ac41288aba806f43ac5f78c6708e24424150803681330ac404c86710205023604680b684f7431c2ae41d79f52075c18342758cc619bc23d4273875e393a07dc305170a0c02016c0fb016a00b2083c70b0e12041a0f6ca5b060900b601681510a6e441421e80fb02ee14c42e385d51afe0e048b992ff188a47fc3a481ed23aa33620f6c1770a62171c2ea8cd4827303e4ae84127a3fe312a016c5310b8e175435d8d7f1dce03ec1c08757005a10f46c2919d101a1ccc35a92370d36062419f824917720f4c143402d8a62171c6e081270f0214c406085c70baa3b9c1c087570272178c8c79381005200b401783d50e1e33140c441398a6203ec09391ff02720304aad85d50d7626141c092ff03da4ffc18041eda22e2f6c3fc874b23be319a093c13901f607b48ff812683db14c42e392d91af9049e35c83810a6217542e392371ece06240938da8827303ec3ab86bb04f61e1413985310baa0e0407d85e10eae1e140c485c71dce04e40f68275126240ec6608454827314c42ea83810312171c09c427b8a62171c07d86b904f50cfe04687570bee09d40f68103139633143874273a7fe09cc96e8d99177104e634d92dd050e53541268cc0806f2f3c62b8cab17de04e464c8037067d09ee3ab87890de609ec9664da9a5fe322c66b4cd5a6fa36a2622d37d1b1909eeaad8d99240103ee1c085310d723b9c2ea85d10b4e4e7466a8151258614dc21e91051b5e03ec9b1917325fe31bc6e087f9207609ec14d8c8a84f71d5c3c48c4524ca07ac13d8abb28353706a628d7c9b5f17540c54cd5870214c42ea818e867f32ac66a8049067d36a664586029b3b0e3432e43d3852a0f4a612c0491849366621a948e9b2f06746b84d7f80fe35fa6c6d1ff08f9362e03c80750a6d361621e86451aff01ec29b4d7d82ae52349cc4ccd97323692660d45519f9049e0a581269897312c3014ca59982336435e8ccd033a064470f4bdb994a2f6a6bdc2ff05113496139827f0ced1fe63fc8efb07723b4265ec581214d32de486949c98df3aac65e8e9f1d5232dc74b4ab18c5e18a45584c5798ae31ba616c42f08210fbe21a83ee8e97052c61647499c3634940d68eaa8dbf1d2436f874a9af335e41d783bb1d0135e677183b11cb135d635b860f041e2aec9ea4d5ba6f24ddc0b74d038d720ac2140c027012a4b8213ac28104e931a6aac86c28f874a8463483bb07663bf209ccd0319563a7c7318e8f1a3a34bc5f78e47006e04e420e86070f8535660c3827d031134be74e8d1d091e3a3a191c1370645) (ReplayFast.packedGroup 6 0x35fe001803b191a2e840238fde88d7317c6208c4f185e30745da8be904c611aa6becc5f189e0ed46204c138e1617842f38bfda38e23a25efc6710bc2198c1448c1314192e465fe8b9103262f7a65cc6710cc60a1c00183d90bc2317c6208c93183a431465c44178006105c20f8c76975704dc09e8baa972b2e5414b8a009867087410d8c3298f3324c2db8c8c97e7000c1ec86630bce08dc9f940d9817e300c06c8bf28013000c026800918f631dc9ed8c78972b01340238b949af317842f383810e7d35d6001841f084232025d9cbb3266916ce6478c830b66301a607c23906052fde33486632bf92efe110821b181d1336035806509991f2e3e58b18977701ac034880c82672efc5fb813317752efe098813d177d140e39e8c7d0a063f5a6b9c7371fad2d1e5a38a769ac304f46b04d6f864a0e9a6b3c7591f85358609981411b75101679e8f350e823c02160c419080a4454259428182520b0422f82809aaf355c5f18e829a9f1cf419a4d2f9f921032682c72124f21d1a526cf271d6a3c645298a4c93a7274c68249ff97b629924bac50f00aa27fa27ec97512f2353a27ac4fd09e910d621a8489091a358256fcadf1a5d354e0708fba9a0b2ffc68281351ae512be25784251aa535667898ef30e823c5a6a9c41f084e3d225a0c3930e5a2d049474c39996230e47274d518496276a6a7c4251fbd31a679184ed1bc52d3e77b8b4f1e25170615f868118d21702378c70d099e1004397884d111a1bc244bc2430ea6225a6a6c4e909de377a398c401119a1cc44654d21924627c219ec33d2111347e5868399146d0f762c383dc9a3b43eca824d1ba4ee1b0c04f84412c1d34563c88b3487bb11241ee4c6584a23192689c2db060d139e1c584e69a230524924477b8e2629d23b7c21b03fd139e38984e687bb1dbc1ee877a968f2cdc1cc8a428c973e547f791bc89cf0b4c273881289d73c7478d84eb1bb9139e325906909ce200c4214731911e2134378c7310de108be1178b468f8319fc3e04d07a1821d9c3458a0c97a318a437a477b871e4b9c3bd4b6996d22f42635c44d26952da65b48ef907763b62633cc670b5231aa682c9d317fe361a450c227019622825bac0c118fa57121eacb7524b1041608283d4957b2b2428d8abc879b0f349b34ce999b21594672cb010a362cda66ccca5153133567708f15076a3c025c7ca750a3629a20d3c1a71aa637a40d28e2a834f2e3c68581a719e9334e527856514ed31c66388e151cfa069c6dd4ccd922e33f40f64cc7998e33346f381a51aa133360d381ab19e533166628cad034e33da60ccc191a25327664e8e7d193a38540d58d1e998f342471481b11b4533160d58cac996b199433586dc81d703ac7d54cad9aaa38b40d28dea995332a44ce4c6b98d63bba655c2db060932a62b2894698df56847328e7d07763b7a0decc6f03792da61dc83b71d9d1b6648c811912d503b607686d916d119b6333866d0db903d67038e3d01ea36aa652c51b1549306670581ab1cbd09ce60c8e6d04e639725b5c0e51a4a2daa638d16b18e1327664e8e290326354264ec195033e3422602ccbb180a32725adcd551bd6066474049fd8c5e23f2046cb5b011a55d24f9c9f313fa287a64cc7132861322eafd8b0c98d73bb42db8e5898cf3bbc77585b11cad31167248e90886710cc9b8483798d6311222dc45b106d31666338c590b6a16dc73d4c7d818249b2637c19b033e33ca635cc6b0b6216a473f4c6b9e6a16b473e486f8d6621ba633cc591e5e16e473e4c65841e0ac262dc71518a1316679a8f310b7639fa62bc7132341314e33382b098a31c84928874498971c543a24bef979e425a404c691174916ae2d5880897d72fac5f74c459d023cdc2db8f3a9873099471d4c31876e0eb499c8746900319f43528800985b28541b78a76984f1a2c4004c219f0a1e8c1b94bef9e4239cc2d88f249013202461085b10b663d62404cea11d4e16bc74d45ab8b5620225f5cbef17d508d611a93f2984b092c0184c219eba16ec7b14c1998320eac1d48e4c983352641da8e50901330644048ea28b5716a42d685ab1d3130662db85b91eb5305e80c8f7e90c3112443095de97f3219c2a54bef8b5216b47384beb9cea16dc7914be79a4606c46df4b998d922e625edc399166900e60018039001e30625cfcbeb1812064c5cf4a33868228ca5b9c00308d2117c5b94bd7961a157c5524bcf80060f6405a880a9773380ca928e34973711bc5ccc6cf0ced0cde0738336971f06ac0d88da4970b10f421c86dc96b72d6c0cd81991aa52d6e6f4819f19e92d0e06a80cf198d082615686b3041e08248734b3f8006108c20b8c7e963f1aa48854af385960b340404aef8d12159425088c68ed728dc0498b088ebf1dac3af876895bb0e045044821a0321da446290351ee620820f2c5ed03c9037e06f90c726bd24b6496819f15b924b64968e2c95c33564a714adf891a122468d4add832a3432569c291053a19da35ad4a90d6a380c0cc8d6e958b06b468b4ab99572346c6db81a51c212ae655c8d050332367a55cc193032233ba301c6110c062e3c0ce8ca88fb32d4484b4333872a1f62002c0d3000902be057833286631c3419840598832016255ac381163d2ac66a68d148c23056c30842b78cfe0ada3f2c4170fc92a0e06a8c3893a704dc5fc4985828e)) (q (ReplayFast.packedGroup 6 0x2c2e3807b2602178c2f0863d00060f6498b8275181a321c05f85e30bca17dc001845f0bc6178431e801280f7171c00183d904ea178c2f086f70f2218f433187711906323c649801908c22ddc1c38b9d091a4ca42f085e315ca2ba43148ae68017000c1ec827500121e3403b85e30bc21e4431e875d0b4e17642b68d87260230346468c87027e117c5528945067e2a8c54f8715068a22f2004c00b0ba20022005c0090bc617942fb800a8033178c2f0847115662f0c55b4013800617842f1801908e231fc64a83c726ea54b41ef400b8cde19a403d87090aaa004c005800300121bf42f086630bc6179c06c93010f1e1b7403b80e916e6117c07291c7190a306c2f681330a5e14b428b8c9b002a30ac5f2853f169504ce5678b0681d3004c03d800b00060f6413a816101b3000c1ec8275190e31fc64a845f09122a5203dc5c70011006600185e10bc6117c00c8ab3156e21245e18829247631fa009c00b00060f6413a80090b4e00ec33787090bc2178c883863d087a036435d878f26da20342e38077042e08cc2aa8013180630245f8841f08be0064025884910461ebc099864118020f1c24493850b062a5a009d11f001210f440682330472085c03d85e30bc218f4883878f00ee171c9b6800b1402105c38486fd0a6e145c88b800307b209d437e87090ce2178433185e30026060c5b9828913162a945538a9f1542293c3918713285e2c7a009c0d9000600ec5d58a9300c64d941918819002628741ef801516e5002e0048c07017e002c2e38c8f01d219040ce8bcc81d3323c0018c83083e169c63d83c7091203a435d878f096601dc42488230b224e12074cc830912324c2d385e10bc64bfc00183c70bc22cc4160862315cd002e2f085e3220e10f4620936d0776313a004c2f10f1e002c00485cb040212ec3138ad700ee07f46c6930926fa03a20fec66f0e1215540018d8d26120584074846903fa00548058b7883fb061c8ff8591173d002600582f10f1e01dc00183d904ea176400481fd00fa10c414584e107ee15b400183d904ea10fc0b08b7308be05dc5f2843703222f2221fc00307b209d42f085e3190e117c5528aa7153e2a8439087130d061aa48e883ad255d0a2e33186690bb207f421886dd00f2000c1ec8275087e12bc14584e1981a300c22f8160895f178c2f28506887f4334570428b80060f6413a803902c2117c8ec41618bc2178c5aa403997a606645d0400980060f642d382f10d761e3c00585d90072002421f86630cd21b74145814515e5006622f84b4801335d400185e10bc64c9406c84e101b2187c6ba807702c204fc145937d09c6002400c4161987e0ee41dd8c5d05ea313201cc00307b209d400585e10bc612bc01c8c0d1806117c5aa403980060f6425786630cd20bc436e800b04ea2d442ec856d0f1e01dc2d380bf0516058427183950072056c5ab80fd002a56b45b9836d154e203c5274039972a2ecc6ba800307b209d401d8189030e2b848868b91052a148c6bf8fdf0072117c64044af9aea002c17886bb0b4e000c2f085e3264a036425784e19802300c3f2845f0f6a211c25a44af8bc6178499280d90c3e002c5d9800307b209d417885d91aea1e3c03b85a702c2138c0048019190230fc1ca845f07722a9c1fdca9f07f62a8200cc003007614947ef8853072a20c400c83c727b6101c61e821b116505865a885a48033000c1ec82750bc631dc8e8845f1541002e178878f00ee1aec001803b07b219bc3848c07191202fc210813f0016172c10086db0aaa323c649862715ae31042708ad518f60ee497183b3045246f40268c5f0f5a231417987ed1ee6431481186348017301c00182f107b219a433182750bb200640fe807900fa10c436e816100162f3421bc0f9277d05866038609219a2e740cc8bcd01fa4efa00cc5d9180e322409f800308420bc43c783d90cd2198c00c828b028a058436e843f15e5058605f85e10bc64c9462083bb189e0bd417c843718be3074617826302c10a2e5a886fd0e12144c2d24019800631ec1e38c8307b209d4644842105e21aec2d386690cc62ed414586dd095e182400c8015173a2bb45bb4609980e2fa4570819317390a2e6448003176a31ec0268c83180e04fc210803b0bc2178c9928c41095e182400c801505162e747658d79177e3da2304cbb5180e02fc0c48be91af20c8c1108c1c895f32240018421179a1ec407890a085e312bc31384af0b96361c178800307b2182442e8111138518262f185e10c7a4c046c644af9b0e178c2f0863d00060f6413a84af07ee4c046068c8708be2a9c54f8aa115462a9438986830e461a8c304888b111a1e8c4518767077211e2257c0031b0e178c2f0863d0b4e4c046068c8d190e31fc257813f08be0f1c271882a895f000c1ec931704ea178c6068c8718fe02fc22f83c715422a641ef84010f6a211c25742f18bc6178431e85a700062ecc6c39301191a0bc42e58c950c4e31fc6c683c709d2115c4154d8d992a19bc3848555191a1bf42868c7f09d22a6457a856316010bc62f185e10c7a361c980800307b209d42ec8c8708be2a9c5528aa316a22b4403b859905e1002e0c8819917d2002c5ce4d878bc6178431e9301192536163858d8493df47fc83e428b8e160c1433886630516361c5f989ee9b0f1c2c2f085e70e7e0c226c2cbf30609) (ReplayFast.packedGroup 6 0x18a009c003191a2edc5f68c7f02764d72007c0010012000c1ec866f0cc6003c009918309060f52009c0010f31003e0028b510002000c1ec82752256425a005cb51000a0004004800307b20182003c663284200145a880010012000c1ec870b0bc2179c84b8bef10161cfc474400580020014003800902aa19a4331853b20ea2e12003d25d192613e4004815500060f642f0853b087209d46418019265212ac2508ae6800b002400183d9000a09d4405817d02e606040078006800b2d440008009000a324c005817f02fa25a401d82f91af9002e0008b51000a324c0018c8908422ed46c3816100162ddc2308c830db631041f980d100662f34004814700024962005cd8700020024334866302e6060400586dd197236140568107028e4962002cc890012000c2f086630bc61bdc31e86bb000a05fc0b8817d0ee22fa45bb80870072320c23080d327121ee43df88290ffe004a01cc53321ea35f2002c61f1912000c2f086630bc62ed409d803916ee08049928c83188211840028a9f044250848528aa6807300240c085e30bc24c946be92951f560022009c0030842178454e8a9f154a2a6c55387ab096216bc38a868307924aa2007c53321ea41ac623823908d5001e649800307b2202c13a84571912002433786630bc617945da8d87027634bc63d86db001e080c0459392800300242ea8001000e004c026800901720582009c61f00121c2c2f085e726022ff49304007800201345a88009000600e40038b7b08d244ac0098088800f00040018039191a108402685a70012460c0be8bb70112042422f84e3190e001c2e68d8c807300040268b51001217842f1863d0f2200e405f80d9002705fc0b88b530025036600085e30bc218f43c88039011202fe00480b98bae2dca044c04d0dfa1c2438585e10bc62a8454f8aa5154e1c8c38a88d513160cec527883d0e8900e6000804d00122d442f185e10c7a1e44001870b02fa05cc0c08b530026117c01c90f5060900e6004817302fa178c2d385e51aea32045d88be526aa138c9ca8c7709d2173c6424013949e2a9c54d837102c62f72000c039009a00240008c931b0e4984005801316ed002e60980088003000c64484210b4e17842f1863d00161aec641808916ee118406984b51092211c41487b7000102262f180031912108400485a70bca05f40b98bb517d203cc85084e3272a31ec27485cf191d0136004800307b2175c13a40398baa0022009c0090006058423085d71905002e2eb800980060f642f085e30bce0024005806900a601545dd8013180e318460689c7139a46340fb913b13ae15945e7894c8027002c997800b1776014402780388017002400183d90016004c13a8439179e4c6c8b4853b25ca055c5f040138026002402680158bc2178c00a87ca809b004c005800926e645a49728c0d009a1314643404d8006117c2dc8a9c8077000c1ec90c517bd004e60380bf0016002400183d90bc2178c298937322d2138c9728c930f96004c0408a1b087231ec64185b3009a0f1cb1c8bcd026200ec13a8088807701340018c93084600ec1ec84a108c2100c5bb88310f4208a41128523188225fc60e40898006324c60380bf07b2198c2f3801901122fdc9f940898006108c01d83d9218a30741f0822521f9004e00192e51926108c01d85e30bce04b40a8815702962ed46278bcd01e208ac381830d06220854617400b8cc6508400580090bc6178400987cb00c62d443ea80778c4642345924063966e419c5a88b0c8017002c22b80090bc6178400987cb25da301c64480bf027e189c63d800f80064c0400786db04523102005c0090bc6178400987cb001600560b0855f002a2d445838623161100565a88bd68017004c0058161002a44ec00180090bc617843e592ed180e32243138c7b078e013409f80bf084600ec1ec93010db63104114806310320f8c8628bf325c5005600180090bc6178400987cb25da301c644862718f60f1c026813f017e108c01d93010db6310411480630fe220641f1801509c646cc3118406802b004c00180090bc617843e592ed180e32242d8862718f60f1c211804d017e04fc01d93010db63104114806310320f8c2f58ce5261241fc5a88c8a8027002c00480030076178433185e31926303464680bf18f2108409f8b1312f22d44582912b1636425c5f785632496004c7ef800f09c6230463f40138bc2179c10b81df03ee307a005c00307b2002c100827480170804004800325da2a74005845d00261f62005c00925da2a742f185e1000617946038c89190602fc09f84590026002c9ca84312096138c60a936d185e30cc27e40138bc62c5454e85e10c7a198c37b913b0ee21e2c505837f150a01dc4cf8a6c8017000c0048c0708c22ddc37e870900162bdc289801517d2064c8ff8b9c8017002458c8b1b0006178458983db180e322409f8c7b27f211845bb87150f62005482d907f1609002637e87090012002c03d85c5002501ee5dd805500a21fa44b5932f0f79002e00485a70dfa1c2400585c700273dc4773400b80060f6413a8bbb00aa2cfc028808900a600ec3f4896b0f62002c5b9845f0a46320463b80b91791002e02a805117761fa44b581610f7900262f085e300121e443c6863d00ee002c2e585d12602189c64a866f0e12155437e850d2015002e00487910b4e))) (q (q (ReplayFast.packedGroup 6 0x470a31ac8410f8222bc53846278aca42c446688c5119e21047b987a5226518863ac844d0d420f6ca7243d384920b244f790ae83130f4c0c445c1894e1a9c2e0460d8afe0052304c56102c615d4304460b889217da304cfa30c1a219cb2046018d4a1a0415f82430eee0dbc009889f1a3517de1b8816306ae0e3446288c90f3a20543708bf88bdf3a2c6ae81991be50d1e6318d3d068d08ae0e2857f1465089e113822b0d8117ae3c38e7a866712ac19945e78312063407181ca8bcb394469d81931c390d861b080c28407452c8e08735040504f6352838f027a402228ac0fd2295085e10b85148bc7484c9018882843b087418887028bc304fcaf440c7818e00d484d93b08a0348449d841f383e61ba227bc50109ed174e060831e89ef13dc0c145cd960e158c59245c5908a33da277c1c50131033e06780c71a4501666c98c9f1b2a016466d44e989de13a4700430b8d6e0c2a2dfcbd50f0e41422d9c6290c422a222d8ce431a5206646e2443987f218ac8e840ab887202aa2d7c0512185160e101812a8a931ac495b4099813229b42a495731639152658c858316361c4c04c8a6d28120de4aa0854929222b645058a3906ea50c22c1c09914da55545c04549813229b4a9b8a3905ba0ddcaaf8b1d0e5a25eca888b050b1651d42a48a9d1ff250522a4c2dd06ee44d4a72829d0e95026604c854906a218022a4c0991472152458b897b0eae2c642c18a0b0f32221c54e86b904920f3c58980a31176212c4a88ac08b072c6404c8a390a9249c458b413d856e04f204cc0990a921e5a04cc0990a920ce61c1879881330e945058549162e531415f836f071a077c39b82db0f320e14769863f26a641d419c8ddb1cda0a5c04c45498a922c7458c85bf15ee1c942c183710b6650243b388cb107616bc16d81df0e6e0e94a6294690b6116fe2c183710a922c742d994090ece23142d782db0e6e030418b8b052a060d5a2d9c713163116c62b68b150de22b022d7cb192812486c46887a7118a3e6446588050c1515262c18b1928120dc490d85491189160eb098b1a8a933dcc8a88ac086af3e640b1838d06ae2f0227cc7f7109613e22a2c67f29d9150e15f89f089e32a742b784d1154a1c9465287870efe40b443b8875109a405c278893f0a8a04545168fd702b6331c2848c708a7f559451642238706088a299c8b9153d088e11188b915321cac29183951fee236c42589f100822a943178a9e8a47088c4048aa28447088c2914527a8421a44551452387821e4455143c1870a0304b034223949e0e5454c872b1fee236c46b88df0fee212c7c287a70782251409e82228a430e14ac843c195321cac1ca8ff711b60d26425804104470e0c4f8413d8d4a1a041b7824300260afc89c883f077a1b0c1e08223084e04f41a443d787ae0a22275c7130e424a0a07fc12b01fe13aa286c36f0a19144e35282bf0d020e3c121877723fa227ca6485b90d8514360e294c88a1715841b890a90a85141e26885851781140e345876689fb16442c989fa89f320fc0ed85ee88e7093c612446d88e611b40cb41098212162c2c88b3c856b0ad47ff858b056913d6060944e89d72bec94d830483571a540d544e19fea134e3568abe898b512c4f844b3a5522a52258c39b0b16465c0b184450dce1482257cd1f14d5120e5278aa5115a28b2235ce2f1b4e13b4719446189d63534634445d8482065a22cc2ab068900060008d66887f0004281443d800213d221bc0011a21105e0008b6a880f00045ba44038002594a1f9c0011a490f8e0008b9887bf000463e43db80022b4a1eac00117350cde0008336879300049c14387800232da1b0c00118750d160008b8a867f00045d3431f80020c7a047c001011d0cc6000963c86470004452431d8002174a18bc00109a50c5600093d485fb00047e942fb8002560a178c00127c50b06000957a85170004a1a42898002244a048c0010121040e000810284eb000417d426d80020c72119c00105f908960009012842f000428542038002491a100c001246107f6000922683bf000448641b980020d820d5c0011f8d065e00086768307000438741618d161a244fb415585b6353a0a5c54914f1051e3898b3882770dc45c14133a2da505c00383150852087c7ef412d8d66518a084cb4d0b0a2d12083d1bd235e2a92079c69504920b246bd90ae81d30e4442140e5861a046429a8dbe81bf347404bc723012d036600080de817f0e440dc40b9947e2f6c53940978d465702044cd4503ae1d04043c087295e06840ce8cf2810f453c751407ba43e29c203bc34113c5018e0318077035e068c0db8cfa80ef018c4968e190356348a031c06300ee2b147064077832e06846804063925a3a02030c56d15bd013628c8c668077056c66240398ac2305a00cc78d1a2900561b895aa80270dbc136400f8dfe0cc2005c6b718c9002696785be800f1c9c18b40058d66025a001c41b0a4d0006000806b00ce001429d8002800b00242ea800380f60006004800307b219bc33186f7000200140058155000e003c0098771230605d4241937322d214ec00a8a1b169210546438b7b18fe21f45f640138012002c0aa800126562d44002800100060f6413a90968017198ca10800b000e00145a880010012000c1ec866f0bc2198c2f185e5212e1f5422b880b02e634bc00987cb00ee) (ReplayFast.packedGroup 6 0x254c02c803900c21dcc04e853d018e138c2d240c7932a1c4c01c805900c215b482e88d70f46014c0288923018e0cec1a0896b02aa2462063d05d11b220ec35490ed18a2187c4c1917311e502762e7898d013a031c2ca896a818f031c2b6905d11ae1e8c033806500d201ac49188f7043a24dc24892631371087646b87a3124623dc1be8b6705ba24044dd40c7938216544d8409d880225cc2b686f10d81018601c805900c202744d286050f1a165c2cc89dd13b218a44c8409d80b200e403085cf0b8e15b404e87870f06165c2cc899500d218140358645131a1c4c3518629018e015402780511d4a335c5f18cf909da3592063c9a712aa4a9c22485f711ea24d4126933c813b1d743c980618f1e269202cc03900b201843c789a50f2215b402a805312ba1b74aeb861f12c6259448a87132336472ca0b406180b225747bd8967007201844b1801f003a0084011895f013a221c4b2409d8ada226c46d884b12ca250433f809d0c5e501c4ad409d80a6013c036804105723ee447540619ef640f202cc059130e00e42b6805500a63dec030809d0c3e031c3c886dd0d5e18dc30e8701043a1c7c4d287130d5a3e5462888d911ae0d043d1892121821a0c1b68b7c843b278449489cf0d5a0d0462d40c7813a3dec034806b0f26501c323409d80aa014ca0040619ef6015402989df0d5a01844ee8791013a18643309420813b2cc4034806b0c3e191ca0788b9120a24ec3bb889f008101867bd875d0f261b743578927073a04644d84059807215b402a805300b21e3c4c386dd2bae1abc30f861d0e3e2694356877511b220ec4ca89190682505c3718b4080b3263402c805500a601a40358793130e018489e940f0de6191c30d406180ca0154027805100d223cc16882bf178a374a02ccf7b130d00e601c8f7b130e013c02a803900b2254c033806500d21e3c0358c3500a6011404e80610b721af46b18ec11e9a087c10e8f51026a06640d288271c5e05cc21a80c719a108760278055007201644a9806700ca01a43c7806b186a01842dc86bd1ac617544388e9480c3019c0328069007201643c7806b186a254c04e81b312a6163c0278055007201644a9806700ca01a43c7806b186a08742448d65013a0fb42d785d5033a01821f6c9af0c5226c210ec05500a6013c2d68d310c0e357a04ec05500a6013c02885f5013a123c2448cf0813b015402780511bea12346774059807201640278051013a25944ac88350c060874495816d12ae158435a421d80a2013c301895900ce007c00e806b06a205bc48189550af2531448a811901ca37f42dd8539010d027601c809d043a15f43fd421d80aa013c02889b7120626a42c785c50232531448e409d8b120154027809d26623d4204ec09d00aa014428c850f12d5027604c8055009e4cc47a8851b132900e602c8953013a267410e83ed134a00e404c43ed843a019c03583ed08e226d21f6c21d12a60fb423089a887db15dc10ec059013a26744a9844900aa014c027805107da25ac2d785190baa269447089950b0e1c4c3908f950b8a209c46c88d7019204c40c8883b202e1d1c3a1854b0c3e13549fb83b1130e10e435e821d1d810fb604e895300aa013c02885810b8a26942c3844900aa013c028900309a2235c80b854b0c2206942ea93cc813b016404e899c86b710044eb409d80ce0154028806b013a16bc4d2897309ae14ec4ca85172a121cf44998399123102764a980550046013c028806b134a25cc4b590030b1a10d446b85c50db23e143d1835b07da251c04e844308be41dc7b5898686b7450432688f302b605b41ad89328de3056c0b68015126515de033806b08e314ec2d7405980b211c42bb80738f1601ca35ec053009e181c69b848b1d8516e602a804f1eae35c42458f608aef0154033806500a201a4035857712ce25644b08f7b186a25744b186290b724cc428789550a3613a47a945b980aa25847bd895d00d201ac0298719110e31d22bbc79701321af47bd806700ca01a403580990aee0154029804f13aa1c6421a85b911c51af62bb806900d63dec02a8053094e1c644c3457780ce0194034806b186a15dc2b886bd0dee1bc44d8890313811bde4d78903137d1bc625386290b591af67bd89ad120626f22d6c055009e3d3c2478d6a88e301644a9809908c30154028806700d614ec287804f0af63d444ca851b12d50166033806500d201ac3c8878d00b2175429b8fe3227a0b444d284610b2611c44c682bf11e511c602a804f0b5a3b92230c06500d20b44027805112c223ac15f845480b3169c02a80510bb2143c02c842b12ce163c4da405980aa0144287804f00b226bc4da895513620e542e28461249a35a44d581a525aa05d471844618946221c54c4059931a01644b38963072a0e1402a805125aa1184419895a80b3019402a8053008a013c028806900d610d47a885c5026a13b46b18ec11e9a128c02c92d50c8e3d5c35e821f1dca031c1688cd1280202d4238405980aa3d340278d63026a06040bf805919a203c428046dd80aa014c35794048d8301540278051157119de3568c268a17112437186ef0ae2142a21ac4351f8119c668c81a1033a33b22d6cd3f09163ba2073c0e7016d01360268eeb1dda16b472a466fa99a451a334cc4b06762352331c0c114b6060a127c6a1032e093c6a846418afe)) (q (ReplayFast.packedGroup 6 0xe6e2388b0e80e32c3c04c839b0afe118c0388461118a2c1c7c188d71f0a0dcc504809d08e3425c8d78a9a88c70dc4587446180e23d7a21ac34112f910ae351837117a10ffe5a18e5901a232ea0fec05103f90fe629885aa87db133c7da4005800a198a127c005049d0fa60028472879f001466643c3800a21ba162c005058900260028008873b0014a4141ed800a07b21adc00518910cbe002851085cf001417342e3800a25da168c0050fc50b0e00284b6855b00145a44283800a24c212bc005112908760028ab4843300141f44207800a524a0fdc00504ad073e002887e8373001457c4199800a0b8a0aac00515d502c600280b0826b00143fc411b800a1d2a087c0050f0903de00284bc81eb00141e740c7800a2aea05ec005155d02ae0028aaa813b00145304089800a296a040c00514a101ce0028a4a80d700145234069800a25ba033c00514410196002905280c300144ed4059800a06e202ac00513a1014e00289ca80a300144e24031800a00c2027c005010101162ce800506f225ba01ec3ab009900e60d88da68047067468b401d8d62065a00bc6a508f5001600e80050b96005c02780510072180a010c69d0c01007602290470039005e01e80170042008c022c0450009008e499816d0505008600b80050042008c022c88728421b3c2664023802e026400e815b007a005c306838f139224241b791390a263fa44ec88df2046275c36e89dd073224a2010c0210702007400b815b000a019c0278051002a0dc42b692591561008600b803d0706272400e8773000a008c0358ca90506514c1f891730daa1e5a00bc0170f22031a00bc053007a001400b802100aa26ca010c005008a008425d896b003a001424e85af0a3226544a9898d0e421c4c35685870cfa28146189274808b001402280558ba216ba022c15b003a269c0b6842b0089005e00b816d09c6014c0ad801d0ee60ad44a9801d2006236c4258055003a1ab4002849d0c9e11242218949097626fc36182bf057240e447b4055803a400c46b9017000a12740338055009e014403492b920ee26f47b5891b069e2704933834119cd005e00e872b09c6014c0ad8005009e0144030842b00e6005c49e8965093e235c7c2913912120e0402c8b5b24b6019202cc01d127a1cac4b2849f11b6210435684e308561dcc002849d00aa0e9c3108f6b129e016494c407389c6007421586f080cb01540288f2d1bd613b479b406180ce0194034806b1ab501661ad8964808b24d400a89b2807b00f4002806700ca4e8401e856d02b600743b98055009e0144022816d011a0e9c1c48f6b00b2018400e8005093a190435686a912b9018600e8939138e00543be89c911ae3e1489c838311f10166029803c808b00f402280538b960012022d1a9003900f602780510d6a00e6002806700ca175c0e5401d934a3dec0028067009e0144034806b007a00742e585d70ba21914a628038803b007401ec78f000a1b5436d806700ca014c027805100d200f40e582ad0f0e0e9401cc34f007100f603380aa807302244ca40218ac6251a00ec00500ca01ac2654017871e24f2008d351240a0862002c01100421d743ca8021002200e4002806700ca072c2cd804f0efe1e1c3ab805100d6007429c832f08fa05b401e8017011900f658c89a91272139c48e401798b2013c0288017003f16d40de4005807200840088787000900760338069069e11fc1ef400580ce01940e5875d0f32014c00f801d009e014423e800502dd0086008803900421e543cc803d0f0e014c002403d927a1e543c389c900ce019402a804f039600f44b24021802201cc0088039110e00844c68787013231d400b402180221e5a00bc06700ca013c02881cb068d004604e815500222cc43c889dc802302740aa8017004201a4008833b068226743c883850706501c49281f70dd1005e4b2879112c1004602c80390ada018482e88d9107643b404e815505a2237c3d388db111e237439485cf0b4e03d444e88a711861d1436f83f907fe1b843718011027e149442d88550f8a1f249a8810f0b4e04fc29288250c0a01140e18fdf043607ec00b811b009e0144034806b1a8e1d2436b8644802f06640c980bd01ee005a08dc04f00d201ac08d86450f22267208dccdd05f2349a008c06700aa013c03484ff039e0d3c09a830d0a4a216c42987db0fa6046c1ca80110ede0f0a07ac0590072173c0338069043a03d41a741cf80a2073a07ac61f00b200e42b6806120ba237c3d385cf0b8e013c1ca820701ea2a0ca83420780aa014c02881c1188a04d40e7c2071b7103d60308395061a169c01c85c70b9e016404e815505a218b4315821d0c3e15b482e88df0f4e236c42086a900aa014c022804f00a21ebc3d6904f0ffa21243ed87cd0fae073c909839d03323114b1683c31b060b0c17c848104c605dc07a439d873a126424d844309690e760608053009e01ac303840107fe34ac6988b891a6a34cc9ed84b504da34b422b9120839f014c0278051039e181c6e3848b19c5073e44786a90e9e177402a804f00a256c46fa8cef1bee12d4243846303fe073c32f421d80aa014c027805109fe16c410e86071bad0b46473879111c9087602a8053009e01442d881990c0e350a0aac09d133a1aec063c06500a6013c034838328420b443308c52813b01843ae877322ba) (q (ReplayFast.packedGroup 6 0x74666c84f11ec5046e54c80210b0a1d74552811b15521e3c04c8531212e167466c8f62823711242c287252b6a235c80b87a32572056c0b18923098a293a08ac3510ee6120c08d81150c3e0c6408d8115154a188c3148a9f03a22a8a08ac38f022a0d221afc38516f90d26552872115463fdc56888db06922a9a08ac11506de0dc44f88383154d0c6690f8aa082372a94390838f11b23fd43568a94822b1dcc1a8848303a22a7c55282db0e2a1c84060838f10761d1419d8115154e0fec03888d5023651c43ac831d02260f2208acaa503a22a7c38a872110761d1419d884d071e1dcc1a8848306321bbc16d875506be2a845de8f6b28e20fdc282811515321644279435f8ee60d44241838f2046235c7c2835f063a436c010435f8d76148a18cc7150e421d3c249865b0ca62a9c267875507be2ef439e8aa115321aa431184e483a303041a8877303a22a8408d85fa83a30744010838f2046235c7c287a32c26469455341d183a2235c1c783510ee6408c550811b018217ea0e8c38f1f0a1e8cb098aa711920dcc0ad89f10cde52fc228855a82371cec24140e993c60e645094071ab0e008610f8b0f00422c343e78add00e6026410f8b0f00e240bc491407381d22c4408d8b0b043e2c3c0e88073141107460748b110236087c0e88b0e81d3087c587811b161600840748a6b0d4a309c56e411b8f1e2c4410f8b0f06322824345802106da03a45358b0d0f9e1d9c462838f1ee6046a18cc3810041087e1c28021843e2c3c01083831411008610f8b0f00422c4458683190f162c2a18cc21f161e0c6434e8a9b057e03a4535824306de4b54583927104d61b1451b81db103e1ba419d94f08633087c90c8b0e8043087c58780e914d60c6458582b700422a6a18cc21f161e0a1e3489218843f03a4535821f050e0c64504878f162219dc55f431986be0c64588435f850e1e3c10f4319850e03a45358371059252cc239428781d229ac1b88b0b050e2c441c784eb16190a1e14381d18eba092435c8757161619f40748a6b06e22c34238921b146e232c41d81d0850f2c2c0748a6b14122004588821f00e72c340748a6b00e649c457a8a370b32531210fc0e914d60dc404c821f050e2c2c2308464850f087c46887a70f9e2c3404c8287141201c60748a6b2a5228dc0398af506e21d740388b110eae07141c683bf06760e9421f94c4850f0c6458386830d2a087c46887a7118a3e644658805119a22143e78b0d01d229ac1b8875d05920924143879503b617c431194f716121c1c51b431981d229ac1b8875d08c62c443ab9610843f1f3c58680e914d60dc43ae89230f3a0e6c23d8a0883a3028c07a8b0683570e3428640f5849203d208dc72109c103a60d58379292228dc1c882530eb62c341a080e9161e0744ab9821f1172026458683411622508c46f87a72aae0ae446c883b0d6615fc3938b070e2a312c876916d0c3e2c24afd961f2bb6046c1ea85a11f9e190c504421f96222c3458588b9057a2c1a0e8c37901d22c3c0d59491146e0e4496a8b070f222c2c419878d162106ae1bc9491146e0e44ab98b11161a0d04074822b161e026496a8b07057a1e4458540e9a92228dc1c887270682094c0398af50e262244ab98b1107ce2c1c15e8b0b01d228248718abe81d31acc16e80c12922094c3ad869503560b24857943f224a014c8ff818318520ac2039c71312da25c4271872506be2c441bb8073146e12bc1a08393201651dc08c916d05ba236446e851d0a3e44b4402884d10761f7c0ad831901d2505c05f821f03a21bbc0e187a109e61ecc92240739622138c039437786da0d7c58884e300e6164451b84af19320ddc3458a0886bf10dc271807316220e941af84e300e62c443588f670f1e167221bc479146e0d04273839114d60e8c51b811909c61d5c3c780992bf614c42bc8f371dfe379c060877f086d11e6585835f08f228dc2738a6a86bf1c4c3ae8b0b06be11c41248abf0f3e282223cc713146e0d041c8926b14120e8c89340df8cfa1c4c90a84011116223406f87a311461e741da84788237030489e80718b4e046c0388a6a82372c3c2d3811b06f252445048a3706ea08aa23dd56f1615119650488cd1096026455f86a72c491186585867d08f62afc35381c508c215f4463446188f6169c3ae8249212e118423282b9070240da230c71708c111ee2538abe88e32c3c58587930f3253141d2859915ea2afc238836d06e20d9453544718d4e2c341af87cf0f3a1bd446682b9111e12144618b0887af173ca62435f8c3e18a490f8b0880e72bd4a3b847b072a0b6c1af836d06ea0dc45048a6b16ce08745868b07106624045858b090d2a1abc39d83d700e50d7e57a947711ae1e8c1ca8471160e0d7c586892309d62824a9d8b0a88f71d74038953514d50d7e58483952046235c3d18b0d12460d7a239cb0708e30e5486088c51ee658a455f43e7872a1d742388a6b07ce0d7a238ca370e5a0e545b38a0909a61f3cac043e7961e0d4461386a50d522c2c584953d095d0d7e504838122e6451c04e94bf0c3e0f9c54d868924c652cc58582b9058a102c48f872d146d046e5878b67160e1a0c38b824d08c60db423888db11ae22143d19129212e02d408d888121ba0d7a231c463118a3dcc238c09900e215fca118a6b20ba1daa231cb0f07364304230c09d160d) (ReplayFast.packedGroup 6 0x5c45c8a0d164e074459182bf27a60e2496888db1096410c5614017802e047c50b80c106f64fec5548b390e2a18bc12c95eb105e221445188bb251a505c59780931489096600b811f142e087c1bd82dd01824fec55486bb0bb62ce49e9838902822e1c3178445057e1d440ed826104d20c0c2ff886302ee044c3518b2f012652149348cc8828318bc15f867b04d6076c181833b077a207c42594e90d89047e08f878d0131047e2d38b81043e047c1bf84450956169c1f3903b04b215b40ad8348823f1ae408f869d06fe0b9caaf40178282005a113c3e7066505062d387730951005e00b821e80db0dec16e8b7c802f005c38a806d03a1005e50981d106f6162c15f867b2922517c00b84a3159101b62c585f30c5e19ec2ed86a51136456416c88bd11b610840a0888510962d8c29285f10d7e01b41138859095a0974478934886731614235407387aa01cc53b40a38aea15f452f407380e6028c2be8a5c80e71e2c03984570986197419c94c5014629d451481c506823a74afa8f068733157c1cc433987aa29dc3c58a7306721dfc2cd839b014612ac2b686b914f6299c0e2863510f22e3c2e1439b8d7601cc3cc83390b36028c5348a5d280e1f1c53743398d760ce403987990ada028c4f3821f0abe0e6c52e43398d7601cc19c43d580e602642b28a7522ce233c3d2807307a90fae26b95b90009028e04c80738f1a028ca6285970b3229d453b8a6900e632f452e40a38f1e0fac53a8a6f145229cc05188bb1096254452e43eb8f1e1e3435c875714ea28a453b8a730e260d041c8926b01ea279a094d4cb02510f9e2af809887ab02647c88a5c873707142e04399aa9e22221bbc5610ebd0d6607b83592a860fac059804e84973fbc7d24067849652c2012c029004a02b4033437388aa35141da8ab086931ea42a3433fa98e062a0f1c4ab0aea40cc42f81e2865745942a5431985b603049be83c906560c120f8c34b03e21ba218bc73d07bd09de42f8f9083a3221c08ac27711b220ec0e88a2d022a06ec5538055154a028c2994115823e2aa408a8a4e84ef015408f8aa90d4a4a3c51681d183ba074452741dd823e0c620e8c1bb2aca2a9a0ddc11f1552045452781bb2a6a28b20ddc11f1552045452780552566235c3d1872d05ba19f41bc8aa513fa248c0e8411f954a06ec3c68aa702362a6408f83a5145a139c18b411f83761e345538aa502362a6402a811f145a0b6c54a80df11de2a8208fcaa503761e34553871302362a6402a83410722139c935811f149d06ee0dd811b013233645528a9900aa00b435d857903ba28b41d282db01821cdc3ab8d7326fa0cfc1e48cab060e31bc03a827683bb0d041c88f0b25ee3bfa0ddc11b0132336454c8055005a0774516949d25363eac0e281ba83bb1cdc08d809919b2015435d8799153200b43ab8579038a0d242a180c1069a0d2c1e481dd2c5614241c28eed284216fc96741dd9d46395497b947b03b90d2602a86bb06710c5e1d18a4e8237046c04c83170f1a2a9a18bcaa500aa19f408d80990b320c5c52783712436232c46288d1298a20147cc87a729ee28b218bc11b2a2e02620e8ca9f16ce27c208dc0550b4e1aec0e28a950986129c2be811b03a23a742f5838d072214fc52741d180aa1aec26186b903a256741d295650042293c1c681631c4e433c0ba869f1e220dbc4f841d1a75e2a9402a86bb145a455c1c883411dfa4bdc783411b952a15f402a84a70b4e1aec26181c5154e19f40388021212e310c09d8f5d06da293c3c3946480e31cd426b859b04ae3e0202ac0551542046c54c872f154601c43ac81d1149e149c553811515520c5c16d873703be53141d284cf0a9a15b454a828b154a1cc4690431783a2293c2938aa702360d2454c41d1aa8201c6038922500e2046c54c802100aa2a841118aa716be23641bc883b292228b418b8aa480e3046c52781d1155201c41118aa683a32a8c0e8878b154d074608d8aa30f1e07421a4ca2d09ce2a920e8c75d1532008404c90970ade14c40e8411b95462a9408d8a4f022a2aa43c7878b071a02645538371064628b40ef831d298a133c01090970ada2f0446291bc86471c4c21a411b80aa2a845528aa32ae62aa4354811b0f222a9ca9a8a2d251e472c18bc7130d521c8c1c9834122025604876861f13e245cc54f411b954a2a8cab98aa900aa2a84354875b02361cf45168341251e236446b883b0f4643b454f961113e2248c5c08aa68237026455295731552015455086a905ba0304144831709b6136401088b111b220ec129805515422a8c1bc8891292205a45168207068243b454f405595460154553811b0f162aa208dc055154e1a4408a8ba5149d015602a8a4f02360c6608a8aa88237015452780c102361ce42fd8a9f0eba1e3c18c870d05c20b6c16f8a2d0646425c2cd81b886471724552431981321d741918317099e008484b81632c4215d493940558182046c39c85fb153e1a0c55287130eba0b741448317099e008402a8aa90f1e026484b85750965015639c80c105ba0c5c0108289099e0154390858b1122461c0ad83890ef2235c80b952f0a95046e5528a9902360c645548115149e51dc46b87a31246467a18cc0c10e66046c3c7809919b214c43ac8a990af20c640ef84dd2c190c6654c8a2d0b0604641c88de70f0e37fa08dc11b1529))))) (q (q (q (ReplayFast.packedGroup 6 0x22e0088e4b00fe302c045408187563a0202fc5e90bda10cc745402f814a348c06586db1cb100460528d230196396403f80c5181600bc36986cb05960b24048846f011e0cdc9da83db0972094474080cf002100be0528d230196396403f802f00be3a2c9ff806b1d56079471f405f80fe0314233402f814a348c0658e5900d6016c062860515c610b402f866106160a74359840d08223eec7458e811faa00bc1e284e30b4e033c22b80d301020332069ce8b1a46032c72c807f00d63aac734801104b609e413e82c51c7e39d408593f080233a2c0358eab046a38fc2f6801080bf18140358ae3252610b40528d230196396403f8eab00b6017c60583f301a600a412a840f044a080427185a7121639a45e193ff1c7e00449a8830d06221fac6df882506d63a8c3a085288023004471f40d3814a348c0658e590c0a01ac571929300fe302c1f9842d1d56031407393b5066e11dc745825105223db474091c71c7e17b400880cf861e035c734823b009d03364158ea2814b47fc03fc07f1976033c14f83fe80ff32ec052807f019e0ffc066873505361e22066c06b07fe32ec06780d31d3a029403f80cd229a0a5c72594db01b2036c94f8ae31655036e75587410c5e39a4485829b1d023d9ca4a917301ae28ea06cceab16621d04734890b05363a047b3949522e6035c51d8bc3149101fe1ff8cbb019e036414b8e4b01a63a744858e6905363a04187805d291638fc0e681ff0fe62094149829f28f601fc06685a700d63aac02d8c0b229a1e4c3a0909f1fe23a2c23683f481b30e0c3c940cd9976033c0698e9d019a02941ff8c0b01b2130a066ccbb01a63a741ff86db1976034c74e8d0f07fd02961ff8cbb01a61b6c74e406b819a029403592d707fd01ae052806b019a302c06d8e8101da396406581391a4503b623780ed08ee0f6a06dc06b019a0b4406686d5019a10ec72c80cb1a4601ac1c4814501b6302c0458e4b01ae02948f6845717523a2c02f8d531d2a191c1e385e907c220b43ed91dd0c0a1912045c08b05520a8c19b40a580d6033460580a51cb20ffc0658d2302723a040788145847e157209cc08b05560a9419b40f1814a0ffc72c80cb1a4601ac066808b276a47b474584bb08ae10ec02f805d1816036c32286470c0a1adc2f483370546392c06b82050fde1ed41f240d786260c3c6df81491cd1029603582d1019901ae06680d71a46032c72c80a51cd2033c65d82791c7e01ac13e8e7504b6042c8e480f082171f843f387b30f9a50ac6c481451b7e31b4078ce4b052a0ea474040a581ae033c65d8d230196396413c8e3f019a08f412d843b00b6017406282c3074236246df80f1021602943e685e90fce079a06bc0d707fe02d406b83ff019a10ec36a8b5c81af302c06b80d98d42036206bc4c7019b302c74e80d31976033406b80c904fe0362066c0c901ae08f436b947a8193032474e80cd1a4503e607c84f702710bae06082eb03050b8e18e8318855b187c2d9807a845b12ac50140978e4a18a404b950d0e860fdc27481f909da17d20cbc6c70d9a065a0e9c303047e13d20a8c04f0586303a02bd57303a6015c2e587950036167a02bc2e30d9e1b6c0e98057122e4df41b990cb05f5015e17884c1097e0d2c25d82e30d9e1b5436d86c92ae6074c16e80c1225a43cc9f59589056a015c18494410bfa13d438881772ad60ab41b182b080af0b8c17882dd098212fc1a59573225a43cc9f581512b12074c15a86d50db60be402b822d08aa52b40658d2285e355cc3ca80c127f6567cab995650f290b8e36795730182175c171422d93a630440eb8455010e08a42148c7283a70b74aaf81d283b30b7406083030e2207640b4806083a71d6c12986cf0db61b2416e8fdb03a60d1417880ab045a0ac2178c6cf01820b8e3b88794855b2da411b8a53065628345c683ab0415074e03a807d05ba03043ad86c90db61b3c156814f06960c24129836905e2030c15881d31f5201848be42ad8226245a0a8c2dd02a20c140ab8309046e0ab20a8c15105c60ab2227c23f181d0b8e16e822d02a20b8c359825305624fac896422d846208b418142e385c608ec32b434b86960d34027426f818e009c12895b7041a19ac7c5800f0aa906be121826e833f067c0da81b7035e337a225cd0b0366369221fc563022910de2b1802082132994084434f96de0d3a21acb47167500763ab801c88433c546f081b11a950fee20995ae87d750dc6f34287850e3ea493243d58ac215c42859160873f0e548d88867022a416434486e10dce45fa1cdc61d271e185a1bdc0e913cd0d663ac83ea86931a641ac43338b12182a012c3810049093e382824e84071d5c101432b850a2932023c047114100263ac800886530ca45b242e781fa168a16cc0210ac62cb211cc2390bf24f7c90742878e7214da135ccad033f067c0d681a919d5067e68081b31b35065660c8195033e33fa125c24b1245098614483df074d0976351928084b31f3400688aa83c7157c0f1421f89be00c20e8c38f04860dbcad141ab903606aa0b2c3310896094c8db86b3073e113c0b295b70061047e2c2963481270dec1438093023e555459a411f81262cc416e837b043e50743908fa511720e0c46b8b211422405c34388fd17862ca44438115088a094c448815b0a960cac26787390511024e1c18017823e) (ReplayFast.packedGroup 6 0x5e00d801680331e440098b3101720adc15f838325aa11d41ca879100262cc435280192a26116a05cc0130706284a036c0130f222cc41c1822314260adc0368013003629d2036c01714e90106a488a748033164c5334013870601b43c883850026011c00c89eb292227941c992d5141a0d048e68a230d6e094c38a88ff0e422e945c382dd017219e40ad8a190212010408c926722da236447e813f03861474402863305a900663c8801900db0e1496a801300da0e0c1c792d111b62214506862f0e2a11d42f881db057a0cec37480e880db0e0c1c292d50026283431784750e420e5496888d900da279a06cc61f0c5201ea05cc73905120bdc0ec406fabb649ec10784088083466c8bb947514ca2b6a009c0db0f22010400980470171010602086a501b20d04959806f07260af446d836d10964b547f980db110e540206dc01b012503661ca82bf0026494ca038a3a8083004c02388ad071e090c02086a5057e4b4492988db1476036496a4041808e22b40098791147d004e00987910032559400987210f22036c18e8a7f008251d206dd56500261e441ca8721008e04248da804185b650841c294070cf22a1c47e861f178601ea009c01325aa0dfc00992d50d020afc3528721072a4b4420588db0c3e18a406c824300f500de16d8bbd1ed6084c10b800e80271a0439082db002618bc020835f1145004eab28681057e1a94390874f01b6037c968840b11b6235c46f87f710963e143d38ff3093a0ab4009836f04861bb409e809f088200dc4a540df871e221c52a40db872a0adc96888db1096589c53140d98d020db427c40d7a6fa061a069d0830ef1033e2c5839e819b0084064c5890b162b3205fc793008e1e6204bc31d012d026e169839109a216140b191990fba02fa04bc09b0b2a135c02385d70ba23e2c9489455019203f40dc90cb012e1b6ca8483a70411026e2ca809b019a17647f38fdc819b165428a8fdc8137026c06680470f26006c1d340cd81361e3ca8483a6819703749e4827a8137032c06685950bb214bc04d9399292a08fca4e80cf1f16563c65a90c7147e2cc44ff8b5a819f03347c58cb5072228fa04dc5950bb214bc2968f8b2522515433a866b0136033c0bc8359050e5222067c09b0cd619d4a2a8089060e1fd4a4440cd9f161994023942122b9032e2ca9455252205ac0b8817501121bea064c59509ae574c2878a8b0bb1025e2ca928b252214547f386971f5d024635683dc8117011c59a4019808e1e4c1c18019071e2844121836f2842221c33c80552b2a2b1a03fc0b507024aec1a74047808e55cc3c7878d00fe022c53b8a730ef628a4039811514ba0e441a0926b13ce024430f862f22e629ba048c6a707220d0493589e70e4e19f4a0b928111760ae442591b90d7d022e023878f0f1a022c51f8a43019200842cb8091012e28d2064c3331461025e39a945506b102463c680470116290c03f871306e21e3c51f867d0ece23147cc838d0a0e008404882c1298654844f140918eae1e3c023807f011628fc3c68a430e261ae4271802d071a0dc433e8767118a141c0108597119a223c04886f9012e212c0ee80c90196536a064ca3f0c3e151451840978e260dc433e8767119620ec466888f147a18a4215809722ea0ae431e941313c502462cb85551462095c90a87331479022e03f80472ae61e3c3c687570b4e0e2c0648b3324e22854045836d01820294141802102c6024438a8b250d36451c8b981f5013a4e340e994c10e3a1c0467e80cd005a2c042c1811906721e1c6cd40cd8b320bf2048c5a7019203045999271142a1c9c3a9809116021664066914722e602749c694c105f90336938899b132e0e2c169872706821d4c8f38b25282e176c122408b8b4e032459986b924e228543ab838101ea02945928283011623ea064c38b05a61c9c1a0871306e2139c40990691006207445a8843000e0c6c1de83bf282e08a406a84291fbe0644b02898880ff55cc3c7878d166229d459b80c90e6a01fc7c584d704ad03263c7878d166e55cc53a8b310d7203243998ac9066600842cb94550736032e107828281932cac3c7878d008e290457f8119166e55cc53a8b3115920ccc2c784010042165ca2a84130506091c6fc40c5985a0dc41ba89e6814b0b7ca2681eb060608c427a409185a60e5c2688659023e13441ae408f870207c495d86a1016a03dc02fc0670739011ea6295730f1e1e343c38599008e0b6c53b8a7314ea297453480df11de29c2023c5990f0e173c2e585c70e6e55cc3c78757011e024404080c1008e4df417a8fd6808f0e340c391ff193a11f41e4831f0c7e017c3e185e5084a0eec7068d811a2e057402340918e6e1d5c08283de811f1e1c0ef8381020a0202045c16300410206a65818880ff2b24199802080770cec1b683b704e500e601d826b00723432017c37902e200ba035d4c50a69017e60c81951c42064c6a0405d84e652641d683b31d89016e0d481ad19e900be16e86fa8023004405280c8802300bc03f801104fa396406591ff1a450046017807f016a096c0088e4b00d63aac02d805d1816022c0bb8d890102396413c827f053238fc20b805f240e079a040ce7500220204725408b9cea0044725808b1cb202060658d23054e0202045c0111c960a5c14a8062805f00bc0088e4b0116348c065822f1cb1)) (q (ReplayFast.packedGroup 6 0xb2416280bd0cfa036400c8ad100f610c451540ed872a2a4205ec395151900de1b880bd0ef60ea41d583890eb2020403980c106e20db4a33803714e20f4c1ca80ed151a19f400c40bd8dca0204119807306e21c4c53c80bd039e0264aa48097022a29a48558fef021d073e390871314ba189c2bd811522fe0274074c68314dd02f604082330d760db405e80992ade03a205ec07306e229e40408233012e29a408788db11b2223c41d80bd14de45cc30f863714e2230c52e410fa006297205ec5db06e202041199549022a1d8c0398a790e261a543ac836d0e9a043c0528a29018e505c2b68a5d0c4646d4356844314e2235c2e788990d5e02f422e410f8e421d6416d81cf189619a419d8111021e0a2a0e7c6950eb2187c3118a710d5e2ef439d958509ba137c30a821107d2073c309423386e229cc372808100e60dc453c883315a2537453741fd8eb2247c171405189b6014412741438ac20082039c371028602041b6956f00e60dc4539407380e60dc40238099094e2972039c08106e201cc08a867d06da07f4466884b29ca0ae452e86a70d8507f61b88073022a0274537836d0d4202d4033875705821ae40fe802105c20444b10818f01320f5c37d405b9772016c225422f8dd61b9c810422d888a4052115d0170f460dda113c1710df508962bc92b484471c04ab8407386e201ca10fc72111962364889921a828701cc08a41178a3e2ffc6b084a5022e050a10cd5d50431085e6fd89991be1008e0d98022825f37ac6aa85d7025e3cec2808f3284274074010420f8ce217ba0fdc37903f5082617995d8800b1d6410f8004840b11f40bd871a81731d64a9f80b905ea0bac2a7818681e303a40934013802603c2100c013086907fe00982d883f3004c2e641f580262d1a0f9c01319c907ae0098cd283cf004c67441e5802613ea0f1c0130a550766009961683a7004c92541cd80261e520dcc013133506ae0098af0832b004c547419380262cea0c4c0131449051600989068283004c4f6413f80262cda09ec013148504e60098b24824f004c50a410b802629da082c013132d0346068909c81f73c5478885b51e2502de3ac8403051602da031c18b23fe018a05fc013017d039e359824905620c841d340df85ca543a06dd0cb051e130c06d82550eb20f8a06dd0cb051e130c2d082550d9e0072062c91f01821a641a4934f03e502e60c5818f020a08ca049c01301cd022e3ab860300c61be43c084068103004c062405d80262c02021c013159500ee009909729ca492a00bc0170076330c1318cbe807709a41338eac802f3acc76982651995004e00b801300860e0c3c58a10802f221c045803b00860e0c00b80210126078c4f3403b8076046c009403b808602041c18a06802702041c18043140e004c04c80b906a200ec02e804307061d541c7864910ce221c0ee837b2bc2133c18b40b980860e0c06d89e680bb037c021c0810086017405c836f110e090c00b80130eaa02640108b03022a410418b84cf071a15d440b40b9802e02e202ec08100ba005c0498a690042004c04c878b01f62bf202ec017012601744438073023501763c5836f002e0084009809901f6005c010801301322b1c44383850236130c1f384a11e3d010e0458017004215cc049810b0102004c3aa888700aa11141f3868d024e010c5348a7500ba0e54324876510ce236446f90b3100a20ec3d386b3099e1b84377831714520d04a0b8b970c3e07e48b88a71281a097caab405d802e024c045802100260f9c0218a7501021d541ca804314d215cc32488672166133c18b822b1451010e121836f071e010c3b286ef00b9049e00b802101265204539410b8026026400b8013110e0454113802081f70dbc2ba80fa8103022c0408887021600ec2718383022a22244348fe9024e047c9144127802e02e400b809300e5042e085803a823f0dbc830410b8732045207dc357035503d628d9181109e0d0a040c013078101767c384c88077005c010402d84e6017401d83b107763b4a00dc4690229005e0099613002e1484a1086650aaa135c2ac8667018e0b7c009888709860e0c04c8081275e24bc9e4962b0fea340a00bc0130a42584c0098787002e4ebc1c1962b28421e0c333801b0226072c06e82b28037004ca03838507064ebc07d815322ae179c2a781de802f1e1c2cd9613002e004c1c1801b070a221c27784c31cda39ec32e836f13e63164116802d13e9020600983f8802f0e1406093fb002e0e2400987550036508429095930d221dfc261810b03be247c08283c91ae6020407a8509024d042e00d8109871a0e440398a2681eb004c6ce401781ea1e2c1c4801b018e519c01386b3002d03d60098797070a004c1c480992b92130c1c182e92b1e14c42d593af279258ac5e340f18f2a1cd4ac6409b838a026a076c395071a2a42074c56500a90166060912700b2512a073c6bb017d007e1a38c59003e023206fc383142d02e60498a788117004c04c40198e46006200bc2512b6d004e3c88013002e022a036c04714f10066314825c802f0e0c06d80170026011c97e8a1714f20e341b78385110e501c16d811502822c9a00bc013008e2ce2009c385110e1e440098b310d4a01b405c8019002e2964121836f11a61954517831d1559005e009879116620e0c00b40198f22004c59883830032) (ReplayFast.packedGroup 6 0x5e0f98098801b00347698019005a08241428017024d003603f802d0772035466580351bb6003402480171d66012c1778d8f0bc60964909404b98aa0304184804b015a3c4420f842508323c347898f0f087a177a025c309029e105406081511e2e02fc20e8423276e3c3c9638f0c8093105411b804904b6023c056834b017e4e6436a80a680930be46c792130f9a1eec66580d5015202841468457010a38946a493eb1e223e4c21384191e2e0f34787400d826201241dc8ccb18aa0354060800d05f20bb40258d8f04520aec10d92131e2e3afc3e683290f7602fc0c180a90daa115c7c983d126cd003666580171d660884006403580fe0ee401680b501760a1400b809d002a00d204ec149013a0b6c1708122813b10540a48c5501820c2405e8f11015a05441a58f1701f2027205ec42508323c4c9628f0e8177082401640b5829208a410d8f171d7e0c9c93440ad817e130436a9373014f3c5c04ec4291e25023e7888427083e3c5c11c8f0c80970ee4047403580fe0ee406a802d006a005c17c8d8f0066376c047804b1d7e0b9c0c2408f81aa0be46c7813718e500d61dc8ccb01aa05140e0800d806a03443d68baf001a1f146c781e105f23aca03fce6d1ca202fc8578cb304ce006409340778032071457740558cea5732018c923002b005401880550016071404c809709fa070c1ca853d003223b44788a070e5651dc4fc80d311b2235c41d87a314261ab43898d050e8a192c7bc82290bc221b42b340158062015400581c50132025c27e83950032284c38984eb068246d44f188d70f46486c7bc8d070cf228440dd9547018a11340bd83c2801700c40058055072a00c429e80190b4e025c03b84cf11da23c45038a1328ee1c4c27588d714223e143d1954124363de44f38769002a194432781bb0ace05740af835505ae22fc43589f90f360f641fe83ca80ef01fc02a839500621d6400c8a132c760f7c03b4015940e279c2c8801480ff01541ca803100321bfc38f807f012e13f40478f8d0ef2235c3d1809d2a82279a04eca1300323de40ee408f82b605b440789e680ff00c4005c00b03990156018800b142d00c60108031142e0e5400c8055142213ac50940558b160e5400c865513ce019c35d807f0ac6015450984bb0e26479410f883b0d261acc0b288a913c501fe00c882113f1019e04c80310042074c00c85750456235c5bf8a1680630064018804703a601fc03380990c12279a033c08f13c6026401880190aea019c3d395510682284a047c0310032152404c856d045621d481689f9245200642a4856d038a2bbc0b2811a80ff55cc018807f0cfa04ec4f3407f803227ac3048a1e80e3234446f8f8280cf21a4468837680630084005d18513ce002c0ef80310a9e15b401b81c5003227e457781dd007f055405f4031a98a002e8c2803713c601fc00581c5072201c4033857901ca00fc740916f0df21e040608872801701fc8c280370b4e023c26b87352b72032c7ee81670a2a330401891e90a2e10bc487800b0819023e03f89e3230a00dc00c91c100ce15e408c8de302ea19341128565037501fe3c380c100fe080c4f19185006e00641c8808f0232376c0bf8175030235dc6cd8de919462e4c08689e702be15948dd80a6811f166c8c28067006d01fe3c3877f0182166c3ab85830b36278c8c28037038a0e446d9811900cf27a41918afe806f011c04c4019806e008400c806700fe0dd40238a168033019c1ba874d011e056c04e85870d5a1124056960311b6236446b887b1082201441d90170ec61d8495c854b099e1bbc1178a5706ea006403f8067142609041b686ad0b4e1d6c1448fdb062e1ce41c488ed11e201dc4f18a0f172e34146288007087218b43038fdf0176126a056c4490b0e1b9c223854a813b019c1ba89f8811f462400c406780ce00dc01040678032019c03f821d087e033a033c07f003200dc0338021043a512c5b38aa9164e056c064945080ff0064ab981cc80e70b3c8474067aae6006202fc63111f900de00c836d2b11006602f803700e6026400c812100be02642bf801980be026400c808106e201fc03389430ac2045453a809d01d2315a03fc37100e629e2033c0370041017e00c8037010201cc1b8836d00be019c047807f022a0334056408f86da0dc40398081006e0064047805e815b02b453a408f80ce0cec04780b5017a045205ac1f1123e02d407b820916c102f63bd8a75017a232c41d868914f2409c3908f7d00f502b63448c5714f1023e0f881c9011e47541908d6f015a169415a8c91017e0b2435980e70d2a0d82056d44d03e20d6c2e7852d12ea02b4057d0af017d023e1e980be80cf030406c809d0d4202d495d807f015e2dbc047832f01de044433994a5031a4e4c08180fd064a1cf42d282b5199e04bc6c8405f86da244401b808100ce0db4039808100be0ed41db8019006e0dc406c80bf01da0e9c16490af195605f472b40ed99aa39fc36b85d50b9e101479d8a810b162a4202fc36d1222006401b808100e602fc02f80d906da3c041d382c9215e32ac766817d1ccd017e34a80b50976017a033c09d0d4202d40578067067e175c1ce40d9887e008205ec981004100661b8877b07520eac1c4808100e60db4a338249123e03b400c94b3206e121408a80bf14e2407c0ed9569072a2c9a00cc39128ce))) (q (q (ReplayFast.packedGroup 6 0x1bfc891855507de015410794b70036000a00bc0c7001e180c0b680230022176402383a720f207a40554011818e009c03e80750186180c011816d022600440ac804706960e9a008d455018e009c04480750186180c0b686b5004601f40ab8305060e011c0bd87f503de0e9c001833507e21bfc10791230035003e0638251005604ac0078027024a01d40618ed70bb20cb406480be801f031c015826f0255002e02380098012008400880990012003c09e81df01a6133c2ba816300861124005854b022a21a41d294c51fd201242ce811f00a2049a008c0990012003c0568020801f002400883a3001e0264051801714e900460088a750132003c00880a3002f050c00988c5206a00845148a5d07da077a008c223008a4522007d5730215002e2af8277010900260e680930001001607780ed009d0006023800080073284602819d0342325a000c011000a153c2cd856d0292034c007800b02e2020c0ba8173000647bc3c381e301b6026409880010012005c0ef830104e200740848f34803b07ac1b780f0802f02f407d838d03d5000e0a48011000a153c005801d013205cc0ba93c90b36020c0b8800f0f0e000c00c8017003e3b7c1da8efe803f0eac1d480b480072d3c2b68009171e04bc098838d221203946ac8d8f1bb6000c787401d870e3eaa005c0050022166c2a787570efe101c0088787013200140a4859b0a9e003c005817b0ada007400f813121be4334004838718dd007604c817b02f24fac06480e5015e03cc046820b075e02ec5c785b7085208a41c680331b65002e00880050a9e077c2cd80ff013205243c3801d21be47fc005401d81e6040400c81f2801f05b4002c0110b3615b40a487870132001401e91ff007e002406b8c70801307cc55e807719b1001600887870b3600143ab93af001203749c990c701ee072c013809500fa05340a0801d175a033406d82af231e07dc68982148013004404c87870b3615b40a480d3001e331c4c28008801f06fc0f98abd00320132002c0110b3605243c38099000a00f40a980eb1f56038c1c393530262069c0f38cc6800b004402c8787001e00fc03f87370b36052406987570092001406190c7005200740a0960d019a0fec1a5400581a603a4881838709ba0012007c59b012a0a8c061800f070d01660088099293a3eac01e91ff0b361dfc05c403d8022166c2b6814901a600f464e81f3157a00640e2804d95de33640678134807b1e1c008d4c500222194008803d0116004401e80990292156486585aa807b00440a485570ab219347ee84df08a64aac04c939300b6079c01e8da31a1206cc719403d807a37fc0d68cf2807b06940d48d6c8023052406980110f123d9c380806b009a089c04c85ab106e2fac0f2803c809b02640ba85ab27d6008e01180588023031c1288011275e01348f791570a120c84681404d802205ac0ba817128aa07b2008c06b00de02640a487570b56079402685ab01b2039422c808703ae1ad40f98229085216dc2d48019002236fc73a803302f23042035c06b00df05242a0806f00ea53147d7406f829e05242a080fd01a64a8c26b9553074a048c03e8f8108a601bc864414f829215043e8809901ca16aa0a4c53109ae1cd412b93c30a61008e0a4802281e706f41f540af97b22f2a011c02319d606846d94039833e00e202cc14f16b5014e1be824d00a60d9406880a500b1014ea2581692a220df402983cf02ee03ca029c37d00ae2d9c1268fdb28961d6ca4880cb01ee02bc09680a52466014c9b6826123fe183c05f4151842604fa0a7c83917cd040638d8101255a36c20a4c023034606dc67041458aa203da05fd5e3017d01ce03980be816f02dc05f412d825a02fa02bc057017d05060cb80be803b007405f413baa8e02fa09bd549017d03ce07980be8263551405f412f98d602fa090c331017d046e9db80be822322fc05f410f83b202fa086c207017d02c605880be820754f405f40f9aaf202fa07bc28b017d02ae05580be81df18ec05f40ed8c7202fa074c2cd017d039e36b80be81cb1b5405f40db8da202fa06cc6cf017d035635980be81a71ac405f40d18d2a02fa067c693017d033634780be81970b2405f40c98db602fa062c4bb017d02f678a8de10842066c9e48e7281771aac6ab40b59d8e372c0d88d38815b006430440a98b0e2182053c047164d012612880488143011c581409d808e2912047c0471599008e0da8022810b157c116407f8b96036a034c0470325018e0b681fa8097006490d4049804e56da01ac4570ac6033a016c69903de0862009c0192379003610b88b708d2117c653400b802600d4006802d001648cca4e818f029e36d417c89a1009636c461c80491c89012e1d58caf1b5a38e4720826900930c4c4f1400b806a003401693cb00920eac0058caf04d2082471c4049a79600d40168cb11c9e002c13282091c75002e0068035017e42bc005838d0281004e01a800d00260eac5fa8049017e00b40a480c10096015c7ed866d24d2066418c404b805a012c05f80fd02923ebc0fe816f04aa4122025c14904624e92024c013001a0eac01a8e0906a632bc00c802d06ce06146da82f9028209a471c4013805a003401a838d072a0524024806313463f64009804700d229e2024cbfb0ba500d6006802d01820eb41d98c370346066c952831f1b99) (ReplayFast.packedGroup 5 0x32000c001003d00ae0008200805300040a5402780024bf2012c001021d008e0008a44802f00040c9401180022ce2005c00114f100260e68001802e002c0298093000200840118037008e002404d80110329008e0238023061a0022011c00b002e024c00080530216017439a802101a2096c02380d30eae04f409f834101ee032c0b180c1070202940128315243a00ec03082751c45005e02380092ae600dc005810b027e1254093400b808e0264ab980171592005c52e83230015005e00b80230afa0064115881d29f2002a011c0930002008200bca75012600040a180470afa005c3e7800b003207143b68aef00ce007607c8114802f0f5453a401187220d0c07a834110a21b8c40391a2801f171c001400d802204fc0068011001e0454001856d0b2a51e41ca877911b6210402186ad092e041402e81b911b220ec2e385cf0a7a169c2b4886d2a8207d408582db03a2049c1c080b103fa04e438a868500be2df431981170f5d004600680030b2a51e42b6839500321de446b87a300223de408a40118032000c2b6800d0b2a51e41ca877911ae1e8c860801115922c8c35682db2a8202c453a8c2700290046001859515fe15b42d383950ef2235c3d188d9109a236c420801900e21e9c08a898f1592264c52086890d5a04643b384970dc21b8c5ac84f317462d0420d833c801f0034001859528f215b41ca877911ae1e8c0078019020d003e023800f2a820802007c043001a045400185cf0eb2550408581d1024e0e040a281fd02510036006801d0006172c096400d80061d64023801f2a820044006854f00d2023c08a92fd02c2051c00c876708862ef4462802314f10036023801d2a822ce4060801f000616543ac801700d24bf40b0814700321d9c16d88cd118a1fdc006937d063e061c1838a79013e06ba006cf990006023c08a84430b965504023800d23fe0a040078a790206008e44b8b2e801b000c08a80690b965504060818b030e0bfc08d800f014e0034163862303360644449807a803f00540c4401d8c3e005e00185950b2e1d6403480a1022a023c59c868900962334447954111864bf45978bbd0a9e3f32008c5cf0005003ea4b90990ab5000e04b800f000604ec0b9864c801f000c2eb85d5018e00ac9558063008e009c9c99455021a003c3fa81d503d20d6c06a8c23286602fc07383fa801f0b7c497803920f229f2001c097018e009c00780110006030c03c80e10a6e1762001c00f0c0605b401180c704a2009c3ac80c1002e000c00d907904da08242a98d8b016d006e02383a68007003ca2a80170c0605b435a8023018e009c02383a720f20834a3780df03de)) (q (ReplayFast.packedGroup 4 0x45422281b9027e041402181270e421ab42c3881103a2236c46c88d702162104402883b202e0b741bc9491027a44b424b834102b602a495c86e10dde04ca00ec001072a005a00cd1190065004e00080170026042c32a84b1003a0202009c001002e162c09f8fa511ae405c16e8379225a056c2de80428003000401080190caa162c011802b006a007400a824b008100060108011004e006400580370002001400980291189009ea9a8023804200ac01d80110e26006401380010062232c46288d110763e643d3811f00da015c16e912d004600e40ad802f06820e44a0b8519077a187c2ec82b90ada035401286250229009e02980268077008401d8035003900ee010858b005600641ca80150caa1a2c1258a7505ba44b4a2f8a4102b650c437080a9159100e60089181013900de0088713007100ae1c0802b00020db41bc802100221c4c28188c5006e01b2015c02106f20db4015865514e900ae1c0801500421c8401589228073140c46280379f32047a019c017236a40c40d5402b918a3dcca3a401fa3fe05ec08040058012007c0298381003a00ac48f801f003a014c01582db006607fc1c081f1015604b41248073000900ae21b802a8067007c029801d086e01a422b8381016207e4342872902a2042c311838f11fa408a00fc009026e) (q (ReplayFast.packedGroup 3 0x446a002c009001a03148a08015000615b4018824b118a3e6400594ff007d00060048007001200140e38113069a056408e82db16da247c03e80010012003409d8111018a00b40bd8b711f19001600481c70226004caa0800d000a003a009c0010011003e0049541012e003409d801b2a96007c1504007801e0002002c009026e0202000c021000e004c0028001002e0064021810b0102024200cc0070002058c08540078b4e0004009801d004654d41bc82dd08ae005c2d3858b003244b446c88d702b6201441d9017000e11040904007802e152c95c86e10dde04fc2b5813d10da45b4a0b800710ae57c2011c005002e) (ReplayFast.packedGroup 2 0x12004c00280172a820e5400080970006003422693c5027647fc06291410b9e001c0408204800f0024aa0813b0166044422680cf0eb2000400d83db05b6035401f802502f6113c03240058012004caa0800d018a450404b8015000a004457f839528ee235c3d18c210ef6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31592 : (runProg 6 (evenMask 217) (s31592,get4 s31592 0) p31592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h32 h42 h64 h78 h87 h90 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u23 23),(R Z5143 u103 103),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1782,Z6322,Z1782,Z1782⟩,⟨Z2610,Z7285,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1121,(R Z5563 u124 124),Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z6654,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2757 53),Z7458,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4175,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1335 90),(R (R Z5759 u42 42) u106 106),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2225,Z6923,Z2225,Z2225⟩,⟨(R u121 Z2938 121),(R Z7701 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4567 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u90 (R u78 Z1543 78) 90),Z6038,(R u90 (R u78 Z1543 78) 90),(R u90 (R u78 Z1543 78) 90)⟩,⟨Z2412,Z7073,Z2412,Z2412⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z5177,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z6402,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,Z7344,Z2667,Z2667⟩⟩,⟨⟨(R Z249 u14 14),Z3827,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1166 87),(R (R Z5667 u42 42) u106 106),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2032,Z6749,Z2032,Z2032⟩,⟨(R u117 Z2789 117),(R Z7479 u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z535,Z4348,Z535,Z535⟩,⟨Z1372,(R (R Z5775 u42 42) u106 106),Z1372,Z1372⟩,⟨Z2259,(R Z6942 u110 110),Z2259,Z2259⟩,⟨(R u57 Z3000 57),(R Z7759 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4586 u42 42) u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1592,Z6094,Z1592,Z1592⟩,⟨(R (R Z2451 u79 79) u103 103),Z7182,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3327⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R (R (R Z5470 u42 42) u106 106) u124 124),Z1023,Z1023⟩,⟨Z1871,(R Z6478 u110 110),Z1871,Z1871⟩,⟨Z2715,Z7411,Z2715,Z2715⟩⟩,⟨⟨(R u87 Z310 87),Z3866,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u32 Z1200 32),(R (R (R Z5710 u42 42) u103 103) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2076,Z6803,Z2076,Z2076⟩,⟨(R Z2881 u64 64),Z7615,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4472 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1401 32),Z5794,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2302,Z6983,Z2302,Z2302⟩,⟨Z3072,Z7797,Z3072,Z3072⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4640 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6194,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2478 u64 64),Z7200,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3735,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1081,(R Z5535 u103 103),Z1081,Z1081⟩,⟨Z1937,Z6562,Z1937,Z1937⟩,⟨(R u117 Z2737 117),Z7437,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z3934 u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5731 u103 103),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2131 u106 106),Z6902,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2917 57),(R Z7656 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4540 u103 103),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1485,Z5970,Z1485,Z1485⟩,⟨Z2351,(R Z7018 u110 110),Z2351,Z2351⟩,⟨Z3177,Z7840,Z3177,Z3177⟩⟩,⟨⟨(R Z885 u26 26),Z4732,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1735,Z6262,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7253 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z944 87),(R (R Z5149 u42 42) u106 106),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1805,Z6338,Z1805,Z1805⟩,⟨Z2634,Z7295,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R Z5574 u124 124),Z1125,Z1125⟩,⟨Z1982,(R Z6674 u110 110),Z1982,Z1982⟩,⟨(R u53 Z2761 53),(R Z7464 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z440,Z4184,Z440,Z440⟩,⟨(R u90 Z1339 90),(R (R Z5763 u42 42) u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2234,Z6927,Z2234,Z2234⟩,⟨(R u121 Z2942 121),Z7721,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4573 u42 42) u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,⟨(R u15 Z2416 15),Z7079,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R (R Z5421 u42 42) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z6422,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,Z7365,Z2671,Z2671⟩⟩,⟨⟨(R Z254 u14 14),Z3833,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1174 87),(R (R Z5671 u42 42) u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2039,(R Z6760 u110 110),Z2039,Z2039⟩,⟨(R u53 Z2817 53),(R Z7484 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z544 u79 79),Z4364,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1376,(R (R Z5779 u42 42) u106 106),Z1376,Z1376⟩,⟨Z2267,Z6960,Z2267,Z2267⟩,⟨(R u57 Z3010 57),Z7773,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4596,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1607 32),Z6122,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2455,Z7186,Z2455,Z2455⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5499,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1885 53),Z6502,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2721 53),Z7418,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3875,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1212 87),(R (R (R (R Z5714 u42 42) u103 103) u106 106) u124 124),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2080 u103 103),Z6827,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u128 Z2893 128),Z7637,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4484,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1418 u26 26),Z5821,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2320,Z6992,Z2320,Z2320⟩,⟨(R Z3077 u64 64),Z7810,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4668,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u1 Z1668 1),Z6210,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2487,Z7224,Z2487,Z2487⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3741,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1093,(R (R Z5542 u42 42) u106 106),Z1093,Z1093⟩,⟨Z1942,Z6594,Z1942,Z1942⟩,⟨(R u117 Z2742 117),Z7441,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3971,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5740 u103 103) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6907,Z2194,Z2194⟩,⟨(R u57 Z2922 57),Z7675,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4554 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1498,Z5986,Z1498,Z1498⟩,⟨(R (R Z2371 u14 14) u42 42),Z7024,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u90 Z892 90),Z5106,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1744,(R Z6278 u110 110),Z1744,Z1744⟩,⟨Z2560,(R Z7261 u110 110),Z2560,Z2560⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,(R (R Z5153 u42 42) u106 106),Z958,Z958⟩,⟨(R Z1816 u103 103),Z6354,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2649,Z7300,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3791,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1157 87),(R Z5585 u124 124),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1998,(R Z6692 u110 110),Z1998,Z1998⟩,⟨(R u117 Z2781 117),Z7469,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z4314,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨Z1349,(R (R Z5767 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2238,Z6934,Z2238,Z2238⟩,⟨Z2946,Z7735,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4578 u42 42) u106 106) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6066,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u15 Z2420 15),Z7142,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z6442,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,Z7385,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z268 78),Z3854,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1178 87),Z5693,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2053,Z6783,Z2053,Z2053⟩,⟨(R u117 Z2834 117),Z7513,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4383 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1389,(R (R (R Z5783 u42 42) u106 106) u124 124),Z1389,Z1389⟩,⟨(R (R Z2289 u106 106) u124 124),Z6965,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),(R Z7783 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4612 u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 Z1612 32),Z6146,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2461,Z7192,Z2461,Z2461⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3724,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5524,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1914 117),Z6526,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2725 53),Z7425,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),(R Z5721 u103 103),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2095 57),Z6866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u128 Z2900 128),Z7641,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,Z5838,Z1447,Z1447⟩,⟨Z2336,Z7004,Z2336,Z2336⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7824,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4692,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z6224,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2497 128),Z7231,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1103,(R (R Z5546 u42 42) u106 106),Z1103,Z1103⟩,⟨Z1957,(R Z6614 u110 110),Z1957,Z1957⟩,⟨(R u117 Z2748 117),Z7448,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4151 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1320 90),(R (R Z5750 u103 103) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2212,Z6911,Z2212,Z2212⟩,⟨(R u57 Z2929 57),(R Z7683 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4559 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1504 32),Z6002,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2403,Z7034,Z2403,Z2403⟩,(R Z3209 u110 110)⟩,⟨⟨(R u90 Z901 90),(R (R Z5128 u42 42) u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1762 u106 106),Z6298,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2582,(R Z7268 u110 110),Z2582,Z2582⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5161,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z6374,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,Z7304,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1162 87),(R (R Z5663 u42 42) u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2002,Z6716,Z2002,Z2002⟩,⟨(R u117 Z2785 117),Z7474,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4332 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1366,(R (R (R Z5771 u42 42) u106 106) u124 124),Z1366,Z1366⟩,⟨Z2242,Z6938,Z2242,Z2242⟩,⟨(R u121 Z2977 121),Z7745,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4582 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z6078,Z1566,Z1566⟩,⟨Z2433,Z7176,Z2433,Z2433⟩,(R u128 (R (R Z3316 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5466 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z6462,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2698,Z7399,Z2698,Z2698⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨Z1182,(R Z5699 u124 124),Z1182,Z1182⟩,⟨Z2068,(R Z6789 u110 110),Z2068,Z2068⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7567,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4396,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1393,(R (R (R Z5787 u42 42) u106 106) u124 124),Z1393,Z1393⟩,⟨(R Z2293 u124 124),Z6971,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3039 121),Z7789,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z728 15),Z4626,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1620 32),Z6170,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2469,Z7196,Z2469,Z2469⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3729,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1069 117),(R Z5529 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1925,Z6542,Z1925,Z1925⟩,⟨(R u53 Z2731 53),Z7431,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3883,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5725 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2123 121),Z6892,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2904,Z7649,Z2904,Z2904⟩⟩,⟨⟨Z595,(R Z4528 u103 103),Z595,Z595⟩,⟨Z1471,Z5954,Z1471,Z1471⟩,⟨(R Z2345 u110 110),Z7009,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7833 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z859,Z4716,Z859,Z859⟩,⟨Z1712,Z6246,Z1712,Z1712⟩,⟨(R Z2502 u110 110),Z7245,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3761,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R (R Z5550 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1969,Z6634,Z1969,Z1969⟩,⟨Z2753,Z7454,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z4164,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1328 90),(R (R Z5755 u42 42) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2220,Z6915,Z2220,Z2220⟩,⟨(R u121 Z2933 121),Z7694,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4563 u42 42) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z6018,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R u15 Z2408 15),Z7048,(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R Z3234 u64 64)⟩,⟨⟨Z917,(R (R (R Z5138 u42 42) u103 103) u106 106),Z917,Z917⟩,⟨Z1771,Z6310,Z1771,Z1771⟩,⟨Z2602,Z7275,Z2602,Z2602⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,(R Z5144 u103 103),Z941,Z941⟩,⟨Z1787,Z6326,Z1787,Z1787⟩,⟨Z2611,(R Z7287 u110 110),Z2611,Z2611⟩⟩,⟨⟨Z175,Z3778,Z175,Z175⟩,⟨Z1122,Z5568,Z1122,Z1122⟩,⟨(R Z1975 u110 110),(R Z6658 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2758 53),Z7459,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4179 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1336 90),(R (R Z5760 u42 42) u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2228,Z6924,Z2228,Z2228⟩,⟨(R u121 Z2939 121),Z7702,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4568 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u90 Z1544 90),Z6042,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2413,Z7075,Z2413,Z2413⟩,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z5183,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z6410,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R Z7349 u110 110),Z2668,Z2668⟩⟩,⟨⟨(R Z250 u14 14),Z3828,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1167 87),(R (R Z5668 u42 42) u106 106),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2033,Z6755,Z2033,Z2033⟩,⟨(R u53 Z2807 53),Z7480,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z540 u79 79),Z4354,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1373,(R (R (R Z5776 u42 42) u106 106) u124 124),Z1373,Z1373⟩,⟨Z2261,Z6943,Z2261,Z2261⟩,⟨(R u57 Z3001 57),Z7760,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z4587 u42 42) u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u87 Z1594 87),Z6106,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7183,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5471 u42 42) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z6486,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2716 u124 124),Z7412,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3868,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1205 u23 23),(R (R (R Z5711 u42 42) u103 103) u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2077 u103 103),Z6820,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R Z2883 u64 64),Z7620,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z569,(R (R Z4474 u42 42) u106 106),Z569,Z569⟩,⟨Z1404,Z5795,Z1404,Z1404⟩,⟨Z2316,Z6985,Z2316,Z2316⟩,⟨(R Z3073 u64 64),Z7800,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4644,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6198,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2479 u64 64),Z7212,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3737,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R Z5536 u103 103),Z1087,Z1087⟩,⟨Z1938,Z6570,Z1938,Z1938⟩,⟨(R u117 Z2738 117),Z7438,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3955,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1274 121),(R Z5734 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,⟨(R u57 Z2918 57),Z7657,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4544 u103 103) u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1487,Z5974,Z1487,Z1487⟩,⟨Z2356,Z7019,Z2356,Z2356⟩,⟨Z3178,(R Z7843 u110 110),Z3178,Z3178⟩⟩,⟨⟨Z887,(R (R Z5092 u42 42) u106 106),Z887,Z887⟩,⟨(R Z1736 u42 42),Z6266,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7254,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z948 87),(R (R Z5150 u42 42) u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z1813 u103 103),Z6340,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2635,Z7296,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,Z5580,Z1126,Z1126⟩,⟨Z1984,Z6678,Z1984,Z1984⟩,⟨(R u53 Z2762 53),Z7465,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4186,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u90 Z1340 90),(R (R Z5764 u42 42) u106 106),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2235,(R Z6928 u110 110),Z2235,Z2235⟩,⟨(R u121 Z2943 121),Z7724,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4574 u42 42) u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1554 32),Z6054,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u15 Z2417 15),Z7080,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5430,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z6426,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,(R Z7366 u110 110),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z256 78),Z3835,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u87 Z1175 87),Z5675,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,Z6761,Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z7486,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4380 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1377,(R (R (R Z5780 u42 42) u106 106) u124 124),Z1377,Z1377⟩,⟨(R Z2268 u42 42),Z6962,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3011 57),Z7777,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4600,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1608 32),Z6126,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2456,Z7188,Z2456,Z2456⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5500 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1903 117),Z6510,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2722 53),Z7420,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3876,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u87 Z1215 87),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2081 u103 103),Z6839,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2895,Z7638,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z581 68),Z4491,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u90 Z1422 90),Z5823,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2321,(R Z6997 u110 110),Z2321,Z2321⟩,⟨(R Z3078 u64 64),(R Z7819 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4674,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1680,Z6214,Z1680,Z1680⟩,⟨(R u128 Z2488 128),Z7227,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3742,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1098,(R (R Z5543 u42 42) u106 106),Z1098,Z1098⟩,⟨Z1948,Z6602,Z1948,Z1948⟩,⟨(R u117 Z2744 117),Z7442,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4148 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1315 90),(R Z5741 u103 103),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2196,Z6908,Z2196,Z2196⟩,⟨(R u57 Z2926 57),(R Z7678 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4556 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z5990,Z1499,Z1499⟩,⟨(R (R Z2374 u14 14) u42 42),Z7025,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u90 Z895 90),Z5111,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1750,Z6282,Z1750,Z1750⟩,⟨Z2574,Z7262,Z2574,Z2574⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z961 87),(R (R (R Z5154 u42 42) u106 106) u124 124),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1817 u103 103),Z6358,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2658,Z7301,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1158 87),Z5586,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1999,(R Z6694 u110 110),Z1999,Z1999⟩,⟨(R u117 Z2782 117),(R Z7470 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4316,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨Z1358,(R (R Z5768 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2239,Z6935,Z2239,Z2239⟩,⟨(R u57 Z2947 57),Z7736,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4579 u42 42) u106 106) u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1560 32),Z6070,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u15 Z2421 15),Z7155,(R u15 Z2421 15),(R u15 Z2421 15)⟩,(R u128 (R (R Z3312 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R u68 Z1006 68),(R (R Z5461 u103 103) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z6450,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,Z7389,Z2681,Z2681⟩⟩,⟨⟨(R u78 Z269 78),Z3858,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1179 87),Z5694,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2055,Z6784,Z2055,Z2055⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7522,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4384 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1390,(R (R Z5784 u42 42) u106 106),Z1390,Z1390⟩,⟨(R Z2290 u106 106),Z6966,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z7784,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4616,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1614 32),Z6150,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2463,Z7193,Z2463,Z2463⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3725,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5525,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1917 117),Z6534,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2726 53),Z7428,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3880,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),(R (R Z5722 u103 103) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z6869,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2901,Z7643,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1450,Z5839,Z1450,Z1450⟩,⟨Z2339,(R Z7005 u110 110),Z2339,Z2339⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7825,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4694,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6226,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z7232,Z2498,Z2498⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3758,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,(R (R Z5547 u42 42) u106 106),Z1105,Z1105⟩,⟨Z1962,Z6618,Z1962,Z1962⟩,⟨(R u117 Z2749 117),(R Z7449 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4152 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1325 90),(R (R Z5751 u103 103) u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2215,Z6912,Z2215,Z2215⟩,⟨(R u121 Z2930 121),Z7688,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4560 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1509,Z6006,Z1509,Z1509⟩,⟨Z2404,Z7038,Z2404,Z2404⟩,Z3211⟩,⟨⟨(R u90 Z905 90),Z5131,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1763 u106 106),Z6302,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,Z7269,Z2585,Z2585⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),(R Z5169 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),Z6378,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,Z7305,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1163 87),(R (R Z5664 u42 42) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2003,Z6719,Z2003,Z2003⟩,⟨(R u117 Z2786 117),(R Z7475 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z517,Z4340,Z517,Z517⟩,⟨Z1367,(R (R Z5772 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2248,Z6939,Z2248,Z2248⟩,⟨(R u121 (R u90 Z2979 90) 121),Z7749,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4583 u42 42) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1569 15),Z6082,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2439,Z7179,Z2439,Z2439⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5467 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z6466,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2699,Z7401,Z2699,Z2699⟩⟩,⟨⟨(R u15 Z290 15),Z3862,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1193 32),Z5707,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2070,Z6790,Z2070,Z2070⟩,⟨Z2859,Z7576,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z561 4),(R Z4412 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1394,(R (R Z5788 u42 42) u106 106),Z1394,Z1394⟩,⟨(R (R Z2294 u106 106) u124 124),Z6973,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),(R Z7791 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z730 15),Z4628,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1623 32),Z6174,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2472,Z7197,Z2472,Z2472⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3730,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1076,Z5530,Z1076,Z1076⟩,⟨Z1928,Z6546,Z1928,Z1928⟩,⟨(R u53 Z2732 53),Z7432,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3884,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5728 u103 103),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2125 121),Z6898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z2905 128),Z7650,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z599,(R Z4532 u103 103),Z599,Z599⟩,⟨Z1472,Z5958,Z1472,Z1472⟩,⟨(R Z2346 u110 110),Z7010,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7834,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,Z4719,Z864,Z864⟩,⟨Z1718,Z6250,Z1718,Z1718⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7248,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,(R Z5556 u124 124),Z1115,Z1115⟩,⟨(R Z1971 u110 110),(R Z6638 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2754 53),Z7455,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4167,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1329 90),(R (R Z5756 u42 42) u106 106),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2222,Z6917,Z2222,Z2222⟩,⟨(R u121 Z2934 121),Z7695,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4564 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u90 Z1533 90),Z6022,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2409,Z7050,Z2409,Z2409⟩,(R Z3235 u64 64)⟩,⟨⟨Z921,(R Z5139 u103 103),Z921,Z921⟩,⟨Z1773,Z6312,Z1773,Z1773⟩,⟨Z2607,(R Z7279 u110 110),Z2607,Z2607⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z942 u23 23),(R (R Z5145 u103 103) u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1788,Z6330,Z1788,Z1788⟩,⟨Z2613,Z7290,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1123,Z5571,Z1123,Z1123⟩,⟨(R Z1976 u110 110),Z6662,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2759 53),Z7461,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4180 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1337 90),(R (R Z5761 u42 42) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2230,Z6925,Z2230,Z2230⟩,⟨(R u121 Z2940 121),Z7703,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4570 u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z6046,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨(R u15 Z2414 15),Z7076,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3623,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5192,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z6414,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,Z7353,Z2669,Z2669⟩⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨(R u87 Z1169 87),(R (R (R Z5669 u42 42) u106 106) u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2034,Z6756,Z2034,Z2034⟩,⟨(R u53 Z2808 53),Z7481,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z541 u79 79),Z4356,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1374,(R (R Z5777 u42 42) u106 106),Z1374,Z1374⟩,⟨(R Z2264 u42 42),Z6944,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3002 57),(R Z7763 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4588 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u87 Z1597 87),Z6110,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7184 u110 110),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨(R u53 Z1041 53),(R (R Z5472 u42 42) u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),Z6494,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2717 u124 124),Z7413,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R u87 Z1209 87),(R (R (R Z5712 u42 42) u103 103) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R Z2078 u103 103),Z6823,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2885 u64 64),Z7633,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4475 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1412 32),Z5813,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2318,Z6989,Z2318,Z2318⟩,⟨(R Z3074 u64 64),Z7803,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4648,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨Z2485,Z7216,Z2485,Z2485⟩,Z3408⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3738,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,(R Z5538 u103 103),Z1088,Z1088⟩,⟨Z1939,Z6578,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z7439,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3958,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1276 121),(R Z5738 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,Z6905,Z2191,Z2191⟩,⟨(R u57 Z2920 57),Z7670,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4548 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,Z5978,Z1495,Z1495⟩,⟨Z2362,Z7020,Z2362,Z2362⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z888 u26 26),Z5098,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1738 u42 42),Z6270,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7259,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z954 87),(R (R Z5151 u42 42) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1814 u103 103),Z6342,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2639,Z7298,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,Z5583,Z1127,Z1127⟩,⟨Z1986,Z6682,Z1986,Z1986⟩,⟨(R u53 Z2763 53),Z7466,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4187,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1341,(R (R (R Z5765 u42 42) u106 106) u124 124),Z1341,Z1341⟩,⟨Z2236,Z6929,Z2236,Z2236⟩,⟨(R u121 Z2944 121),Z7733,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4576 u42 42) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z6058,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2418,Z7119,Z2418,Z2418⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5444 u42 42) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z6430,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z7367,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z262 78),Z3837,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1176 87),(R Z5684 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2046,Z6779,Z2046,Z2046⟩,⟨(R u53 Z2820 53),Z7503,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z546,(R (R Z4381 u42 42) u106 106),Z546,Z546⟩,⟨Z1384,(R (R Z5781 u42 42) u106 106),Z1384,Z1384⟩,⟨Z2273,Z6963,Z2273,Z2273⟩,⟨(R u57 Z3012 57),Z7779,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4604,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1609 32),Z6138,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2458,Z7190,Z2458,Z2458⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5521 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z6514,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2723 53),Z7423,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u87 Z1218 87),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2082,Z6845,Z2082,Z2082⟩,⟨(R u128 Z2896 128),(R Z7639 u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4496,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u90 Z1423 90),Z5834,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2332,Z6998,Z2332,Z2332⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7820,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z6218 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z7228,Z2489,Z2489⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3745,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1100,(R (R Z5544 u42 42) u106 106),Z1100,Z1100⟩,⟨Z1951,Z6606,Z1951,Z1951⟩,⟨(R u117 Z2745 117),Z7444,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4149 u42 42) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1316 90),(R (R Z5744 u103 103) u124 124),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2198,Z6909,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z7679,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4557 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,Z5994,Z1500,Z1500⟩,⟨Z2401,Z7028,Z2401,Z2401⟩,Z3183⟩,⟨⟨Z897,Z5113,Z897,Z897⟩,⟨(R Z1760 u106 106),Z6286,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2576,Z7263,Z2576,Z2576⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z967,(R (R Z5155 u42 42) u106 106),Z967,Z967⟩,⟨Z1818,Z6362,Z1818,Z1818⟩,⟨Z2660,Z7302,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3800,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1160 87),(R (R (R Z5653 u42 42) u103 103) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2000,Z6702,Z2000,Z2000⟩,⟨(R u117 Z2783 117),Z7471,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,(R Z4328 u103 103),Z493,Z493⟩,⟨Z1363,(R (R Z5769 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2240,Z6936,Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R Z7737 u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4580 u42 42) u106 106) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6074,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2428,Z7160,Z2428,Z2428⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3645,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z5464 u42 42) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z6454,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2689,(R Z7392 u110 110),Z2689,Z2689⟩⟩,⟨⟨(R u78 Z274 78),Z3859,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1180 87),(R Z5695 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2056,Z6785,Z2056,Z2056⟩,⟨(R u117 Z2843 117),Z7528,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4388,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1391,(R (R Z5785 u42 42) u106 106),Z1391,Z1391⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6967 u110 110),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),(R Z7787 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4620,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1617 32),(R Z6154 u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2465,Z7194,Z2465,Z2465⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3726,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5526,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1919 u103 103),Z6536,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2728 53),Z7429,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R Z5723 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2102 57),Z6884,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z2902 128),Z7646,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4520 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1469,Z5843,Z1469,Z1469⟩,⟨(R Z2342 u110 110),Z7006,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7827 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4696,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6234,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2499 128),Z7235,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3759,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R (R (R Z5548 u42 42) u106 106) u124 124),Z1108,Z1108⟩,⟨Z1963,Z6622,Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z7450,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1326 90),(R (R Z5753 u42 42) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2217,(R Z6913 u110 110),Z2217,Z2217⟩,⟨(R u121 Z2931 121),Z7691,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4561 u42 42) u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1515 32),Z6010,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u15 Z2405 15),Z7042,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u90 Z908 90),Z5134,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1764 u106 106),Z6304,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2598,Z7272,Z2598,Z2598⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),Z5171,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z6386 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,Z7334,Z2665,Z2665⟩⟩,⟨⟨Z225,Z3823,Z225,Z225⟩,⟨(R u87 Z1164 87),(R (R Z5665 u42 42) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2030,Z6728,Z2030,Z2030⟩,⟨(R u117 Z2787 117),Z7476,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z522,Z4344,Z522,Z522⟩,⟨Z1368,(R (R Z5773 u42 42) u106 106),Z1368,Z1368⟩,⟨Z2250,Z6940,Z2250,Z2250⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7751,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4584 u42 42) u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u15 Z1572 15),(R Z6086 u110 110),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7180,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5468 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z6470,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2713 u124 124),Z7404,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u15 Z296 15),Z3863,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1196 32),(R (R (R Z5708 u42 42) u103 103) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2071,Z6791,Z2071,Z2071⟩,⟨Z2878,Z7586,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),Z4416,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1399 32),Z5792,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7792 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6186,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2475 u64 64),(R Z7198 u110 110),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3732,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1077,(R (R (R Z5532 u42 42) u103 103) u106 106),Z1077,Z1077⟩,⟨Z1929,Z6550,Z1929,Z1929⟩,⟨(R u53 Z2735 53),Z7434,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5729 u103 103) u124 124),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2126 121),Z6899,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,Z7654,Z2908,Z2908⟩⟩,⟨⟨(R u15 Z611 15),(R Z4536 u103 103),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1473,Z5962,Z1473,Z1473⟩,⟨Z2347,Z7013,Z2347,Z2347⟩,⟨Z3158,(R Z7837 u110 110),Z3158,Z3158⟩⟩,⟨⟨Z871,(R Z4724 u124 124),Z871,Z871⟩,⟨Z1724,Z6254,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7250,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z5559,Z1116,Z1116⟩,⟨(R Z1972 u110 110),Z6642,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2755 53),Z7456,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4171,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1330 90),(R (R Z5757 u42 42) u106 106),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2223,Z6920,Z2223,Z2223⟩,⟨(R u121 Z2936 121),Z7699,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4565 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1534 78),Z6030,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u15 Z2410 15),Z7070,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3237⟩,⟨⟨Z926,(R Z5141 u103 103),Z926,Z926⟩,⟨Z1776,Z6314,Z1776,Z1776⟩,⟨Z2608,Z7280,Z2608,Z2608⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z943 u23 23),(R (R Z5148 u42 42) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1789,(R Z6334 u110 110),Z1789,Z1789⟩,⟨Z2623,Z7293,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3783,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1124,Z5573,Z1124,Z1124⟩,⟨Z1981,Z6666,Z1981,Z1981⟩,⟨(R u53 Z2760 53),Z7462,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z436,Z4183,Z436,Z436⟩,⟨(R u90 Z1338 90),(R (R Z5762 u42 42) u106 106),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2233,Z6926,Z2233,Z2233⟩,⟨(R u121 Z2941 121),Z7720,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4572 u42 42) u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1546 78),Z6050,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2415,Z7077,Z2415,Z2415⟩,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z5419,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z6418,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,Z7364,Z2670,Z2670⟩⟩,⟨⟨(R Z253 u14 14),Z3830,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u87 Z1172 87),(R (R Z5670 u42 42) u106 106),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2038,Z6758,Z2038,Z2038⟩,⟨(R u53 Z2809 53),(R Z7483 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z543,(R Z4360 u124 124),Z543,Z543⟩,⟨Z1375,(R (R Z5778 u42 42) u106 106),Z1375,Z1375⟩,⟨(R Z2266 u42 42),Z6957,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3003 57),Z7766,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4592,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6114,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2454,Z7185,Z2454,Z2454⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),Z5494,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1883 53),Z6498,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R Z2718 u124 124),Z7417,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3874,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1211 87),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2079 u103 103),Z6826,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2890 128),Z7634,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4476 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1413 32),(R Z5815 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2319,Z6990,Z2319,Z2319⟩,⟨(R Z3075 u64 64),Z7805,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4656,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2486 128),Z7221,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3739,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1090,(R (R Z5539 u103 103) u124 124),Z1090,Z1090⟩,⟨Z1941,(R Z6586 u110 110),Z1941,Z1941⟩,⟨(R u117 Z2741 117),(R Z7440 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3966,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R Z5739 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6906,Z2193,Z2193⟩,⟨(R u57 Z2921 57),(R Z7674 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4552 u103 103),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1496,Z5982,Z1496,Z1496⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7023 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z890 u26 26),(R (R Z5105 u42 42) u106 106),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1741,Z6274,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7260,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z956 87),(R (R Z5152 u42 42) u106 106),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1815,Z6350,Z1815,Z1815⟩,⟨Z2648,Z7299,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,(R Z5584 u124 124),Z1128,Z1128⟩,⟨Z1995,(R Z6690 u110 110),Z1995,Z1995⟩,⟨(R u117 Z2780 117),Z7468,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),Z4188,(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1346,(R (R Z5766 u42 42) u106 106),Z1346,Z1346⟩,⟨Z2237,Z6930,Z2237,Z2237⟩,⟨(R u121 Z2945 121),Z7734,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z4577 u42 42) u106 106) u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1557 32),Z6062,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u15 Z2419 15),Z7128,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R Z5451 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z6434 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z7380,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z263 78),Z3841,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1177 87),Z5685,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2052,Z6781,Z2052,Z2052⟩,⟨(R u117 Z2833 117),Z7509,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4382 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1388,(R (R Z5782 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2275,Z6964,Z2275,Z2275⟩,⟨(R u57 Z3013 57),Z7782,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z721 15),Z4608,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u32 Z1611 32),Z6142,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2459,Z7191,Z2459,Z2459⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3722,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5522 u42 42) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1907 117),(R Z6518 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z7424,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1224,(R Z5719 u103 103),Z1224,Z1224⟩,⟨Z2083,Z6853,Z2083,Z2083⟩,⟨(R u128 Z2899 128),Z7640,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4508,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5836 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7821,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z6222,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2490 128),Z7229,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3746,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1101,(R (R Z5545 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1954,Z6610,Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z7447,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z387,(R (R Z4150 u42 42) u106 106),Z387,Z387⟩,⟨(R u90 Z1317 90),(R Z5745 u103 103),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2207,Z6910,Z2207,Z2207⟩,⟨(R u57 Z2928 57),(R Z7682 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4558 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1502 32),Z5998,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2402,(R Z7031 u110 110),Z2402,Z2402⟩,(R u128 Z3199 128)⟩,⟨⟨(R u90 Z899 90),Z5114,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1761,Z6294,Z1761,Z1761⟩,⟨Z2581,Z7266,Z2581,Z2581⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z5156 u42 42) u106 106),Z970,Z970⟩,⟨(R u4 Z1822 4),Z6370,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z7303 u110 110),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1161 87),(R Z5655 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2001,Z6714,Z2001,Z2001⟩,⟨(R u117 Z2784 117),Z7472,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4330 u42 42) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1364,(R (R Z5770 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2241,Z6937,Z2241,Z2241⟩,⟨(R u57 Z2951 57),Z7739,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4581 u42 42) u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1565 15),Z6077,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2430,Z7173,Z2430,Z2430⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5465 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),Z6456,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2693,Z7395,Z2693,Z2693⟩⟩,⟨⟨Z277,Z3860,Z277,Z277⟩,⟨(R u87 Z1181 87),Z5698,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2067,Z6787,Z2067,Z2067⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7536,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1392,(R (R (R Z5786 u42 42) u106 106) u124 124),Z1392,Z1392⟩,⟨(R (R Z2292 u106 106) u124 124),Z6968,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3038 121),Z7788,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z725 15),Z4624,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1618 32),Z6162,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2467,Z7195,Z2467,Z2467⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3727,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),Z5528,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,Z6538,Z1924,Z1924⟩,⟨(R u53 Z2729 53),(R Z7430 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R Z5724 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2121 121),Z6886,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2903 128),Z7647,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4524 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,(R Z5854 u124 124),Z1470,Z1470⟩,⟨(R Z2344 u110 110),Z7007,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7830,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6238,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2500 128),Z7241,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3760,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,(R (R Z5549 u42 42) u106 106),Z1113,Z1113⟩,⟨Z1966,Z6630,Z1966,Z1966⟩,⟨(R u117 Z2752 117),Z7451,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z410,Z4160,Z410,Z410⟩,⟨(R u90 Z1327 90),(R (R Z5754 u42 42) u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2219,Z6914,Z2219,Z2219⟩,⟨(R u121 Z2932 121),Z7692,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4562 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u90 Z1531 90),(R Z6014 u110 110),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2406,Z7044,Z2406,Z2406⟩,(R Z3233 u64 64)⟩,⟨⟨Z913,Z5137,Z913,Z913⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨Z2601,(R Z7274 u110 110),Z2601,Z2601⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),Z5174,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z6394,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,Z7340,Z2666,Z2666⟩⟩,⟨⟨Z228,Z3826,Z228,Z228⟩,⟨(R u87 Z1165 87),(R (R Z5666 u42 42) u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2031,Z6745,Z2031,Z2031⟩,⟨(R u117 Z2788 117),Z7477,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z529,Z4346,Z529,Z529⟩,⟨Z1370,(R (R Z5774 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2252,Z6941,Z2252,Z2252⟩,⟨Z2999,(R Z7755 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4585 u42 42) u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u87 Z1590 87),Z6090,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2450 u79 79),Z7181,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3682,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5469 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1865,Z6474,Z1865,Z1865⟩,⟨(R Z2714 u124 124),Z7408,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z304 u23 23),Z3864,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u32 Z1197 32),(R (R (R Z5709 u42 42) u103 103) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2073,Z6797,Z2073,Z2073⟩,⟨(R Z2880 u64 64),Z7588,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4420,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1400 32),(R Z5793 u124 124),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2299,Z6979,Z2299,Z2299⟩,⟨Z3062,Z7794,Z3062,Z3062⟩⟩,⟨⟨Z758,Z4636,Z758,Z758⟩,⟨(R (R u32 Z1629 32) u64 64),Z6190,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2477 u64 64),Z7199,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3733,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1078,(R Z5534 u103 103),Z1078,Z1078⟩,⟨Z1935,(R Z6554 u110 110),Z1935,Z1935⟩,⟨(R u53 Z2736 53),Z7435,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5730 u103 103),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2128 121),Z6901,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z7655,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4538 u103 103),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1476,Z5966,Z1476,Z1476⟩,⟨Z2350,Z7016,Z2350,Z2350⟩,⟨Z3175,(R Z7838 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z877,(R Z4728 u124 124),Z877,Z877⟩,⟨(R Z1734 u42 42),Z6258,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7252,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3775,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1118,Z5562,Z1118,Z1118⟩,⟨Z1973,Z6646,Z1973,Z1973⟩,⟨(R u53 Z2756 53),(R Z7457 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4173,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1331 90),(R (R (R Z5758 u42 42) u106 106) u124 124),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2224,Z6921,Z2224,Z2224⟩,⟨(R u121 Z2937 121),Z7700,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4566 u42 42) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),Z6034,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u15 Z2411 15),Z7071,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u128 Z3243 128)⟩,⟨⟨(R Z938 u23 23),(R Z5142 u103 103),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1777,Z6318,Z1777,Z1777⟩,⟨Z2609,Z7284,Z2609,Z2609⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31592 ok31592)
