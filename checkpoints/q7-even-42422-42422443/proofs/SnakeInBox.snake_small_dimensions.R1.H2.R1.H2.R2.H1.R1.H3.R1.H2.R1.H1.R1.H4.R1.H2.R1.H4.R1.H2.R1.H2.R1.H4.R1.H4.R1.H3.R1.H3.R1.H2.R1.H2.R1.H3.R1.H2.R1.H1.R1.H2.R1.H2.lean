import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23862 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927837189810274350) (lf 90117) (lf 90117)) (node (lf 10805829785) (lf 1080959576402952238) (lf 10805829785) (lf 10805829785)) (node (lf 44535388872717) (lf 5903633721598635327502) (lf 44535388872717) (lf 44535388872717)) (lf 2007157)) (node (node (lf 1646737) (lf 139647037456460) (lf 1646737) (lf 1646737)) (node (lf 12550758539) (lf 1144031961552699468) (lf 12550758539) (lf 12550758539)) (node (lf 47834326425623) (lf 1153006177068728342) (lf 47834326425623) (lf 47834326425623)) (lf 3178761)) (node (node (lf 11879587985) (lf 6862972508620426952734) (lf 11879587985) (lf 11879587985)) (node (lf 9002839869819446395028) (lf 1022407285298987028) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 128108474179749) (lf 140749837697056) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 50031738707979) (lf 102260621656108) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1022435875420307518) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 999917876343930928) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1204359) (lf 98964972994612) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 102262903357494) (lf 125906229469349) (lf 125906229469349)) (node (lf 122609439694991) (lf 999887087736193038) (lf 122609439694991) (lf 122609439694991)) (lf 8523800663)) (node (node (lf 11476787339) (lf 1026938371845161046) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 117655797973078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 135804653068439) (lf 936849887629803542) (lf 135804653068439) (lf 135804653068439)) (lf 3178773)) (node (node (lf 12013756563) (lf 9371783745845017919518) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1022435873004388378) (lf 105015911276699) (lf 105015911276699)) (node (lf 1908841) (lf 999913477223612448) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 1269901) (lf 113258019799084) (lf 1269901) (lf 1269901)) (node (lf 1026930679425286276) (lf 972891875365814352) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718415) (lf 122060287705176) (lf 17114718415) (lf 17114718415)) (lf 86870344433694))) (node (node (node (lf 1220741) (lf 9060679734) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 125352647884854) (lf 127005338427555) (lf 127005338427555)) (node (lf 7583965257) (lf 999917874062229518) (lf 7583965257) (lf 7583965257)) (lf 1007675)) (node (node (lf 81605370723237347941498886) (lf 1035953267681312868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 1080990362728530022) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1558312547387064394) (lf 828750302701420570) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3408159)) (node (node (lf 1237015) (lf 927837185984806956) (lf 1237015) (lf 1237015)) (node (lf 8389042221) (lf 1022424878559035428) (lf 8389042221) (lf 8389042221)) (node (lf 1080992018976014504) (lf 828759099599880230) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3514795)) (node (node (lf 34636696838159) (lf 1144039658134208556) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 1152999579327774732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303419314385) (lf 1153035867104346182) (lf 141303419314385) (lf 141303419314385)) (lf 86870345056286))) (node (node (node (lf 335889) (lf 102262903357445) (lf 335889) (lf 335889)) (node (lf 15637749927) (lf 963872583160873018) (lf 15637749927) (lf 15637749927)) (node (lf 1728659) (lf 999895884231999508) (lf 1728659) (lf 1728659)) (lf 9445881521099734106302)) (node (node (lf 2214731791) (lf 139646903238780) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 1022424876948422668) (lf 1466419) (lf 1466419)) (node (lf 23622975520) (lf 828752502127362080) (lf 23622975520) (lf 23622975520)) (lf 3408183)) (node (node (lf 2214797333) (lf 98964368425004) (lf 2214797333) (lf 2214797333)) (node (lf 69823216672799) (lf 124809469362224) (lf 69823216672799) (lf 69823216672799)) (node (lf 1859787) (lf 936849889374634032) (lf 1859787) (lf 1859787)) (lf 3441009)) (node (node (lf 105014032031887) (lf 963865983540887598) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 999895883695128588) (lf 14564270279) (lf 14564270279)) (lf 679987) (lf 8926216236)))) (node (node (node (node (lf 548871) (lf 95666572296238) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 7600896326860307644468) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 7674521152677973508110) (lf 1695823) (lf 1695823)) (lf 8389566565)) (node (node (lf 7379454317793767374980) (lf 113258758094926) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 125352647884876) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419007622332438) (lf 7674566193072293806102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293449)) (node (node (lf 1204243) (lf 783713204902936606) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 124809469132820) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003074083391570215076) (lf 7969849211738563002400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)) (node (node (lf 10671579275) (lf 102262634922028) (lf 10671579275) (lf 10671579275)) (node (lf 13624729795) (lf 140754334236734) (lf 13624729795) (lf 13624729795)) (node (lf 7449927759) (lf 1153049059767681072) (lf 7449927759) (lf 7449927759)) (lf 3441021))) (node (node (node (lf 1335435) (lf 102263641554998) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 8322121782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8781587041621250719886) (lf 7674638246268285353998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986667575)) (node (node (lf 7453250302387237781643) (lf 117656670666838) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1035945570361720918) (lf 97318524510351) (lf 97318524510351)) (node (lf 9076770979996205891734) (lf 7674701301061115166742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293461)) (node (node (lf 10182836929063844724740) (lf 963857187716382750) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126004372998013082) (lf 124806919094304) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500754985) (lf 1153040262600785952) (lf 66527500754985) (lf 66527500754985)) (lf 3359067)) (node (node (lf 1220749) (lf 117655797940268) (lf 1220749) (lf 1220749)) (node (lf 56630687948871) (lf 140751447810128) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454063665) (lf 140753059119208) (lf 62129454063665) (lf 62129454063665)) (lf 810734803405406238))) (node (node (node (lf 122887) (lf 139647037456438) (lf 122887) (lf 122887)) (node (lf 1035923583082487942) (lf 131949717749814) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132505178595473) (lf 7969669061156398088212) (lf 132505178595473) (lf 132505178595473)) (lf 2089087)) (node (node (lf 113811198713999) (lf 125353252061284) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719401) (lf 139646433460344) (lf 3288719401) (lf 3288719401)) (node (lf 140202699579599) (lf 1153018271965249562) (lf 140202699579599) (lf 140202699579599)) (lf 3227941)) (node (node (lf 84023517546404981246148614) (lf 95665565057068) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341791) (lf 101166210834470) (lf 4228341791) (lf 4228341791)) (node (lf 909355) (lf 891813892429758502) (lf 909355) (lf 909355)) (lf 3359079)) (node (node (lf 88521357615247) (lf 1144046255204073516) (lf 88521357615247) (lf 88521357615247)) (node (lf 4899528773) (lf 1153003977374351372) (lf 4899528773) (lf 4899528773)) (node (lf 9445818464107210014928) (lf 999917878491414608) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 1144001175697211422))) (node (node (node (lf 79791760605869320014184452) (lf 1144016568860000314) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1026922977944174650) (lf 12416589993) (lf 12416589993)) (node (lf 14564352197) (lf 140749837598740) (lf 14564352197) (lf 14564352197)) (lf 17249059056)) (node (node (lf 3288473613) (lf 86865042833438) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 124809469067276) (lf 12148170915) (lf 12148170915)) (node (lf 1876195) (lf 8560036935707285307424) (lf 1876195) (lf 1876195)) (lf 3522871)) (node (node (lf 10805780631) (lf 113254932594732) (lf 10805780631) (lf 10805780631)) (node (lf 140200551768223) (lf 140754334122032) (lf 140200551768223) (lf 140200551768223)) (node (lf 1663147) (lf 140749837828144) (lf 1663147) (lf 1663147)) (lf 3391859)) (node (node (lf 122606218043535) (lf 8855364992568851546158) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012101) (lf 1044936278015803404) (lf 15638012101) (lf 15638012101)) (lf 2007251) (lf 131950321729580)))) (node (node (node (node (lf 286739) (lf 98965106638900) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 927840487606960180) (lf 11476983971) (lf 11476983971)) (node (lf 12322920481182758551566) (lf 828747003361181710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16443547829)) (node (node (lf 2885787659) (lf 113258624122958) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 8322482252) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 1153009475603660822) (lf 122610110881943) (lf 122610110881943)) (lf 3244301)) (node (node (lf 5570207763) (lf 86869740535838) (lf 5570207763) (lf 5570207763)) (node (lf 12416614552) (lf 1022425977131155478) (lf 12416614552) (lf 12416614552)) (node (lf 108203214782563847118798886) (lf 7305793446681575456800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440975)) (node (node (lf 102815008776339) (lf 6040420396) (lf 102815008776339) (lf 102815008776339)) (node (lf 55530236715075) (lf 124809469526084) (lf 55530236715075) (lf 55530236715075)) (node (lf 7449731119) (lf 122058542874686) (lf 7449731119) (lf 7449731119)) (lf 3359103))) (node (node (node (lf 1597603) (lf 113258757996598) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 113258019799094) (lf 56628003282983) (lf 56628003282983)) (node (lf 1712209) (lf 122058139877390) (lf 1712209) (lf 1712209)) (lf 13872496543863466164312)) (node (node (lf 81000834017446539126980612) (lf 126452897726554) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 125352647884890) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120901719) (lf 999907978994302998) (lf 8120901719) (lf 8120901719)) (lf 3227927)) (node (node (lf 1243022086067363844) (lf 1026907584512950302) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 483373) (lf 1022425977802244128) (lf 483373) (lf 483373)) (node (lf 132506789404841) (lf 999895885305741348) (lf 132506789404841) (lf 132506789404841)) (lf 3490139)) (node (node (lf 18144022454287) (lf 131948912263212) (lf 18144022454287) (lf 18144022454287)) (node (lf 98531217821735768226848774) (lf 140752723837016) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192074417) (lf 999917877283455038) (lf 132507192074417) (lf 132507192074417)) (lf 86870344695838))) (node (node (node (lf 1171591) (lf 927843786880041018) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 1080966172667117626) (lf 3288670247) (lf 3288670247)) (node (lf 131955422773392) (lf 828750302298767380) (lf 131955422773392) (lf 131955422773392)) (lf 1720444884832075838)) (node (node (lf 113811198828687) (lf 126452763689062) (lf 113811198828687) (lf 113811198828687)) (node (lf 91882494582086001678942224) (lf 1022399588180606988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 139652943757518) (lf 1044936278955327514) (lf 139652943757518) (lf 139652943757518)) (lf 3211559)) (node (node (lf 7895918115861830975622) (lf 837768490630152236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 1022435873809694758) (lf 8523341879) (lf 8523341879)) (node (lf 1958125) (lf 140749837746214) (lf 1958125) (lf 1958125)) (lf 3359083)) (node (node (lf 105014166282391) (lf 810743594062610478) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416069) (lf 7231844329804901122060) (lf 5436416069) (lf 5436416069)) (node (lf 9445818464106941382832) (lf 140752388292696) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 9060139052))) (node (node (node (lf 1384583) (lf 9060433996) (lf 1384583) (lf 1384583)) (node (lf 3154485291) (lf 1144016568390221882) (lf 3154485291) (lf 3154485291)) (node (lf 2007257) (lf 999913476418306068) (lf 2007257) (lf 2007257)) (lf 2105584)) (node (node (lf 5436219409) (lf 86867458752542) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 1022413881966198798) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1876069) (lf 7674638256163890004000) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 12416393365) (lf 126450682740780) (lf 12416393365) (lf 12416393365)) (node (lf 1144019321196232862) (lf 124809066774616) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584194605) (lf 1153025970023153712) (lf 7584194605) (lf 7584194605)) (lf 3375481)) (node (node (lf 8191075032088930599054) (lf 8486466139891008454702) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 1153035863212032012) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 9060679724)))) (node (node (node (node (lf 1138821) (lf 98965106933812) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 98964368982068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609573945543) (lf 828750301896114190) (lf 122609573945543) (lf 122609573945543)) (lf 8121147495)) (node (node (lf 10403029131) (lf 1144027564110495822) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 1035941172315209806) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976631495) (lf 1153012774138593302) (lf 122609976631495) (lf 122609976631495)) (lf 3211535)) (node (node (lf 10403094675) (lf 837756398149779486) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 140752723296278) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394310) (lf 1153029267484344352) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211601)) (node (node (lf 10805797005) (lf 8322121772) (lf 10805797005) (lf 10805797005)) (node (lf 11953940559313576148996) (lf 1022435875957178438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194287) (lf 122059079745606) (lf 16175194287) (lf 16175194287)) (lf 3473791))) (node (node (node (lf 172037) (lf 9060433974) (lf 172037) (lf 172037)) (node (lf 88858040197222780681601030) (lf 8053801014) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7583965263) (lf 1153025967741452302) (lf 7583965263) (lf 7583965263)) (lf 1693419988130267224)) (node (node (lf 25840603766799) (lf 8926494810) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 139646433460314) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12691900403601495359512) (lf 999917874599100438) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3162395)) (node (node (lf 12147957909) (lf 86869741076510) (lf 12147957909) (lf 12147957909)) (node (lf 8389091373) (lf 1044959918857977888) (lf 8389091373) (lf 8389091373)) (node (lf 1080992019110461608) (lf 140749837729828) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408225)) (node (node (lf 34636831121423) (lf 1035953265466703916) (lf 34636831121423) (lf 34636831121423)) (node (lf 127008023044291) (lf 140753059471464) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507057856689) (lf 1153035866970128452) (lf 132507057856689) (lf 132507057856689)) (lf 963857190736281630))) (node (node (node (lf 598023) (lf 102263641817146) (lf 598023) (lf 598023)) (node (lf 7046832169) (lf 927843785873408058) (lf 7046832169) (lf 7046832169)) (node (lf 6107619411) (lf 8560009907512451268628) (lf 6107619411) (lf 6107619411)) (lf 141304358887647)) (node (node (lf 7600842271574581174406) (lf 8926494840) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131953275027624) (lf 1022408384273760268) (lf 131953275027624) (lf 131953275027624)) (node (lf 1144036915261587614) (lf 999917874867535898) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3440943)) (node (node (lf 1253401) (lf 98962086723628) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 124806919225392) (lf 34638576148527) (lf 34638576148527)) (node (lf 1958115) (lf 999913477626265638) (lf 1958115) (lf 1958115)) (lf 3506539)) (node (node (lf 122608365609119) (lf 95665833558062) (lf 122608365609119) (lf 122608365609119)) (node (lf 7047094345) (lf 999889286625263628) (lf 7047094345) (lf 7047094345)) (lf 958547) (lf 8926101548))) (node (node (node (lf 1384581) (lf 9060679756) (lf 1384581) (lf 1384581)) (node (lf 11745452195) (lf 1144027563506122828) (lf 11745452195) (lf 11745452195)) (node (lf 1613973) (lf 1153049057888632852) (lf 1613973) (lf 1613973)) (lf 3416479)) (node (node (lf 14026940559) (lf 86869472018462) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 124809469083662) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076771388835266596) (lf 936849888300892192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205)) (node (node (lf 1269787) (lf 139646432886828) (lf 1269787) (lf 1269787)) (node (lf 4228259873) (lf 17181728952) (lf 4228259873) (lf 4228259873)) (node (lf 8389501005) (lf 8560181059691454447664) (lf 8389501005) (lf 8389501005)) (lf 3473785)) (node (node (lf 8191210140077751713934) (lf 95665833852974) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893198019) (lf 1153049057351761932) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 139646903238700))))) (node (node (node (node (node (lf 155653) (lf 963865986829303854) (lf 155653) (lf 155653)) (node (lf 10805829777) (lf 9372026949020989390894) (lf 10805829777) (lf 10805829777)) (node (lf 12249124497688531386436) (lf 828744804337893390) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 8389599349)) (node (node (lf 1384601) (lf 963883578881130574) (lf 1384601) (lf 1384601)) (node (lf 837765199679471754) (lf 125351037190220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104419557713788998) (lf 828750302432985110) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3211529)) (node (node (lf 14027071633) (lf 783713201681711134) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 1022424877485293588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003074085041039229124) (lf 7231979448788838760480) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211591)) (node (node (lf 10404224882845061103626) (lf 1026922976333217836) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 124809469476926) (lf 5033746499) (lf 5033746499)) (node (lf 8523751535) (lf 1153040263674527792) (lf 8523751535) (lf 8523751535)) (lf 3375485))) (node (node (node (lf 1335431) (lf 98965107212340) (lf 1335431) (lf 1335431)) (node (lf 810740302977712260) (lf 1144016568389681206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 122609439662223) (lf 1153009475066789902) (lf 122609439662223) (lf 122609439662223)) (lf 8523800631)) (node (node (lf 13624270987) (lf 1035945571099918422) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 117656066408534) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798002144061571270) (lf 122058139942934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157)) (node (node (lf 14161240211) (lf 86869740716062) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1022407286104293408) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243941) (lf 8560226086891635212320) (lf 62129454243941) (lf 62129454243941)) (lf 3490135)) (node (node (lf 10805747853) (lf 117653784674348) (lf 10805747853) (lf 10805747853)) (node (lf 1630279) (lf 1022435876628267088) (lf 1630279) (lf 1630279)) (node (lf 17114718383) (lf 140751985377368) (lf 17114718383) (lf 17114718383)) (lf 86870478651422))) (node (node (node (lf 1351813) (lf 8926494774) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 126451891093558) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7583965201) (lf 1153040261392826382) (lf 7583965201) (lf 7583965201)) (lf 2089211)) (node (node (lf 96216999387275) (lf 1080989263955099748) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959233624260750) (lf 126452159676518) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1558312547387064346) (lf 7010483408616565243930) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3522847)) (node (node (lf 47832447049751) (lf 963865983540641836) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1022435873675477028) (lf 1564735) (lf 1564735)) (node (lf 909421) (lf 999895885439959078) (lf 909421) (lf 909421)) (lf 3391845)) (node (node (lf 10551816850933027127318) (lf 126452159529004) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8486466157489772093574) (lf 1153002877862707212) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 141303419314353) (lf 999917877820325958) (lf 141303419314353) (lf 141303419314353)) (lf 86870479274014))) (node (node (node (lf 598033) (lf 102263507877946) (lf 598033) (lf 598033)) (node (lf 11879653541) (lf 102262635184186) (lf 11879653541) (lf 11879653541)) (node (lf 14430134467) (lf 1153018271562596372) (lf 14430134467) (lf 14430134467)) (lf 9445881521099733975230)) (node (node (lf 3288473615) (lf 139647037456508) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 1022425976460066828) (lf 3691421747) (lf 3691421747)) (node (lf 193519952724000) (lf 7010501426313609642016) (lf 193519952724000) (lf 193519952724000)) (lf 3424567)) (node (node (lf 5972893717) (lf 1144013269854748716) (lf 5972893717) (lf 5972893717)) (node (lf 105015911243935) (lf 1044959919931719728) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859755) (lf 972878686393663536) (lf 1859755) (lf 1859755)) (lf 3457393)) (node (node (lf 122606218076303) (lf 95665565302830) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638012103) (lf 1153018271025725452) (lf 15638012103) (lf 15638012103)) (lf 111830139851395718072385586) (lf 125353251864620)))) (node (node (node (node (lf 155659) (lf 95666438111278) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 837768495059386420) (lf 11208532131) (lf 11208532131)) (node (lf 44535523106831) (lf 999881590177972238) (lf 44535523106831) (lf 44535523106831)) (lf 8389566517)) (node (node (lf 1138699) (lf 1026933973664432206) (lf 1138699) (lf 1138699)) (node (lf 3288702989) (lf 126452159529036) (lf 3288702989) (lf 3288702989)) (node (lf 119311441748167) (lf 7969714098252183502870) (lf 119311441748167) (lf 119311441748167)) (lf 3326217)) (node (node (lf 1543675923) (lf 6862999530218191224862) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 140752723279892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1892455) (lf 999903581618815008) (lf 1892455) (lf 1892455)) (lf 3375437)) (node (node (lf 12550660251) (lf 102262903357484) (lf 12550660251) (lf 12550660251)) (node (lf 14161600707) (lf 1022425980218163268) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 891817192172601406) (lf 7449927727) (lf 7449927727)) (lf 3473789))) (node (node (node (lf 1597579) (lf 8926101558) (lf 1597579) (lf 1597579)) (node (lf 1026919682362613892) (lf 139646433067062) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8781650092566125297806) (lf 1153018271159943182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114783975)) (node (node (lf 1155085) (lf 117656804884566) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 1080981566635507798) (lf 105015240155303) (lf 105015240155303)) (node (lf 9076798002144061472918) (lf 999903580947726358) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326229)) (node (node (lf 1243006692703223812) (lf 963857189998084126) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1126002723126591642) (lf 1022421579755667488) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66528037642341) (lf 140752387833888) (lf 66528037642341) (lf 66528037642341)) (lf 3391835)) (node (node (lf 87971266199692) (lf 117656066375724) (lf 87971266199692) (lf 87971266199692)) (node (lf 98530627489893313900199942) (lf 140752723771472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577312605488510992464) (lf 1153029269497610302) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 86870344515614))) (node (node (node (lf 188423) (lf 102263507484730) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 8322482230) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131955422773448) (lf 1153003977911222292) (lf 131955422773448) (lf 131955422773448)) (lf 1720444884832141422)) (node (node (lf 96217938911371) (lf 1080990363466727526) (lf 96217938911371) (lf 96217938911371)) (node (lf 3288719377) (lf 124805308178464) (lf 3288719377) (lf 3288719377)) (node (lf 122609976598687) (lf 855785094605422618) (lf 122609976598687) (lf 122609976598687)) (lf 3260709)) (node (node (lf 118208171548823) (lf 95665833492524) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341883) (lf 1022424878693253158) (lf 8523341883) (lf 8523341883)) (node (lf 811083) (lf 936849888703545382) (lf 811083) (lf 811083)) (lf 3408231)) (node (node (lf 105014166282395) (lf 8322482220) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416071) (lf 1153006176397639692) (lf 5436416071) (lf 5436416071)) (node (lf 9445818464107210014896) (lf 1153040265822011472) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1144001175831429150))) (node (node (node (lf 1106053) (lf 1144016568994218042) (lf 1106053) (lf 1106053)) (node (lf 15637815465) (lf 1035930177198932026) (lf 15637815465) (lf 15637815465)) (node (lf 1728709) (lf 999903580813508628) (lf 1728709) (lf 1728709)) (lf 2105598)) (node (node (lf 5435957261) (lf 837756396002181150) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1044959917515800588) (lf 12148170899) (lf 12148170899)) (node (lf 1892579) (lf 1153012774809681952) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 12416393367) (lf 117653515976748) (lf 12416393367) (lf 12416393367)) (node (lf 105015844126878) (lf 124807321944126) (lf 105015844126878) (lf 105015844126878)) (node (lf 9224444023323630321834) (lf 7674701315354766327856) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627)) (node (node (lf 122608365592727) (lf 927837189072076846) (lf 122608365592727) (lf 122608365592727)) (node (lf 14564335817) (lf 140749837533196) (lf 14564335817) (lf 14564335817)) (lf 2007219) (lf 131948911886343)))) (node (node (node (node (lf 548883) (lf 98964972601396) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 963869284625989684) (lf 12013854883) (lf 12013854883)) (node (lf 114912858300615) (lf 7010456380421731205134) (lf 114912858300615) (lf 114912858300615)) (lf 2007221)) (node (node (lf 1812062219) (lf 113258758340686) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 139646433460300) (lf 34637904994343) (lf 34637904994343)) (node (lf 135804250415303) (lf 1153011674626949142) (lf 135804250415303) (lf 135804250415303)) (lf 3260685)) (node (node (lf 1812127763) (lf 1144001175226859550) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 1022431474689376278) (lf 101716906541208) (lf 101716906541208)) (node (lf 108203214782563297027211302) (lf 7674728328156437577760) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457359)) (node (node (lf 102815008776331) (lf 125351037075500) (lf 102815008776331) (lf 102815008776331)) (node (lf 55530505150531) (lf 1044959921273897028) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175194343) (lf 1044939579503476798) (lf 16175194343) (lf 16175194343)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 117656670355510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 117653784674358) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465229) (lf 1044936278150021134) (lf 5436465229) (lf 5436465229)) (lf 1693419988264583272)) (node (node (lf 9887797121270329483268) (lf 131950321729626) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 126452159529050) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973401625) (lf 1153030366324899862) (lf 5973401625) (lf 5973401625)) (lf 3277079)) (node (node (lf 12147925139) (lf 1035914783767707678) (lf 12147925139) (lf 12147925139)) (node (lf 1024059) (lf 1022431475360464928) (lf 1024059) (lf 1024059)) (node (lf 132506789388489) (lf 1153018272636338212) (lf 132506789388489) (lf 132506789388489)) (lf 3539291)) (node (node (lf 34636831121435) (lf 8053801004) (lf 34636831121435) (lf 34636831121435)) (node (lf 127008023060679) (lf 127558584352872) (lf 127008023060679) (lf 127008023060679)) (node (lf 141303419363537) (lf 1153040264614051902) (lf 141303419363537) (lf 141303419363537)) (lf 86870478913566))) (node (node (node (lf 1237127) (lf 963872583764852794) (lf 1237127) (lf 1237127)) (node (lf 7046766631) (lf 102262903504954) (lf 7046766631) (lf 7046766631)) (node (lf 1080978823360086160) (lf 7010483405318030360596) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 141304358953199)) (node (node (lf 6420178585566483398790) (lf 126452897906790) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132503030849705) (lf 1022401787203895308) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609909481630) (lf 140749837647898) (lf 122609909481630) (lf 122609909481630)) (lf 3227943)) (node (node (lf 963853893275631750) (lf 98961147199532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228243487) (lf 124809469280294) (lf 4228243487) (lf 4228243487)) (node (lf 1941731) (lf 7969849215037097885734) (lf 1941731) (lf 1941731)) (lf 3391851)) (node (node (lf 122606352326807) (lf 837765192095285294) (lf 122606352326807) (lf 122606352326807)) (node (lf 5973286981) (lf 7674566187574735667212) (lf 5973286981) (lf 5973286981)) (node (lf 9445818463007429755056) (lf 1153049062452035672) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 102263507337260))) (node (node (node (lf 1646727) (lf 126452897726540) (lf 1646727) (lf 1646727)) (node (lf 3020251171) (lf 1026933971449659468) (lf 3020251171) (lf 3020251171)) (node (lf 1777813) (lf 1153035863748902932) (lf 1777813) (lf 1777813)) (lf 3162371)) (node (node (lf 9731956877) (lf 1026907583170314270) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 124806918946830) (lf 1482805) (lf 1482805)) (node (lf 59930430971973) (lf 999895885037305888) (lf 59930430971973) (lf 59930430971973)) (lf 3440961)) (node (node (lf 12416458905) (lf 131948911968300) (lf 12416458905) (lf 12416458905)) (node (lf 139650795946142) (lf 127558584041576) (lf 139650795946142) (lf 139650795946142)) (node (lf 8389501029) (lf 7305793455477668479024) (lf 8389501029) (lf 8389501029)) (lf 3408249)) (node (node (lf 8191210140627843104918) (lf 963865986091106350) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 999917873928011788) (lf 5302231115) (lf 5302231115)) (lf 2056419) (lf 8926494764)))) (node (node (node (node (lf 1204357) (lf 1035926879402246196) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1144013269855338548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912858267791) (lf 7010483402019495477262) (lf 114912858267791) (lf 114912858267791)) (lf 8121147479)) (node (node (lf 11476770955) (lf 117656670388310) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1080977168588996686) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609976631447) (lf 7969786155846221561878) (lf 122609976631447) (lf 122609976631447)) (lf 3244303)) (node (node (lf 10403111059) (lf 8855274911780210950174) (lf 10403111059) (lf 10403111059)) (node (lf 4228341787) (lf 1022405086678351898) (lf 4228341787) (lf 4228341787)) (node (lf 9076870068535266394278) (lf 999907979665391648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369)) (node (node (lf 1319067) (lf 139646433067052) (lf 1319067) (lf 1319067)) (node (lf 11953940561512800755716) (lf 124809469542470) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114718439) (lf 140750777417798) (lf 17114718439) (lf 17114718439)) (lf 3506559))) (node (node (node (lf 303109) (lf 126452763508790) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 8322236470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465169) (lf 999906878945787918) (lf 5436465169) (lf 5436465169)) (lf 1024123)) (node (node (lf 43433863667727) (lf 9060712538) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 1035953266943115364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384969) (lf 1153040261929697302) (lf 14564384969) (lf 14564384969)) (lf 3195163)) (node (node (lf 1253525) (lf 1144001175227432990) (lf 1253525) (lf 1253525)) (node (lf 434221) (lf 140752723378208) (lf 434221) (lf 434221)) (node (lf 8855486620552901755048) (lf 1153025969217847332) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440993)) (node (node (lf 17044242358287) (lf 1080989262411497516) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 5903597691702104670220) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419347153) (lf 1153040265016705092) (lf 141303419347153) (lf 141303419347153)) (lf 86870479028254))) (node (node (node (lf 335877) (lf 1080966174210916410) (lf 335877) (lf 335877)) (node (lf 11342766245) (lf 927843786141843514) (lf 11342766245) (lf 11342766245)) (node (lf 6107586579) (lf 1153009475469443092) (lf 6107586579) (lf 6107586579)) (lf 141304358756543)) (node (node (lf 7600842271574514024582) (lf 9060712568) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131953275027600) (lf 1022413881831981068) (lf 131953275027600) (lf 131953275027600)) (node (lf 5973352481) (lf 1153040262198132762) (lf 5973352481) (lf 5973352481)) (lf 3457327)) (node (node (lf 1677910037) (lf 1026919677798285356) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705591) (lf 1022421580829409328) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056431) (lf 1153040263003439142) (lf 2056431) (lf 2056431)) (lf 3285391)) (node (node (lf 87421577519247) (lf 1144009971319881774) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047159881) (lf 1153011673955860492) (lf 7047159881) (lf 7047159881)) (lf 958515) (lf 113258623778860))) (node (node (node (lf 1646725) (lf 8322121733) (lf 1646725) (lf 1646725)) (node (lf 12550791339) (lf 117653784674380) (lf 12550791339) (lf 12550791339)) (node (lf 1098997070428668052) (lf 5903651740395191353366) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3514795)) (node (node (lf 10805715085) (lf 86869740453918) (lf 10805715085) (lf 10805715085)) (node (lf 828761849185206420) (lf 140752723230734) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 130307766132933) (lf 972878685319921696) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 50029859659787) (lf 102259682132012) (lf 50029859659787) (lf 50029859659787)) (node (lf 401441) (lf 17181376635) (lf 401441) (lf 401441)) (node (lf 8389500973) (lf 1153030368069730352) (lf 8389500973) (lf 8389500973)) (lf 3506553)) (node (node (lf 1318945) (lf 1144009971320176686) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 999880490666328078) (lf 13893197963) (lf 13893197963)) (lf 1859763) (lf 139647037456428))))) (node (node (node (node (node (lf 548869) (lf 95666572050478) (lf 548869) (lf 548869)) (node (lf 88521290481808) (lf 95665834098734) (lf 88521290481808) (lf 88521290481808)) (node (lf 12249124497688531386380) (lf 7010438366023221690382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8121131109)) (node (node (lf 1646745) (lf 963883579015348302) (lf 1646745) (lf 1646745)) (node (lf 24741897609229) (lf 131948912263244) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104419557713788950) (lf 7010483406417541988374) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3227913)) (node (node (lf 14027202705) (lf 783713202621235230) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296204436) (lf 1022431474555158548) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003074085041039229092) (lf 7305766425083811184672) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975)) (node (node (lf 10404368998033136959498) (lf 1035930175722176556) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13356277955) (lf 140750239850558) (lf 13356277955) (lf 13356277955)) (node (lf 7584211023) (lf 1044957171152650288) (lf 7584211023) (lf 7584211023)) (lf 3391869))) (node (node (node (lf 1597575) (lf 1144013270325116980) (lf 1597575) (lf 1597575)) (node (lf 1026913085091496068) (lf 113254932774966) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297862) (lf 999890386271125518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986798679)) (node (node (lf 11476885643) (lf 117656670634070) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 1144031961552732246) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191327264458147414166) (lf 1044936278686892054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 8486430102297896402974) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 1022408385615937568) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500755045) (lf 1153035864554209312) (lf 66527500755045) (lf 66527500755045)) (lf 3539287)) (node (node (lf 1319061) (lf 1026938369496236076) (lf 1319061) (lf 1319061)) (node (lf 47834058006599) (lf 124809469624400) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040714415) (lf 127558248497256) (lf 16040714415) (lf 16040714415)) (lf 783713205641134110))) (node (node (node (lf 1613957) (lf 9060712502) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 126452159529014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 101553901283135817486237712) (lf 140752387686414) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056379)) (node (node (lf 96217938927759) (lf 125353252028516) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 131949717815408) (lf 1450033) (lf 1450033)) (node (lf 1558312547386998810) (lf 999887088541499418) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3178789)) (node (node (lf 84022336846697872777953286) (lf 95663551791148) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 1044959919126413348) (lf 4228341815) (lf 4228341815)) (node (lf 893003) (lf 1153018272770555942) (lf 893003) (lf 893003)) (lf 3424613)) (node (node (lf 10551816850933027127310) (lf 131949449314348) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8486466157489704943750) (lf 5903633720499123699724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789224625) (lf 1153040265150922822) (lf 132506789224625) (lf 132506789224625)) (lf 86870345089054))) (node (node (node (lf 598041) (lf 102262903357447) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 102262903619642) (lf 12416524453) (lf 12416524453)) (node (lf 14430134419) (lf 936849887495585812) (lf 14430134419) (lf 14430134419)) (lf 9445881521099197104318)) (node (node (lf 5435957263) (lf 783713199668428830) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 1022431474018287628) (lf 3959873587) (lf 3959873587)) (node (lf 827491) (lf 7010510433512864399392) (lf 827491) (lf 827491)) (lf 3473719)) (node (node (lf 5972959257) (lf 102258474139692) (lf 5972959257) (lf 5972959257)) (node (lf 140200551866543) (lf 140749300326448) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056395) (lf 122058140155952) (lf 2056395) (lf 2056395)) (lf 3482023)) (node (node (lf 122608365592731) (lf 8412643134799017001006) (lf 122608365592731) (lf 122608365592731)) (node (lf 14027399365) (lf 936849886958714892) (lf 14027399365) (lf 14027399365)) (lf 2023669) (lf 125353386082348)))) (node (node (node (node (lf 286731) (lf 95666572329006) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 927840484519936052) (lf 11476967587) (lf 11476967587)) (node (lf 12322920481182758551622) (lf 1153003977508569102) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 7852564533)) (node (node (lf 1006739467) (lf 1035941173053407310) (lf 1006739467) (lf 1006739467)) (node (lf 3020201997) (lf 131949717749836) (lf 3020201997) (lf 3020201997)) (node (lf 122610110881991) (lf 999887088273063958) (lf 122610110881991) (lf 122610110881991)) (lf 3178765)) (node (node (lf 1812111379) (lf 810734802667208734) (lf 1812111379) (lf 1812111379)) (node (lf 101716906541208) (lf 1022405086409916438) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731273252903) (lf 8560145022098342395936) (lf 57731273252903) (lf 57731273252903)) (lf 3440973)) (node (node (lf 12550627475) (lf 1144016568389681196) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 1022431477776384068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735119) (lf 936853188446388286) (lf 8523735119) (lf 8523735119)) (lf 3506557))) (node (node (node (lf 1335443) (lf 9060319286) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 113255738097718) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125265038) (lf 855785093800116238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114783959)) (node (node (lf 9887652990688889487364) (lf 1144031962157006934) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 117656066654294) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 1153025968278323222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162391)) (node (node (lf 10182836929063844724740) (lf 86869740830750) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 1130507970812559392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108807751488355205353373736) (lf 1153049058693939232) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3440987)) (node (node (lf 1302559) (lf 1144031961552699436) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 124809469689944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577312605488510992432) (lf 1153030369009254462) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 86870478733342))) (node (node (node (lf 319495) (lf 102263641702458) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 139646433460278) (lf 1384489) (lf 1384489)) (node (lf 114912791167120) (lf 1153006176934510612) (lf 114912791167120) (lf 114912791167120)) (lf 14093884496544902529086)) (node (node (lf 113810124955787) (lf 126452763656294) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703087) (lf 1022395190134030348) (lf 7583703087) (lf 7583703087)) (node (lf 140202699579551) (lf 936849887898239002) (lf 140202699579551) (lf 140202699579551)) (lf 3309861)) (node (node (lf 118208171532435) (lf 1144009971319816236) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 1022425978204897318) (lf 4228309039) (lf 4228309039)) (node (lf 614443) (lf 122058140074022) (lf 614443) (lf 614443)) (lf 3457383)) (node (node (lf 122606352326811) (lf 139646433427500) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973286983) (lf 6493974566855176880140) (lf 5973286983) (lf 5973286983)) (node (lf 8892402629997261095088) (lf 140752388227152) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 95666571690028))) (node (node (node (lf 1187975) (lf 113258623778892) (lf 1187975) (lf 1187975)) (node (lf 15637881001) (lf 1080966173472718906) (lf 15637881001) (lf 15637881001)) (node (lf 1728661) (lf 1153025968144105492) (lf 1728661) (lf 1728661)) (lf 17249059056)) (node (node (lf 3288604689) (lf 86866519228446) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1022401787338113038) (lf 12550824099) (lf 12550824099)) (node (lf 1859779) (lf 828759099197227040) (lf 1859779) (lf 1859779)) (lf 3473723)) (node (node (lf 14563877015) (lf 6040240172) (lf 14563877015) (lf 14563877015)) (node (lf 139650796044462) (lf 124807724597316) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941613) (lf 7969849220534656024624) (lf 1941613) (lf 1941613)) (lf 3506547)) (node (node (lf 122608365592719) (lf 963865983809404974) (lf 122608365592719) (lf 122608365592719)) (node (lf 15638077641) (lf 1153025967607234572) (lf 15638077641) (lf 15638077641)) (lf 2023651) (lf 131950455947308)))) (node (node (node (node (lf 548899) (lf 927840488210939956) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 98964368736308) (lf 1351717) (lf 1351717)) (node (lf 122609573945547) (lf 1153006176531857422) (lf 122609573945547) (lf 122609573945547)) (lf 2023543)) (node (node (lf 2885902347) (lf 113258624155726) (lf 2885902347) (lf 2885902347)) (node (lf 26941189316623) (lf 113258019897422) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 828753600967917590) (lf 119311441649815) (lf 119311441649815)) (lf 3293453)) (node (node (lf 3422740499) (lf 7600896314765679738910) (lf 3422740499) (lf 3422740499)) (node (lf 12416516248) (lf 1022435872735952918) (lf 12416516248) (lf 12416516248)) (node (lf 128108608413863) (lf 999906880153747488) (lf 128108608413863) (lf 128108608413863)) (lf 3490127)) (node (node (lf 837756402512576650) (lf 131948912148524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 140752723673156) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114734831) (lf 140750240546878) (lf 17114734831) (lf 17114734831)) (lf 3408255))) (node (node (node (lf 1089541) (lf 117656804573238) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 1035945568885194806) (lf 30239724199971) (lf 30239724199971)) (node (lf 62127843434573) (lf 140749837549582) (lf 62127843434573) (lf 62127843434573)) (lf 1693419988264583256)) (node (node (lf 79174300680324) (lf 8926462042) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015105904783) (lf 131949717749850) (lf 105015105904783) (lf 105015105904783)) (node (lf 8120901705) (lf 999913476552523798) (lf 8120901705) (lf 8120901705)) (lf 3293463)) (node (node (lf 1220755) (lf 1035914784036143134) (lf 1220755) (lf 1220755)) (node (lf 3959857197) (lf 1022435873407041568) (lf 3959857197) (lf 3959857197)) (node (lf 132506789388457) (lf 936849888569327652) (lf 132506789388457) (lf 132506789388457)) (lf 3318163)) (node (node (lf 18144022421519) (lf 8322236460) (lf 18144022421519) (lf 18144022421519)) (node (lf 118211393151171) (lf 17181728990) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507191877809) (lf 140752388079678) (lf 132507191877809) (lf 132507191877809)) (lf 927828393583034398))) (node (node (node (lf 1368199) (lf 963872583899070522) (lf 1368199) (lf 1368199)) (node (lf 3288670245) (lf 927843783860142138) (lf 3288670245) (lf 3288670245)) (node (lf 131955422724240) (lf 7969714097152671875092) (lf 131955422724240) (lf 131955422724240)) (lf 141304358953183)) (node (node (lf 7600770206283894702214) (lf 131950321827952) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030849681) (lf 1022405085738827788) (lf 132503030849681) (lf 132503030849681)) (node (lf 139652943757470) (lf 1153025968546758682) (lf 139652943757470) (lf 139652943757470)) (lf 3309863)) (node (node (lf 963857191877664902) (lf 927840484519739436) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341871) (lf 1044959919260631078) (lf 8523341871) (lf 8523341871)) (node (lf 1941707) (lf 999903582021468198) (lf 1941707) (lf 1941707)) (lf 3441003)) (node (node (lf 105014166282383) (lf 95662612332590) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047028805) (lf 999887087601975308) (lf 7047028805) (lf 7047028805)) (node (lf 974965) (lf 140753059430504) (lf 974965) (lf 974965)) (lf 102258474057735))) (node (node (node (lf 1187973) (lf 131950455947340) (lf 1187973) (lf 1187973)) (node (lf 3154468899) (lf 113257751363660) (lf 3154468899) (lf 3154468899)) (node (lf 14564237461) (lf 1153040261795479572) (lf 14564237461) (lf 14564237461)) (lf 3227907)) (node (node (lf 10805715087) (lf 1035914782559272990) (lf 10805715087) (lf 10805715087)) (node (lf 3557072917) (lf 1022424877082640398) (lf 3557072917) (lf 3557072917)) (node (lf 57731139018789) (lf 1153018272367902752) (lf 57731139018789) (lf 57731139018789)) (lf 3522881)) (node (node (lf 14563942553) (lf 8053506092) (lf 14563942553) (lf 14563942553)) (node (lf 516145) (lf 138004280049768) (lf 516145) (lf 516145)) (node (lf 7315693645) (lf 8560172052492199690288) (lf 7315693645) (lf 7315693645)) (lf 3424633)) (node (node (lf 8191210140627843104910) (lf 1080959575597465646) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 6107537483) (lf 1153040261258608652) (lf 6107537483) (lf 6107537483)) (lf 2056403) (lf 8321859591)))) (node (node (node (node (lf 1597573) (lf 1080962875676033076) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 927843783054671926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131406606508239) (lf 7674566188674247294990) (lf 131406606508239) (lf 131406606508239)) (lf 8121147447)) (node (node (lf 13624254603) (lf 117656804606038) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 9372026966613175435342) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804653068487) (lf 1153018271696814102) (lf 135804653068487) (lf 135804653068487)) (lf 3260687)) (node (node (lf 12013723795) (lf 837756400163045406) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124557991190806554) (lf 1022424877887946778) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8781695141208057757862) (lf 8560181050895361425440) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260753)) (node (node (lf 10403094669) (lf 1026933971449659436) (lf 10403094669) (lf 10403094669)) (node (lf 15369543875) (lf 1044959921408114758) (lf 15369543875) (lf 15369543875)) (node (lf 16040911055) (lf 122059750834256) (lf 16040911055) (lf 16040911055)) (lf 3539327))) (node (node (node (lf 565253) (lf 126452897726518) (lf 565253) (lf 565253)) (node (lf 88859811120685952419553286) (lf 139646433181750) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7583965261) (lf 1153030365788028942) (lf 7583965261) (lf 7583965261)) (lf 1040507)) (node (node (lf 81604190059559036492267526) (lf 139647037456474) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781442908838841073806) (lf 1080989263216902244) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384921) (lf 140752387751958) (lf 14564384921) (lf 14564384921)) (lf 3244315)) (node (node (lf 12147957909) (lf 810743593928343596) (lf 12147957909) (lf 12147957909)) (node (lf 1024053) (lf 1022408385884373028) (lf 1024053) (lf 1024053)) (node (lf 1049465172316979368) (lf 1153035864822644772) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473761)) (node (node (lf 34636696870935) (lf 125352379449388) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 6493893502061884063756) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303419347121) (lf 140752388128836) (lf 141303419347121) (lf 141303419347121)) (lf 1035914784640122910))) (node (node (node (lf 598021) (lf 102263507845178) (lf 598021) (lf 598021)) (node (lf 11879653543) (lf 963872580879171642) (lf 11879653543) (lf 11879653543)) (node (lf 1761491) (lf 1153011674492731412) (lf 1761491) (lf 1761491)) (lf 140204310257855)) (node (node (lf 1187857) (lf 139646903238776) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 124806918930444) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 23623041104) (lf 140752387784730) (lf 23623041104) (lf 23623041104)) (lf 3211569)) (node (node (lf 2214797335) (lf 1035926877187244076) (lf 2214797335) (lf 2214797335)) (node (lf 34638307647519) (lf 1022424879364341808) (lf 34638307647519) (lf 34638307647519)) (node (lf 1958091) (lf 140752387883046) (lf 1958091) (lf 1958091)) (lf 3375473)) (node (node (lf 105014032031895) (lf 837765196524503086) (lf 105014032031895) (lf 105014032031895)) (node (lf 13490512069) (lf 1153012773467504652) (lf 13490512069) (lf 13490512069)) (lf 974931) (lf 113258757996588))) (node (node (node (lf 1253521) (lf 8926494796) (lf 1253521) (lf 1253521)) (node (lf 11745452171) (lf 117655797940300) (lf 11745452171) (lf 11745452171)) (node (lf 1761367) (lf 828747003898052630) (lf 1761367) (lf 1761367)) (lf 3547567)) (node (node (lf 11879456909) (lf 1144001175226777630) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319140) (lf 140754333843470) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 130307766132901) (lf 122058140024864) (lf 130307766132901) (lf 130307766132901)) (lf 3260741)) (node (node (lf 50031738740763) (lf 927843783054671916) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926021586976) (lf 1022424880303865918) (lf 175926021586976) (lf 175926021586976)) (node (lf 7315497005) (lf 999913478297354288) (lf 7315497005) (lf 7315497005)) (lf 3539321)) (node (node (lf 270367) (lf 1026916380605972526) (lf 270367) (lf 270367)) (node (lf 113263322349706) (lf 1153002877996924942) (lf 113263322349706) (lf 113263322349706)) (lf 1728691) (lf 810743599498428462))))) (node (node (node (node (node (lf 90119) (lf 1080959577006932014) (lf 90119) (lf 90119)) (node (lf 1335331) (lf 98964368441396) (lf 1335331) (lf 1335331)) (node (lf 12249124496039062568972) (lf 7305586271203111387150) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8121131061)) (node (node (lf 1646761) (lf 113258623877198) (lf 1646761) (lf 1646761)) (node (lf 3288703013) (lf 8322236492) (lf 3288703013) (lf 3288703013)) (node (lf 103367511405016791359471638) (lf 7231844335302459260950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260681)) (node (node (lf 7674638256168252850316) (lf 783713204634501150) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 1022435872601735188) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003056068993060733092) (lf 7674701306558673305632) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260743)) (node (node (lf 10671579283) (lf 1080966172666970156) (lf 10671579283) (lf 10671579283)) (node (lf 13624713411) (lf 140752723623998) (lf 13624713411) (lf 13624713411)) (node (lf 8523735143) (lf 140752387964976) (lf 8523735143) (lf 8523735143)) (lf 3416479))) (node (node (node (lf 1204363) (lf 102263507337270) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 6040420406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8191291231262545068174) (lf 1153012773601722382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7986798647)) (node (node (lf 13624369291) (lf 117656804851798) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 8486529212276024311894) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076798002144061571222) (lf 140749837615126) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3277077)) (node (node (lf 1220629) (lf 927828392979054622) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 1022413883174158368) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642343) (lf 999917875270189088) (lf 66528037642343) (lf 66528037642343)) (lf 3211609)) (node (node (lf 1319053) (lf 1035945568885194796) (lf 1319053) (lf 1319053)) (node (lf 56630687899719) (lf 1044959922079203408) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 17181687992) (lf 1974385) (lf 1974385)) (lf 810734803271188510))) (node (node (node (lf 1105927) (lf 139646903238710) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 1144040757645852726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 132505178595529) (lf 5903633724897170210836) (lf 132505178595529) (lf 132505178595529)) (lf 1711436586065756268)) (node (node (lf 113810124972175) (lf 125353386246244) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288719405) (lf 1144046255204171888) (lf 3288719405) (lf 3288719405)) (node (lf 12765696388194831515674) (lf 1153009475872096282) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 1026916379263352876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341807) (lf 140752723410980) (lf 4228341807) (lf 4228341807)) (node (lf 909387) (lf 855785095410728998) (lf 909387) (lf 909387)) (lf 3457381)) (node (node (lf 88521357615255) (lf 131949717749804) (lf 88521357615255) (lf 88521357615255)) (node (lf 1646665) (lf 999881590043754508) (lf 1646665) (lf 1646665)) (node (lf 141303419117745) (lf 140752388145222) (lf 141303419117745) (lf 141303419117745)) (lf 86870479306782))) (node (node (node (lf 598057) (lf 102263642095674) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 1026922977675739194) (lf 15637749925) (lf 15637749925)) (node (lf 1777875) (lf 1044936278552674324) (lf 1777875) (lf 1777875)) (lf 9408965512754617893054)) (node (node (lf 2214731789) (lf 810734797835304990) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1022435872064864268) (lf 12550840499) (lf 12550840499)) (node (lf 843875) (lf 999890387479085088) (lf 843875) (lf 843875)) (lf 3506487)) (node (node (lf 10268893333) (lf 5100716076) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 140752723509296) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056363) (lf 1044936280431722544) (lf 2056363) (lf 2056363)) (lf 3359091)) (node (node (lf 105014031999119) (lf 8486430111093989425198) (lf 105014031999119) (lf 105014031999119)) (node (lf 14564270277) (lf 972878683977744396) (lf 14564270277) (lf 14564270277)) (lf 2007267) (lf 126452763508780)))) (node (node (node (node (lf 548875) (lf 1144009971924451374) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 98964368621620) (lf 12013838499) (lf 12013838499)) (node (lf 12322785372643846045710) (lf 5903651735997144842254) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 2007269)) (node (node (lf 1812045835) (lf 1080977169327194190) (lf 1812045835) (lf 1812045835)) (node (lf 7315234829) (lf 1144046255204073548) (lf 7315234829) (lf 7315234829)) (node (lf 135804653084887) (lf 8560009908611962896406) (lf 135804653084887) (lf 135804653084887)) (lf 3195149)) (node (node (lf 3422724115) (lf 837756396002263070) (lf 3422724115) (lf 3422724115)) (node (lf 12416614568) (lf 1022424877619511318) (lf 12416614568) (lf 12416614568)) (node (lf 108203214782563847118798918) (lf 1153025968949411872) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357)) (node (node (lf 12550627467) (lf 117653516156972) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1022435875822960708) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 972881985465417790) (lf 8523735087) (lf 8523735087)) (lf 3539325))) (node (node (node (lf 1597587) (lf 113258623778870) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 113257751363638) (lf 30239724216359) (lf 30239724216359)) (node (lf 8781650092016033906830) (lf 882806691564388366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781975)) (node (node (lf 9887797105876965343236) (lf 125353251864666) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015240155279) (lf 1144031961553010774) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777753) (lf 999906879482658838) (lf 1777753) (lf 1777753)) (lf 3211543)) (node (node (lf 1243022085866012676) (lf 8486529181489698734110) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 483381) (lf 1022424878290599968) (lf 483381) (lf 483381)) (node (lf 132506789404901) (lf 828759099465662500) (lf 132506789404901) (lf 132506789404901)) (lf 3473755)) (node (node (lf 18144022454295) (lf 125351037190188) (lf 18144022454295) (lf 18144022454295)) (node (lf 98531217821732469624815622) (lf 1044959922616074328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192074449) (lf 1153035866567475262) (lf 132507192074449) (lf 132507192074449)) (lf 837756401169678366))) (node (node (node (lf 581639) (lf 927843786745823290) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 927843783054819386) (lf 2751782949) (lf 2751782949)) (node (lf 1080978823360086160) (lf 6125039689778361270292) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1720444884832141374)) (node (node (lf 113811198697611) (lf 126452897874022) (lf 113811198697611) (lf 113811198697611)) (node (lf 7583703085) (lf 1022398488668962828) (lf 7583703085) (lf 7583703085)) (node (lf 140202699514015) (lf 122058139975706) (lf 140202699514015) (lf 140202699514015)) (lf 3162407)) (node (node (lf 711652314142883974) (lf 98959670804524) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309023) (lf 1022431475763118118) (lf 4228309023) (lf 4228309023)) (node (lf 109412288176133264657432618) (lf 1044936279760633894) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309929)) (node (node (lf 88521357582479) (lf 139646433460268) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028807) (lf 7010483400919983849484) (lf 7047028807) (lf 7047028807)) (node (lf 9445818464107209818288) (lf 1153049061915164752) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 98964972404780))) (node (node (node (lf 1253511) (lf 113258757996620) (lf 1253511) (lf 1253511)) (node (lf 1400875) (lf 102262903865402) (lf 1400875) (lf 1400875)) (node (lf 1777861) (lf 999907978860085268) (lf 1777861) (lf 1777861)) (lf 17249059056)) (node (node (lf 5436088337) (lf 963857187447603230) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1022405085873045518) (lf 12550824083) (lf 12550824083)) (node (lf 1859747) (lf 7010555469509138186272) (lf 1859747) (lf 1859747)) (lf 3350935)) (node (node (lf 10805780629) (lf 125351036895276) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044446) (lf 124808529903696) (lf 139650796044446) (lf 139650796044446)) (node (lf 8389533805) (lf 999903582692556848) (lf 8389533805) (lf 8389533805)) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 8412679163596036030510) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638143177) (lf 1153030365653811212) (lf 15638143177) (lf 15638143177)) (lf 2023635) (lf 8926461996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964972716084) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1080962874937835572) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912858300559) (lf 6493974567954688507918) (lf 114912858300559) (lf 114912858300559)) (lf 8523817079)) (node (node (lf 9597722763) (lf 113258758373454) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 8486529207877977800782) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415255) (lf 999890386807996438) (lf 135804250415255) (lf 135804250415255)) (lf 3162383)) (node (node (lf 10134659219) (lf 7896044219945569435678) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 124809469149206) (lf 101716906541208) (lf 101716906541208)) (node (lf 135805189808295) (lf 8560172043696106668064) (lf 135805189808295) (lf 135805189808295)) (lf 3178833)) (node (node (lf 10805797013) (lf 8053686316) (lf 10805797013) (lf 10805797013)) (node (lf 11953832472922519257092) (lf 1022431477910601798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175194319) (lf 972886383511928902) (lf 16175194319) (lf 16175194319)) (lf 3441023))) (node (node (node (lf 106501) (lf 8926216246) (lf 106501) (lf 106501)) (node (lf 56628540203047) (lf 117656066375734) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465225) (lf 7674701296663068655630) (lf 5436465225) (lf 5436465225)) (lf 1693419988264484952)) (node (node (lf 1171471) (lf 9060679770) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 8322482266) (lf 105015105872015) (lf 105015105872015)) (node (lf 8120901657) (lf 1153035863883120662) (lf 8120901657) (lf 8120901657)) (lf 3326231)) (node (node (lf 12147925139) (lf 1080950780309930014) (lf 12147925139) (lf 12147925139)) (node (lf 8389091381) (lf 124809469231136) (lf 8389091381) (lf 8389091381)) (node (lf 1080992019110461640) (lf 972878685588357156) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375457)) (node (node (lf 34636831121431) (lf 139646433181740) (lf 34636831121431) (lf 34636831121431)) (node (lf 127007486173379) (lf 17181925598) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507057856721) (lf 1153049060707205182) (lf 132507057856721) (lf 132507057856721)) (lf 927828393717252126))) (node (node (node (lf 1630343) (lf 102263507599418) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 8855364999165921312826) (lf 7046766629) (lf 7046766629)) (node (lf 1728595) (lf 999887088138846228) (lf 1728595) (lf 1728595)) (lf 141304358953151)) (node (node (lf 7600842263877932630150) (lf 131950456045680) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318457376912) (lf 1022407284762116108) (lf 97318457376912) (lf 97318457376912)) (node (lf 139652943691934) (lf 1153035864151556122) (lf 139652943691934) (lf 139652943691934)) (lf 3408175)) (node (node (lf 963857191810515078) (lf 963869282075574316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 140752723427366) (lf 8523341855) (lf 8523341855)) (node (lf 1941675) (lf 1153025969352065062) (lf 1941675) (lf 1941675)) (lf 3457387)) (node (node (lf 122606352326799) (lf 95663551856686) (lf 122606352326799) (lf 122606352326799)) (node (lf 5973352521) (lf 1153009474932572172) (lf 5973352521) (lf 5973352521)) (lf 958563) (lf 102263641554988))) (node (node (node (lf 1253509) (lf 8926462028) (lf 1253509) (lf 1253509)) (node (lf 3959808043) (lf 113258019799116) (lf 3959808043) (lf 3959808043)) (node (lf 2007237) (lf 140752387735572) (lf 2007237) (lf 2007237)) (lf 3260675)) (node (node (lf 11879456911) (lf 1080950779504066590) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 1022431474152505358) (lf 101716973740197) (lf 101716973740197)) (node (lf 107598678076773038304280612) (lf 855785095008075808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)) (node (node (lf 14564139161) (lf 8321941548) (lf 14564139161) (lf 14564139161)) (node (lf 516129) (lf 17181376611) (lf 516129) (lf 516129)) (node (lf 7315693613) (lf 1153029268558086192) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 8191210140627843072142) (lf 95665565417518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6107553867) (lf 140752387670028) (lf 6107553867) (lf 6107553867)) (lf 2056371) (lf 9060712492)))) (node (node (node (node (lf 1138823) (lf 98964972961844) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 102260621656118) (lf 125906229436579) (lf 125906229436579)) (node (lf 122609573945487) (lf 7969714093854136991758) (lf 122609573945487) (lf 122609573945487)) (lf 8523800679)) (node (node (lf 10403045515) (lf 1026938371710943318) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 113258020143182) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609976533143) (lf 855785094336987158) (lf 122609976533143) (lf 122609976533143)) (lf 3326223)) (node (node (lf 14161207443) (lf 837756400431480862) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276715) (lf 1022431474957811738) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076870067985174806694) (lf 1153030366995988512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359063)) (node (node (lf 1269909) (lf 113257751363628) (lf 1269909) (lf 1269909)) (node (lf 15369576645) (lf 140752723689542) (lf 15369576645) (lf 15369576645)) (node (lf 16040911023) (lf 140751448506448) (lf 16040911023) (lf 16040911023)) (lf 9060679685))) (node (node (node (lf 1155205) (lf 8926462006) (lf 1155205) (lf 1155205)) (node (lf 96218610196643) (lf 125352379449398) (lf 96218610196643) (lf 96218610196643)) (node (lf 5436448785) (lf 1153035863346249742) (lf 5436448785) (lf 5436448785)) (lf 1007707)) (node (node (lf 81605370651179753903570950) (lf 1035953267547095140) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715651726) (lf 125352648048740) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311374549144) (lf 1153049058022850582) (lf 119311374549144) (lf 119311374549144)) (lf 3277083)) (node (node (lf 1482901) (lf 837765192095219756) (lf 1482901) (lf 1482901)) (node (lf 1024045) (lf 1022413883442593828) (lf 1024045) (lf 1024045)) (node (lf 1080992019110232232) (lf 140752387866660) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3490145)) (node (node (lf 34636696870927) (lf 125352647884844) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486430125394151096454) (lf 999877191997177868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057660081) (lf 999913479773749318) (lf 132507057660081) (lf 132507057660081)) (lf 1035914784774340638))) (node (node (node (lf 204817) (lf 102263642062906) (lf 204817) (lf 204817)) (node (lf 12416524455) (lf 963872582892437562) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 1153012774004375572) (lf 1728707) (lf 1728707)) (lf 9445881521099734106334)) (node (node (lf 1140973581) (lf 139647037456504) (lf 1140973581) (lf 1140973581)) (node (lf 131953274978448) (lf 1022421578413490188) (lf 131953274978448) (lf 131953274978448)) (node (lf 23623041056) (lf 1153049058291286042) (lf 23623041056) (lf 23623041056)) (lf 3309873)) (node (node (lf 5972893719) (lf 98964099989548) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 1022431476434206768) (lf 69823216672815) (lf 69823216672815)) (node (lf 1958059) (lf 855785096081817648) (lf 1958059) (lf 1958059)) (lf 3408241)) (node (node (lf 122606218076311) (lf 9371783754641110941742) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399367) (lf 7674638245168773726220) (lf 14027399367) (lf 14027399367)) (lf 1007667) (lf 117656670355500))) (node (node (node (lf 1384593) (lf 9060712524) (lf 1384593) (lf 1384593)) (node (lf 12550758563) (lf 117656066375756) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 7010456384819777716246) (lf 48934106488855) (lf 48934106488855)) (lf 3383707)) (node (node (lf 14026940557) (lf 783713200205316126) (lf 14026940557) (lf 14026940557)) (node (lf 1098979476296319124) (lf 1022405086275698708) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134705812644005) (lf 1044936279357980704) (lf 134705812644005) (lf 134705812644005)) (lf 3342661)) (node (node (lf 50031738707987) (lf 963872580610506796) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1022431477373730878) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 1153035865627951152) (lf 16175177957) (lf 16175177957)) (lf 3187075)) (node (node (lf 270353) (lf 1035923580129165358) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 5682272792713718054926) (lf 42336231399437) (lf 42336231399437)) (lf 9224480056518695862450) (lf 95666571755566))))))
set_option maxRecDepth 524288 in
private def p23862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x385e02b8e169c9b014c7264e158c8a3852707c25b1c1d37fe1368dfe84870154121424580aa0912123c055048d092e02a824a8783015c1e043c580ae0f121dfc057077d0ef602b83bc8787015c1e146638c86198a330c6430cc1199632186648cbf190c32f46678c86199a124c0550491089602182249bbf01546ef432d8c8a0cb21c6c4ed0719035e02880d681b7014406d451f89d6147a0a8c05302a1054e029815282af014c0ab415580a6055206cc05101b1034e02880d281ab014406a40b5807e02d20a7c053029d141627485048a0f13a4283451d89d6147228dc4eb0a35146627585188447010c111422b808608aa113c043044d08a60218228874301141d043258c8a0c92193c645064d0ca6322832886571914195450989d21422763c0511d8d3b1631d8ec498df010c6374e3780aa38da76bc28b050e2f6a376c4b10c6119ce339801685471bb41514ed581a60284051856a825301a409486a30d053b4e76982cd059e252a769ca01058e271a1c5c3c109da0e2c2ff4ed18bfe04947654ecf8ac60a0413f85ff1d9b118c23280329d97158c2b080a91c5d3b1e07c84171d8d3b262098389077d3b1e05180d49d8b18fc3208a649d870fcc21984109d8330e414a8d5693ff163c2c389fe9d3b00ac1fd8e9c98e30fec06680a898df01c4011822697f731c45fd840b18dd39ce6828c1b0816341a288c4e70b16189c28847859ce61e12288c2370a213afe35c81829d7b164c2e547138eca1c4a75dc2e306113ae62af85ce9d6f17f423d46ed8db61bb25aac24f16a93ad615482af06593ace03a807905ad3ac62ca86609d5f164c28d4ead899a3982755c041008a11ec25784dc8e531ca43c9873709b93aa60fe8d2a8e8f1d943a346858ede1a140344e919d2201a23a2c7450eee1e22753c2ab04891ab63bf86ac9d4b1d343974e9582e63a523b4c7870ed2178a343c68700d11a8e3c086a29d4701a4056868f0d053a8608581469d3f05b40a74e9d878210ba74dc30b0f2e1b8e3bb86e29d3312a4268476b8eee1dac2f146978efe1a5a74bc34b06a22882347c7810d1d3a5608080889d27040c04446878d0e04ac3ad86a69d231a143b7871a8d931dbc3644e8f81f20222746c17701113a2e2cc82be9d13040c102808508a538e632185a31c713a1e321862b0b361982742c64106b61caa741c4e11beb37d43944e8182020812732ce650cc11c863bb87208e2b1d0438a4e7f87d6129273ec6e50e9b1d943a64e7b88b2130273cc64102fa131273bc10508aa39d604382de9ce71e1c39c470b89ce1c2a30fc61f0b0e192a738c0f701a939be1d4850e9c6319fc7184e6d84d20c5a735c3e901111ae63bf86b89c3338640344e6988b21212733c64506ca1992732c5f10649398e2c1864a8eaf1d5c2a74e618b2a197a72fc599057539760a18cbc9cb718b432f46798cf21e12714c63f07ea15e47144e5984f615aa72bc0d108553956322827b06ca168c19285f10ccd394e3c987289c6318fc26284c30a8e38c2328c63d0ca1394639c84e08f2307f4270473f8b2a1992395c6230c9d19fe31d87910f2a19fc33c87830e56394233dc67b0e7d394626284c30a8a17643234e4f8c9219aa726c11b02ad392e2c18e498c46192a723c2d91b0d391611b8d549c8719ac6da4e4188be118401944ab8c8a0d9c33342db84d60b5a16cc2db00fe0b62252c4ab0bde1292326c58f0c7a188c1af864c9c7f0fec1fc80329c7b18f43238e1f0c7a187c2c3864c8a27139c2894e3b89d616741dd862f0a3d38e61b286609c6f13ac27782448ea319fc3a8854e8ea7153c14f87530f0e1b5a398c67b0e611bd62bc863d1c6e191c3c1867f0e521e4437a4e3787ee163431e85d50bb2192c22884c09c6b1e1c395445188a21caa719c2cf0b5938c62ee864a9c5f13b427780328e1f1d94387475f8f0a1e1c3af4e2d88ba12a2715c3f50c7a38a63ca86790e561e4433f87830c8e17642604e278c7a1932712c2130495388e13d82be9c3f387c3c8495f94320cfc4af470b8752144a325c63d0c95101626084050e521e4c3854e218e52387e3c987828db71d9436d4e1d8486167c1234e1b80aa090c2cf8dfa9c331d6c3434e17870a0efa182c04304b6082c11342fb85f617ac182405b80c2016c04780ac9c2b0b9c1924e138be217f42514e11808205c40444e0f84160892691c61305fd347620a844c9a2f34141e78d0c9a27344c68b83d11a4534466888d1d0792345a688c3cf07aa3442689c3d907aa344a000c00f00020e5a674c25104b233a2706c05504be0222705c36b0b460dba704c49d093217fa703c05707c60222702cd2d0b523492701cc5b0cb6315a700c315010a14fa6ffc3ed0b8214fa363c7810d8d37ee12d8dfa9bfb05cc1024dfb80aa082c12347018efe1c026fcc5a5085d37de6f384dc9beb1e4c39b44518cf21e52225c44b010211426f9c43307e610126f8c3b5006537be21984e09bdb0b9c181450389d2140a6f5c6b10ede1a6a37ac63d0b1a0fdc32585dd098119f633e86f49bd305f418e4de79bb21cda6f2c14303851bae3c386ea9bc710cc26e4de187d214fa188c63d0e521cac33f86790f061e5432385430c950c3e1888083061d377e17682469bbb12c430d8ddb8c0e18d26ecc7930f21375e1f983a9081914e603e808305bd14de29b80870a71) (q (ReplayFast.packedGroup 6 0x89a7dcce3f1f714016309813f05fe0c0c801c265044940060808dfc9cd701147354fff9c3201a435987090292004c1d54ffb8c8a25443228ffb1ffb282c19889609ff719147fcc33b065e262a7fbc09701693fd61b680d106dd3fce37f86329fa71c8c3bd4fd19fa23f4a7f5c61b1fd53fc61998fc69fdf0cfc4bf4fed8c26390423d4feb8962120a7f4c5431c4d3f9e34587709f9309a47e44fe5822605127f1c0e301c233c27f0c093017d3f7e07780e5182d3f761eb8ba69fb705c41814fd980fe01f418b4fd782d60c527eacfd113963f4e19989889fa30cfc1988a6e9f9f3b342534fcd810a0c526ebc3dd1bad3f2e37f87968433082410c4fc9855e03dc16b4fc7866226aa4a8c33f06660cf44a84fc583fa19446f384e09f870cac7a583269f8305a40aa4fbf81ea03627dec12d1f771a8c3574fb98b3a15aa7dbc58f1c4d3ed60dd8c1a9f6709ec70a4fb184ae38627d7c36504f638e42f8832c9f5b0c9c19485f10abe19827d5c6930d4d3ea603e82dc9f4f09ec1964fa58c2e193a3bbc3650eed3e8e1ab8f9a9f43046c0a84f9f8bba151c2604f9d85c60c2a150c35304e20a827cdc79b0f1a194432785430baa191a52bc1430615294652b843314a13e6630b8f829f2f184c2ff4f958b3a18bc1dd85189f270fbc2a0460d842e183427b436186c21caa7c8c54d06393e3e2d183650ccd3d361738f4d1eed3e360cf819b18a53e2e1738ecf1c293e2609f8d229f0f17647764e7987ea39e27c2ce3f0ad53e0e3238e1f0c9d3d8633186650be23d82308c6110a053e062a584c09eff08dc1844f7d812e00ca7bdc237053d3de673e83089eef0b9c1934f758cfe193a7b9c613027e11ea7b8c28106513dbe37f8634854302ec2c882a09edb1a940964f6b82ae393408e83269ed308dc6ab4ec3817616447614f678c063bb27b2c1430c5239a27b1c16d02a9092612f82489ec3157c19247778b4609ec3bb4f5f82de11ea7aec08104093d6e71084c49eb305cc18a4f5780fa11527aac2e705fd3d4e0b4814e9ea315143234f4f85ce17fa7a6c32b1e9709ec1b94e919d2211127a4c7310f36193a7a3c6170c060c42789c13b1e253d163ca86790c8d3d0e2b986090c8d3bbe2588eef1da93d0613f8f3f8502390279ec3a309453cd679a84de9e7718ac2cd865e86230c4426085450a8e191c70f864a9e7309bc18e4f378962137a79ac7390e6e19e46ec86470a86192a799cdd90982151c3254f318746120a797c73109853cb61c283bc9db73bb42198edb0f193cae3c6867b1d413ca613085409e4f06bc65640c384fa030c15f4f259a4a347c2058c229e4709841214f2182e20c3278fc3970dde01a238fc71f0ee13c760fe8f1b9a52347c23f8c909e3309ec1614f178e62178a78ac09f01a53c4e08b814e9e2319e43b94f0f84ca0c52786c11b1e1705ac0a74f059e0a2922784c6ff0e593c1e767832a9e0b0cfc4b94f03857e0b0413c82469e03120c390872c9dff094c3424efd84f60c9277dc09f01b53be609e82fe9def042c0a486ad0ced3bd630785029de7027c06a4ef18b46396a777cdf509bd3bb62bc86468edb10cc3b64eeb8c063ba62bc8ed51dcf38843234ee581f20362771c7130e5d3b862d08e5a9dbf38d42614edd891a12fa76dc67b09b93b660fe8c229dab116475ac3f509813ab661181b718193a9e72987371d4307f426f4e9d84d614ea74ac3f7098139ee08d814e9cdf0fd42624e3d8af238f2732c263044538ae135853e9bd3168432f47118e221c842414dc581ee0362213c55d084d356e6ad850d1b89375e1c283c085330a643aa44058c7e10123c9c26506251e1e0288ed48f03007c74e477f8c4a39ba3bbc6431cc91dd62b78e2a8edf19046f4476d8b12375a3b3c6451d691d960258ea08ec7190c756475b80aa3a9a3acc2691d291d5e31f8e7a8e9305ac186472b8c7a1caa3a1c0fd05bd143e273850e843700ec10d421d8076087210cc03b04310e5e01e8396873300f41cc40b1806e02c2056c037015902be01b80ae816700dc0594149809605220a3c04b028d05160258144825b00e409640bd809202f2060c049018102fe02480be8477013411d4239809a08e2098c03902610e6e01e839a847b013411e412f807204ba095c03902550eb602783ac875f013c1d743ab809e0eaa1d8c04f0761193e31e864e8e831e1c3a1468b8f261a2a38fc7930e911c763c9871e802f1d6c00b46fd8eb61bf2365c75b0d951a4e3ad86928d3b1d6c34e47078eb61c72382c75b0e0d19d63b786748df71dbc37d46d38ede1b4a358c76f0d611a963b786a48def1dbc38246e98dee1ba2361c6f70d851c8e3a087228eab1d943ab474f8eca1d8a37fc7770ee91bbe37786fe8e131bbc38447358e6a1d3a36fc7350dbd1b5639a86d48d9b1cd436646f98f021be235dc7810d7519ce3bf86728d9f1dfc36745e38eda178a345c7670bc5153e3ac854e8d131d542a740698d1601a2341c68900d11a0634180688cef1a0403440178cee005a33ac675002d0c76320831c8c8f18ec32344c58c7e1312260c63f0981130e31f84c2898f18fc26344f789ca13da27cc4e509f13b2602b8ec89d3f014c74f4eb18c863ac2738c0511ce13abe2758eae8e7f190c39f4e618c863982733c5a31ccd396e3218e5a9c4b01547124e1b84b6386a70ec0551c39) (ReplayFast.packedGroup 6 0x174e22c90488ba3174c2a885d08eff139c3bf4e219c42131a824c6471c423a52823c5a1099e12aa822c61b0962410e3238f110c611a2e17186290d1541061dd8f95206612b428f8e9f04c200b4121503f87be0f0a81ec1fd2077050c646503982d6055281bcf110c6940d63c5874f0b5540ce1dd862f09451c7e1f9840c8dbb098c16b42d184b203a405682d10d1e1b72287c6310e3e143a3b0c6330dfe1d82719c62f0a3115c62b88e32a06314bc2c985c89cb7165472d4fcb9f96389a817c2e30d1540b61f483a0a057082c121502984da0c5279fc5fd1fee3cfc1954ff39fe61e5a813c45d097d1d063a08772a04b05d4811c10304091dd62c187750c9504ce175813305fd3e2e3228f8aa043112c22a80f9085d405614d8238a01f054c08fc11f023a17fa34fc7090d3d3a267448676a013042c0964ff785da09fc1954fcd87920e0409586ab072d3ea6286823a9de305ac12f83129d131ab43678145047206b414880d29cff039c01b804b02161a1a2d7c5b70b5e15aa35bc57f0a7910b638486b6884f109c2164a238b36199a4a0c355068e0d3451144938926021404383151b4d1bbe26d8dd089271bbc69584931e76169c73f8dcd09b6374468b84bf1282020c03e82df1b0d39fe2d38e7f1c8e361a73fc6ef06f634aa68bcd170a7d39ae0438fcc9c8f041422a4dd380fa12fa6adcd5b1ba5381e0438d17810612fa681c0831f512cb613489e38a720c524f0cdd708f51bbe59684930b4e27840ba86df0102021c1f782051282341437749e1965a124c2d389e10b46345c33282cf1a0527866e68dd1087a169c7038d87059a278c25889e09a2f373421e82911a0a069c68b4e0782020b741348da69a2f37345fb8439088602cc34686970182311407a8dfd1b4d34361f183c29a0b168c1b486649a07361c16c81010a720da41024b2d8926169c08186950b4219945968369040a021422a4b2d8b4e391c16682cf165a340c36f8dd09a070fac6e84b2d928612c44a446ef85ba361a355c6ef0d551b7e0ba84be8d9b058c80f44938b4e3b8431686630d9a124c744810303a2114c1ef8e7e8927373424982cf059a3bc477086de928337342d48dd48dbf10e44a046cd9a560dec24946c582ee0c5234ac5a70895124e77884928ce7046c74f44939b0e169c16c4469810e0b72227c1431f8232ea033c163021611fc0a44011889e34240088cef00ce041468383d108de340a033c0671a060f54686801119de0f4468385c5078e1152033c01119de1b3402280671a0e0f2c1ec8d051a1a09ac7034067802233bc1e380670b8a1152033cd17002233bc1e380450d9a015c044826919ed00460338d050796341c0088bcf01fe403c234448b81e63fda234c3c71a1a345c1ec8d0701fe405422643918d4a1a6a107c1210bfd0046008820e8457042c095420f9a2e019e2278d090d9a0f1c25f844f20123422008c01119c6099c033860f0c2608aa033c01119c6099c2278d090d9a0f1c5958b2d00ce34141e48d0308d2140424585ff041e0e44113448b8a7a18bc25f4067889e342436683c700ce124c25f40678d9a113c68483c716562cb4033848b0ce617fa245c48b097d19ce0088ce307230bdc67b40678022338c1338067044502c624a84be80cf0044671844f1a122cac596820f08ce17fa032c5010a8100460088c53089e11cc6844059825a002c05640118162016414486cd072200440338d050792340c735805300a2321460d810b011a4082008c06500c6003400886c480cf016405886cd00ae0a241c88e6b1a06019403386a7204d019e03180670d261b2c059839504350e461368cf681630a242278d0900ca018c03383c71a1a345c1ea8d03070a11d462980b10d2202b4005800d02560e8435384f10d96086a058c44f1a120f54681847518a61b3403286a5025604240858c8500bb12540a94059851201646868d1707b20f546838d0301f2306c0468385078e409427883a080b340a468183d11a0e03e460d808d0512018c811807f2052340c1e88d0701f2306c02c8011079234141448067078e086c278839500ba142c28a80b119c9017603f853c80b302341e48d050512018c03383c7015a1a4434a868d0d921b7c02c821b040e08246728515048a0a4416885a70a7d01661e48d0500c6017402c8067078e13c41c88673040e08246728515048a14ec14885a705a140a6227846f1a11409e09882f3062633da812c06300ce4084008821b20471b2434880aca043113c684806500c611d462986c5815a3eac095444f87ae0f346838d05089e03e460d90150d89113e1e98d03079a34141eb8d0707b634341e383850742405422746c587b634341e98d03079a34141c283c70742140467184f107ae341c03383bf089e142c28a80ff020a33945e78cef04120a54362501f821a04aa362c28904761b1410d40b180c6019c14a808d047602c434786d0a01b106424f83bc8d9b0f1c3668d09079a34141eb8d0700fa0f6c6869015201940763b2901b8d5e4066351812a889f0efc297844e8d8b1b3c36246cd82ee33da354c6cd0d51405e3478698a01f0f1c80750158832342a809c12d1f76051a808c07d089940368068452a01f1154806c5c11a1d030604680c0a017044c0c281470d621af2804c48d1a153f3e04b80f301a937c67668fcf094605346f8500784c6))) (q (q (ReplayFast.packedGroup 6 0xd8c19646e58ea21d7236dc27705ca08dc14fc309053e1b6c372513d9a760a345f6415182d60542063c0c7084d44ee08b8150a273148416285d089ef15cc30484f69eb70fd47ad8f42a26f3f6c17e4c3d9fe630f23b0c26d0a81144611b8f790a4a14422d6c7610b59426e30e86328e97139c3a5411588b60452227c1ad089d3ee62758fb89be3132c6f84f078c8a3c1a7a2c56f1e89000e1e680028973058c25c4f6f8c2e3dba489d09b12253b3e3228ece8717015c1c5440587ea1012877c11321dd42c604990b09cff057473f4d1787de345a89ac3e5089944be2cd912e9d27014c74950b381ca42ca855c3d5215513fe0af84fea123093c848512d82c204aa7d4c2531f51001613380049fdb107c8964e2b87da38aa09bc1371fd901961338064a16f0fa485b4ee18c5a3b8210cc24f04313c5e0f18f168eff16243bf50318afe40c2060c0df018144ce13182249fc703947f14fdf81e23f7a3b2c15b0ec91d8e31687628eb709743ad513184d21d0a815c25b2055145e0248516944718ac5114f2d87ba3cb2764c3df1d91386e1058e1a9c2f0f7470b4e0f8086383a897c62b20b541460da8c309e8b3d14828510f85d6443a713c20304020222228c4c508a2389a746c2691d191da61d0802b01691b863b486e1061143b630785069fff0f7c20c83c2800b0fa48764003809e11fc7ff800500061acc0a4512d83d23b92895c02d02a544a6025815f0d09184611186110449086e12984f50412086a893c59705b9449607c841f2247078c77951218b2e173488fc55508551bee2d28428801300f437d868500120e5a88ec0f71e29446e2af8569085d446615a856aa22f06c484e511581f2035a052c0a7014a15aa889c60f21e5444608184549c571714715510f85d200ca886c48d09a5442e0188224a213107c883c0f90899100e2bc83f508053a4e0b48e92a20b18b47584f4f8c8a3d3a881c5a306d21982880c2e905d638fa87fc18f031a38ba87ec2a921f703dc3c350f987e6100a6e9c3df077d0b060408dd285730b042af82b8a1ef1e2c3a384f89b9303d47794dc3988237242058dc2a037042c80d422b82b608aa87ac49f02a143ce2bf8504841f020c03f82048247048c10750f1811a037c05750b3812642ca877c08f006e03bc0ae81af009619dc34086b90d1e060c198908aa033074c10240b182da02c27f6c0270042006c0168fec8e4f10b41d744b98972406439350ed8a0214f2875c2471c3a1462874c3df08320ef2873c3ef097d0c1630983049edb3db434d501d8216056c23e901ca1cb03ac20080ae838f071c0a750e3811e02ba870c62d0992428a86fc3cb075543761368088a1b705d407a8204a10b05d4102501b82b6406c84250d982ea432286bc1cd0409435604680df017d434e2bf85caa1a3196c33550cf82da12fa3e5c11700b91f263e587c9011143362d08664a19709b418b50c987d612fa863c01b00420222862c019003e02227d0c1df1f41409e03e8081204d430e08f909ea1830fac85fc103089942f61c383a08e971da43a58512a17709b429e50b982c2407a04ec09b013a15aa7d0c4911f4142de28083a0a16b0a6c05e50b3881602fa858c1bb052a02f2857c1bb1fc11a1e01c8686a15b00e40b183d70d0d42ae1c0850d075942a60f08f149f4305b47d050a788ba12b2852c3eb08a9428e2d086669dc313247c742b389923b82154c2a9056615aa850c1df1f4113fe23f814680cb0fa4032430589fe0c1284fc16d092205427d8c03b02be012c1ed8fb09ebb05d47ae86de843b093c104821c9e2f108c77940058e0a386400283aa822b044c08a8f17098d427604980bc96b30dec5ac4b6b86ee2daa5c0cb8109b62dfa590c09f1c5d248659084db163d244e48981fd1241244e1a281fd1225426e1a5835103fa243a84cc0e115ed425e6ec864ea12b16a459940b3880203ac059509382b64216085814496ab04947174b45a10a2e4c1e88ba6967b2cf45aa8b44a1230bd410c508f8b8614da583c16502c22c1a846c0f3012e034a845c0e72113023c056500789d213bc803508781e2038c57b4fdb861e3f6c18a4b3d84ae094c59e508587b20f545c65081a1021a02841c0e701de2b9202cc6850d021a443518058a1031a8c098507f85f2089a83ecba709b62eba835c3e120d541ee59b9079974a136c5d65077960e136c5825075810a021c18b507387961a02113c4e909de089a838c4f5165d41be0ae81469623013c0258b10a0db17b42fc84eb09da12a42538419077d130e22c84c2a0d713ac276848d078141a65d88bab09b62cea833c3e5074141961f2906381fe1152830c0ff0899089e1328226a01b2e6c5d6847f162d30f62c186171c4d145e025851718192bf610982f08a2f013461385171de230d202ec16d00b9145e0278c3d0a2e127c6224517a01a4184309804d184e013c61e8afd15f6145a806c16902da308c8068c42a0c304fc0278c3d07c20f74042861308f6117423081528a2f054c017811f0a2e0f0282fc25f048d40360278c3d09b630fc62283df0832403424f802f2022054a7f5c4591fd54176176827f0649416e28f8f230a31416628482670a05415e07a8f14a0ab16fc2da856aa0a7014c02881f89edf0d443958f6f0f2d41463118e26a09f079426b4f9788ba3e5a826c7710c69412e31084590621) (ReplayFast.packedGroup 6 0x3d24262466f8b4e19ba91fc18b230148f630991b88a37087c707851f243a146a91dc2cf11c9307e6848c1f0382322a91ccc35194e06d468052378b4e19c23afc75f0b0948d633882b28ddb186c376409b81360caa82dc59320b51e163c284e0a46735dc27a8d329b9307246e4523181b230823c2c7851e8548be532817f1475143e292850ea45b165c2124f339ca63cca915ca4902fe29b2914cde3150d489e1da8424a44b0d4439552238b1e0d54328517984ee45e2910c53d0ba124ce2918932a43f133c6f4521d87c6099c2a050418b3a410290dc5b90ad53afe75f86a0a43345647404ec39d861cf290bc0f501a548562938523157d470e8e18df7887a37da909c3e1078148460fe8deea41f069423d4ee78af217742ea8ee71d693e6e7148f9b0c9e1cc42ee8eb4a41b1ce439b8e351bb23ad42ee864ea2c302948b0520b82020b7a7d5cfab0455482608d9207813e065286ec3ed21b9481662281b51979466626e83a32331480e2588ddaa403185c3254a6b8c1e14124c2ca6b067e2612893c4250852034426a42a584ba08441528242817b023405e50fb81ee43ec89380d8a3ff0f9c022805101ee3a328fec3791b2947ee00b86bf030545fe13d818b22fd47e63098302a3ef04fc7aac6131ea91d1622c8e9489ef13dc3a28f42a3eb19ac6ca51f382161a1a8f8c3f50ea947be2908636a3db0e3c25784571ee547ae19991ea9cb3191472c50b181c642c27f4c57f1fd146ae31691aa8c1b15dc3064e89809a3a228f5c17f0662273a761c7131d853cc62908f30a3d30fac226519b8c56466a8f3c26705f53cc63158f312335479671a8756890f013c0258486a3c703446fc51d1886643e2809c73909b916162c284390b55384e321862d0bfe12b4709816d023e053a6f5c1fd1a51131e085901286b718bc8e8417f9d0a0ccc3ca833102fe457c71a8fc71daa266218ec385074106063758e35098d05fe23e87970dc60d6c324861d05ca19ac6f5813f061605fc6ca8c6d229e08ac35086ad0eca06b40fe8dfd1a1d05fe3cb86e306b60b9430e830b0f2a1bac1988deb027e1924335915f08fa0c641b7836d035a0a448f184b7063a06040bf81470d5e1acc351869d045631dc0ec81ed18b62ff40ff80bca3c71e5471a87970dfe462c2ec8eb5133137ae324866b0f2e1b8c1ad861d05ca0c6418791dd06de0db4148830b1b4e132c0f281d919a634040ff8deaa3c3165c214513f899644fa8d4c5d91d691c7e219871e9fd3164c8d44f918ee61dc433c8dd91fd13e162cb8f84898f3e44263517b8af245ea539c4cb20652836303909a8a9b12c431a4549887210f45394451887a283218ec31d0a92153422851df925a050c55151d38b4a474a6f5c113035a36546d384d103da11f461a906f1bd642728eec30f1b29476e25884dca3b30f6c34251d79c2e11ea8eac5690579474e06882bca3a30eec25651cf8c5e167c28d451d8b2614728e6cf2d0a3938ce2cf8e32a37f164c8df51cb8772147a8d3c3290abe469a8e4c56f0c8d3e061da838c8ed71e243c1876b1ca63e02244c5890911471e08f8156a37f15fc8df51c587da11327a2c5831e89470e30b8e629caf03442d28e57238315a415f51bf8a5e172a3a8c59107e61d428bcc3f722f1140e2bf85029fd33fa432351bd814a06aa8ddc0f501a946de31685fe9ac7358c6c746638cc646dc3334f7b84e20b1c7bd51b98086010418151b78b2a19c289dc16722753ede1aa8fb685430b1c150475389ce162c11b8752a36b14bc7ca51b381a20ae284bd0970ee146c60fb81f3013e035a72cc5991cb146be32185a31cb111a60408468a35b310c0da8cbaa357133433151a98a5e17328d3c62d099a12aa8d2c2e723393c46788918aa34707bc32d81f09f7b042c0ad8fbca3430da48cfc4cf214540be8c5902f0ee146761b28efca05f18748174fe78c820b9430e8fe72315466e2cd8518a33310c4213518d8c5a168c8c65197899a199a8cac4cf14454636266918ca32707f41a7837ca3230d9c8c144a38c5a128a8c7c0f50f0d46361b48666a317187431a5189a0a20d3c32d8cf7185a06d464f5187891606aa8c2c59906e5460e0c58f768df31be438c49fb947a0d344fd518185ce0caa52bc62914ad45fe1b18328a2fb0b9c3ae517b87e61d528bcc5910ea945de02a80570a3d45d635d818293eb26c416389f49f7b3ef40a25173821a04b28b8c5270c3218ca8b7c97f130a3e544be45718a4e15c28b3c4e722cd45b60628106a2d7139c2c48754a2d3097c15c51678c4a1daa8b2c59b0c56146a8b1c02f032945860918194a2bf0cc44da515d923e0cc447d4eaf8c5e3aba8adc0bb18614566041807d05ad455e07e80b4a2ab09a416b5153870e0ff2828ccfd20a2328a8a8c1af193d453e03f807d062945361b2914b84f60ca255ecac5157a149456051498a562b0a8a3c935122208dc4844fa786ca3e9a370c4e70c4e08dc3704d5f9abe0dec67b4ef99e163be40a7514584d20c52501c3631f652536501894d13910ee602b83b90065280e16782c71405358e6b1837919f5450e029805103ed2536166894c9ce30aec73882c2a283384c74f84ac8e971d2c1a6834f12111d2e488835313b1178e07b82de891318a427383a90e96178c1838723091144fe06881f4a0b3142482c82229caf169472b475d84f6)) (q (ReplayFast.packedGroup 6 0x13a4277828920062d02033c0150d8e49f45a581e715c2498c0338b4083cf13bc2749133168209a400a86a3024e17ec2f3830305ea455c04c8b1d021a04b40ad8749161d02e6086929c80cf0a348484015a4fa00e45a5804d03ce2c3c0ad92a1077e1a0400a83a71719005600a8b4b03ce2c3c0ad92a1007201341df868101ba042c05c806715c203a4073838a81730a4406e86af0e060fac1ef83ed171e2e2c5c984ff08fe14340d680b90762497c57a40159696079c587815b254200e402683bf0d0203741d3801517190e9e07880ef07172d74597814984d23d6200ac3a715c2079c1df8b0f16961b44381806707d60f7c1f68b8f17162e4c23f8fa90a1a00541d74067807e2d2c0f38b0f02b64a8401c804d0d5e0efc340810b024e17b42fc85fb0be613ac2f38149171e41b41c58b8b00ce13fc1838b7d25562d7407680e3165e2bd4028809703322d520a4cb4b03ce2c3c0ad92a10072013435783bf0d0205dc0a4847d097d05260bb810b02b61d940a481ad060e2df495592b916b90efe27584ed078e249492d8b93079e2e2c1df841917210e9e5a581e7161e056c950804d007217b42fd85f309d6179c5a283a7010a05dc0b98b8f165e039c3408925079a41b494c4b458d32020406e8681124a03e40818af5165e06d405e492589d213ac5a243a79696079c587815b2542042c02686af007215642b18fc916ba4a8c57a83a716fa0aec1839093035a06f478a8b1c874f4a8c57a80e90d020f1c35785ed0bf617cc27585e720e6051c23e838b17222e2c0f683cb074e0e945c6841f12494a8e0748699017a41ce9518b909f93079c58786991f922bd406f92a901793f268398fc916f941ce5a581e7161e4a843688307047208249538b4083cf079c9578b5c83cf4acc5be816b1696013401c85590ac613ac27682c504a24ad415e81e725764adc04080c901ea03e41df8b2f171a2e2c0b09072a56f05ac9598b7d0ac6156416292b5057a079c95d8b4b04a2013401c84e909d64af45978161256d4af60b592b316fa158c2ac82c5256a0af40f38204a577037495cc0ed040a2cba95ad2b316fa4ad406e80e901da038c5708b2f15ea025c0e880d2a56b2d2c12892b316fa2d2c026803909d213ac95a92b78d020f1c93f90bb17254ad62b1816102c62cbc5c781d10ce60dac8c0830e968b42ec5a252b3824e4abc5ae8b9106f22cbc0b585f90bce074c0aa849108f54ac60e78204a55f05ac8a252ad81d61a02950c25104a62d749508b92a54706b4951820515ea06d459752a3835a081459780ed035e1a0458e9125171a3c5c95152ab835a4aa457a80f7055e42a458e81af1bfa2cba954c1ad036a400459752a789de13a480152a585220b5a951c3cb171549fe1e3927f079e49bc5c5526982d249a2094c10b02514a8627484eb211e2e5294fcb8d01d62b8424580e515e94a760b0812ca53749f45b6529987162e2a94bc1891c5d274e1a889d2a52b13ac27782910536092c5a5529381c203b457852918ab2158c947c05100aa0b0a5c0cb8116554a3627584ef04ba091a945c04109de13b404f811900651b6e313858b06b21b6a942d285172d4a0e9418b30a51313a427683a09fbb3f741ed83d917453f767ee8baea50f13a42769066a50b2e9c2868b4ea5072c942868b3896af2d5c5dc528184ca1b1287bc5730c1243dc7a1527f87aa0f6c5c7527d89d613bc82f4b5796ae14345cf4b4797722e5427a8b46a4f741c459c526d8ac617ec936527983ca0caa93bc1d51bf949d61f7826aa4b709b492d426b84d614f2939c5f90bce11ea938cad5164e0a245914a71939e0cc4538526f89d613b424a83c0a4db43fc1955071a0e22c8a935c07b00e617b42fc85fb0be6179c0d2819b1da149a60e88204a4cf17b42fc85fb0be6179c0e881cb1da149960cd832a96cf16a45b34b5996b22ca2931c4e909de44ca84acb39212a2c9a930c00b2259497e20480d89643046c590453b87de14ea92ec3eb08a5496e1f6853ca4b3155c2af85ca9f17184c8dc8f8aa4af04048aa4e8f87d63a3a88fc551223d201e16382cf100d472e22c8f46a0271484281485f9b9a371c2058c44909b219c42c885f10993e1e037807310b612fa42fc06b00ae0144257885f084e2144435c433091d217e2578431091d216e316845d249d123e6fb901280d712bc92b885110ce21644268ee700d6168442d886a80d7495c428886710b2213402a8021003e01ac0118e2910be1e0c7298ed510aa132424791cb10d6187c4c2485f9ece217a6fbce350cf23e1c75a485b8b02165c3258df710b5495e42f92570c06219a92bc4af10ce3b6c42652558b1a4802929c06f00e612fa61ec59b0c5645da20ac5970aaa10542e445ad87c20fac212456f8c0615bc2c18617187a0dd42d64c3d8c06185c61e52518c460d4475d524f80a6015c25651418be24502147c28f01593de623f8cbc9d4b0b941a28629046e1c2e7bc870a958b0fdc3ab8ea50e152716562833f1389493622c8488a4970f7c1e0470b8c4a1c2a57ec4eb0c5e0eec2ce835b0bfe147c08f8afc819b0fec066842ea4930d1c6b8453d89d613a429e454f89ca15d41f9854ea48f099c112524585da09fc19642ff8c260c0c17f82651eb1490e71c82d88ea709c416387528e171624385524187ee131214ec39d20b10a6614e82989e93) (ReplayFast.packedGroup 6 0x41da005cb110a462c240ff8ae7002a4a1c7ee89e51732032c00a928720f22e8c07784e909da0e8423c8085160e41dc34080691cfe2c3c34787090d0e2c54490800b00264284057847d0866437a291c0cb002a4a1c0ff8ba301de2c447ee84e909da11e4583907707420f744f28b0f034224820ffc0cb03fe032c26d8b11002a4a1c7ee852313ca059458e80390d0201a43518709160a2c3c4908b1303422b92589cb97225a39fc098801316260bcc1d78ef125092c760658015250e11e483b4b17a4c202ba584c039007600dc5848ace93cb49f44f24b0588fa032c0b28015250e2e5c027847f174a2c4c0b590a1163e2c3c23c8b048a47148c00a4b11802a032c9438b7109b62dba587c10d0d0d2c2656b907f15b92b860d890b293d303b40738ada93cb013c0268b4c821f03bc84c41098b8e19c2065c109002a4a1c237810f13d2069c0d29289010a021c1ee8fdd01ea014402284ef09da2794102803303aa073c0eb80cb1622403471b8b5315d22e945d68b1717662e0c5848253060e00dc07581631ded043e084810f002a069c9448081010a49ac10281d315f127a65808014879b13a427583cc821300540878aef09d213b4816928708f204223f5c34b1309042659c8b3307b22bfc2458ad501d61fac0848163165247fc59a410993d22c8c0f38b250412013459c82570076011434086a30212407c58d410983ce2c9407b805109de13b404f8b2100662c340848e89060e0ec459547eb9666122c56a80eb15fe2ce41ec89e91646095c01d8051008a15642a990950b9a49c43f58ae116422c0c5864ae18fd62b5457f8b1b21121a44342815902b6058c5868b3507ce12fc2488b3693d34a9c59449e784da38424f2c0510bf217ec10289e7039e0492135c5ed0bf208140eb81cf095908662ac84e90aa613ac29b826b0b9d043e00a810f13ca00544f484eb0812385c10c80b709d213b40d383a124d602040429018952f056c26349e793ce08124f4d2870029279627584091c2e2cc42058a96821f005408789e50a462cc24f2c01509d213b483389e493cf061c94b49e5802a13a4276902d034a069c05b85230ac2156421489e501ca012402284e909da0e84039808707ce066c765926d15c1148e27484ed0a45279627484ed172e148e1ee83a0821f00540878a97034a2c049438ba7079e15841d18559016e10a42b184eb161e2dfc291928d250a2d3c161829b13cd148e5bf8ba7016e15642b184e90aa613ac2e68b5f057e0a5c4f289e70a4627a2587cb050ac2156405b842909d613bc587875b250a2dbc275888d020201140d392671bf92c3e5d38049016e2d7c843825916de11bc5d1816316061a1c589810903a23c2a581c15b23e52bd608181bf03762b7c9348ad0822313a427581109597040c6fe4a97a50e2cca088c5c51d39043e57a8015086215841d18559016e10a458084e909d613bc27683a1010e043c0888a96821f13a42768015086215841d18559016e10a457a83a1010e11e457f846f16022ce459a8acb01ca012427584ef021e2a64088c2472505043e0b18039079618247a190f70f12095c8568069002604440878709075a459c86f4b0189d213b48164af5802a15841d18559016e10c421480e5009201142b185fb09d213bc27681a708de066c0d280a906560e84039808707d200cc570c1090bf613a427584ef044a40145708af5168642b41238b3c95c32b3c580828d15c2268419b897c95eb0bd4570ca0914220ce44aa49258cb6135a1c5cbb916ce2eaa10ccba508162e6a035d0170159005600a8b0300822e44035838b0e9208640b38117033e06a476581e9029d1d262f685f900a6015c25446d18226051a29ec07100e614f21c5c06b1722124410c4227899219aa035c015160601ac89d8219961e0054581819f034a2c7459786d1043101ae5c8806b03a607ac597837716f901ae587822700d62c72113cb91002a2c0c0208119071606240f28e2f15ea2df402a929116964a5409ac3070ffd01ae5c88015160601042fc85630bf6179c0bc82270346075c0ec832b16fa0c6c09a920f00d63b2a364c0511ef9089e59781ad0433044c00a8b0303522b84047822721161a4434686c90d72060c197929b16da2d2c83f821916811b4600a8b03035e06d458e838b15e90f362e085368717014494542ad89d613b49254227851a0a2c5ae92631681079e12e82ad1c6d005600a8b6c80cf023c07480ac802b2e5409385f90bce11ec1138b2f02c200e40338b5d01da13ac1c58dff172609641e686d1161e49fc034870902d6005434781e70d460fac93784bf171611f4095844d002610241d546d1802a1a8c11541e781fe03e45708af503ce0efe04680ac844f066c11343b1855e42a2113c227002a2c7408686a3025d089e00a868f163a089c57083bf07622d721dfc0e903ce42221d8c3b1165e0bcc0b98e6c844f2c7411383be879b013493e8b4a844f0f345ae86d1021a0054351812d05e60bd41138b408da305cc1c580ff007e0054363816302b62e3c58783eb1c1a3a4c5a5826516820a1c84843cd871600fc08680150d4609a41e6812d02c6056c5c78b0f07d63a4a1e6c4ef09d244cc17a8b40877f2cbc1d8cb1d002a0e9e35190b88717019c5ae838b06f62cba1c5c06716ba005494f868f0716069c570438b83ce42240cd8b1c83cf)))) (q (q (ReplayFast.packedGroup 6 0xffc32744c784f600641fa803f0292181430b8041008a1e5c3ca86ff1c6a3ad4262845702f20cb42f5847b095e18d21ffc28500320d4442143958fe60a1601f80191eb605e42ba81490c2e18147c183430dea0a148a5884f02fe20ba142c03f003215d40a486170c0a3e0c1a18f47050a00641ab83510f550a1601f8f5b02f2115c00c8e290c3e05243028ee922960ccc00c898510a629cc2578f6f104d052601f801910ee23643048f430f161e0c3a38e531bb21fbc0a48433112222d47748e310c3e22940bc88cd1f2a20fc2908e8506c2183442e87c122fa207a0a4c0190c9219ac00c803f11b221dc7a187831ca61e2c3a386090aea0104021814909f231741ca88b51dd238c4247810d0971052601f87ef11b221dc7a1878d0cf61e0c7298217103e184c45a850f1d6900fe26380190c9218f403a803f0086011403d8149118a21dc3078509080a19a42b689c508aa0a143f741498032131c32480750086011403d81490c1e142420286690ada11541ff887d067e1f621ffc63d007e010c02284ed0a462354142c583087a2fc469e8db9175216ac1ff82850dc9148e30b8041008a180c7b387890f061bfc72986310dda12bc23d845708ba3ad444d44ed8fe61fa47b38583087a40d2263c521008a010c876814991920cfc3f140198032238400c84c702922092263c01906821fe2202c043008a183c2bf8508803b0a2c69840198032007420291a1098e1f12202c0770082011403d84ec803b010c022801d0a4615cc22e8405114a224445a87450e5e1cc43a7878d1e86231487685090a4215b42bf85851389101600e857308ba101444188871dd621b2202c01d0a4615cc22b85fd008a46e430180190086101487685090a4215b42bf864720921d7c45945738a46007400c80770082011403d847b095e12fc8c687c10f6a180c76d87b08a47007400c86010c26183c291918d080a229444888c5116a15cc2e944058a4646342e188af1116227c20285d28b873d0c3c486ff0b86220c354c4b10c3618d22e1c573067e1f842e987de8a471e9c1a087a0803b006400e807b0f8a225446c918d077a22a4258861b11721d1439687210dfe3fac1d488d123de466a287c4571d55131e00c833f0f4100660d6807700ea081400c401b8376323200cc1ad098e006c020803f003206540d544f383fa3402263c0770082011403d84c71f1e13b62f285ef0c5a12fc23d44c786ca01040228efd0bd63adc2f88e3906ca09ec2d1807700ea006403c807b097e132424680d51ce20afc6ef919b0b8619c2216ccc31f6a3212202c5730af61f8a18ec60320890ab604680df00d602f2135c6050a1d052646e8847247a47ac17388688223015402885690aba0b0a087c3dd0639018e309830e80bf13248194015821e005402f81a71619017e00a81a9002a068400a810f00be002c1c785f90bf613a4277812500c6052457f8aef021603940718b33164e44cc088928d164649ec59282f5025a1aa410e4149834e0052031c03f09de13b43644015821e002c1c785f90bce018c07480150292483c593414984d6005420282ad021e002c1c784e909d60444263928d02922c3459a8b3925062cc423f842c898f09ac0848b78880b17b42fc8405095109ae00a806301be03ac08780dd00160e3c2fc85e716662bdc7af820503ae2e9200ac06301d203ac087801516662d7c0ba914500c603ac5b78015898e430400a806301d2037c578841f16c1005603180df01ba131c1358921002909ae0a48af302ea0fac13586de898f0fac03180e901be043c06e8aef164e131c20f84530b8e2cea263c10f166d10b6553926320e110161ef906c80c7043c56a81a50bf2002c1c785e700c62b8c574906b08f5079e005838f24e5018e0f3810f15aa2ba40318acd03ae1014005838f0bf2179c0ba847a880b043c56a80dd0409018e0f38ad100c6043c56a80e515ca038c56d8acf00be066c5698af5098e0bcc17a900715ad018e0728ae501c62b6c0888aeb021e2b54567810b00160e0402f80630902066c5698af5012608ac7e686a10d4e1ae437e8185073213cc20241e7821e069456a410f80c6002c07380e10a46043c8418acd0222079c5758ad912422b8c1c0850d0e122b444f28ad3022606bc39388bf075e10b483748bf92422b8c23f847315cd1c9e08780e70e122b44031908301c22b3429181e715b20444575892115c614344f28ad3035e22fc005838100a20374567872708fe2b9c1f58e8d15b927968928ae88e4f1c9c3b2470981ce043c291908302222bac0708acd03ce2b644908ae30a1a22fc0288b210e1122fe00584e909d6010c45f84f515ad1c26073810f15a6148c931810f01ce148c0708acd03ce2b6456b800b2106044457584f512422b8c28684e909d61c2456f81b3125e07a45744709855e3fb4574410f93ca1c2408749e581c21c242918af315f6171c8984921883613ac2768dd28e13025c06e80b482230fb4088468787020eaa291d293091627a21d8c7050d4d07fe34786a3162d00568358af880170054237800a81970f2c70c4069879e3862005c01516022c440058069175e094c93e8b5080d3002c0348253002a4a1c06581ff09b62d3a0ffd27d162101a600a928720fa032a009c0f70761002e0ff8015250e3f7406584eb20f2148c573800b1bae127c23c8b151cfe) (q (ReplayFast.packedGroup 6 0x1c0c33586a3045631d22a3c6170c96193c2c783430a8e27e477e922e8a8f185c32585470c9e12c479984c10e6e1dc439684df0e4212140db8ddb244a19ac7de8c748a872a8c53f8eb50e621e6c39592010686163c4f98efd14c205fc51b43618c2e11742fe88130a8629ec7b387831bb20d8452e817f1465150e23585e90a86180c3cb87950dfe19e47a18eed23922a0c54290130dd9150e30186170962192c2a190370c8d0d8640a892906c228ca40ac18b0eba3edc4f648138c06185c22b83109017023c0c148079e5e1caa328c72b0c9e19443988f9e8ff3076474047f383e63fd40f847ef84c60bf220dc3df0836441a395c79b1f4a1e3432786510e5617542a1864714951fa68ba86988fcf0fd47108eec80d74354046806a8fc7027405a47e18c7e47c23efd1d50df51c4608981bd03051b2e84882f50d961a9c30643f78c4a0ea42c483f708b21c44206401980323a3a3edc01921fd1f6600c926c8fa7006471347cf80323e121dcc01907711f1600c91008f83006488747bd80323a323dac0191e811ec600c8f3e8f5700647dc47a7803237c23d0c0191e0d1dee00c8ecc8ef30064767476d80323b423acc0190eb11dae00c8e3e8ecf0064720475f80323832019c0190065022600c80888eab16548c242d3814e0ff215dc01924da170a154c643236d028e13d86451ce20b0c15d809f01460b4c2de87670bf60aa23a3c18b06ce469a3a0c0191e8217f479f832502f20d0c7ba472785824292384c5f90bde17d42f491c68dcb3ab40e081b91921032e02780ca882305cc20841ff81ce07fa364c2e71f151a1e2fe91408ceb187418546698c7e45e2066c4cb019918f607a92768c1b056c804429581f20a52300c3c90d0d010e1fd8042805f0f8401745d381c2445a231c4631f0102f606f80bc8b87184c7a741338c2604ca17ec61305f907260e490568b57181c817458d8c263be2288c63f0ed5113e3138510822b18fc08a40af88fa113a020c62f2081003e31d917a8007057c00140098802002434880af000e003c02040cb81de032a2c2d15d0b070ccc19f88ea8ae734ac6da81b9188915b62a8855508511536433853191b605fc422452383720704644450f8bca17a425444f99962102c65a44ed80de01b410244c783fa12d602b80511a4230842058d1a895b3b54771876c85530aa487d43018c260c0224ac4911ec510467ec8204880b05ac0a781550942047a1ffc5311d79019e14580668757006486e4147835e051a1ccc69d0e0a02fc00783aa872b042c27f431387020f241cc430383a6053a14ac41b01a90a16764905484e70ea47f5414d81a216941b18f18819b00642d2862f0776147c8f180cd048238fc766814d0959085e21e8ed51ca61cdc8ed41dda3fa34020e3c0190be217f49278f81006502a60ee8f0c80f3184c175830280bb05a408d81c680b7057c0a3404384fa033c054402f892a017401783c0808300f420083d11e3d0066020801900861f4a020c3330081010e19f80408033016c00c40418032184c02080431bda218c19887f280eb0bd4631401984e601e403a8019059a0cf4405407980ea085c00c88070fd101de61682951a8d01d603c8077062e006403a821705ba19c46b44217842e09ce410833f0f9d085e19e8217080a232210bc07900ee0c5c00c880b0fe6006402182c7042e3acc697414997c60a3469940918c2637b203dce631c3e4722022c15303ed00fe0258b02806b18247764019806a052400c882b02fe212c02d881310fa0d043ec4035807e052404885250a4209cc01a80450032016c41d817f1309011630980770082011403d8f95097e11ec2fe923c806b00d41398285102e052401f80910032185c292852106263e541a087e686273d9c3c486ff0c0a0d042a687de850b00d445c4273807e052403a807b089a09cc0a48035003222e47b387831bb24954417805b02fe213a139c01900ee010c03c8273050a1fcc44a821708660c4c69a428580323d9c3c18dd924aa0d043ed4273902a208492a8e1f1ecd024601a8149007e00643f0883702fe215c02d88170c1a1d04506405b85ce48f201ac3f5007e15d40a484e5003218f41488035050a0e541ff84b5096e22542c6843324aa1e643ca879b0e1e1c4c3aa8e350cf637cc87c840d0822024475a84c51bde039c1c9804f222e116c34d86990cea1a14347827300b50ffe1ca801902920a1444a8de31bce49521cac285003200fc0a4861700ee0104022807b072a0ffc1a1864f241a131c3cc87970f2a0d8c3a386ff1c6a3ad422b850f0a421494276847b095e12fc26f8f9503fa1ef2276c33b09f10ffe1ca828507ea00fc0a486050032185c1ff84c709da148431980190292185c01f864900ee0104022807b0ef21dcc3b8877b0e8e38d4799867b0c1a131422b817909f211ec25784bf09be07ec89f891289db131c1ca8019007e052414286050c2e148c75a8f330e621dc43cd861f0ada153427645238032052430b803f08ae116427685230ae6187c2b645738f321e5c3a386ff0a1d15b63f580188a47052401f80190a4a1faa263c395003200fc0a482850c2e193c3cc87970f2a1d1c37f8e351d6a3b5422b850f0a42149427684c68a1f181402080450c1a18c4257847b09f3184c41044ed80323e54429817f1065131e198898487ff00640a48617098e) (ReplayFast.packedGroup 6 0x2fc403385808d5704fc30981cb0a3317f47c443b3978a2f441ea803e8237046c0a9408b8206022a12dc2b72055022e22a87eb011500362d3800d19fe36a41bc8d930d9e19b20e5d06320ca022e1f5847a801b003409f8c6700aa3e2417d85f11c3637ec0e581a70a3232945f4828b01d22084045808d011e1f046198cd1076e37220e5c16900aa04cc17d814f02a6096c6fd902b040638cc1d98088801b47dc162813f05e61aac4248c671a9e08ac3508697001a364c0e5836f1b521b3e32d8da48397072c0ea8cd1216230ca11cc08f1041003611586a10d9e0c1c1498fbd047206f40068cd103322fa414580e9104121268fb83751091212e0b480f5256121263098b7316ea364c652816903a20dbc0aa814f0c5a047a423c6910d4a04ba421cc59007e323a41fd01d097d20ee3b28fbb045502c61f080b0906f11fc451469f881642cc34f86008e130a2c15646ab8d5609641288d4e8d5735041298d6686271aac189449b89361c22419cf71006520be2588f648d0f0bbc343482b938a10f421c8a74904f31fc66181b51825209641281bf036606f46004825885a06c40d78c048037331400d8c2090433eac056481f97ea10046dd48179856102c6bd48159782102c5f741499dae0522409c5a10992489a3fdc43309ba1cec39c86ff1c6a46a431a472989621ca43a247eb87ca11523f2c38d00651e6e22c8f010e891e6625885aa8efb3cec74381e506d51dd63058e3c875705cc08183aa8edf117425d847a8033014400c45618ac215642144059807201623a7c501221642da3a0c0ff2269054608d8150803706c400d46ef8b4a1bba178c02905e1084e10982468e47136c66b471d89b631ca381cd011b46136c6cf42f1804e0bc2377c0d11e05007600e8287051a2f8200ec01d17b11b9e3778dcc89eb0a3427a81c286bf253c1af893c8bd329442c6c43d0872293a2c0ccc919ae16a466f4551987e02f45f842bb8aae154494742a39ca63b520e1c9af137e070c4e082a306861cac398858d130638c40bc833d12b60b9c15d91808547070c4e0896f05460d442b8c30f23e90a8e2b881c3138217a44c141c38b1a260c0e182a312b615c61738e15057709fc80241c3935e16344c181c30fca195c1b3896f11e626f4151857112b6269422e82ba86bb1ce490842a3867a26fa0e1c1c30c5a0a8c4a38e390e39070e4d289af0e060d744dc81c311e6133c4ce84ad1325070e151894712de0d3c0fe81c302f205f47d7898286bb0a8c4a3896f0c563a1c8818e39068623cc4c181fd02fa070a151c7030546133c4ce84cd134a25bc4de858113061c8c75286e713710a8e4b788f306ba267405d874f137226bc151874113051d3e1488e870e820daa1aec8f312de0acc4d789a50ae226f2151c2370b160d7413b82e505461dba391c703099e267426689a512de1c8c75289b88e4725bc38184cd134a18a44d7862b0b36459428f8521074626f42588feb1fa618da373ce8712de0d341488703045a26f430e858113060dac17284cd061226944d786e70dd212c422c87230efa3cc431b4741937a16064b7834d052216043a083671d0e36544dc82491ed11d064ce829111e602ec3a08c351df6036c06c8cd3004e01f407a814f1a0206bc653474191e6453c06c8dfd1db116064b782b3135e16044d247038e061c762c689828e0725bc24989bb1cb61cfc4d2836711e6050c325ccbd0c6340e46d345e982fe26f22c6c333137d1606148834d0ae223cc1b384cf232a36444dc82491c8915c625886291eca26fc38e8603209914260cd8cf4890f0e3c00541c3828611640e18edf0d8106461778191064d12160428f568603099c13683008707112416a80c9062315b42e740a181420e0c1888a7087070284188833f06662632188c3830622028422e84610bfa14244718a930f6a121c55c8ed50e5a29342428a1b247e163449d84d52079121637f84848a8f0cfc4db4509814214242a1c33f0ff51426284818b0f61142628480a1067e23f2284c383014211740d681fd09aa1c2428484870cd634aa284c1ad00da01bc42482052075121e0cd87b0890b480c564438381421174557845d067e26b21b0c1f503f208040a94311814211741b08311154a18a451e4361955e18a4526431188ba02847738a810c5228aa050c3830142117422b8361138a12142ea862106222a82242c4830eea11b2188c31120963b9c53e436188d60d84241c33f13650d861b0846d867e265a1b0c5ef08ae17a477383111c52182430f864b0b020eb43a0846d1d0a26141b08a6688db28fc1b08a42875b45dc467438381422a4422b80a107061cc475a8ab6870711743cd83830f36489451b43838c42193c325861f068616042fe838313fe3bf43f54383868617bc2fe91771d2e1ed419243618a5e140a050c36108ae17f422e85430c2e119c235846d0bde151c3cc87970f2a1e6c3a787210dfe38d433d84b109be13742418485090e0eb421880ef07460f2c0ae83830b0e028475a887b133215c474885290c6d028625885e9150e2a548e18ab501421bb429085250a062ac2050c597117611842fc85f50bd218143038ab1142a15fc284821f0ed61f3c3b380a108510eb63a292288707185c25884dd090612141d183cb07062a1c54a8ab32386167428c8ab50a4214bc318860515610e0e3ab8383075a))) (q (q (ReplayFast.packedGroup 6 0x58c0758131086a13c42c68291049a06b40df8d711fae47dc1b54371a46e072c09f86130b4e0dc4242808b0896040c2f780a1243e08121b8d2370396066c243800d06e21aae6158cc9037632721b8d2370396069c2438001001a04fc1798d7f18c630ac5f1858d0455072e35592370b4e1eac2258409090a121c000800d027e184c179882101423dcc0e58d8319ea318c61587eb17c6058c098807f0d421a5c86a80c1035a06e41488d7106e23f5c8fb482188120bcc1598d8319ea318c615816302621a8434b8827036220846c3482781c2124c7f08821a1423322355d2370b4e1eac2258409090e0004006813f05e6208435585a70f5639ac83146aba46e169c3d5844b0812121c000800d027e0bcc355882199ea318c6158c9d17c6220c0da86a10d2e43523d5c00d090e000491b87619b0633d426d8d7e8e87136c6c046e58dca30e468781b519591c762d385e9025e337c18d8db68dfb1c7463a44878882121a2f1c02b205913ee2ab82790c21121e2d3813f09f6121a2c0c0eb01be30fa2a0c5a1233e4582278c0392101121e2d38e77000248dc38143918722174a1cdc09f03c20652097c5a7090d03360b0815b190500062d3800107d6121422a807f062a00042d383eb1c8e178a000c39b09e203342a085a70ce20e6c0cd81a708de003409f82f318c62f8c2c0810d025e1a9c34986fd000235fa278c00d09e215061cd813f0b4e13ee080859b05bd01966118bd7011a01921cdc54102ee40a42d38671073611bc006813f05e613ec6bf8c6319ea058409886a70dfa1a4c5f180019b1235dc1ec84010002439227dcc630342122c2c0810d025e1a8434b8d7f09f6160467a8c2b087206c47f045e38ce200346b4455180aa02222a0c39b001a13c691b8d688883169c596439b8b4e0e6c3b089e28737169c3b08743027e06ac2f182d9052211bc1798f8905f60ba411284f10ce231a4680816102621a8434b8beb073615442a084fc87370584098843502c204c435386fd088210f41cd8c2e886b1a8435386970d2610d4060477d904a209c0dc81b717fd1d8609f859a8d9f0c1c80d401b83fa006a2face0b22320daa115c22b0262058c64d459b84c609a417d458d8d421a9c34b869321aa10d621a90f08adf15bc07380ef17bd15be5e680eb19e10ede1db8c1701be2f3228dc51b183915266638c23037632422a0c1ad0ce514fe7d08d868a37148c68344fd987e06d465b44fb9fc63f7c6144487905614ac2a443e9827e121c7c443b781ce03845de40c3859e0b344a2406597ae316c4108c90801b01942fe813f05fe0034061826d0b4e380403280c3246e00342d380a10b36117423085ef0bfa17d409f91f90a3622441db83e909fa487489743e98bf217d404e91bc876f3cec61e826d220609f418a84d30f56021427e876080cb030c032800d019b09b47ac4065801a15041db800d018609b491b8521027e169c7b98b0107d201946f0876109f60e748fc85f705ce03342cd877d0a7e06aa1dbc3b7001a150606183b982ee40a21dbc00d018609b409f85a71ee62c041f48de10ec2167c27d85410bee0ee41db91bc8a833dcc00685a700ca04fc8fc451980de0c52061c0c308ce1462066c5a7019a3b4a083c0c9020d14fe3f1809d00da1f021dcc3b90a6e215c6f043b98b3e1b3a1dbc5f10bee150429f839d0b3e0edc04e87c0876f167c8bb40c38b4e003428c813f05f6099c7c482e90bf617dc1f791f7246e150429f84fd01860edc79d859b225e1df424682c10dbe1f8c0d543b7801a169c0618ed30a4203364a682cf059a15bc4a440c3827e184c17d85a7001a099c28c83ef0a8213f429f8f890bf617c42fb91f7246e167c0618f3b2206430c8b080cd035605d410280f50b0a04ce6538cd3037630d2066c6131f1217c409f82fb0b4e00348fb82670a320fbc2a084fd0a7e167c2fd85f7246e030c88191611e76430c0e581a70fc60b0491a8585019a163419982cf087a2662066ccd71a4a06bc65b40c3858a48dc28c800d07de04fc17d82671f1217c42d3853f0b3e45dc03282e9026647dc44580cd035605d436f87d3040a0dbc07a80c3057e1f041dc85690719033691b82c50a3200341f7813f05f6099c7c485f10b4e14fc2cf91770a8213f42fd85f723ee184c0cd9161014a1f041db84bd019a0224225916c876f12fc24283b7112b13446d343b78be2167c8bb83b70f8a449a445c1a71091146628c888a912317bc61e851b0ecd222e2d3800d027e3dcc03282fa90af01c41ce87c08d9f17c41f491770f820e141ce8f290a3d019e0b08856801b0b1409f82f3001a224491b85811116019c2d48c73021a04bc35386930d9d019e1798bf900ce31e2445c1a7111522460cd888a890f09948fc41378c2604dc243811e9117003491b837b1c09221e0f1920690c701544314883826218340b18cba90f706c486a400d90f601f403f8315001921ee43d8e6b001921f60248c0690f7169c22a487781c603a45dd4709852e1c22436c5ef1bd20282434c28b00b10efe14583be90c71f04019820b23f121760da8bc690af058c0ad8c8a90a705740b28c48909f3c3c8fc47cd859e0b343e6484786f634b2006c13f0c260bcc2d3800d0b52213c0cd81a71f1217f40458c65199a2f94033c10d108e019a427d23710930dec6804069809e01a2367c5a9058a) (ReplayFast.packedGroup 6 0x1c8c663493197ae136c5f846e78dce34aa29ac331211114ce29a8533011116fe4988c18854f0a9c695431f811e024c5e041259fee0c7c1408125006516d676385bf0b6a43f219ccd27036636c219ac335067125362cb90d320cd251e1bd8d6481670a2c059494582c604b2499d15700523992498ccc1037e33da497c37b06ee35c21a0c37b1b0d0cde1bb8d8e866b0cdc19a8341123d21765ea885d177d22ce85e88b29253111c2248e109243043c7f48dd69167043c21742b1856222ca489c0ff013123f61f283df0719090612082bc91e7294c548817f145123863018f9891bb116440348d9865e0cc44b1428386ee425c31a420d9bf6083415c828291ab021480848cd8b662332468cd5f06ea33b23f4c1130fd123362dd88c981fe1f8a462ced50e621caa460c33f130122fe52d843314a522a62d988a8917315542ae85ce916b18bc82d48b3951e10cc54e484f909e488210cc5590aa608642e448af8ce2490a454c5bb0ad522966598cbf0a1a326243bcc7d182206d4660486d87de0fac2e6442f8b2e10ba11fc2b90b32090411f8f0290a70fac884484f87de0fac2e843c980160f541e48b9c9057014402b8426904b1dac215481386ce46aa3f5cb5711811f6e0ba8e808427168c13d821305850ac621e843914f10a9e0d98db4852f0a9c158856a85273b041498297184d1d963b287db037a06fc60647db982a07046404765987232b40dd8cd487331d941cc86b2828f044c0a34761a40a34aa135c61904d50f0612483c08c7305a431c451980e214621c1c5990705051e0ae814683b7076c904475387f2204a3a7c16110a51c9e133874e88c70fe4231471d89962bf237dc34d0ea51b3e6758c99036a309a2b2c34d068e243a2adc55b0aca10ba2c0c62d232d114e08184528adb07bc24881f483bb07746b445398b4a470437d4527a17a043c6fc4507931a47ac4bc442d9aca36441bc8cfc878340ac12582e905f90ede07c8f14876704fc187439b820649721c5ca5b065e2842078c0e501e230aa097c84f1a4500060009237092503b607683b6824705840ae8c4a800300040cf812e819b1f048fc4009821e42f42144001825e0b0404c80010cba381c1d985a70e4e04bc91b86430012004c1cd838b08e2048a004c009000219742c083b30b4e1c9c09786430782119c23880cd0bfd00262c084d280031b3c2d392371d0e345c2c0800124a6381c1d98727025e3e8431b846708de11c426985271b52484c2168539005a088c2838761001233e2216c6e50ada3bd421646cf858220ac0974581825e07342d3872703ca133c00083b30c6e20921d9c12f0b4e160436792531c0e0b047d092370c86119c23887db0eee3c5416e83b3090f197424343b38eee3a1c82e86e5048e0ecc2d446cf858220aa2d4cd71193a35143678c62819b048400080cc8b03062c09744fd89fa3492115ce870455148e0ad8ca6867324344738339121511462288d8888d3179c2fd85f90ed903b6076887688a335142868d7a84730c1c6ca412f8b4e148c09782c1210a000431b9237109104be91b85a70e4e11bc2398001099e08e40d5812f06d2114423488a4825f48dc2d38e871a2e04ba228c36708a108e60008637246e169c393847302ea069c0e981d721ce148c6b485a90b0221b465b8bf119ae31cc1458238825f18dc91b8fad025e43b424587eb03dd04be097871d1b9d2296692837b1afd227e1578dc4909321246b4489b9136331c64881bd1a1d16a65f18bf90b522fc244dc89b19aa06dc640489b83663c9a448cc6318f216a463945498a92224460a81b5190114ee9198d888717169c27584e90a760e2a448c1b1035e3032445c6091db520863d58c628133026405a412f825e2082419d05d032220ca443c7c11a45220e30d861d0c3228d2415c17521ad18e60e98e80809f012c027463782ee20aa1e0d06b0ac109761e08cf88427097410944699a0611a425f45d58c6e175431c487da18e43140ca486d887a215e42b8953067e283a42bc33d10870cec4cc433791d60cdc47d482ba0ea12fa413c0330ece0e32412c4511043208467c44518b4e114419785e890430ddc6c647eb82da12fc043912b04451f9690a914915751eae0b08b0e8efb0034187476183fa10b22b7c25f042514ae2b7852a8b1b06dc0da8c368a73027c443842120ba1f92027c04f10f9114621c84508a4714e4291456f81da15ba295c56f01e203a45e945278056458a291c2c11cea12fa243c3210bfd12160058adb16c613d459f442d885a24c4293892e88870f8476e44359b1a32841838d4a83971df40e5442d8a5624ca1e0c37b1ac10ece166923a86e330242918ca8860710ac21383f907810bc6511822b8b463c0a0e5c42d104a303c0e08c7a81d703ac6ba83c91af103ae1ea83cf1ae5033617881948013002467f825719c1002622184311a26210c62880cd076600fc0048c86811730b40db8c02801b169c309813f001a0004243808b01d648dc181884b0ec103ae179800d090e00042d38613027e022c91b83030f56066c0d38c631afe2f8c664822b01d61a9c34981ca8607112c07c87eb083e21b423d41cb887a438a045c13f0c26169c0e5923706e205a421a808b089617bc23080a1060637a221ac371246e072c0cd81a7090e0004006813f05e6360c6bf8c630a2e30ac6648be307ae)) (q (ReplayFast.packedGroup 6 0xcf419f89588fc70cfc47647498afe1d223ecc9db068a277a3e7c57b0af22642289ce7d0a251e1e30e8f9c8edb184c17385370f42115c3f340c3818627d23adc09f2229128e22e84a28e9309bc27446f9932614a22ffc0f91de510860a086748017002c21045af801616ba2fdc00b149d17e6005918e8beb002c52645ed8016288a2f3c00b134916d600585b48b93002c46445c3801622a22cfc00b11990a5e00582968a83002c2a0456b801617d22b2c00b0fc510160058404850b002c14242a980160aa22b1c00b22c115860058e128ab3002c3e7455380163962052c00b014914f600591ae8a6f002c2e1409d80160272294c00b20a913d60058f96823f002c08f44ef80161e1a275c00b1c1113a6005856a890f002c2ff4403871e100a242c4571e790ebe1c083ae85a30cfc16844698aae157c2e444158b4220921ffc39d04490f360dc8c9e8793002c3218486832741740c943978c3214a43194375869e19d2152c34f1bc908a62a4889f1135089e20a8426843325342e841f7854a0ffa035c0df00d507d62cf81f683cf38a47738e628147166405140158df20e5a005c1f5002a17e42f6800b00e61b7c92781e709da133433541e783ea0054039853d00ae01542ac855303ce44442e592630fd5079e2b181f5002a01cc0cd85fb0656069410c8a848017002c00ac1f5045201bc036807303ce11cc25f801506ea089c226437583ea08a403981e708e601bc25f80150a7a015c02885590aa615841ba85cd0792196c8a28a82879307d40f3806f00e611cc25f866b00290dd625784e9246e230c46b888f111621d200ac47d0a7a015c1e48053002a01b4028807306ea11342048b3b16322bec5cf8b0b036a0e621bac53d00ae01542748375001a31bc3f5437580e6086429e805700aa13ac27a41e783ce0f3408481f5079a0dd411443cd83ea1d2429e805700aa014c2758bb116322d5c41b8b9e83cf07d42b185fb03ce067c195906900a2015c2b0822900da014c33590d123464a442b242298a7a015c02985ed0bf213a4275924f24a6403445388a1114614945d941f583ea0f341148109176908a611481a50a6d0f3611481a5079a08a42348a9d09d212121e6c537079a13ba29bc1f5045211cc83d44ef89de13a492384eb0a6e1f642fd8a790ed911a60d482298bf6179c11484688bcf17ec27484ef248e11a68fc88ca83eb179c0fa81090eb62de20fac1f5034e06942f3819b08d2400493187d9146907d63ad87d90bce256c0fa90d1150528d62fd876c92b713a42759275211e41a23adc5e7154209a436281e683eb1564274855309d613bc2e48b3b177207d48348a8f066641ac3ad8b57130915962b28b808be704141f587bc8bcf179c0d28b590bce06a43ec85f309d241fc24245f38bf613a427792470be6496c3b6c2fd12a117ce2a984e909d614dc2ac85cf06eb43444ad8b2b06ea2c9a2f3c1e70bda17e42fd85f30bce29f43ec819b034e11a45428a3521b61db2542c5fb09d213ac29b8aa5045317ec27484ef150a08a253ecb5915461f6453e85fb154b47e44a84aa383ce13a427583ef21762d624adc37706f62d6a2b2c0d90aca256c0d981b915d92a860b89144953b41fc5ac4a8f86ee2e1a542ca7d1a45002e2fc85e700160e3c90744698bda17cc0eb81d308d12a0e5b58b2891971f644a847eb80160e3c27484eb168e1faa27acb5711951216242837b001613a427a4a81893e055253ec00b071e154c27782650c2125464a88ff91ff929ee13382fc89eb2c8c56a84f516711f7e2d287de946b15642a98a3494f315642a985cb24b6173a283c507139929d62ca845294cf40c422949bb881626ea52ec8b923c110862108597083e43f42e74a51896234a2527c5b1243527964f28ca6949b184c2f8900e87ff155c10883fe946b124451a4a3f8afe416251eca3d037a06dc6604a3d990606cc63e4a3590da433a43bc877146a30640dd8c82946b06c40d78c029467107c7724a238c8a264c2de856a8e471c8c66d4a1987be418235bcd57047232b2229c5d10d6e173a20ec41d08a523ce4798a9293db16542cb84d6935b17944d641939066064c01949e98c2e3f2c31a406984a601a24f2c3071aa1278e93c83248d3f1a7c6bf4293852635c46a2829b185524c64988bf493af023485a469f9af630ac6bb869f19910ffe1ff824293a7155c75c474f8b2e447c2e743ff87fe092a033c74f00cd0ac62f4834b056123fe148836c80cf019c47f815f188d188e1a886231d3639224cec34b1339270612f8e1c937f11748eb84a28ddb19c4682454586da36d218ec6ed063a1dcc2a291e4937b14841d1919b1309144622c851093770f2c74847e189ce162c3f049b986aa0d444eb47e782f21f9a4dbc34d1add1c2e5568a19153e2814561870b149526be1a68d948fcb0d342c58f7a84f30b646b84241884e0f8c2aa41f784f209020fac7e51579046e0fb811b03e926b62f7847a934b05ac807499d86aa274a385c2e30e150e261c482d28e1718a411b834d0e151756184822d22ca14842ea499384f60b5a4a3c94719f915762fe89928aab15542ae85c892031dac4134415882a478247fc74f00ce31522b2c56512020d1447f49938f6a0cb24c1c265044525be4c484b112fd246e19a800d1235256e58d81bf15dd246e49b833312350cde19b8cfa8e47) (ReplayFast.packedGroup 6 0x20ec64e8063080900ee073803b17c501260fd8848807b039c29a403b802e0384615809713bd00be6c381fd002e42e4350869709a6102420f8fe11855005e01d8cf5002e30ac6c381ed125d005e00b8cc9005e07946c3402f807624bc67a4017805e04fc00b402f802e00ec0178f211091005e0778093035a318c0868017193a018435086b91b0e060c0f59248802f318c086803b19ea024c07081ad00ea1a6c35e80bf0306005c1d386ae802f03bc13b859102f202dc01d814103de0d0c0868cf502c200e404980e1009206b40a3803d0c520b9419780b90d4e0a7c23e8409045e08d470c8017078e0e941bf83bd1af503be6b4803b19ea174c077813f02e200bc18640ef8d3601d63528061807603bc67a403d82ba3f9201dc4a1193a361c0e681d703b233246158d71012600ec34c86bb0e2100ee0d684a1193a361c0eb81cd199207646b8803b007a35140308d8302ea30ac14d847d213a03c48648d7e80c30c1c615829b08fa057c23f81451af61ad435986d50d3a427403080f1047a35fc2858ffe807b00ec23e84a1193a361c0e681d91ae2075c0178075045600f4018924503ea084474586ef078a35ec23f8d8307360ac46bf403d80aa00bc3e98075052200ec2508c9d1b0e073466481d71856076401781ad078e04d46c1847f1af60f7c1f183dd1afe36246bb80f1007a427434d91291ad2095c4e08d3309f60afa09acd8703b2075c0178075045600ec23e83eb07c214e426840759b0e07340ec8d71005e35a41218249248a3a1c3ec403b9b0e073466481ad0942327408980751b06016c35781351afe075c61586b30d3a024c07880bf086600ea09acd8703b235c40eb8c2b026a059402a820882cb059401787d282cb06b42508c9d1b0e0734664811300ea360c02d86b30e0a075c6158093009600bc1e383ed07ca0f7c6bb8d7b007a0e041d780170a1611441038246826b06b42508c9d1b0e0734664811300ea360c02d86b30e0a1a7435786a303ae30ac049804b005e04d41e383ed07ca0f7c6bb8d7b007a0e041d780170a1611441038245052202f40b28be2826b361c26590be80eb128464e8d87039a07646b881d7185600bc0d68175043601d4081813480eb06b46c381cd03ae086c017807500ae1f4a03acd8703ae35fc07884a1193a073461581ad1af61a7c03a83cb07321b4a10dc3eb07ce0f8434f41358aa202246a282b9053604d2104cd4505720a6c401403b8d1e1a8c0b28be321e200ea0b2c1a30d9a318a077d0b918c500ee01d8c2a80eb205c01dc1d71b0d00be6b48a7919ea00bc10d80751af635fc136820904ca34cc03f808701061d7c6a2824d0342332401d81610352318a01dc0ef0076013433b869715c2293203acd6914f233d410d8d7f01de09b4017820904ca34cc01d807f010e020c3af8d45009a09340b286810d8e0684664807508f2208203acd330a7608740d4807482cb05740b28161193a360c3e58c62843700bc04390611ad200bc10c8a7919ea06b4204826504da35dc1048d33007601fc04380830ebe35140268d89049a0264527848b199230ac7f0869b0dee1a14855815d02ca35ec64e80b11b0508663a090650b2e1da2104cd8907b20f541e78d7f1aee35ec3a09065070a0862017cd6914f233d41328d33007601fc04380830ebe3514026826d1b122f8c01782091b0e07ac0f281ed193a3324615821b07b20f6c1ea83cf1afe360c6bb8d7b091a288a10dc0e7049a01fc043867721de1a5c6bf887b08121132104ccf502ba32740f58d86805f29e467a8be304ca34cc01d807f010e020c3af8d45041209b412681ad1ae200bc615821b0476327210dc1ad049a01fc04380830ebe09b41328d331a8a082401d8a7919ea2f8c6b8802f1856039c6c4815d0436360c7d886b3028a33240f18d86843705740a08be301ce09b46c4807f010e020c3af8d4504ca09342d48d330076013423a8d7707aa1a04363814904351b4e23a8c62847707a46c3402f81ce35140268d89011a0a6c85a869b0da6405411d83070a16114464e802f1b0605948ec4a79894232741328d3300fe021c041875f1a8a06b40d28c6305ea3ef41838d7103b2361a4fdc4b90a4a0eba250c9fb02d22da40a7820f1f82361c250811f0c260c346b449fb83a6361a4dcc9b913f5260e664810d17c629e4352917305e635a419a8ff7130529e634886bd0a69293e07380e117c629362458c2a946b06846644a2388323cb24c1c2f305ea260c699425b84ae094c699825b1a8927d61eb83cb07a2360c6bd8d770846123479649df81ba03bc06a841f1afd26960ae8161193a3c4c631498f815224ba3b4cb6901fe0f94233c5650afe1da2120c44704810f2623884670791256e4458da089f313e4605494d89b636824a0c1fb09fa136c8d648e9801a2712138c237058e09c414f48e581fa1b72388c31b0e2114d629a880a828b044c1838144919b0fbc044826d23cd232e0da8ce6919312c44e2478782861e1a461c1790a9122a608f8e9e91432664199897a8fd70b3c4cc800d067a254a0abc157023a1faa44dca7f067e263a3ecc9410fb1223e1ab835111d11f664ce87d8911711fc6cc48758c06410a2d6c35706aa23922aac3ef0aaa16b2153c2a719b920de2cb842a8607165c181482587521e6a2e7c613226d0a5e14b85ce8fd73c4c81c8d228fcf))))) (q (q (q (ReplayFast.packedGroup 6 0x14402b805309f2136c25a81a517f6222c41d411f8f7601bc0368205098d032e335805700a2032c7c38dc2819719ac08f805700a630f425784a51156228c45386030c32226c6fb84330ee636fc0658632823f30f402b80511f0e370c25888cf095a21e2065c05500a21434612840b1ab1032626b8e3b09a9031e028805303961524868801a8093169c036807105220b34024404199fa328c0d78cce80333e541f78e3b04c218bc2ce917708ba0d6c0b680890032109c06380c90081006622e835b02da3e54317859d22ee0fbc71d82610112112400c8f932042156c30783f907f6032c243811f03fe00cc176871c840f05746d3411b8a5e4592077c20d0412190c0fa822b02364634316895101de0ccc198894b0db6270a08dc11b041208ac26781f5041a081c19888a112a23fc4199894b027e1b6c4da89c3043607848ca420783ea3f5208dc2090456133c103820d0b4246841b48d0501a21854315811b03f60d14172837d0de61bc437186eb06160c240a0822d03f20b0c0bc8f38845707d4104822b047608fc11e833f0455046e068811b010a020c18185c71e0508fe115823b041207d410690e1068608fc121c33f12f508fe301861d12a20cfc4c08eed0f161e243c7870f0dfe19f431a837d095e136c22e84031ee508ee11581f51fa108ae26781f50412294c537898b045643848ca8a61130a15f47628a6507ea086c37d80d113b908ae0fa836913ba294c4c5822b0cae15f410484cf14de190c7628a6507ea1bec4c2895101de2984529823b043508ae2be8209099e07d4537861d0b423cec3328d05130a0d0c4ee858b04e2177c37d83f514c90836267822b214617c4103919521c207d41628209048608344c589cb1356270c1a284b1047e252c11b89511f120f040ae8d52847f133c8ca90e101a246cc178823f20be381c6c7420d8486081c267822b219a465487081f5058a168432182c7066229844ee8a6f0962034415f91b305e2395c11f827d041a417c703859f1a6e0a245f34245955a2a4476a8ab684870cfc11590e103ea08244508333131225fc117c603096208d2115c36903ea133c10489511faa08bc121822b114204fc0f0821b1369090e23e8fd5067e0ccc11ec603114225bc11acf111dd908be0fa8fd503ea2544117833f066608d44bd422f83ea081c4a88369068608bc11dc13f03c108d610482f306f60da426784090c860cfc1998f670c0625fc49f87d50f1218b416582c90dfe426c8c58521095e12dc1ed845d01de45bc25384f1078208dc0e8813f189d08be104861d099e07d44a886430456262c4a589ab0fee0b9431680ef09ea270c3e2858b046e10bc18483a30a2508ae19882c713b9078624581d503c206aa077c61309ea1174077421d81fe02d210cc5a7040d0826267821901a246341048a4b146e28a451d821b89623b543968e530e421cdc8cc8fea843308244ec82190c5a185410e84cf041228dc52581ad043612c43908a3b1ba239a4239901b18ed0876104862d146e195c10d8721041218b40fa8a210c2a133c0d68a4b146e12c41a38a3b1b6239a4239901b18d5086e514872d1daa28ea10cc4cf04121684255821194420cc44bb420983ea0cfc1998964840f133c376820703ea08245368a491402133c3388f3b15823b4c36d4209866607d4103833f130d081e33884cf092507fe30987c1090d07d61b39047030b17c40b2c18b064d057670386c482a33b0c9084149834a312a0a2cd15187606d465741358a3616341b8409d83fa2342021c09d008503ce07d820481e3332c64f81bb185903be38e8e3b1f2a0ba479140dd9ea63f04316811e819722a424b8f62817319c47334097835a13b203ac5191869018e769800680c3169c905405b862604aa026c1d909d9012616e8006807b41942cb9060805f0cec19e88fa802f013477f4007800e33d42508017005e1aac64e8cc9037a35c431e8d68805f001c28440179ad2001c67a81a70336128464e8017034a318c0ad8dfd01ba260a003c02f1b06001c664819f18c601246bf803d17c6039c00b846f1aee0f4420081ff0e32361c02d84d309aa10240008444809300bc6c18049193a001c29f8cc8809300bc6c181fb109207f41f580071992067c6318177107d00f651a8007949e00bc6c18473000d00ee01e86ae800f361c0fd8c63021a42e435086970d721a9c3498039005e360c01d8d7f00b60124003808f01262f8c61580f300a227d43d5892f109209340bb825b01120fbc6c44049805e360c00b89a5009230ac26984231af6032c12686c51ad1016e0178d8303fa11f42488074809300bc6c181fd002e2b8405f8d7b0812443201dc02f1b0607f45b2843107d61374884873d1856024c05f85d303060614204866920c20a3c5f1402f809201840fd84db1afe00bc10c81aa805f0124664806118c6043402d8d87007635dc1e984b908fa00ba024c04909b635fc6c3806118c607f4031898f00eb20ec64e4063802e11f40a884d3193a106423f8d7a80c301840cf8cc880c304fc0d48be3002e07f40fd884902e2018c64e811300c20c6440586bf0d26422c3c9814880c3005c19a405b8092018402d8cc880c301840cf8c6280b70184631801700c63274089806118c607f4258805b03521abc5f1803d8d1e1aec01e4063822e3c2a030cd8703fa005c5b480490962) (q (ReplayFast.packedGroup 6 0x4540e5800f002a441439f8017004604448f0816c8047008c2678021003e0654012821b0f71009602880530ec9008e418880106b2214200bc071187a01cc2ca806508a5005602b8051002a165c8f08311022201b403882d6802b22641aa880102220aec2a9834b10a1003e04e8003022a072c00a800f0b4e01bc02b805500a2014c03a8cad1b5e355c6d680e5079600942228c6d0e3600e4085815b0d4a005c0968db705e6432c6ca400fa20a01bc039800f113a22dc25f84b11b65003e61e8055001e06bc0118603119e20247b48840801f441402b80510ad2478400788848047441461e81af00aa355c7748835100608dc4514015839618ec08a8003013a015c02a8051002a22648f0888107e204442bc880f11be180c7768075170a355c14c878a802b000c04e8015004604fc6364023802a0bcc001809d1b5e015c6d683cb00a201d407280551aae014c65681cb022a169c023803902b61834353870700d238642228db704a215e400388e10b62047a00ac003013a36bc02b8dad00a201d407280551aae014c65681cb022a169c023802300e20054818803f18da00e40ad820d1376093c1118d3a841b3e6c4588775103100fe001809d1b5e015c6d683cb00a201d40298cad022a169c012820d08f236aa012c0e5088a1c5c38c86970d1e42bc8788cd5033a2fb200ac02500e631bc69d8015074236aa00ac0551aae093c02b8dad0796014403a80e500a632b41c0803f18da083400a8444841b10040d48bec807f0f2c072803e83970454001809d00a2015c44b91e10222072c42280551aae014c656806f00e20c5411c41cb901a0d3442240cb9b5e102c6d6406580da01c44c981af05ad000e0018065022a225a051c8d3101a08dc42240658146150c038809d00e630f453a800303961d8c06580648413014402b8f2500ea014c27e81b5081632ca032c06f1d020274028807500a61edc0fe822909fa06840cf80e5067e01920e5c09d000601c40398c3d14ea190c31d805100ea01b402b8055003e009402983fd0396229c442889b113a228c30183f30af23bb43c5878322d6394c13784c50bf622940dd82d706d21ee20e5cc3d00a2015c029800f10f221bc43888730c36217c1d48cb31b8204d43d981d91e4a136c3cd4135828620b2007c01f004a0ff461e8057001e222445883a908663702007c595187a190c7758ee91daa224c46785d70c121cbc2c4800f0e92231a001c0a3013a01bc02b805100a601cc113882b0b2e4784290831107e204d40e58c3d0992133c3fc84bf0006086c4a08f1a800701bc03984bf0812014403a805700a6226c453889d11461ee43018df703fa37ac27e87731922347c072909b072e000a0e5c06f00da0144029807100e6237c44088bd0c063bac3fc8eed115a1e0c2658e530f92230c262413580a2015c2cb8311105601bc02b805300e6238c26484cf0ff212fc4558f1d0f8d028e04e80510686015c051882b0b2e478418883f1026a236c7d286170f2a38d445d834300de014402987f90eae3d244558179099615243e341358686014402b82270a42165c08f8fa50c2e180c7f9411f916e21e4714861f0c9e18541d640a3813a032c0514115813a032e028807500ae14646cf840b1b35028e09a8896813b19ac065865b187a082402a804700a619c42d381150a32027426680a30f3e233c45b88a71082224c31283a9086a2b143a2879b087610dc119872f0e6212cc341874d0f1a1cd43bf8f430a59028e0658209022a0274266865b0a3230f402a80530c06072c21a80a32306062c109811f026b0cfc3ee411f823e0d3409a8805041a200a109cc3d00aa01447d382130571083631d8ee908b21224439413585c20b8c3ae87fc8147072c44180a305ca261442c8855026a21420e5c883106a20c441e8839026b0ea4258879a8147180c31d805500a610d40b6811f068a261442c924d10a9027632d85190ce2196404e87b700aa014c3d68435023e0d141a687af01461e9204ec06f00da0814010801f00a2014c03881cb032a04d44c98315013904d600f802100de01b4102805100a6072c0ca8e1500e20c5c338802507fa17b404e4115841219c4065865b187a01bc036805700aa011c028805300e6132426791e1097e08141f88111041a229c44e889b1006228c3dc860303fa3b9c1a984e7026a072c6428ce51f1a342421f8115046242b2106c06f00da0814106821b8f861ecc77587ba841b01bc0388315041a12c419b420d80e201bc18a805100a6462442042098196236c3358671041201bc036805100a601cc32d820d040a1f1c0fe821b099212fc45584b1183d086e3e3805700aa014444b80a31ce60d4c406420d987a234c037805700e201cc26684cf230612fc4558897062e12c41d48d96841319ac61e865b11a622ec10484cd099e22ac44b84b107ee10cc43f420980de01b4028805300e201cc10287c710fa072a0d7c05500a21664161413580de01b40288053035a081409a411f80ae01446c5840b1859032e3358c3d00a2015c213805500a6032c446811f0f6e13b40d78851106239544008237184a232c64b41af80a6014402b84270f6e006c010801f0632065208fc05100ae109c06588970cd6216c08f816d8666214208fc02100a20d9c0c583608197014402b866b0196047c0d6806f00e23e1c6e183151b3a) (ReplayFast.packedGroup 6 0x138400184310052009c0b640038c5a07f432184e108621d4c22e800312a104de12e81fd048e095c316864314c6093c6fb8a590e720cf475084e108ba257c2578431094e13d43a9813705d2000c0b6c0cf02d9091e12e82570992091c12b84c904ba08bc2d3829102f73d9c3c7867d0f1a19ec3c18e530f121bfc3c5870f08ba180c2bc81fd049e137c52a84af07ea13140bd833d14123dcc50e838f2136101c168919284bb095c8c68579123a3d9c3c587890e1e1b8c37f825d0992245448c845d086621ac87c84af071e3dcc19a425da31a2474301862d0c86198c487834323160cf4257890b08ba13d425382e10841095e12b8fee845f19c4117425b887a1e446fb873884af095c12d8eeb1fa1096e531891909623cac7b3425781de3f4430184b11ece08fc3c486ff23162872127d2110e720cfc6fb8980849311f425881fd1a523d8c648423f8c0612c476d422f845e3f44537422f847608bc775823e845f08fc532822f143d08fe11d823f14be4634159891d048f298c52c8df706b908fe2d18fef231a18b415986610686180c2bc8f670f161e243c1870f0dfe394c11f890f067a246448a918b12163ad48f691d0847f3d9c3c7867d0f1a19ec3c486ff0c0648440fe8a1d09c2426c21885e922720df211ec60b0c0623a44af423b94ca29bc11d80ef123e08f453084b11d4e3b5211ec0ef0c86117431682b3099248d44a8861309ea01dc175856105d20ed401980cf04fa170c41b423b94ca29bc11d8a61231a247c316845d14b622fc1fa92110e7a1cec39c87130dc61bfc71a84c1098a17642f08a2123160dd42578141037612a41d1840e847722fc3948a5a8473277419f893e84671774260423191aa408a01fc03f19f908ae12e8d6309b62342114c4330e51025604a827704ea47ea10dcdf52421084e0b49022841b274c096925880330eec00c42098abe155c07c84ee83ff180c18e41cb9daa3c246ee4003800607fa0d7c0031199064e001876c82ff000c0c9416d8006105209ac0030be504b600183aa824b000c480411f8006049208ac0030ab90446001853281cb000c49440cd8006221a063c003019902d600188328147000c413409d8006279a04bc0030fa50226001855880ef000c3e2407580061ef2039c0030f6901c600187b080df000c3d3406d80061e82034c0030ef50196001877880af000c3ac405580061daa029c0030ecd00ce001803280a3000c044404d80061b22024c33f09ee070a023c7431af900fe4a68d9c802f005c65d40238dfa380a00bcc9109b632da00ac59509d1003e6e88f791b8d000e00b803f1046003c00a8649000601bc02b805100a601c4186884506a219ac46d802300ea011c6698ca71b36181c0bf87c70226024c433818306c61af440686b10b1e13fc4f4403f8006005400786490cd6011c00b8333007e0cf43d4403f802a003c001805100a601241a1835106aa07bc82988290ffe09ec01f404980e201bc00b8317001e1924335805700aa0cf44af88110c2e180c7a28f911aa2366c319881d0a42143428e881a808f01bc0288053035a408c2a4403f80aa014403982c3035e1072011c06f00aa014c038866b062a1ada00bc017001e153400b800f00920cfc3eb817f0fe1005e007806d002a3ddc8c0807113260c643248f4d035a005c026866b00aa0144029807519ba001c6ae8cbd01261fa485840178c9201bc038866b002d00861a08d2a802f0c5442440158046062c00b8179001e00540108858802b0054433867f244a20a200ac34b06661cac46e87311156132c00a40238046005c0bc800f0c9201543dd80c90f7e187c33f87c68047005c01181ad001e19240018055019210c47e281fd0b0e1384458920d10e5008e1ab800e802f005c011805300a21d84727800e8047025c00bc19b001e005c01183510f59008e00b87bb002e05e400788070bba3dd43e3401782f2003c02b80532286062c1a18017109a216425288dd10a9005e00b800e80430ccc45d4015a482005200bc3330a6100561998896801f005c0078014803f13242264015800601b4039801501de113200ac06f00da008400f8205032a031c2c2400f804601bc0388025001e30f4001806f00ae0154028805300e200542e3830d007e234c42288230146203446d82e31a8232546a4834d0c0e2d24370807708ae120432d8657249e22aa01fc07100de0c3418c800300da01cc226822b040a00fc0238049867e1f42023c05100a6462201fc33f0f45009618a91f6801f0d940074023800601b40398017089a000c159806f2192000c61e80ef056610c401f8e2b0a42001c01280231156227444d88a71bee3b9c30187730c65008e3128023117622dc4388579096221d2011c05100ea014c023887f10f212c40118cba808f3b54729873706f6138201fc0ef056630f402880750862015c02a8053004a22946ad8049007e011a024c8ab0962236a023c89b026a1eca01fc03f0f7222740da8df71ca100fe10d814310723bac4204025916221cc46988a31dd6233a011c4dd0e7238d424784c303761eca00bc54311c50056001806d00e61152001c09d00060054024805100ea01b402b8055003e01c416f80b5000e1f3416787df05721f7442f8017009a0824156401780ae014440a8bf0802b235c19f87ec801f044415d853c8007027402b80510006))) (q (q (ReplayFast.packedGroup 6 0x333c61881bb1945012649b833f11ed011e1eb91288073014418683c705e600e2021c04719e500c6090811e80531694021402594820cfc0e14023844209d4028402185fa09b42e74013801e00c4012807d010a004c4e9816b05ce04f48fc8215010605641958e150ba2148417986e713c61d5453384531c1e08940d08727019200a4295919d0046034c09886a70d26014c01080491271014e00b800700ca25040294065952e0dec528402585ce003c00985d1004a021c03f8065060100c609f803080cb014404e8a7a80a7001c27e86cf1a32316c648825107a2012e0ad803880630b9c691800f0026174418086c4804307f40038d251a3202cc5eb4013827e0b9c009919d05ce348c158802080270b9c8fc8013065609ec47281aa80270b9c69182b100263ecc010d1590629004e17391f91a46003c30986450646004c05480210062012c27589e3209e27b4214822700a60fe485b82ba80a7191430982e709d638b2025c00f0dce00c6173803080430b9c010803185620b9c3628d2280430c8c173800f0dce278c26a400f85ce19141548065000a011401880530042041415885b5013e1be4195819f1a4640e405382f309aa1d843258c7701423dcc54b91530826003a010c0530062011403282a905ce008492c832b033e212481c82f300ce001c0d0837b108e34a462d8c9117ae09641ed804b01d221a2010c04500a62124018800500ca16dc027802105f2212417382f3000e0dec62d8c232072324430686a70d2601a45eb81a11f8501a607183be804300c40228053109209b4002806505ce47e407284d90041014e0298031808a0b9c91f809f24b20fb40348103041a0bfc01882fc80d348fc04f804524b2157c2ab83ed0c8a062c8fb914f013a15940d540538206408c6fe82be809f191476380f90aa60a22022c0050cd500c613381b8804f04fc63b4005804e0b9c00286571eee00c40cb82fe8063009c00286571c2a0a042b4905d1eee19542dd85c105ce467431585ef00ca0aa40188209008a446c6eb8f72808b235402280330232047c18a8d22808b23f4226807f00d2173a018c1f503221d6c46a8044800b464409f802705ce348c8a791f9233a013c31585ef00ca4554018865d1ffe385482e856905024964002838d031a00ca018c02705ce348c735914f233a013c1db80650c561654154844d0f020b9c69191f904ca06344d688b30062087c019404f809e0b9c2ca86450656155c04f92590b920fb4424914f013a06aa027c2e7029e0bfc09c9022804f0b9c3098645090e01c40cd86450c260b9c2438073055205b40388e1506ce01940ab8595233a0edc02780a5058a21248a78e6b08be39848748431031e0fa409f80531a3a218c2e7821f0b5e147c423802701d603b6556833f135103ae07582c713e214944f740eb838614944d34027804e0b1c0758f1d1212240c775890481d7241c50280eb13f9009e0e1802711f2272c075c1fd0f09009e2928971004e23d2052c2e7233a1914309848700e201cc70a8367076e01940ab82a902da013c09f91f9053e001a027c9130c26121c22f859505e6171c2e085bb0cb6170c05282d308260fa409f8f89009e3d64033886301da11ac09780eb02e236141298d4282e3019c2788c60825f03b40b8812f06f634420b8c37b19d104be278837b18ad01961738613051e019409f812e823f046403c82651a45027e17381050562264a034c0310c2101961738613010601f4335809f0ad20a0413f827b00ca01a4317820b029605ec19185cf1326496400282bf02e205cc08f8463071a445424e81f082f7052c173861300ca18bc140827f00d209ec2b4807d02f60a547aa82fd02de0a7c1424295829618bc2b4807d0106184c0b98fdb22aa0a1692c800508c60e3424e91b084170b9c309809f00ca18bc140827f00d209ec2b4866b00fa020c1058f77057e05cc7ed915524b200140c68033071a1274010420b9e96027e91f809f06e638520b5c2e70656385405481671ea9027e173832b0cd6020c15486451406173c10581390556166403e80851a4605ac04f82bd0a520a1468e84a4813f449404f829509490aae2cc8e3b239e17fc2e282bc84173854155820b1bf646fc11242bf82723d5215dc13f135904be173812e814715a4140827f01450aa6173813f05510ac613487ee8553348c94091f8853f041436e4129862e39b48b44039809600e4094429998da0bd469d424782d6091a147c45d0551005632180148197032c61c428d8fb21512031c2d900c50a2606c859709dd09d63078274829f0d9c0a74043814a010a06ec64301b908262b3820882db19140b6427d8bee17d200cc0192065071e3218540823f0c8c08f405580aa071a13ac39f0222140a130c9e50d6d053e7b081cd1f59017602e814e84bb324c1468bc882ab17ac75b414f864e0bbc7a9411d829e0554232811d0551095e33586630c5a054a127c3912171091e20286130bca097c7858a81219600b4875423b82c600e41eb92ac837305bc028403180620ffa01ec3e501fe00f42339064836716fc0d981b9182108be29b836e82ff3d443ab417b832205fa06bc1f903e603d406b416d88c20bbc24341378502063c1944027896218a40a181fd09c61cec37186ff06ea176c31a4003847604dc7b3878d0cf6095c117824704ba169c148817b03fa) (ReplayFast.packedGroup 6 0x13340e080ef12f907063c18e530f161c4c1fa84330b223a54242840c836f0ccc25781b71fa2180c77687890dfe462c077886b143906de53184af0c0608d450f41b586d643820c2d159013d04164ec833d13a102fe2098388810f112c01085c7020a11340438e3905ad01ae046806b017e0cec7b6416582ca16048c8829482cb160455681ad02ca284c07780c282cb4644104414f8c7e377422c87730f3238d42a587568187013406180d7867626d2061c581067626ac0e58998814f01340418a6f2322257c19d89ca81070cc44e5404d81ae020c05386550186013408ec02f12190136026915c81af160c05380830caa030c026833d067e239a061c4d3014d02e6297826c814f020c333814f0042029c48b833111dd029e05389111272247c1a284b11b6205746c840a7814e0ccc48e81ff1231029e49383331229029633880838cca198431684d28093274c16d8468804300840d8804901060a14258833f1495020e0d882850c56185404180ef23220cfc5258a45147628c450382731fa6376a041c62d0be2020c8ce80a51ba219746d983271ed632ec0db81c11a52072462140a58be2467431686550cae36c41938f6b197206dc0e08d2703923102041c33f1221012604180a50c5a0b0470385f102ba3d746d3865d00920772052c021036212bc142862b01de02940538a39145a08fc51340a78af6029c5178eeb1449029e22c81212092180c52140a5948a28ec51884ad1451020e316815d0cae19541608e070be2020c33886570ca6195431685f101de062c7d3832d0aae0a0415480d681073d7404140218c5a17c405280b90042057470382c11eba369c32b8083885a012677e82d6804302e405282850042195c02480831cb9012601086570172029414280a7092612c40248da3229e37f4009830e814f06d447c40838cae18b431840218be200840cd83268043008405290cd0ce218ac31685ef0be2179419283270ad2020c916819f13c1020e338804502120c3c04f40218be23bf405280b901060a940c6818f018600840cd80a6804318ac31685ef0be20c3c7358e15078641747b085570abe15a40198671071a01142e690bb0a020082053c62b014e417412540a7814a0a14315862d04c2029c33880450455030e05c80a505b2456439f91451d02042401f40a7861e00fc81f80a6810718b42f885e501ba047481c8e4d010601f47d382d7085902e62f8836702c9029632a865d014a0a1430a85f11dfa08f40c280c30f9e0aac32384b1051202e20c2c0a50cba195411e8185050a3ba4158816b0fc50ac623680a4847b180c305823d12be0a261448f768557030c3e782ab0c06120a155c6470f1a19ec26f81fb00261e2437f863501730c3c4af82e30c1614444d789f6814b02940c580b90cba0a962f88326814b02e432a865d0c5a17c42f282ab014a037408e8e4d010601f4196899303b9029615580b90caa1974142862b0c5a17c41308dfb05fa2dec6ca8b77194e0a940a191df0962029448642ab817219542f8830f229e37f48ce801300c50a961a7893881730a1431685e50172195c1b382a5096224e40fe81431a56037465e42a5840e374205cc0b90b2a0a14315862d0be20a94077818b23223e9c196830f0e16155c14084b101ae3684154ce070582433c16b886c854b0a14154893903fa0d3c0a182a485530a1431584b1055224d449684e70c7e11643cc890d234a0f048a3874b1aa90aa6142862d0bca050c15580dd1c9a3d8c15442ab9972057465140b98ce202e403142a986723362152c5e51956037468542898192004a142c62b0c5a0a241529191050a24aa152c62d0512284c19d89aa851318b41448295867e0cf44ab4289867e18ac316919111de0a161428a37067e25aa142d1a5078207f41a78289155227cc11b828485130d3c8d283c103fa0cfc14a8289050b0a1414bc1a500c90a568d28942851308dc4d3428599ca195c675427f84be3f5a136c5930afe183c2818a6b20563abc8e6417f9d421ce471a867902fd07fe22c8e950e5a1c840ff8feb04e626f2121c24314a5031e09f80c684cf151c55c41bb99ba32f40dd8c448147028c194425393aa0d545154227821a3afc8b942218666230210acab5151a2aac54d84ad1581031e10f80c6841704fc8c342099fe229820fac0e91d45079e0ec8dfc8373111c41b41b5867e24e20d9cfbf185906c60d8845d12ee06cc0d8862d0666259429b833d129d06ce4b6897712f206d40fa87831e86070c0d9896b037225a44b381e71c5225cc30f91b512e107d66ec888f0ca106e60dc8976836b25e44bb81b312d606d44b481b98dea259a0dac45d12ee132c00c89710c3e38a44b341b392f225dc4b691cb12e906c64b6896b12ce25dc7758974832f00344a841819d2e29c20bdc66d00c505c64ed87e1148d05ae258918b1fa620ba0adc10d1d7e04aa0abc16102c634220a7c66b0c5a198a08fc1fd023d04f67418eb48117022c6418c19038233da097c599052d030e16c80c3000d04863128824823f0b941a7845902fa060436082a4823348ac56340f981423dca075c3ed02060142072c003047103260cb80648167168c71140a98b7e06cc66581b11859029e4ad8ca2814b11642d5409f91a20ddc6af409d947a332c8a88cf68117022c0da83cc80cf333c61881b119f9019617382fe80a7)) (q (ReplayFast.packedGroup 6 0x1c01c8bed051636544978d0f040636d40d68bed006e01d46d98173000e07340eb81d319aa145c61c831f195a0ab40af82c9052607d41e3875e807336544978d0f00ea36cc0b9800701f603cc0d681a3033231b466a81630d9a1a8434b8db503ae074c61c8cad01c64274164829304be00e202ac0212145012615b914a804b0124012866b01de46441b38595035a015408e833f0b2a029c0618a110452283a02ac0250cd603bc8c88367035a19ac3f38595142a030c55b4049804a19ac8c8859503620474024803513690126024803512c101260a7833d139500960c58319035a009402481d5034e07440d28065061e334c634831f0a46056a024c13d00260c3c68080490316334c0128319035a369c0f681eb186a329c049811303061af435f86b10d3a051c857840908fa2252024c0e701c22fac2458c34804b062c152917f027a460c0c5924500fe07ec1008203034a0ca405a8327032209bc2ab8569050207dc02485eb0bfa23f401283850bfa17ac907844d2192110c02a402591fa10c40d6830f20b60e34237844d053a01bc0a9826109c206c40488105004a1cf44dc825306aa15dc0b8407fa2fe04f48c1830f0316045403f815702b207bc0ae8d01014630d20aec419093e1342051ccd31b2a491482d824b1aa20a6c1278c69022e11e40514159883e3fb420d88531d31055e8c180f7861e369a03fd183061e369c8c1818b248a45fc03f8049065101fe03f82c102ad01fe03f815708de11c4246856d147e22d407b884e82af0c3c381413d80420d9c7584103946e2abc1a8818b020627cc8be83630ae1040e08189aa823b0d9c0b24103858e28dc1a68aaf0c9a0cec3ce8a130cfa0df40fd866b002502ce21e843914ed0246656901b18d901e666e81bd197901d603c807507d6024436f80b30ce219ac2d98580816701e403a83eb0dbe02448d5810301660c3a081c07900ea0fac36f810302ea1d7c09a812d012208347578e5f000e46ac23e81ad00a2099418782f3001e04fc1f487d918da0b8469d8a97050e141c0d88623006a27fa03cd02500eb05d403a914f040901d6187820300f2057404891ab077202cc03a85d0816702448c1800d138a00d408c4075897601d203cc09102ea19c4335914f0b2a01e4102408982060222048c63d02ea12bc187861301220ee48a78671210a19ac8689269062a0da41b3865704d2099412f8e0721e6459485380b301de47a2059c3a32242011401a8fd5016604744c28331138504762c4826b03860cc453440b3806a27ac0598a5b0237268416386da816700d454c4091861e453c0f38175040a06b4934815d08fa3d64132813f012102968af8a64813f0a1c365409198ee32f469f82f5152d012e3388006808b00d41084011809a24ea002c377013e0c3c0258011013e01146b580070ce200d4335859503fa136c0028d6d00f316040ae4045813e39ac02580070ce201142dd8613013e19ac6b78655027e06ac0e38059a29e1132025c37b0023027c187809119de027c0d5861305e6314c5e780e90516004401a89cb0fea0164025815902ee21a468482550962338c4d582f7051d01663358d0e80971fd4687831505e6314c008824d04ca012c02c8079190a055c7d0825681230ecc04f4089820203d43a7404d809a0014043c67100c5006622e8018809b001449b8923010e0134495892d042e24e2043c005123501362d1800506ca3b8405240438a5e046c8159112800b45744968043125600144868923039624e2002c005004204fc29b80731c2a196c0328012808700140108595099211740448537124610cc026830f0cb60d946cf8909010e001c1638090800b047449c8e550042184c09f82e70a6e47dc032828f000a01c40ae914f22aa24ac04c88fb008612c41458bf2812300d447d4089806a249a03dc0210ce238e202fd14d1caa0d940598dc922463f6404f4035836a0cf419f803500be19ac4a9899713360b9c301861700f626548fb83e91eb2004a02fc33f036a017c01a80891eee460c7d98179027a099c2d68090827b38a473787310f1a3bb430189cd24462522048c57904ce23844d9408986860b9c335813f001a0bfc00989b11f36272202fc33d12be180c77687831bb20cf401a81b5067e25644b181b70ca245fc1af4035836a0cf419f817f006a257c4ac8f670f121e0c3c686e31ca619ec76a82950e8e239c7378eb51d424844773817908ae17842578955229a017c870893d036225741a18f7e806b06d48c8817f00420cfc01a88f911e2180c7b381930f060a8c477403582fe06d40108537067e07f401a89b31ece1e3433d8f3708ba268a01ac1fd036a14dc22b86130c8a0cfc12d8eb5027a1cc4219878d1ece00d44e2899f038604fc0b680730afe024410f808882ff06d40108645067a0cfc4a98991132e0b9c8c8860311da13d444d84b102fd0706264842a836f0cf419f895912a6258c47383f506ae3e8c714864f0e6208ca0dac1b506660cfc4c68221036e25fc8e58fd0836f06d4199833f131a06dc2c281c1095e2624301861705063cd20e0c45d12f638a437a861f12fa29cc4c241b786ae3e6c12141b5867e0ccc0db88eb03fa25ec072815112fa000c1108df70e72137c0da896e836f0ccc121833f066626040db8333067e26243018eed0f06394c1fa8333067e1d5c7f780e50c5a) (ReplayFast.packedGroup 6 0x1f400f802f00623bec187808b030a39ea018c01f21c201f402f8951009603840108661005e0c3c726808b00624474115407d80be067c4a8818f031a007c82e80330042012c07086611ff63bf413d830f0bd617f423d83870a7a04f407e822a80bf06844a8818f031a007c82e804b01c200843308667005e427c187808b006201f4237805f01aa3c5c092405f92a2012c082810700bd01f606980db21c20b0200fc02f12a200847fd832106460d94187801f090e01f486880bb0ce6409c8549050817700bc02580be80fb3fec4a883210042007c243830f06ca00bc02580e10cbe126c1e480bb0e05007e2388951009603840108ffb061e039c32f8365005e1c0c1db92391cf63934042807d003d039e191802f0096434423880bf807e00c409e9051017e128c72640bb876e48e2030c20f00c101e6076911e80db00d402ac06d005e292c0fe8a3b00aa0acc05d405580da28ec5258055140e01e42648a37039628a203cc02f00f228840d8830f03fa33f472a921913b20b1c6b24055805e01b451d81fd1496039c02a8657022a14dc22e80ba822b0d0c01781fd1496190c510817d145239e477787331ca628dc361873709ea07142708077016e10c40534055805e01b40fe8a4b00aa43845108a37069212c46858f5d1b61039e0178a3b03fa292c26480bb946e3bbc514406d806a00bc0368a3b02fa28c406c8a2880f30cbc503406d806a03245108a31004200bc0fe80e100da19843bb81b113b20b1c05d8007113e4864611406d805e00840fe8079147606c403682a1140e1b5c29b8e351452115c75a407993b20d9403c8fb3140d036610d8e6e80f30cec0d8406d805e02ec1a9829105e601b403c84111fb2036460d4079836633da036c02f01760a44492806d22b63efc67e406d88223f649184057a2962542027c66b005e01e46da403181da013a016cec70285006e8bf806e802b1df400a800f061d005600a802f01de006c09683b9005a0c3a00dc30f0036005401780ef06da00c40618057005b028401640579eb2015c0ac81608063031c0618177026a1d7c08c91d2805b005401780ef0fe606240c38ff50186184c0cf847b02920e740364015803606b45658761082e06b41878acb0036003c1b5836f056a033c08a80150be2032c105803104ca089401681948063173c018819480370c3c91b800f246e19ac07686430036105c077856a803748dc073866b0cae0c3c30980ed0c8603bc0178acb0ac6006a0b0c25f23a50576448807a82b736d40df8c448193012c0cb402f806a00ba026c2e70c260a3a017d15d11f600bc167833b121a0b9c91b800708823e22017d15d005e2434026866b1e9a0324009404b8b4e012a044c5a702f5016e044805a8087010c02d41038206016a012c02500b502e605c805a8027004c02d40638b4e018a0acc20d00b5003e007805a802b005402d40238046016a027c04f00b5021e043805a8147028c02d415794ba016a097c12f00b502be057805a8017002c02d415394ce016a0a7c9d300b50446088805a829b248402d41499166016a0a1c8b900b504f62e1805a825722d402d411d8706016a08cd25900b5045e3b1805a822b398402d410b8a5e016a082c2d500b503f62de805a81db16ec02d40e98b72016a073c5b300b5038e2cb805a81c3165402d40cb8afe016a063c44900b5030e223805a8183172c02d407b8ba2016a037c025009600d40bd404b80de01ec02580351da502d63f38a14815f165c2aa40a78b420702051c2410371024601a838a811b06b441d4087810a09d203fc62704e101be01088ae80db031c019405b806a016c5368331138d01a61878d008033132400c405b80fe01b40bc8069126e2ad402d8ac706ae1cac3988e6f1519016e1738613051e016a036c05b010e18b40378a170c260b9c036408780d23d3403fca1700df0cec4e3406980b6292403484cd158e19b41a8806f14060d8c8ee406f80b601a4266817a80d3016c52480690cda0d9c8c68a0105b23b4c4db406980b629244098ac706a236d41b1817a80b72924043806900b624dc0378ac7004219c4881406f8c9205ec034827b00b624dc1b18aab0c9218a433683510c9e36d43cb84d10dc605341168ebb247e285a034c06902322712034c05b126e19c40348e8706d2018a034c05b126e03bc10a405b835a2aac46489c5126e3c140a1867104923d7405740478c2e1884076403982c604ac350870100b60f4c4fd401180fe066c037803918da01a4687804705e605e401a81db195a07f4496801111ba2a5a03fc19b00de00e40348d95008e184c5c485850dca10142b9406f827e011a034c047027e01a2035d2a5017901a60348cad03be36d2034c19b1a1e06845f680e718da05840d6804705e600dc085860d0d421a9c34b869300d230e4046806b017a43c40568291086644f414f8dae808f00dc6ca82691e42011a034c1e31b69011e4a880399b2a00dc01c905d006a09a4111829912c244f407e809880730b147aa8fb304f2495c009403780de001c01c8bed01d200dc6ca892f1a1e01d46d98173171237f456580f51b5e145c61c80690d221a3434786971b6a01fc20480cb012208ec0238c6d195a045c87a40919712095412c82511a7636dc6ab83050a2a34342b784ea80ff145c00380e9006e030416482930476011c123814880df)))) (q (q (ReplayFast.packedGroup 6 0x1340f281df19220ddc656404f80061342026c003024e012401481ad0cd606ac02681eb19223204091809306f6001c0279173044e1a8418c869711fe174a027c2f305ea24cc649404d8006012405b80290cd607bc0268cc706ee3352026c0030cd601346ca92af006d013600180b7009219ac18d804d06ee3402026c003005219ac13f92af05720a4c02a4049800600a40d6866b040607640eb81cd03a606940d38049195a30346258c811792024c18d810d01be1c2440580070d7e1a7434980ad00d6329c132825c8093000c0d381a5005207340eb81d9040606b4335804917fa31b46268bc30636044c06f87091016001c35f869d13ae01ac634825f18bd0126001802909a211f4046404597b61e4c5f540418e22057c35e86b10da100b601a81808053010400184d7005a066c014404380060dca016c0030cd6135c5db800d0462010c0228fbf113e00b409740458006083c017866b033606ec7eb8da68087000c11884d70cd600342ab80cb0086069c001866b000200bc025810f033606ec1b78fc10d0e4992021c0011f9e227c8dd804b0bc601ea020c0030cd6135c754802e807f1b9c237804a8067000c1b74029800600bc335804f054e014c66e4021810e014200ec0030cd630e200cc05f0091003e09f861307ca1dba001c00f003600d4006801d006600040728003144200a401086d9003229a402189850fca262a00cc033003a003c00680e1144200a4010872d0e1a000453283f510c2219453785810686039476281ad09ca15d422789850032296c2c891d11d2a39bc344839308b60252014c62d0c860b8417184f514150086371803314de003c00680e1003a288430e85810686133422e862d0002039433a8309028208dc2538985095e016200ec033001e000401a8a6f14ca298411480ef14b5003e00e813f0c2600fc01781fd00020034321802900423d54026853700ca179c8a7807300e211ac007801301323854854865b028a21742008d20805300740178001006603940a8803500da00bc0198a6f14ca296c02e802914c100fe00080330006469400e403d808203c2019c035007a03bc1988033065e2582019c02f00da0cc401e8319007e00a6309800d0c86117487082b309920a3c2b0836b05d60ba41da80330052033c03c403d808a292c022803d146228ec1148000808b01148af40598c3a1b8c37f85d4808b00040418045007b00f47e340458c3a12c403f403fa2be047c4d5403d807a0c64022403d801a0384033802f00b20c3c8c68581068601f40008117099a11743168319007a018c25784a703a200fc084894680c7187418c87fb01210166033802f001a46340708581068601f4000845d0c5a190432184f505d2016405c812b0746043c7b984af00c609dc0428a9f157e16442a787150e3d021630e807f8ff601fa02cc13f0c26019c017800d231a03842c0834300fa000426689bf095e0164031ca0500c627aa02cc067005e133409f8613137e12ec257862d0c8613d400680e1231a38942c0834300fa00040428a9f158610cc11b8d4d00b23562042c61d0ff6046c54c407f8662268203ec641156e28ec4fc8a9505ca09dc2c8832f142a01f4559807f136901f6316864309ea0ba40068a3b0c3a2a544fc800108ba02e40958ab1021e139430285751ee61d44257904c80cf000419889b5134205f406c40638c3a1fea030c05b2109012e6de8bf70802373201ec95f065e29ba006c03d005e012c01a80610362018c4e5800d1c961e5c37f86e306ae1e1c9288607141a26ac11691710a42473c4e14063809600d4324808880c30b3c91b8007246e110401e802f00c213ca006c00d12c1012e0068197009600aa01ec03d043200d4337806322fe065a01ec0c9001a00d433780b30d2a00f202fc06f13390156037823880a7212c0ad403d861e367a000c035007a2a4c000889b00a6090c026885680a700d41988998800300d401e8a9300a6012c121864100aa08640598695150e00345078a2900022a4202ac03d006a2a4c029804b048600bc02a811f150d014e01a803d15262a1c029802f00aa2a4402ec34f105e05ac39285db0dd2295a029c0530036090a029c035007a2a4c0778035150e29dc54884b100a604845454053806a00f4549847d00a62a24065810b23363cb477a4053806a2a442588a8708b213943028fe714510006303847d09621164354800117421a2c3b8404986ae00ba01ec0350c9223cc024803d0c9219ac14b80128093210c507403d807a1fac514802f1c961e7433e9192807b19244798999246e0cec0318a03141d00c601a80d7016900ae01a8a1b0676273a00fc01d12a245fc187802f003e19ac279401f81ea2544187917f003a19ac425820f040a329c0b7819b18d23fdc024914b044635441578007013e34e200ec01f0336007c4a8804b01c23fec7fb914d061e00c4017820f2432088c036834f006a00f40158053042603740b48fc10bd603cc1958569029e029c868801d1296456c4d04053808200ba015c0f50bf2485c86d82050aae032c015808502760cac1d08154808304cc8688052807b00bc09b805d242e03c2018c9510096009200fc951009600944a88ffb005e007c8a6830f00623c4c0d5908d00ce02a486884950e0600f410e8155013500c60178877008202748468a3321a206ac2398702803f) (q (ReplayFast.packedGroup 5 0xc002866b01ee000c000800f000e02ac002866b003a0b0423791e90095007600180a10cd6001409f8c7705e60a44000800f000e02ac01481ad1ba23dcc0b18f2d0262371c35086970d5a02f41ca8c45197a212c0629135007d003e00180070156001401481ad0cd6003423e80f705e604fc63b883b197a00940008017052200746e8816302621a8434b80bd188a212c062803f001e113200ec0030cd600140038001015612ec237804b089a453c6d3401780060a32003c003000a19ac5fb81a70006001c002866b17ee005c00e86e720c241d46d3401d8006001c23e866b000a2fdc00b86371b4d005e23e80030cd6001405082070dce1d047b940078006001c00280290cd6005c0d38d2a802f000c0d6866b17ae08040cd81a517962f0c00b8bc9152e0bcc17a8044802f043410081ad03a2073c5f68bc1063e0c6c0c186bd0d4a2fac03a827f17ea2f744a2829b05e604a402a4007800600143358017000e2fdc00181a1000a19ac65e8c7719ba043400e906114321d0407f91c507d6371c6de8dd50072374200ec003000219ac0d08cdd03f61b9c6e680b1086611bc6e38dbd0c020ec485c4017800600143358017003a06745fb401d802e00a40c58003000a00a40d6866b12a20bcc54b8c76802f05040fd8005005207cc0f88003000a00a433581e1000f06a45fb40058006001c3358029035211cc0cf8005009206b409f84790002134423e80171a52331c5eb8d1902be044c04786d10802010480586af09c21aec90688d91015005e00184d108fa001c09f866b005211cc0cf8005009206b400b801d19a63f6483a844d0e450076089803b028d005e0018007027e19ac0d48473009224c400b844d1fb22faa00bd07517d5001e001800502820124014866b002e134423e808d18b61bf40038bc320c228643a0850f0edd001e00180170cd60124002802909a211f40468c5b0dfa235400e8c4d03ca31b41bc804f000d0076001866b005211f404681ad0226023c0a386af0d76060c18c8951001e11348a78c68802f000c01484d108fa001433584bd011a31a41dc9145229e47a40ae4005800600a4335801d000a077c0cf8c4a800b000c00e866b000a312c0248c9108e6005c46a813f06f6001c7368ca6800b00b40268004809f45146344005800619ac01480490356059c0f58377000a45146ca402d800600343358029009207ac687802500590136001866b009201340d48c5a809b000c335802903d606a41bb8c6c803b013402880030cd600a40f48049184607ac00e804f02960de4003914518690146001866b0052013460681ed195a01241bb8c90809b000c02480290cd6) (ReplayFast.packedGroup 4 0x2e24008802f0eca002c07480368037001400d800d040a3a0402d80f502ae001c24e84990081006e09c81731eaa00ca00ac003001e00bc1ab820f000a03ac096821302723d5401980111b6a107c3b240038072000c006813f00ca0074009400f801e07641a1801b0002008400a400f8036066c0068201004600040108005004a4364061800f012e005401d805704fa0fa2012c005003a006c0118021034a003410080251b6a00ac05180d1007500ae00680e3012e25442cd83e9008a01dc0a68424804b02bc25f4021834a066c0d3820304020074002802108c600ac012800d00ea12ec04b89510b36033408c8c70805708041018025035e2542012c04512a10086006800501c600742378477004a032c08880210a0a098c0604025801a043c252884b01460522011c02309960012011c0010036008c00ac0350029008e00d80350091005601c8209118a0292007c03f03aa005400682010186031c015802512a2003c02282fb0046149a01fc1f9009a0344037803a805706940068025007d000e001802a809b000c721404b8006040a024c0030301011600180f88083000c117403f80061fca01dc0030fb100e60018a70805b000c8f5402980063fd200ec0030cd5003e001836c800f000c26a4005805200340128003000e00143358016800f))) (q (q (ReplayFast.packedGroup 3 0x4e0098017801603da009c00b002600142658015801a012c4a840138002000c00988c500162854310864f0f2e1bfc6ee8ab68027000c005800f803245fc4a8400b801a002c0098049001a000c00780470c9e1e5471a800b002602940008245118a29840168a36801f0034002800f0016004c2658049001a004c00180a50e5636d469580170e6200a41488c45000239bc1278026801f00340058013000600bc1ab81fd0066343a005c00f001600540178003027205cc7aa83570066365200ac00d20463a0403d4011801a0042005c0050006003c0178357002a006c6da8007001a002c008c639093e212c0ab400b801a) (ReplayFast.packedGroup 2 0x47378179061e365468080430022007c01e400980260014017800b00060d5c0fe8019003634a41078021001a038c04080c7020203d407d8dcb02a6002440f8000804337f46d1401b800e00bc0fe848d00364214034401b801a0014063811d0036010c687401b801a1f6c86d8156803300346e880611a55)) (q (ReplayFast.packedGroup 1 0x1400b80010996003c3958731048a002400280170002132c00584b1002900060058031000600bc1ab872b0cf6005c0fe800b000e13842188731000a) (ReplayFast.packedGroup 0 0x7401a80030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23862 : (runProg 6 (evenMask 217) (s23862,get4 s23862 0) p23862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h28 h30 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23862 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4212,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z785 78),(R Z5308 u126 126),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1937,Z6902,Z1937,Z1937⟩,Z2946⟩,⟨⟨(R u68 Z170 68),(R Z4512 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),(R Z5679 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2204,(R Z7187 u64 64),Z2204,Z2204⟩,Z3351⟩,⟨⟨(R u68 Z377 68),Z4923,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1338,Z6114,Z1338,Z1338⟩,⟨Z2602,(R (R Z7443 u28 28) u64 64),Z2602,Z2602⟩,Z3642⟩,⟨⟨Z619,(R (R Z5107 u86 86) u109 109),Z619,Z619⟩,⟨(R u1 Z1663 1),Z6582,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2806,(R Z7679 u47 47),Z2806,Z2806⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4306 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R (R Z5429 u91 91) u126 126),Z905,Z905⟩,⟨Z2018,(R Z6943 u47 47),Z2018,Z2018⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z213 65),Z4600,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,(R (R Z5793 u109 109) u124 124),Z1153,Z1153⟩,⟨Z2234,(R Z7242 u28 28),Z2234,Z2234⟩,Z3412⟩,⟨⟨(R u65 Z430 65),Z4978,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z6274,Z1485,Z1485⟩,⟨Z2666,(R Z7476 u47 47),Z2666,Z2666⟩,Z3719⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5146 u86 86) u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R Z1761 u102 102),Z6653,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2846 117),(R (R Z7724 u28 28) u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4050 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4360 u91 91) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R (R Z5497 u91 91) u126 126),Z956,Z956⟩,⟨(R u48 Z2047 48),(R Z7028 u47 47),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z304,Z4676,Z304,Z304⟩,⟨Z1180,(R Z5864 u126 126),Z1180,Z1180⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z7296 u28 28),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3462⟩,⟨⟨Z493,(R Z5062 u86 86),Z493,Z493⟩,⟨(R u30 Z1518 30),Z6370,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R Z2718 u124 124),(R Z7567 u28 28),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3763⟩,⟨⟨Z722,(R Z5182 u86 86),Z722,Z722⟩,⟨Z1815,(R Z6730 u64 64),Z1815,Z1815⟩,⟨Z2902,(R Z7822 u64 64),Z2902,Z2902⟩,(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4413 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z5557 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7115 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3259⟩,⟨⟨(R u4 Z339 4),(R Z4730 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,Z5998,Z1235,Z1235⟩,⟨(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R Z7400 u28 28),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64)⟩,Z3574⟩,⟨⟨(R u4 Z557 4),(R (R Z5086 u86 86) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1572,(R Z6482 u47 47),Z1572,Z1572⟩,⟨(R u117 Z2747 117),(R Z7637 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3828⟩,⟨⟨Z745,(R Z5249 u102 102),Z745,Z745⟩,⟨(R u68 Z1853 68),(R Z6826 u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2928 57),(R (R Z4158 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4244 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z5329,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z174 68),(R Z4524 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1088,(R (R Z5696 u102 102) u126 126),Z1088,Z1088⟩,⟨(R Z2215 u47 47),Z7196,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3357⟩,⟨⟨Z387,(R Z4935 u126 126),Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z6158 u47 47),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2611,Z7456,Z2611,Z2611⟩,Z3651⟩,⟨⟨(R u78 Z627 78),(R (R Z5112 u86 86) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u65 Z1698 65),(R Z6600 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2818 53),(R Z7687 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4316 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u86 86),(R (R (R Z5452 u91 91) u102 102) u126 126),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2026,Z6976,Z2026,Z2026⟩,(R u57 Z3015 57)⟩,⟨⟨Z225,(R Z4614 u126 126),Z225,Z225⟩,⟨Z1158,(R Z5809 u126 126),Z1158,Z1158⟩,⟨Z2239,Z7259,Z2239,Z2239⟩,Z3418⟩,⟨⟨(R Z461 u14 14),(R Z5021 u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1497 u94 94),(R Z6306 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2675,(R Z7482 u64 64),Z2675,Z2675⟩,Z3733⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z5162 u86 86) u124 124),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1782,(R Z6669 u64 64),Z1782,Z1782⟩,⟨Z2878,(R (R Z7732 u28 28) u64 64),Z2878,Z2878⟩,Z4060⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4368 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z5504 u91 91) u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2066,Z7048,Z2066,Z2066⟩,Z3211⟩,⟨⟨Z317,(R Z4686 u126 126),Z317,Z317⟩,⟨(R u32 Z1187 32),(R (R Z5872 u124 124) u126 126),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2444,(R Z7342 u64 64),Z2444,Z2444⟩,Z3491⟩,⟨⟨Z517,(R (R Z5070 u86 86) u124 124),Z517,Z517⟩,⟨(R u32 Z1556 32),(R Z6407 u28 28),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u53 Z2729 53),(R Z7581 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3784⟩,⟨⟨Z733,(R Z5189 u86 86),Z733,Z733⟩,⟨(R u4 Z1822 4),(R Z6763 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2906,(R Z7834 u47 47),Z2906,Z2906⟩,Z4118⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4418,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z5575 u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2164 106),(R (R Z7127 u28 28) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨⟨(R u4 Z346 4),(R (R Z4906 u86 86) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R Z6018 u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7421,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3579⟩,⟨⟨(R u68 Z577 68),(R (R Z5091 u86 86) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1599,(R Z6492 u64 64),Z1599,Z1599⟩,⟨(R u117 Z2751 117),(R (R Z7642 u28 28) u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩,⟨⟨Z749,Z5264,Z749,Z749⟩,⟨(R u68 Z1860 68),(R Z6837 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2933 121),(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4256 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5371 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2001 u47 47),(R Z6921 u28 28),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z181 1),(R Z4542 u124 124),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1129,(R (R (R Z5705 u102 102) u124 124) u126 126),Z1129,Z1129⟩,⟨Z2222,(R Z7201 u64 64),Z2222,Z2222⟩,Z3375⟩,⟨⟨(R u1 Z396 1),(R (R Z4964 u91 91) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6206,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2635,Z7461,Z2635,Z2635⟩,Z3683⟩,⟨⟨Z637,(R (R (R Z5130 u86 86) u102 102) u109 109),Z637,Z637⟩,⟨Z1715,(R Z6618 u47 47),Z1715,Z1715⟩,⟨(R u53 Z2822 53),(R (R Z7702 u28 28) u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4328 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R (R Z5462 u91 91) u126 126),Z924,Z924⟩,⟨Z2030,(R (R Z6989 u28 28) u47 47),Z2030,Z2030⟩,(R Z3073 u64 64)⟩,⟨⟨Z251,(R Z4632 u109 109),Z251,Z251⟩,⟨Z1164,(R (R Z5826 u109 109) u126 126),Z1164,Z1164⟩,⟨(R u48 Z2248 48),(R Z7275 u47 47),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3425⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z5044 u124 124),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z6322,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2699,(R Z7509 u47 47),Z2699,Z2699⟩,Z3739⟩,⟨⟨Z707,(R (R Z5168 u86 86) u109 109),Z707,Z707⟩,⟨Z1790,(R Z6686 u64 64),Z1790,Z1790⟩,⟨Z2892,(R Z7788 u47 47),Z2892,Z2892⟩,(R Z4074 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4380,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z5528 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z7071 u28 28),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z327,(R Z4702 u126 126),Z327,Z327⟩,⟨Z1205,Z5962,Z1205,Z1205⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z7351 u28 28),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3500⟩,⟨⟨Z541,(R Z5074 u86 86),Z541,Z541⟩,⟨(R u32 Z1560 32),Z6430,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u117 Z2737 117),(R (R Z7587 u28 28) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩,⟨⟨Z737,(R Z5193 u91 91),Z737,Z737⟩,⟨(R u4 Z1831 4),Z6785,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2910,(R (R Z7847 u47 47) u64 64),Z2910,Z2910⟩,(R (R Z4132 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4484 u102 102) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),(R Z5586 u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z7160 u47 47),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R u4 Z353 4),(R (R Z4913 u86 86) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),Z6054,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2560,Z7428,Z2560,Z2560⟩,Z3615⟩,⟨⟨(R u68 Z586 68),(R (R Z5097 u86 86) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1603 u96 96),(R Z6514 u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2757 53),(R Z7659 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3858⟩,⟨⟨Z753,Z5280,Z753,Z753⟩,⟨Z1871,(R Z6873 u64 64),Z1871,Z1871⟩,(R u121 Z2938 121),(R (R Z4180 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4284 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R (R Z5415 u124 124) u126 126),Z885,Z885⟩,⟨Z2008,(R Z6935 u28 28),Z2008,Z2008⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z206 65),Z4552,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R Z5745 u126 126),Z1141,Z1141⟩,⟨Z2226,(R Z7226 u64 64),Z2226,Z2226⟩,Z3384⟩,⟨⟨(R u65 Z418 65),(R Z4971 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z6230 u64 64),Z1447,Z1447⟩,⟨Z2660,(R Z7467 u64 64),Z2660,Z2660⟩,Z3690⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5136 u86 86) u102 102) u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1736 u42 42),Z6634,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2836 117),(R (R Z7715 u28 28) u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4340 u91 91) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R (R (R Z5485 u91 91) u109 109) u124 124),Z938,Z938⟩,⟨(R u48 Z2038 48),(R Z7008 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z289,(R (R Z4642 u109 109) u126 126),Z289,Z289⟩,⟨Z1176,(R (R Z5837 u109 109) u126 126),Z1176,Z1176⟩,⟨(R Z2266 u42 42),(R Z7284 u47 47),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3441⟩,⟨⟨(R u78 Z478 78),(R (R Z5054 u124 124) u126 126),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u30 Z1509 30),Z6342,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2714 u124 124),(R (R Z7521 u28 28) u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3759⟩,⟨⟨Z713,(R Z5178 u86 86),Z713,Z713⟩,⟨Z1805,(R Z6710 u64 64),Z1805,Z1805⟩,⟨Z2898,(R Z7807 u64 64),Z2898,Z2898⟩,Z4088⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4392 u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z989 4),(R Z5539 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2095 57),Z7080,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3245⟩,⟨⟨Z332,(R (R Z4722 u124 124) u126 126),Z332,Z332⟩,⟨(R (R Z1230 u86 86) u96 96),Z5978,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2452 u112 112),(R Z7389 u47 47),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3539⟩,⟨⟨Z546,(R (R Z5080 u86 86) u109 109),Z546,Z546⟩,⟨Z1564,(R Z6450 u28 28),Z1564,Z1564⟩,⟨(R u117 Z2742 117),(R Z7620 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3808⟩,⟨⟨Z741,(R (R Z5220 u91 91) u126 126),Z741,Z741⟩,⟨(R u4 Z1837 4),(R Z6803 u47 47),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2917 57),(R (R Z4142 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4504 u102 102) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1062 117),(R Z5662 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z7172 u64 64),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3331⟩,⟨⟨(R u68 Z367 68),(R (R Z4918 u86 86) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R Z6090 u47 47),Z1328,Z1328⟩,⟨Z2585,(R Z7438 u28 28),Z2585,Z2585⟩,Z3633⟩,⟨⟨Z599,(R (R Z5101 u86 86) u91 91),Z599,Z599⟩,⟨(R u32 Z1614 32),(R (R Z6530 u28 28) u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2761 53),Z7671,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3862⟩,⟨⟨Z757,(R (R Z5290 u109 109) u126 126),Z757,Z757⟩,⟨(R u117 Z1909 117),(R Z6883 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2942 121),(R Z4186 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4220,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z786 78),Z5309,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1945 u46 46),(R Z6906 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z171 68),Z4518,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1070 u86 86),(R (R Z5681 u102 102) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2210 u47 47),(R Z7191 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3352⟩,⟨⟨(R u68 Z378 68),(R Z4925 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u94 94),Z6138,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2607,Z7453,Z2607,Z2607⟩,Z3644⟩,⟨⟨(R Z620 u14 14),(R Z5109 u86 86),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u1 Z1672 1),(R Z6590 u47 47),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2808 53),(R Z7681 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4308 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z911 u86 86),(R Z5430 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2021,(R Z6945 u64 64),Z2021,Z2021⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z214 65),Z4604,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z5794 u109 109) u126 126),Z1155,Z1155⟩,⟨Z2236,(R (R Z7245 u28 28) u47 47),Z2236,Z2236⟩,Z3413⟩,⟨⟨(R u65 Z431 65),(R (R Z5000 u102 102) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z6294,Z1487,Z1487⟩,⟨Z2667,Z7477,Z2667,Z2667⟩,Z3722⟩,⟨⟨(R u78 Z689 78),(R (R Z5157 u86 86) u109 109),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,⟨(R u117 Z2847 117),(R (R Z7726 u28 28) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4052 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4362 u91 91) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z5500 u91 91) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u48 Z2050 48),(R Z7030 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z310,Z4680,Z310,Z310⟩,⟨Z1181,(R (R Z5866 u124 124) u126 126),Z1181,Z1181⟩,⟨(R (R Z2318 u46 46) u47 47),Z7298,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3467⟩,⟨⟨Z512,(R Z5064 u86 86),Z512,Z512⟩,⟨Z1553,Z6382,Z1553,Z1553⟩,⟨(R u53 Z2721 53),(R Z7575 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩,⟨⟨(R Z728 u47 47),(R (R Z5185 u86 86) u126 126),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1816,(R Z6747 u64 64),Z1816,Z1816⟩,⟨Z2903,(R Z7824 u47 47),Z2903,Z2903⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4414 u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R (R Z5563 u109 109) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 Z2123 121),(R Z7117 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3260⟩,⟨⟨(R u4 Z340 4),(R Z4732 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z6002,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z7402,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3575⟩,⟨⟨(R u4 Z561 4),(R Z5087 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1593,Z6486,Z1593,Z1593⟩,⟨(R u117 Z2748 117),(R Z7638 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩,⟨⟨Z746,(R (R Z5255 u102 102) u124 124),Z746,Z746⟩,⟨(R u68 Z1854 68),(R Z6828 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2929 57),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4246 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5338 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1984,(R Z6914 u47 47),Z1984,Z1984⟩,(R u57 Z2953 57)⟩,⟨⟨Z175,Z4530,Z175,Z175⟩,⟨(R u30 Z1090 30),(R (R Z5700 u102 102) u126 126),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2217,Z7197,Z2217,Z2217⟩,Z3359⟩,⟨⟨(R u1 Z389 1),Z4938,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z6166 u64 64),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2613,(R Z7458 u47 47),Z2613,Z2613⟩,Z3671⟩,⟨⟨(R u78 Z628 78),(R (R Z5113 u86 86) u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u65 Z1700 65),Z6602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2819 53),(R Z7698 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4322 u91 91) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z916 u86 86),(R (R Z5453 u91 91) u102 102),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2027,(R Z6981 u64 64),Z2027,Z2027⟩,(R u121 Z3036 121)⟩,⟨⟨Z228,(R Z4616 u126 126),Z228,Z228⟩,⟨Z1160,(R Z5812 u126 126),Z1160,Z1160⟩,⟨Z2240,(R Z7262 u47 47),Z2240,Z2240⟩,Z3420⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5027 u126 126),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1498 u94 94),Z6314,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2677,(R (R Z7487 u47 47) u64 64),Z2677,Z2677⟩,Z3735⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5163 u86 86) u126 126),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1787,(R Z6670 u64 64),Z1787,Z1787⟩,⟨(R Z2880 u64 64),(R Z7775 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4374 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R (R (R Z5506 u91 91) u124 124) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z7052 u64 64),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z321,Z4696,Z321,Z321⟩,⟨(R u32 Z1190 32),Z5895,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2445,(R Z7344 u28 28),Z2445,Z2445⟩,Z3493⟩,⟨⟨Z526,(R (R Z5071 u86 86) u126 126),Z526,Z526⟩,⟨(R u32 Z1557 32),Z6418,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2731 53),(R Z7582 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3786⟩,⟨⟨Z734,(R (R (R Z5190 u86 86) u124 124) u126 126),Z734,Z734⟩,⟨(R u4 Z1825 4),(R Z6778 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2907,(R Z7836 u64 64),Z2907,Z2907⟩,Z4120⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4420,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z1015 68),(R Z5579 u126 126),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z7142 u47 47),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩,⟨⟨(R u4 Z347 4),(R Z4907 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z6022,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7422 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R u68 Z580 68),(R (R Z5093 u86 86) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6498 u28 28),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2752 117),Z7654,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩,⟨⟨Z750,(R Z5266 u126 126),Z750,Z750⟩,⟨(R u68 Z1862 68),(R (R Z6838 u28 28) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2934 121),(R Z4175 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4266 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5388 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2004,Z6923,Z2004,Z2004⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u1 Z186 1),(R Z4544 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,(R (R Z5707 u102 102) u126 126),Z1134,Z1134⟩,⟨Z2223,(R Z7214 u64 64),Z2223,Z2223⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R Z4965 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6210,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2639,Z7462,Z2639,Z2639⟩,Z3684⟩,⟨⟨Z639,(R (R Z5132 u86 86) u102 102),Z639,Z639⟩,⟨Z1718,Z6622,Z1718,Z1718⟩,⟨(R u117 Z2833 117),(R Z7703 u28 28),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4334 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z5473 u91 91) u109 109),Z926,Z926⟩,⟨(R u48 Z2032 48),(R Z6990 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z254 u14 14),(R Z4634 u109 109),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1165,(R (R Z5830 u109 109) u126 126),Z1165,Z1165⟩,⟨(R u48 Z2249 48),(R Z7277 u64 64),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3427⟩,⟨⟨(R u78 Z472 78),(R Z5048 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z6326,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2704,(R Z7511 u64 64),Z2704,Z2704⟩,Z3741⟩,⟨⟨Z708,(R (R (R Z5169 u86 86) u109 109) u124 124),Z708,Z708⟩,⟨Z1799,(R Z6702 u47 47),Z1799,Z1799⟩,⟨Z2893,(R Z7790 u64 64),Z2893,Z2893⟩,(R Z4076 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4386,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5530 u102 102) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2081 u112 112),Z7073,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3242⟩,⟨⟨Z328,(R Z4704 u126 126),Z328,Z328⟩,⟨Z1215,Z5966,Z1215,Z1215⟩,⟨(R (R Z2449 u109 109) u112 112),(R (R Z7352 u28 28) u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3501⟩,⟨⟨(R Z543 u91 91),(R (R Z5076 u86 86) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1561 32),(R Z6438 u47 47),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u117 Z2738 117),Z7600,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩,⟨⟨Z738,(R Z5208 u91 91),Z738,Z738⟩,⟨(R u4 Z1833 4),Z6787,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2911,(R Z7848 u64 64),Z2911,Z2911⟩,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4496 u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z5657 u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7162 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3317⟩,⟨⟨(R u68 Z361 68),(R Z4915 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,(R Z6058 u28 28),Z1288,Z1288⟩,⟨Z2572,(R Z7431 u47 47),Z2572,Z2572⟩,Z3616⟩,⟨⟨(R u68 Z589 68),(R (R Z5098 u86 86) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6526 u28 28),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2758 53),Z7660,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3859⟩,⟨⟨Z754,(R Z5283 u126 126),Z754,Z754⟩,⟨(R u53 Z1874 53),(R Z6875 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2939 121),(R (R Z4182 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5417 u126 126),Z887,Z887⟩,⟨Z2010,Z6937,Z2010,Z2010⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z207 65),(R Z4590 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,(R Z5748 u126 126),Z1146,Z1146⟩,⟨Z2228,Z7233,Z2228,Z2228⟩,Z3385⟩,⟨⟨(R u65 Z424 65),Z4975,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u30 Z1450 30),Z6234,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2661,(R Z7471 u47 47),Z2661,Z2661⟩,Z3691⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5137 u86 86) u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R Z1738 u42 42),(R Z6642 u47 47),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2843 117),(R (R Z7717 u28 28) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4350 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R (R (R Z5486 u91 91) u109 109) u126 126),Z940,Z940⟩,⟨(R u48 Z2039 48),(R Z7013 u47 47),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z301,(R (R Z4644 u109 109) u126 126),Z301,Z301⟩,⟨Z1177,(R Z5855 u126 126),Z1177,Z1177⟩,⟨(R u106 Z2270 106),(R Z7286 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3443⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z5056 u126 126),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z6346 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2715,(R Z7538 u64 64),Z2715,Z2715⟩,Z3760⟩,⟨⟨Z716,(R Z5179 u86 86),Z716,Z716⟩,⟨Z1808,Z6716,Z1808,Z1808⟩,⟨Z2899,(R Z7811 u64 64),Z2899,Z2899⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4408,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R Z5540 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2102 57),(R Z7081 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3247⟩,⟨⟨Z333,(R (R Z4724 u124 124) u126 126),Z333,Z333⟩,⟨(R (R Z1232 u86 86) u96 96),Z5982,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u48 Z2472 48),(R Z7391 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3540⟩,⟨⟨(R u4 Z548 4),(R Z5082 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1566,Z6458,Z1566,Z1566⟩,⟨(R u117 Z2743 117),(R Z7626 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3823⟩,⟨⟨Z742,(R Z5221 u91 91),Z742,Z742⟩,⟨(R u4 Z1838 4),(R Z6805 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2918 57),(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4505 u102 102) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),(R (R Z5672 u102 102) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u106 Z2186 106),Z7173,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3337⟩,⟨⟨(R u68 Z371 68),(R (R Z4919 u86 86) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1335 u94 94),(R Z6098 u64 64),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2598,(R Z7439 u28 28),Z2598,Z2598⟩,Z3635⟩,⟨⟨Z614,(R (R Z5103 u86 86) u102 102),Z614,Z614⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z6531 u28 28) u64 64),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u53 Z2762 53),(R Z7672 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3863⟩,⟨⟨Z758,(R Z5291 u109 109),Z758,Z758⟩,⟨(R u117 Z1913 117),(R Z6898 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2943 121),(R Z4188 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4224 u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5310 u124 124) u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1948 u46 46),Z6908,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z172 68),Z4520,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1082,(R (R Z5683 u102 102) u109 109),Z1082,Z1082⟩,⟨(R Z2212 u47 47),Z7193,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3353⟩,⟨⟨(R u68 Z379 68),(R Z4929 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u94 94),Z6146,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2608,Z7454,Z2608,Z2608⟩,Z3645⟩,⟨⟨(R Z621 u14 14),(R Z5110 u86 86),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1689 65),(R Z6597 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2809 53),(R Z7685 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4310,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u86 86),(R (R Z5443 u91 91) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2024,(R Z6968 u47 47),Z2024,Z2024⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z218 65),(R Z4610 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R Z5795 u109 109),Z1156,Z1156⟩,⟨Z2237,(R Z7246 u28 28),Z2237,Z2237⟩,Z3415⟩,⟨⟨Z436,Z5007,Z436,Z436⟩,⟨(R Z1495 u94 94),Z6298,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2668,(R Z7478 u64 64),Z2668,Z2668⟩,Z3724⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5159 u86 86),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1770,(R Z6662 u47 47),Z1770,Z1770⟩,⟨(R u117 Z2848 117),(R (R Z7730 u28 28) u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4056⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4364 u91 91) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R (R Z5501 u91 91) u126 126),Z966,Z966⟩,⟨Z2053,(R (R Z7035 u47 47) u64 64),Z2053,Z2053⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z315,(R Z4682 u124 124),Z315,Z315⟩,⟨Z1182,(R (R Z5869 u124 124) u126 126),Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7304 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3488⟩,⟨⟨Z514,(R (R Z5065 u86 86) u109 109),Z514,Z514⟩,⟨(R u32 Z1554 32),Z6394,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2724 53),(R Z7577 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3778⟩,⟨⟨(R Z729 u47 47),(R (R Z5187 u86 86) u124 124),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1817,Z6749,Z1817,Z1817⟩,⟨Z2904,(R Z7826 u64 64),Z2904,Z2904⟩,(R Z4114 u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4415 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R Z5564 u109 109) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2125 121),(R Z7122 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3261⟩,⟨⟨(R u4 Z341 4),(R Z4904 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7414,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3577⟩,⟨⟨(R u4 Z564 4),(R (R Z5088 u86 86) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1594,(R Z6489 u64 64),Z1594,Z1594⟩,⟨(R u117 Z2749 117),(R (R Z7640 u28 28) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩,⟨⟨Z747,Z5262,Z747,Z747⟩,⟨(R u68 Z1857 68),(R Z6833 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2930 121),(R Z4168 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4248 u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5352 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1998 u47 47),(R Z6916 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z176 1),Z4536,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u30 Z1093 30),(R (R Z5703 u102 102) u126 126),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2220,(R Z7199 u47 47),Z2220,Z2220⟩,Z3372⟩,⟨⟨(R u1 Z392 1),(R Z4950 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6174,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2623,Z7459,Z2623,Z2623⟩,Z3674⟩,⟨⟨(R u78 Z631 78),(R Z5114 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,Z6606,Z1706,Z1706⟩,⟨(R u53 Z2820 53),(R Z7699 u28 28),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4324 u91 91) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5456 u91 91) u109 109),Z917,Z917⟩,⟨Z2028,(R Z6983 u28 28),Z2028,Z2028⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z249 u14 14),Z4620,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1161,(R (R Z5814 u124 124) u126 126),Z1161,Z1161⟩,⟨Z2241,(R Z7264 u64 64),Z2241,Z2241⟩,Z3422⟩,⟨⟨(R Z464 u42 42),(R (R Z5034 u109 109) u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1499,Z6316,Z1499,Z1499⟩,⟨Z2692,(R Z7488 u64 64),Z2692,Z2692⟩,Z3737⟩,⟨⟨Z705,(R Z5164 u86 86),Z705,Z705⟩,⟨Z1788,(R Z6678 u47 47),Z1788,Z1788⟩,⟨(R Z2881 u64 64),(R Z7781 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4376 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z5508 u91 91) u126 126),Z970,Z970⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z7067 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z322,(R Z4698 u124 124),Z322,Z322⟩,⟨(R u32 Z1191 32),Z5954,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2446,(R Z7347 u28 28),Z2446,Z2446⟩,Z3495⟩,⟨⟨Z532,(R Z5072 u86 86),Z532,Z532⟩,⟨(R u32 Z1558 32),Z6422,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2735 53),(R (R Z7585 u28 28) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3789⟩,⟨⟨Z735,(R (R Z5191 u86 86) u124 124),Z735,Z735⟩,⟨(R u4 Z1827 4),Z6781,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2908,(R (R Z7841 u47 47) u64 64),Z2908,Z2908⟩,(R Z4124 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4470 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R Z5582 u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z7144 u64 64),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R u4 Z351 4),(R (R Z4909 u86 86) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z6038,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7423 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3594⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6502 u28 28),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2753,Z7655,Z2753,Z2753⟩,Z3840⟩,⟨⟨Z751,(R Z5277 u109 109),Z751,Z751⟩,⟨(R u68 Z1863 68),(R Z6855 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2936 121),(R Z4176 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4270,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z5395 u109 109) u126 126),Z864,Z864⟩,⟨Z2005,(R Z6931 u64 64),Z2005,Z2005⟩,Z2999⟩,⟨⟨(R u1 Z192 1),(R Z4546 u126 126),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1135,(R (R Z5730 u109 109) u126 126),Z1135,Z1135⟩,⟨Z2224,(R Z7216 u28 28),Z2224,Z2224⟩,Z3378⟩,⟨⟨(R u1 Z401 1),Z4968,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z6214,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2649,(R Z7465 u47 47),Z2649,Z2649⟩,Z3686⟩,⟨⟨(R Z651 u109 109),(R (R Z5134 u86 86) u102 102),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1724,(R Z6626 u64 64),Z1724,Z1724⟩,⟨(R u117 Z2834 117),(R (R Z7704 u28 28) u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4336 u91 91),Z35,Z35⟩,⟨Z928,(R Z5476 u91 91),Z928,Z928⟩,⟨Z2033,(R (R Z6991 u28 28) u64 64),Z2033,Z2033⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R (R Z4638 u109 109) u124 124),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨Z1169,(R (R Z5833 u109 109) u126 126),Z1169,Z1169⟩,⟨(R u48 Z2259 48),(R Z7280 u47 47),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3428⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5049 u126 126),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u30 Z1505 30),Z6330,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2705,(R Z7516 u28 28),Z2705,Z2705⟩,Z3756⟩,⟨⟨Z710,(R (R (R Z5170 u86 86) u109 109) u126 126),Z710,Z710⟩,⟨Z1802,(R (R Z6706 u47 47) u64 64),Z1802,Z1802⟩,⟨Z2895,(R (R Z7795 u47 47) u64 64),Z2895,Z2895⟩,Z4078⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4388,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R Z5534 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2082 u102 102) u112 112),Z7077,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3243⟩,⟨⟨Z329,(R Z4714 u126 126),Z329,Z329⟩,⟨Z1218,Z5970,Z1218,Z1218⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7369 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3505⟩,⟨⟨(R Z544 u91 91),(R Z5077 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1562 32),Z6442,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2740 117),(R Z7602 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3805⟩,⟨⟨Z739,(R (R Z5210 u91 91) u102 102),Z739,Z739⟩,⟨(R u4 Z1834 4),(R Z6790 u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2914 57),(R (R Z7852 u47 47) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4135 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4500 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1036 53),(R (R Z5660 u102 102) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u106 Z2177 106),(R Z7166 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3321⟩,⟨⟨(R u68 Z365 68),(R Z4916 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u30 Z1305 30),Z6070,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2576,(R Z7433 u64 64),Z2576,Z2576⟩,Z3619⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z6528 u28 28),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u53 Z2759 53),Z7665,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3860⟩,⟨⟨Z755,(R Z5288 u109 109),Z755,Z755⟩,⟨(R u53 Z1879 53),(R Z6877 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2940 121),(R (R Z4183 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,(R Z5420 u91 91),Z888,Z888⟩,⟨Z2011,Z6940,Z2011,Z2011⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z208 65),(R Z4592 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1148,Z5749,Z1148,Z1148⟩,⟨Z2232,(R Z7237 u64 64),Z2232,Z2232⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z4976 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1473,Z6262,Z1473,Z1473⟩,⟨Z2662,Z7472,Z2662,Z2662⟩,Z3692⟩,⟨⟨(R u78 Z683 78),(R Z5142 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u106 Z1746 106),Z6646,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2844 117),(R (R Z7720 u28 28) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4352 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R Z5487 u91 91) u109 109),Z942,Z942⟩,⟨(R u48 Z2044 48),(R Z7021 u64 64),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z302,(R Z4648 u109 109),Z302,Z302⟩,⟨Z1178,(R Z5858 u126 126),Z1178,Z1178⟩,⟨(R u106 Z2272 106),(R (R Z7291 u47 47) u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3445⟩,⟨⟨(R u106 Z482 106),(R Z5057 u86 86),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z6350,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R Z2716 u124 124),(R Z7556 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3761⟩,⟨⟨Z717,(R (R Z5180 u86 86) u124 124),Z717,Z717⟩,⟨Z1813,Z6719,Z1813,Z1813⟩,⟨Z2900,(R (R Z7816 u47 47) u64 64),Z2900,Z2900⟩,Z4102⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4410 u124 124),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1002 68),(R Z5551 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7094 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3256⟩,⟨⟨Z334,(R Z4726 u124 124),Z334,Z334⟩,⟨(R Z1233 u96 96),(R Z5986 u28 28),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R Z7396 u47 47) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64)⟩,Z3546⟩,⟨⟨(R u4 Z551 4),(R Z5083 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1570,Z6462,Z1570,Z1570⟩,⟨(R u117 Z2744 117),(R (R Z7631 u47 47) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3826⟩,⟨⟨Z743,(R Z5233 u126 126),Z743,Z743⟩,⟨(R u68 Z1848 68),(R Z6817 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2921 57),(R Z4148 u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4506 u102 102) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),(R (R Z5677 u102 102) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2189,(R Z7177 u28 28),Z2189,Z2189⟩,Z3339⟩,⟨⟨(R u68 Z372 68),(R Z4920 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u94 94),(R Z6100 u64 64),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2599,(R (R Z7441 u28 28) u47 47),Z2599,Z2599⟩,Z3637⟩,⟨⟨Z615,(R Z5104 u86 86),Z615,Z615⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z6570,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u53 Z2763 53),(R Z7675 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3864⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z5300 u124 124),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6900 u64 64),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,(R u121 Z2944 121),Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4238,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R (R Z5325 u91 91) u126 126),Z811,Z811⟩,⟨(R Z1949 u46 46),Z6910,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z173 68),(R Z4522 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u30 Z1087 30),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2213,Z7194,Z2213,Z2213⟩,Z3355⟩,⟨⟨Z384,(R Z4934 u124 124),Z384,Z384⟩,⟨Z1358,Z6150,Z1358,Z1358⟩,⟨Z2610,Z7455,Z2610,Z2610⟩,Z3647⟩,⟨⟨(R u78 Z626 78),(R Z5111 u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u65 Z1692 65),(R Z6598 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2817 53),(R (R Z7686 u47 47) u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4314 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,(R (R (R Z5446 u91 91) u102 102) u109 109),Z914,Z914⟩,⟨Z2025,(R Z6970 u64 64),Z2025,Z2025⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z219 65),(R Z4612 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,Z5802,Z1157,Z1157⟩,⟨Z2238,(R (R Z7247 u28 28) u64 64),Z2238,Z2238⟩,Z3417⟩,⟨⟨Z440,(R Z5010 u126 126),Z440,Z440⟩,⟨(R Z1496 u94 94),Z6302,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2671,(R Z7480 u47 47),Z2671,Z2671⟩,Z3726⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5160 u86 86),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1773,Z6666,Z1773,Z1773⟩,⟨Z2859,(R (R (R Z7731 u28 28) u47 47) u64 64),Z2859,Z2859⟩,Z4058⟩⟩,⟨⟨⟨Z88,(R Z4366 u91 91),Z88,Z88⟩,⟨(R Z967 u91 91),(R Z5502 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2062,Z7038,Z2062,Z2062⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z316,(R Z4684 u124 124),Z316,Z316⟩,⟨(R u32 Z1184 32),(R Z5871 u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2320 u46 46),(R Z7306 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3489⟩,⟨⟨Z515,(R Z5067 u86 86),Z515,Z515⟩,⟨(R u32 Z1555 32),(R Z6398 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2728 53),(R Z7579 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3780⟩,⟨⟨Z732,(R (R Z5188 u86 86) u126 126),Z732,Z732⟩,⟨Z1818,(R Z6761 u47 47),Z1818,Z1818⟩,⟨Z2905,(R (R Z7831 u47 47) u64 64),Z2905,Z2905⟩,(R Z4116 u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4416 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z5574 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z7126 u28 28),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,Z3263⟩,⟨⟨(R u4 Z345 4),(R Z4905 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z6010,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7420 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3578⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5090 u86 86) u91 91) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1595,(R Z6490 u64 64),Z1595,Z1595⟩,⟨(R u117 Z2750 117),(R Z7641 u28 28),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩,⟨⟨Z748,Z5263,Z748,Z748⟩,⟨(R u68 Z1859 68),(R Z6834 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2932 121),(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4252,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5361 u102 102) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1999 u47 47),Z6917,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z180 1),Z4540,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u30 Z1096 30),(R Z5704 u102 102),(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2221,Z7200,Z2221,Z2221⟩,Z3373⟩,⟨⟨(R u1 Z395 1),(R Z4952 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6202,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2634,(R Z7460 u64 64),Z2634,Z2634⟩,Z3675⟩,⟨⟨(R u78 Z633 78),(R (R Z5129 u86 86) u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1712,Z6610,Z1712,Z1712⟩,⟨(R u53 Z2821 53),(R Z7700 u28 28),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4326 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5461 u91 91) u124 124),Z922,Z922⟩,⟨Z2029,(R Z6984 u28 28),Z2029,Z2029⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z250 u14 14),(R Z4626 u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1163,(R Z5816 u126 126),Z1163,Z1163⟩,⟨Z2242,(R Z7269 u47 47),Z2242,Z2242⟩,Z3424⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z5042,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z6318,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2693,(R Z7501 u28 28),Z2693,Z2693⟩,Z3738⟩,⟨⟨Z706,(R (R Z5166 u86 86) u109 109),Z706,Z706⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,⟨Z2891,(R Z7786 u64 64),Z2891,Z2891⟩,Z4068⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4378,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z5521 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2079 u102 102),Z7069,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z323,(R Z4700 u124 124),Z323,Z323⟩,⟨(R u32 Z1197 32),Z5958,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2447,(R (R Z7350 u28 28) u47 47),Z2447,Z2447⟩,Z3498⟩,⟨⟨(R Z540 u91 91),(R (R Z5073 u86 86) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1559 32),Z6426,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u53 Z2736 53),(R Z7586 u28 28),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3799⟩,⟨⟨Z736,(R (R Z5192 u86 86) u126 126),Z736,Z736⟩,⟨(R u4 Z1828 4),Z6784,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2909,(R Z7842 u64 64),Z2909,Z2909⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4472 u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1023,(R (R Z5584 u124 124) u126 126),Z1023,Z1023⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z7155 u47 47),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u4 Z352 4),(R Z4912 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),Z6042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7425,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩,⟨⟨(R u68 Z583 68),(R (R Z5096 u86 86) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6510 u28 28),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2755 53),(R Z7657 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩,⟨⟨Z752,Z5279,Z752,Z752⟩,⟨(R u68 Z1864 68),(R Z6868 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2937 121),(R (R Z4178 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4282 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R Z5413 u126 126),Z882,Z882⟩,⟨Z2007,Z6934,Z2007,Z2007⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z202 65),(R Z4548 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z5738,Z1137,Z1137⟩,⟨Z2225,(R Z7224 u47 47),Z2225,Z2225⟩,Z3382⟩,⟨⟨(R u65 Z415 65),Z4970,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6222 u47 47),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2659,Z7466,Z2659,Z2659⟩,Z3689⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5135 u86 86) u102 102) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1734 u42 42),Z6630,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2835 117),(R Z7713 u28 28),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4338 u91 91) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R (R Z5479 u91 91) u126 126),Z935,Z935⟩,⟨(R u48 Z2035 48),Z7003,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z281,(R (R Z4640 u109 109) u124 124),Z281,Z281⟩,⟨Z1172,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1172,Z1172⟩,⟨(R u48 Z2261 48),(R Z7282 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3430⟩,⟨⟨(R u106 Z476 106),(R Z5052 u126 126),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u30 Z1507 30),(R Z6338 u47 47),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2713 u124 124),(R Z7517 u28 28),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3758⟩,⟨⟨Z711,(R (R Z5171 u86 86) u109 109),Z711,Z711⟩,⟨Z1803,(R (R Z6708 u47 47) u64 64),Z1803,Z1803⟩,⟨Z2897,(R Z7796 u64 64),Z2897,Z2897⟩,Z4080⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4390 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),Z5538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2083,(R Z7079 u47 47),Z2083,Z2083⟩,Z3244⟩,⟨⟨Z330,(R Z4716 u126 126),Z330,Z330⟩,⟨(R (R Z1229 u86 86) u96 96),Z5974,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7387 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3538⟩,⟨⟨(R Z545 u91 91),(R Z5079 u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1563 32),(R Z6446 u64 64),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u117 Z2741 117),(R Z7604 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩,⟨⟨Z740,(R (R Z5214 u91 91) u109 109),Z740,Z740⟩,⟨(R u4 Z1836 4),(R Z6792 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2916 57),(R Z4136 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4502 u102 102) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R (R Z5661 u102 102) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z7171 u47 47) u64 64),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3323⟩,⟨⟨(R u68 Z366 68),(R Z4917 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,Z6078,Z1316,Z1316⟩,⟨Z2582,(R Z7435 u28 28),Z2582,Z2582⟩,Z3620⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z6529 u28 28) u64 64),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u53 Z2760 53),(R Z7666 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩,⟨⟨Z756,(R (R Z5289 u109 109) u124 124),Z756,Z756⟩,⟨(R u53 Z1885 53),(R (R Z6882 u47 47) u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2941 121),(R (R Z4184 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4302 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,(R (R Z5423 u91 91) u109 109),Z899,Z899⟩,⟨Z2012,Z6941,Z2012,Z2012⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z212 65),Z4598,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,(R (R Z5750 u124 124) u126 126),Z1151,Z1151⟩,⟨Z2233,(R Z7239 u28 28),Z2233,Z2233⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R Z4977 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1484,Z6270,Z1484,Z1484⟩,⟨Z2665,(R Z7473 u64 64),Z2665,Z2665⟩,Z3716⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z5145 u86 86) u124 124),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u106 Z1752 106),(R Z6650 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2845 117),(R (R Z7722 u28 28) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z3962 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4358 u91 91) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R (R Z5496 u91 91) u124 124),Z944,Z944⟩,⟨(R u48 Z2045 48),(R Z7026 u64 64),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z303,Z4674,Z303,Z303⟩,⟨Z1179,(R (R Z5860 u124 124) u126 126),Z1179,Z1179⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7292 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3446⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z5059 u86 86),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z6354,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2717 u124 124),(R (R Z7565 u47 47) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3762⟩,⟨⟨Z719,(R (R Z5181 u86 86) u126 126),Z719,Z719⟩,⟨Z1814,(R Z6728 u47 47),Z1814,Z1814⟩,⟨Z2901,(R Z7820 u47 47),Z2901,Z2901⟩,Z4104⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4412 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z5556 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7106 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3258⟩,⟨⟨(R u4 Z335 4),(R Z4728 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5994,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R Z7397 u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64)⟩,Z3550⟩,⟨⟨(R u4 Z555 4),(R (R Z5085 u86 86) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,Z6470,Z1571,Z1571⟩,⟨(R u117 Z2745 117),(R Z7634 u28 28),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3827⟩,⟨⟨Z744,Z5234,Z744,Z744⟩,⟨(R u68 Z1851 68),Z6823,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2925 57),(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4508 u102 102) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),(R (R Z5678 u102 102) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z7179,Z2198,Z2198⟩,Z3341⟩,⟨⟨(R u68 Z373 68),(R Z4922 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u94 94),Z6110,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2601,(R Z7442 u28 28),Z2601,Z2601⟩,Z3641⟩,⟨⟨Z618,(R Z5106 u86 86),Z618,Z618⟩,⟨Z1659,Z6578,Z1659,Z1659⟩,⟨(R u117 Z2780 117),(R Z7677 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3866⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5305 u126 126),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1931,Z6901,Z1931,Z1931⟩,(R u121 Z2945 121),(R Z4196 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23862 ok23862)
