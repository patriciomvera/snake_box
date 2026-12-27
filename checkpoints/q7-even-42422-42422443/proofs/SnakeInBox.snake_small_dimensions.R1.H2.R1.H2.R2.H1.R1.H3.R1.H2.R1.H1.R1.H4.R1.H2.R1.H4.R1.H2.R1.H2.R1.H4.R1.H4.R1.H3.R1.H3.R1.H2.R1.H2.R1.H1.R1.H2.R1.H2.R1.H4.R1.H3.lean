import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s33686 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 1035927981128999046) (lf 1144040758250029158) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5302214667) (lf 9372081008709192351820) (lf 5302214667) (lf 5302214667)) (node (lf 893005) (lf 7231916387398939181068) (lf 893005) (lf 893005))) (node (node (lf 1646761) (lf 98965106622469) (lf 1646761) (lf 1646761)) (node (lf 3959840803) (lf 1080989262411497518) (lf 3959840803) (lf 3959840803)) (node (lf 132505178595529) (lf 8486511200076538052698) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056371) (lf 7674638252865355120666) (lf 2056371) (lf 2056371))) (node (node (lf 10182981059645284720644) (lf 981884783385329718) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11511025036863824265240) (lf 8412553067204515938358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 846758100450377748) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 1153029268558086192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684894349) (lf 123154362794068) (lf 12684894349) (lf 12684894349)) (node (lf 4094042145) (lf 8412679170193105797178) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076771388835266596) (lf 1022421580829409328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244315))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 837769590141796398) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 9298185947122674466894) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 1153011674090078222) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758505101) (lf 117656804573230) (lf 13758505101) (lf 13758505101)) (node (lf 64324987297813) (lf 8412553066105004310580) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8855473106447699329120) (lf 5839167571) (lf 5839167571)) (node (lf 16980549813) (lf 1153022670414479392) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026202252887867526) (lf 963872583899070522) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559963) (lf 1135007169977679926) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389304397) (lf 1022425977131155478) (lf 8389304397) (lf 8389304397)) (node (lf 17249067249) (lf 7674701321951836094524) (lf 17249067249) (lf 17249067249))) (node (node (lf 1564833) (lf 1026938371845161046) (lf 1564833) (lf 1564833)) (node (lf 55531042086981) (lf 9298185936127558189114) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128805) (lf 1022435875017654328) (lf 16175128805) (lf 16175128805)) (lf 3375405))) (node (node (node (lf 1613957) (lf 3359083) (lf 1613957) (lf 1613957)) (node (lf 7315169293) (lf 1144016568389681198) (lf 7315169293) (lf 7315169293)) (node (lf 44535523106831) (lf 1035947767908483156) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419363537) (lf 6493974571253223391252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288604689) (lf 837768495663366196) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 9371873829932193398836) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788998) (lf 138001326563388) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781943) (lf 7674638258362913259556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780629) (lf 981896874993221637) (lf 10805780629) (lf 10805780629)) (node (lf 8389107765) (lf 9371972910223507357750) (lf 8389107765) (lf 8389107765)) (node (lf 1761487) (lf 1022421579755667488) (lf 1761487) (lf 1761487)) (lf 3547567)) (node (node (lf 15100813465) (lf 1135026961925505114) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1008918473160163404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 1022424880303865918) (lf 893003) (lf 893003)) (lf 3178809))) (node (node (node (lf 598057) (lf 3449251) (lf 598057) (lf 598057)) (node (lf 7583703087) (lf 138546787287086) (lf 7583703087) (lf 7583703087)) (node (lf 44535523156041) (lf 1144046255204073556) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 7969822183543728963604) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1080962875541815348) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9371927873127721943092) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248755897) (lf 6936804530807277813808) (lf 17248755897) (lf 17248755897))) (node (node (lf 12550627475) (lf 113258758045774) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 927843783457488954) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441489) (lf 1022418281623388198) (lf 141302345441489) (lf 141302345441489)) (lf 3260687)) (node (node (lf 8412526037914533249156) (lf 1080989263820882020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 8855419052257054507084) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 140752723837016) (lf 1958059) (lf 1958059)) (lf 3522881)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 1144046255808168048) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1135020364117213262) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 1153024868095590412) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033271307) (lf 98964972404782) (lf 5033271307) (lf 5033271307)) (node (lf 12148170915) (lf 1144040757645852718) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 8486529214475047567450) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224480056518695862450) (lf 1153030366593335322) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 1035927978913873974) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416639129) (lf 7896125297933001785398) (lf 12416639129) (lf 12416639129)) (node (lf 14698569931) (lf 1022425976996937748) (lf 14698569931) (lf 14698569931)) (node (lf 2089087) (lf 1153035865627951152) (lf 2089087) (lf 2089087))) (node (node (lf 103364831690892) (lf 131950321729620) (lf 103364831690892) (lf 103364831690892)) (node (lf 1441185969645944864) (lf 8265123232001670463546) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15369543845) (lf 936845486160740400) (lf 15369543845) (lf 15369543845)) (lf 3244321))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 385067) (lf 1026920777309929518) (lf 385067) (lf 385067)) (node (lf 130306155323589) (lf 9371981930616901648462) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194319) (lf 1153018271159943182) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961448974183116652550) (lf 125353251864622) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025196665124454420) (lf 918833285667848244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 9372026976508780085344) (lf 14430134467) (lf 14430134467)) (node (lf 8523800631) (lf 1153024869437767712) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825410071) (lf 1035930177802911802) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 9371909859828724056118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101255887) (lf 1022405086678351898) (lf 15101255887) (lf 15101255887)) (node (lf 17249050849) (lf 1153030368875036732) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 1135024762902249558) (lf 1269903) (lf 1269903)) (node (lf 97926681115943860034904068) (lf 9371981919621785370682) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892521) (lf 1022421581634715708) (lf 1892521) (lf 1892521)) (lf 3522861))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 11068532865973654683660) (lf 1008918473160097838) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 12322920480632667160590) (lf 1026943867054456916) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177905) (lf 7231862348601457147924) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805715087) (lf 927840488345157684) (lf 10805715087) (lf 10805715087)) (node (lf 1499191) (lf 1026919677798547508) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1022413881831981068) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249001657) (lf 1153025969217847332) (lf 17249001657) (lf 17249001657))) (node (node (lf 14563942553) (lf 1008918475777507404) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 9372026953419035902006) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 1022435873407041568) (lf 1843297) (lf 1843297)) (lf 3227913)) (node (node (lf 2617548835) (lf 1035951068658057312) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1135019264605585484) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355)) (lf 3309881))) (node (node (node (lf 1253511) (lf 3391869) (lf 1253511) (lf 1253511)) (node (lf 401425) (lf 1135024762163740718) (lf 401425) (lf 401425)) (node (lf 62128917192783) (lf 9298140915524447191126) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 1153025968144105492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 1144013269854748677) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 9371954894725486215220) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1022420479036063758) (lf 53332287332425) (lf 53332287332425)) (node (lf 1024123) (lf 1153022671488221232) (lf 1024123) (lf 1024123))) (node (node (lf 14698111123) (lf 1008919575289135182) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866551) (lf 8855364999165921312826) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 1130507971215212582) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 30239724216359) (lf 1144039658134208517) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 8486511192379956658252) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7674485122781442850828) (lf 1663147) (lf 1663147)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 837768490630152238) (lf 3825606697) (lf 3825606697)) (node (lf 8043708269824413548682) (lf 9371909873022863589454) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 1153035863212032012) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 102263507337262) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 819754093865517108) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 8855473103149164445786) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389566517) (lf 7010555469509138186272) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546404981246148614) (lf 1135007170716205110) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8855355989767643299894) (lf 1531963) (lf 1531963)) (node (lf 6510305357) (lf 1022405086409916438) (lf 6510305357) (lf 6510305357)) (node (lf 1720444884832075838) (lf 7969840217733447778360) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805797007) (lf 138546787287047) (lf 10805797007) (lf 10805797007)) (node (lf 13624713411) (lf 9298140900131284402234) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 140749300326448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 918836583665713198) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697860) (lf 981902372551442516) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657386792662171696) (lf 7674728318260832927758) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1187857) (lf 126452897726510) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 8855355988668131672116) (lf 103916265447589) (lf 103916265447589)) (node (lf 981902380672499858) (lf 9371981942711529554020) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089207) (lf 1153030366995988512) (lf 2089207) (lf 2089207))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 9371927874227233570870) (lf 1548349) (lf 1548349)) (node (lf 1843407) (lf 1022421579353014298) (lf 1843407) (lf 1843407)) (node (lf 3162371) (lf 1153029269497610302) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 1026940570868416602) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 927853679062138956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876169) (lf 1022425979681292348) (lf 1876169) (lf 1876169)) (lf 3522863))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 1008919572671741998) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1144037459110920276) (lf 131405666967751) (lf 131405666967751)) (node (lf 16174948529) (lf 6936768486617095995412) (lf 16174948529) (lf 16174948529))) (node (node (lf 11879456909) (lf 963869285364187188) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 1144013269855010868) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1022424876948422668) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105589) (lf 1153018272770555942) (lf 2105589) (lf 2105589))) (node (node (lf 1270046982567772170) (lf 1035940073541779532) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1564735) (lf 7896125300132025040954) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1022413883442593828) (lf 53332287299617) (lf 53332287299617)) (lf 3178765)) (node (node (lf 11476983971) (lf 1135030260326170720) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8412679180088710447180) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 140754334285892) (lf 1958125) (lf 1958125)) (lf 3473723))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 131953274978448) (lf 1080983764853276718) (lf 131953274978448) (lf 131953274978448)) (node (lf 62128917192721) (lf 9298185951520720978006) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007251) (lf 7010555464011580047382) (lf 2007251) (lf 2007251))) (node (node (lf 14161207443) (lf 837769595174993974) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8855473082258443518004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 1022435872199081998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 7674692308155511570480) (lf 2072827) (lf 2072827))) (node (node (lf 10805797013) (lf 1080977169327194190) (lf 10805797013) (lf 10805797013)) (node (lf 4228358201) (lf 1008908577555513402) (lf 4228358201) (lf 4228358201)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195)) (lf 3162391)) (node (node (lf 88858040197222780681601030) (lf 1080990361923141637) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777865) (lf 8486529206778466173004) (lf 1777865) (lf 1777865)) (node (lf 8389533805) (lf 7674512144379207122956) (lf 8389533805) (lf 8389533805)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 1384615) (lf 1035926877187244078) (lf 1384615) (lf 1384615)) (node (lf 42336231399437) (lf 8412724217184495861838) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1153006176531857422) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 113258757996590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 7527109350565335220276) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609906966672) (lf 9372081016405773746266) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2072821) (lf 6936804522011184791584) (lf 2072821) (lf 2072821))) (node (node (lf 12282175639) (lf 918836587625283642) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 981884780365381686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353549) (lf 1022418280549646358) (lf 8389353549) (lf 8389353549)) (node (lf 9445881521099734106302) (lf 1153025970560024632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819112087) (lf 139646433132551) (lf 12819112087) (lf 12819112087)) (node (lf 14161633475) (lf 8855446063959214129210) (lf 14161633475) (lf 14161633475)) (node (lf 16577781927) (lf 846777891659677752) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 565253) (lf 3408231) (lf 565253) (lf 565253)) (node (lf 4094042149) (lf 981886979388424238) (lf 4094042149) (lf 4094042149)) (node (lf 1062962225558880396) (lf 1135024762163740756) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657386792527724592) (lf 1153040261392826382) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5435957263) (lf 138547525812270) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 8043708256622689763380) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 9298240003512342544486) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 1153012775078117412) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 112159112200268) (lf 10268893333) (lf 10268893333)) (node (lf 4094124085) (lf 9298167919530025418806) (lf 4094124085) (lf 4094124085)) (node (lf 1794263) (lf 1022413883174158368) (lf 1794263) (lf 1794263)) (node (lf 3293443) (lf 1153035866970128452) (lf 3293443) (lf 3293443))) (node (node (lf 1297089471455625232) (lf 1080983766396960858) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630687883331) (lf 9298086866831360507980) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080990369708572840) (lf 1022435875286089788) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3408183))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169870) (lf 1144027563506122798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198023) (lf 1080990361923141716) (lf 13893198023) (lf 13893198023)) (node (lf 958563) (lf 7969786154746709934100) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 1026919680013271092) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 8412697181293080428596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 140754333827084) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007225) (lf 1153025969352065062) (lf 2007225) (lf 2007225))) (node (node (lf 1269907) (lf 1135019265344110668) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 8486421110491804434490) (lf 4228309039) (lf 4228309039)) (node (lf 15101272225) (lf 1130506871569350692) (lf 15101272225) (lf 15101272225)) (lf 3326221)) (node (node (lf 88255274414891845003001860) (lf 1144037459715145824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9371909871923351961676) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 140754334302278) (lf 1941675) (lf 1941675)) (lf 3375425))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1035951066443415598) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 9298239994716249522262) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 1153025968278323222) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 927841587856785462) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 9372026952319524274228) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 1022407285298987028) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 7969849220534656024624) (lf 2072701) (lf 2072701))) (node (node (lf 12684845205) (lf 117656670355540) (lf 12684845205) (lf 12684845205)) (node (lf 4228325409) (lf 1135009369000935482) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 846773493613166640) (lf 1876069) (lf 1876069)) (lf 3293463)) (node (node (lf 127005875298467) (lf 1135033558861054054) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107537483) (lf 8855473095452583051340) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 7674584201973245181964) (lf 7315693645) (lf 7315693645)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 1135039056419192944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 981897974504915022) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 7674638245168773726220) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767374980) (lf 100064618266629) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959840787) (lf 1135032458745249838) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353743) (lf 8855446081551400173658) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859795) (lf 1153018271965249562) (lf 1859795) (lf 1859795))) (node (node (lf 10268876947) (lf 1008906381149601846) (lf 10268876947) (lf 10268876947)) (node (lf 101717107974297) (lf 9297996782744185028662) (lf 101717107974297) (lf 101717107974297)) (node (lf 6107586587) (lf 1022420479438716948) (lf 6107586587) (lf 6107586587)) (node (lf 1153060609606975676) (lf 7674737344151785357360) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684796045) (lf 125353251864660) (lf 12684796045) (lf 12684796045)) (node (lf 3825606689) (lf 8486466146488078221370) (lf 3825606689) (lf 3825606689)) (node (lf 15906676933) (lf 1022424879364341808) (lf 15906676933) (lf 15906676933)) (lf 3277083))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 1450153) (lf 918834384642424878) (lf 1450153) (lf 1450153)) (node (lf 5436448781) (lf 9371972923417646891086) (lf 5436448781) (lf 5436448781)) (node (lf 7449731119) (lf 1153012773601722382) (lf 7449731119) (lf 7449731119))) (node (node (lf 918813498284261508) (lf 119855693643822) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93089501971846011145191444) (lf 8855274923874838855732) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107603027) (lf 9298194964217533874272) (lf 6107603027) (lf 6107603027)) (node (lf 16443547829) (lf 7010609512704666730528) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 981886982408585274) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 1144014369366638646) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101288655) (lf 1022431474689376278) (lf 15101288655) (lf 15101288655)) (node (lf 17249067233) (lf 1153025970828460092) (lf 17249067233) (lf 17249067233))) (node (node (lf 10403111055) (lf 1035945571099918422) (lf 10403111055) (lf 10403111055)) (node (lf 97926090784102505085681668) (lf 9371972912422530613306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 140752723574840) (lf 1892581) (lf 1892581)) (lf 3391789))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 11068316686594471133196) (lf 112155823800366) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 61028331806735) (lf 1080983764853276756) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507191877809) (lf 6789122476433113088020) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 837768495797583924) (lf 5436088337) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 963869282075836468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 1022395190134030348) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577650871) (lf 1153018272636338212) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 981896877879017548) (lf 12416393365) (lf 12416393365)) (node (lf 1024061) (lf 9298194941127789690934) (lf 1024061) (lf 1024061)) (node (lf 2089175) (lf 1022424878290599968) (lf 2089175) (lf 2089175)) (lf 3383707)) (node (node (lf 15100813457) (lf 1144034161180262490) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 1026932871938080844) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1022435875420307518) (lf 892971) (lf 892971)) (lf 3211577))) (node (node (node (lf 79791760605869320014184452) (lf 3187075) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288719401) (lf 139646433132590) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 1144052852273938516) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7231970434992514236436) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1080962875676033076) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 8412724202890844700724) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1022408384407977998) (lf 1777753) (lf 1777753)) (node (lf 1777849) (lf 7010591507102250238000) (lf 1777849) (lf 1777849))) (node (node (lf 12550627467) (lf 963883579015348302) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 7896134307331279798330) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 846767996055027750) (lf 123709622460577) (lf 123709622460577)) (lf 3326223)) (node (node (lf 1026919682161262724) (lf 1080989263955099748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 9298140910026889052236) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 140754334449752) (lf 1859787) (lf 1859787)) (lf 3547567)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 1144027563506171982) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 7674701295563557027852) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 98965106622510) (lf 1812062219) (lf 1812062219)) (node (lf 12148170899) (lf 1135039055815114798) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 8855464095949909688410) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007157) (lf 1153011675298037792) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1080963975053443126) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 8043699250522946633782) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 1022435872601735188) (lf 14698569883) (lf 14698569883)) (node (lf 1720444884832141422) (lf 1153040263674527792) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103364428988556) (lf 131950455947348) (lf 103364428988556) (lf 103364428988556)) (node (lf 1597507) (lf 8412697184591615311930) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1022431476434206768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277089))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 483371) (lf 1035927976698888238) (lf 483371) (lf 483371)) (node (lf 114912724033677) (lf 9298239990318203011150) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 1153022669206519822) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593089371192508422) (lf 125353386082350) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740181) (lf 7896125296833490157620) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 7969849211738563002400) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972893719) (lf 1080966174076698682) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 8265123229802647207990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114603735) (lf 1022413882771505178) (lf 17114603735) (lf 17114603735)) (node (lf 141304224686305) (lf 7969930291925018607676) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1564827) (lf 1144031962157006934) (lf 1564827) (lf 1564827)) (node (lf 125907840311491) (lf 9298239979323086733370) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974501) (lf 882808887701962812) (lf 1974501) (lf 1974501)) (lf 3408175))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 11068532865974057336844) (lf 1080976068271767598) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 114912858300615) (lf 1035951066443415636) (lf 114912858300615) (lf 114912858300615)) (node (lf 141303419347153) (lf 6494001592850987663380) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879456911) (lf 98964972666932) (lf 11879456911) (lf 11879456911)) (node (lf 31339772796951) (lf 1035926877187506228) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384967) (lf 1022418279878557708) (lf 14564384967) (lf 14564384967)) (node (lf 2023641) (lf 1153029267752779812) (lf 2023641) (lf 2023641))) (node (node (lf 14564139161) (lf 1026932874152804428) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 9372080996614564446262) (lf 16980091067) (lf 16980091067)) (node (lf 6510288977) (lf 140752723378208) (lf 6510288977) (lf 6510288977)) (lf 3260681)) (node (node (lf 11208532131) (lf 1080987064797626464) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 1144026463994544204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051)) (lf 3359035))) (node (node (node (lf 1384583) (lf 3416479) (lf 1384583) (lf 1384583)) (node (lf 925745) (lf 1144031961552699438) (lf 925745) (lf 925745)) (node (lf 53331750412305) (lf 8855446079352376918102) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023669) (lf 6789122477532624715798) (lf 2023669) (lf 2023669))) (node (node (lf 14161191059) (lf 1144013270325116980) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 8855464075059188760628) (lf 135801968320663) (lf 135801968320663)) (node (lf 103971162662587912732344344) (lf 1022424877082640398) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 7010609521500759752752) (lf 1040507) (lf 1040507))) (node (node (lf 12550627467) (lf 1026933973798649934) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 9371873833230728282170) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 56628003282983) (lf 1144039658604183652) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646789) (lf 8855446073854818779212) (lf 1646789) (lf 1646789)) (node (lf 9224444023323630321834) (lf 1152999579327774732) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 98961684070446) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 8265123242996786741326) (lf 1679437) (lf 1679437)) (node (lf 8523751535) (lf 6493920524759159963662) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 102263641554990) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 8264961099116549947444) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906966728) (lf 9298194960918998990938) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7852564565) (lf 7674638256163890004000) (lf 7852564565) (lf 7852564565))) (node (node (lf 10256777044238889312262) (lf 1144014369836744758) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 9298077847537477845046) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389402715) (lf 1022407285433204758) (lf 8389402715) (lf 8389402715)) (node (lf 14093884496544902529086) (lf 1153024871048380472) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819112091) (lf 138547525812308) (lf 12819112091) (lf 12819112091)) (node (lf 14161584323) (lf 9371927876426256826426) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 140752723509296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227941))) (node (node (node (lf 106501) (lf 3424613) (lf 106501) (lf 106501)) (node (lf 102266058326154) (lf 927843783054671918) (lf 102266058326154) (lf 102266058326154)) (node (lf 936861435992506508) (lf 1008923970718318676) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13577312605488510795824) (lf 1153029266276384782) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140973581) (lf 131950321729582) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 9298077846437966217268) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973385285) (lf 9298240002412830916708) (lf 5973385285) (lf 5973385285)) (node (lf 2023655) (lf 7969930276531855818784) (lf 2023655) (lf 2023655))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 3825475609) (lf 3825475609)) (node (lf 4094124085) (lf 8412724203990356328502) (lf 4094124085) (lf 4094124085)) (node (lf 2089185) (lf 1022424877887946778) (lf 2089185) (lf 2089185)) (node (lf 3195139) (lf 1153030369009254462) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 1035947767908483077) (lf 1564815) (lf 1564815)) (node (lf 1026932878649892996) (lf 7896134317226884448332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876137) (lf 936852083230507068) (lf 1876137) (lf 1876137)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (node (lf 25841409253391) (lf 1035941170838618158) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858267791) (lf 1080989262411497556) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419117745) (lf 7010555462912068419604) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14026940557) (lf 981883683873701940) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 8855401024664405458996) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985305) (lf 7010591501604692099110) (lf 17248985305) (lf 17248985305))) (node (node (lf 1270064574753816586) (lf 1080976069681348684) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401054597152) (lf 1022418281489170468) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195149)) (node (node (lf 12013854883) (lf 1135030259721961479) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 8486466156383682871372) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 1022431477910601798) (lf 1941731) (lf 1941731)) (lf 3506491))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 16107577488) (lf 1135026961187029038) (lf 16107577488) (lf 16107577488)) (node (lf 101553310987325458780586000) (lf 8855473100950141190230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 7674638250666331865110) (lf 2007219) (lf 2007219))) (node (node (lf 12013756563) (lf 837769595309211702) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 9298194940028278063156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 140752723230734) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089211) (lf 7969840213335401267248) (lf 2089211) (lf 2089211))) (node (node (lf 10805797005) (lf 1135020364721520718) (lf 10805797005) (lf 10805797005)) (node (lf 4228358193) (lf 1026922976333430842) (lf 4228358193) (lf 4228358193)) (node (lf 1892579) (lf 140752723427366) (lf 1892579) (lf 1892579)) (lf 3211543)) (node (node (lf 88859811120682653817520134) (lf 1080990363332509798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8855464088253328293964) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 6493974566855176880140) (lf 7584194637) (lf 7584194637)) (lf 3227975)))) (node (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 1080962874132037678) (lf 11879653541) (lf 11879653541)) (node (lf 5167996941) (lf 8855446074954330406990) (lf 5167996941) (lf 5167996941)) (node (lf 7449927759) (lf 6493974567954688507918) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 8926167086) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 837768492375031860) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906933904) (lf 8855464099248444571744) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2007269) (lf 7010591498306157215776) (lf 2007269) (lf 2007269))) (node (node (lf 12282159251) (lf 927843786880041018) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1008906378532257846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510256205) (lf 846759199962005526) (lf 6510256205) (lf 6510256205)) (node (lf 17249067261) (lf 7969876246530466807864) (lf 17249067261) (lf 17249067261))) (node (node (lf 1319063) (lf 139647037456468) (lf 1319063) (lf 1319063)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1022420481854636088) (lf 15503777959) (lf 15503777959)) (lf 3227943))) (node (node (node (lf 1155205) (lf 3424615) (lf 1155205) (lf 1155205)) (node (lf 3288637453) (lf 1008908577555300398) (lf 3288637453) (lf 3288637453)) (node (lf 1062963875027648652) (lf 1144031961552699476) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248952559) (lf 5903633724897170210836) (lf 17248952559) (lf 17248952559))) (node (node (lf 2214731789) (lf 139646903238702) (lf 2214731789) (lf 2214731789)) (node (lf 134702322458773) (lf 8265069185507607035956) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 9372026979807314968678) (lf 5704818709) (lf 5704818709)) (node (lf 17114783959) (lf 6936768495413189017636) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 112159246417996) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 9371954895824997842998) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794255) (lf 1022418281220735008) (lf 1794255) (lf 1794255)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 1135026961187028997) (lf 1319065) (lf 1319065)) (node (lf 56630687948871) (lf 9371873843126332932172) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 140750105632828) (lf 909421) (lf 909421)) (lf 3424567))) (node (node (node (lf 335889) (lf 3473779) (lf 335889) (lf 335889)) (node (lf 91277957943850287122137102) (lf 119852807913518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 1135033558256894036) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 1153018271562596372) (lf 958547) (lf 958547))) (node (node (lf 7674638256168252850316) (lf 1035926877187244037) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 8486484157588052852788) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 1022398488803180558) (lf 14430036119) (lf 14430036119)) (node (lf 16443449529) (lf 1153029267886997542) (lf 16443449529) (lf 16443449529))) (node (node (lf 1269899) (lf 1144026464464650316) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 8855355991966666555450) (lf 8523341879) (lf 8523341879)) (node (lf 17248821457) (lf 1022424878559035428) (lf 17248821457) (lf 17248821457)) (lf 3162383)) (node (node (lf 125906229436579) (lf 1035953265466703877) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973286981) (lf 8265123241897275113548) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1022435876628267088) (lf 1958115) (lf 1958115)) (lf 3408193))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 3691421747) (lf 1080987063388209198) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573325) (lf 9372026971011221946454) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 1153030366324899862) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 100064484294710) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 9372080995515052818484) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 1022408384810631188) (lf 15101272265) (lf 15101272265)) (node (lf 14020088513050675347516) (lf 1153025970023153712) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684845197) (lf 117656804573268) (lf 12684845197) (lf 12684845197)) (node (lf 4228259873) (lf 1144016568389894202) (lf 4228259873) (lf 4228259873)) (node (lf 64328745918533) (lf 1022420481317765168) (lf 64328745918533) (lf 64328745918533)) (lf 3326231)) (node (node (lf 819747502366670982) (lf 1135033558995271782) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5167996939) (lf 9298194953222417596492) (lf 5167996939) (lf 5167996939)) (node (lf 893029) (lf 1153011673955860492) (lf 893029) (lf 893029)) (lf 3408207))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 1135039056553410672) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1008919572671791182) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 1153018271025725452) (lf 16980517101) (lf 16980517101))) (node (node (lf 1006739467) (lf 126452897726469) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 1144039658134208558) (lf 12282405043) (lf 12282405043)) (node (lf 123709085573265) (lf 9298167939321234718810) (lf 123709085573265) (lf 123709085573265)) (node (lf 1859763) (lf 1153024869035114522) (lf 1859763) (lf 1859763))) (node (node (lf 12147925139) (lf 1026920779524898870) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 9371783759039157452854) (lf 12416639157) (lf 12416639157)) (node (lf 6107521051) (lf 1022421578950361108) (lf 6107521051) (lf 6107521051)) (node (lf 1153060609606910140) (lf 1153030368069730352) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 87971266199692) (lf 126450682986501) (lf 87971266199692) (lf 87971266199692)) (node (lf 1441185969646010416) (lf 8855401027962940342330) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16443547845) (lf 882802292242808880) (lf 16443547845) (lf 16443547845)) (lf 3178785))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 1515689) (lf 100061195714606) (lf 1515689) (lf 1515689)) (node (lf 5167947789) (lf 8855473096552094679118) (lf 5167947789) (lf 5167947789)) (node (lf 16175194343) (lf 6936768483318561112078) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 119855827861550) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 9297996781644673400884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 9371981940512506298464) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 7674692299359418548256) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 1008908580172857402) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 8265105215404137693238) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114603739) (lf 1022435872735952918) (lf 17114603739) (lf 17114603739)) (node (lf 141304358904033) (lf 7969876248729490063420) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12819062935) (lf 1080981567239487574) (lf 12819062935) (lf 12819062935)) (node (lf 97926681079912863791333380) (lf 8855473085556978401338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974503) (lf 140754334187576) (lf 1974503) (lf 1974503)) (lf 3440941))) (node (node (node (lf 122887) (lf 3457387) (lf 122887) (lf 122887)) (node (lf 11068532865974057386020) (lf 963882476215304238) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 43435743043599) (lf 1135026961187029076) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952557) (lf 7674566191972782178324) (lf 17248952557) (lf 17248952557))) (node (node (lf 5436219409) (lf 918833288956182580) (lf 5436219409) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 981883680853753908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 1022405085738827788) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105591) (lf 7969840206738331500580) (lf 2105591) (lf 2105591))) (node (node (lf 14563877013) (lf 981896874993221639) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 9371981917422762115126) (lf 8389107765) (lf 8389107765)) (node (lf 2089167) (lf 1022425977802244128) (lf 2089167) (lf 2089167)) (lf 3178761)) (node (node (lf 15100813457) (lf 1026943869403299936) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1035940071327039564) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 140752723623998) (lf 909411) (lf 909411)) (lf 3227961))) (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 3288719377) (lf 1035945568885194798) (lf 3288719377) (lf 3288719377)) (node (lf 62127843434573) (lf 8265123247394833252438) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 7969840197942238478356) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1135006071070359604) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 8855446060660679245876) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1022413881966198798) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153056760913395896) (lf 7674674293757002055728) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14698373275) (lf 981897977524863054) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 8265069188806141919290) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345441441) (lf 1022420480646676518) (lf 141302345441441) (lf 141302345441441)) (lf 3178773)) (node (node (lf 1026919682362613892) (lf 1135032459349426276) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646791) (lf 9371927886321861476428) (lf 1646791) (lf 1646791)) (node (lf 1859755) (lf 5903597691702104670220) (lf 1859755) (lf 1859755)) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3408215) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 8855401038958056620110) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 1153025967607234572) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885804043) (lf 100064484048942) (lf 2885804043) (lf 2885804043)) (node (lf 12550856883) (lf 1144046255204073518) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579089) (lf 9298185953719744233562) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566565) (lf 6789194540624220913696) (lf 8389566565) (lf 8389566565))) (node (node (lf 10256632912558071889926) (lf 1080963975187660854) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 8265060179407863906358) (lf 12416622745) (lf 12416622745)) (node (lf 1126020317460381850) (lf 140752723279892) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529086) (lf 7010609525898806263864) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 103364831641740) (lf 138546787287045) (lf 103364831641740) (lf 103364831641740)) (node (lf 4765294659) (lf 8486484160886587736122) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 936845487771353136) (lf 1892455) (lf 1892455)) (lf 3326241))) (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 1135007169977434158) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 9372026966613175435342) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1153024868229808142) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593105863866925062) (lf 126450682675205) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915996995733) (lf 8043699249423435006004) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 1153025968949411872) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 1080966174210916410) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 8855419040162426601526) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843415) (lf 1022418280818081818) (lf 1843415) (lf 1843415)) (node (lf 17248952545) (lf 1153035866433257532) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819030159) (lf 1008926172358901850) (lf 12819030159) (lf 12819030159)) (node (lf 918844288368394372) (lf 9372026955618059157562) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175112393) (lf 1022424880169648188) (lf 16175112393) (lf 16175112393)) (lf 3440943))) (node (node (node (lf 1171591) (lf 3441009) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 1135019264605519918) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448523) (lf 1080987063388209236) (lf 14027448523) (lf 14027448523)) (node (lf 17248952529) (lf 6789149498030877360148) (lf 17248952529) (lf 17248952529))) (node (node (lf 14026940559) (lf 98961684070407) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 1080962874132299828) (lf 34638441930791) (lf 34638441930791)) (node (lf 16577667287) (lf 846753702403866636) (lf 16577667287) (lf 16577667287)) (node (lf 2023609) (lf 6936768496512700645414) (lf 2023609) (lf 2023609))) (node (node (lf 7969822190145161576596) (lf 1026932874287022156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 7600977394952135344186) (lf 16980091061) (lf 16980091061)) (node (lf 6510288929) (lf 140754333990944) (lf 6510288929) (lf 6510288929)) (lf 3293449)) (node (node (lf 11476967587) (lf 1080987064931844192) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 8043744298613848326220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443)) (lf 3391803))) (node (node (node (lf 1646727) (lf 3441021) (lf 1646727) (lf 1646727)) (node (lf 11879645328) (lf 1008926169741606958) (lf 11879645328) (lf 11879645328)) (node (lf 62128917192781) (lf 9298167937122211463254) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056437) (lf 6789194535126662774806) (lf 2056437) (lf 2056437))) (node (node (lf 10403111059) (lf 1144013269854748679) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 9298185932829023305780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565912) (lf 1022425976594284558) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1007707) (lf 7231970450385677025328) (lf 1007707) (lf 1007707))) (node (node (lf 14698111115) (lf 1035941173053407310) (lf 14698111115) (lf 14698111115)) (node (lf 17114325175) (lf 963872580610719802) (lf 17114325175) (lf 17114325175)) (node (lf 811075) (lf 1022425978204897318) (lf 811075) (lf 811075)) (lf 3293461)) (node (node (lf 30239724199971) (lf 1144039658134208519) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564335817) (lf 9298167931624653324364) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 5903624713299868942348) (lf 1941613) (lf 1941613)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 963869282075574318) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 8855419053356566134862) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211023) (lf 1153002877996924942) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 112159112134702) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 8412535051706494795828) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 9298239996915272777818) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852564533) (lf 7969786161343779700768) (lf 7852564533) (lf 7852564533))) (node (node (lf 10256777044238822162438) (lf 1144014369970962486) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 32439015923739) (lf 9371864823832450269238) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107603021) (lf 1022408384944848918) (lf 6107603021) (lf 6107603021)) (node (lf 17249067247) (lf 7674701319752812838968) (lf 17249067247) (lf 17249067247))) (node (node (lf 1319067) (lf 139646433132549) (lf 1319067) (lf 1319067)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 16040911047) (lf 140749300523056) (lf 16040911047) (lf 16040911047)) (lf 3260709))) (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 3288686605) (lf 102260219002926) (lf 3288686605) (lf 3288686605)) (node (lf 8707800064226900869260) (lf 1026938369496236116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510795824) (lf 1153030365788028942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214731791) (lf 131950455947310) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 9371864822732938641460) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852466261) (lf 9372026978707803340900) (lf 7852466261) (lf 7852466261)) (node (lf 2023639) (lf 1153035864554209312) (lf 2023639) (lf 2023639))) (node (node (lf 5972959257) (lf 1144016568994218042) (lf 5972959257) (lf 5972959257)) (node (lf 499771) (lf 8486511180285328752694) (lf 499771) (lf 499771)) (node (lf 14698602703) (lf 1022407286104293408) (lf 14698602703) (lf 14698602703)) (node (lf 3227907) (lf 1153035866567475262) (lf 3227907) (lf 3227907))) (node (node (lf 855771900466610318) (lf 1035947770123173978) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1630279) (lf 8043708269816829296716) (lf 1630279) (lf 1630279)) (node (lf 1974473) (lf 1022431477239513148) (lf 1974473) (lf 1974473)) (lf 3473717))) (node (node (node (lf 204807) (lf 3359091) (lf 204807) (lf 204807)) (node (lf 34637770711055) (lf 1080977167783411758) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040730831) (lf 1135032458745249876) (lf 16040730831) (lf 16040730831)) (node (lf 9445818464107209818288) (lf 7231916391796985692180) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879587985) (lf 1008905281503756340) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 9371909858729212428340) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 1022435872064864268) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985273) (lf 1153022670817132582) (lf 17248985273) (lf 17248985273))) (node (node (lf 1270064576834265106) (lf 1080976069815566412) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4228341807) (lf 8265060181606887161914) (lf 4228341807) (lf 4228341807)) (node (lf 15101272273) (lf 846766896543399972) (lf 15101272273) (lf 15101272273)) (lf 3244301)) (node (node (lf 1351717) (lf 1135030260460388448) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 8855401037858544992332) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 1022435875957178438) (lf 2056429) (lf 2056429)) (lf 3522875))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 131953274978448) (lf 1144034160575987758) (lf 131953274978448) (lf 131953274978448)) (node (lf 101553901283135817486237712) (lf 9298194958719975735382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 1153018271696814102) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 918834388467810358) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9371981916323250487348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 140754333843470) (lf 15101272279) (lf 15101272279)) (node (lf 2056411) (lf 1153024870511509552) (lf 2056411) (lf 2056411))) (node (node (lf 12684894363) (lf 1135020364855738446) (lf 12684894363) (lf 12684894363)) (node (lf 4228358177) (lf 1035930175722389562) (lf 4228358177) (lf 4228358177)) (node (lf 1859779) (lf 140754334040102) (lf 1859779) (lf 1859779)) (lf 3227927)) (node (node (lf 88859811120685952419553286) (lf 1080990363466727526) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 9298185946023162839116) (lf 5302231115) (lf 5302231115)) (node (lf 925805) (lf 7231844329804901122060) (lf 925805) (lf 925805)) (lf 3260743)))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 1135006070465789998) (lf 12416524453) (lf 12416524453)) (node (lf 5436448837) (lf 9298167932724164952142) (lf 5436448837) (lf 5436448837)) (node (lf 7449927727) (lf 7674566188674247294990) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 9060384814) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638464533) (lf 8043618184630142189620) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855446076609772716176) (lf 9298185957018279116896) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007221) (lf 7674674284960909033504) (lf 2007221) (lf 2007221))) (node (node (lf 118209782145171) (lf 102263507550266) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 1026920777310175286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389402709) (lf 1022420479572934678) (lf 8389402709) (lf 8389402709)) (node (lf 141304359002353) (lf 7969930289725995352120) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 12819112079) (lf 981902375571374166) (lf 12819112079) (lf 12819112079)) (node (lf 55530505183301) (lf 9371954898024021098554) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805189808295) (lf 1022421581366280248) (lf 135805189808295) (lf 135805189808295)) (lf 3260711))) (node (node (node (lf 1220741) (lf 3457383) (lf 1220741) (lf 1220741)) (node (lf 4094042125) (lf 1080966172666970158) (lf 4094042125) (lf 4094042125)) (node (lf 1695823) (lf 1008926169741606996) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 6789077440436839301140) (lf 16175194321) (lf 16175194321))) (node (node (lf 3288473613) (lf 139647037456430) (lf 3288473613) (lf 3288473613)) (node (lf 6936804533563976614036) (lf 8855364995867386429492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 9372081023002843512934) (lf 1761367) (lf 1761367)) (node (lf 17114783927) (lf 7010555471708161441828) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 8855464076158700388406) (lf 8389107771) (lf 8389107771)) (node (lf 2089179) (lf 846764697520144416) (lf 2089179) (lf 2089179)) (node (lf 3482023) (lf 1153040265822011472) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 1135026961791287386) (lf 1319057) (lf 1319057)) (node (lf 98530627489893313900199942) (lf 963882476215369804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 140752723607612) (lf 893027) (lf 893027)) (lf 3473719))) (node (node (node (lf 598033) (lf 3539315) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 123151745450030) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1144040757645852756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 7010591491709087449108) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1035926879268028468) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8855419039062914973748) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650839) (lf 1022399588314824718) (lf 16577650839) (lf 16577650839)) (node (lf 2105561) (lf 1153030367398641702) (lf 2105561) (lf 2105561))) (node (node (lf 1532059) (lf 1144026464598868044) (lf 1532059) (lf 1532059)) (node (lf 8523341871) (lf 9298077849736501100602) (lf 8523341871) (lf 8523341871)) (node (lf 15101206689) (lf 140752723410980) (lf 15101206689) (lf 15101206689)) (lf 3211535)) (node (node (lf 810740302977712260) (lf 1035953267547095140) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352521) (lf 8412697194487219961932) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 140752723771472) (lf 2056431) (lf 2056431)) (lf 3440961))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 3959857203) (lf 1135030259721961518) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 9372081014206750490710) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056419) (lf 1153035863883120662) (lf 2056419) (lf 2056419))) (node (node (lf 10182981044251920580612) (lf 100064618512438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772813353) (lf 7527109351664846848054) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 1022413882368851988) (lf 15101272217) (lf 15101272217)) (node (lf 141304224653501) (lf 7674728336952530599984) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10805747853) (lf 119855693643860) (lf 10805747853) (lf 10805747853)) (node (lf 4094107697) (lf 8043744288718243676218) (lf 4094107697) (lf 4094107697)) (node (lf 13134604257418382426180) (lf 1130506872374657072) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162395)) (node (node (lf 1035920284480454790) (lf 1144040757645852677) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214723) (lf 9371981929517390020684) (lf 5302214723) (lf 5302214723)) (node (lf 8389501005) (lf 7674593209172499939340) (lf 8389501005) (lf 8389501005)) (lf 3440975))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1080977167783460942) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 7674674273965792755724) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812045835) (lf 139647037456389) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 1135033558256893998) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595473) (lf 9371954915616207143002) (lf 132505178595473) (lf 132505178595473)) (node (lf 1728691) (lf 1153025968546758682) (lf 1728691) (lf 1728691))) (node (node (lf 12147957909) (lf 1035927978779656246) (lf 12147957909) (lf 12147957909)) (node (lf 12416639145) (lf 918834385179476022) (lf 12416639145) (lf 12416639145)) (node (lf 12765696388194831515674) (lf 1022424877485293588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548161054703804) (lf 7969930285327948841008) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364831690900) (lf 126452897726548) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441185969646010400) (lf 9371909862027747311674) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 16443547813) (lf 1022425978875985968) (lf 16443547813) (lf 16443547813)) (lf 3211553))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 981884780365135918) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9298194954321929224270) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734831) (lf 7674638246268285353998) (lf 17114734831) (lf 17114734831))) (node (node (lf 43433863553039) (lf 123154362794030) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568007182266614972436) (lf 9371783757939645825076) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 9298240000213807661152) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 7969840204539308245024) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214797335) (lf 1026922978548154426) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 9298122883533751631926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843419) (lf 140754333909014) (lf 1843419) (lf 1843419)) (node (lf 17249050865) (lf 1153029269363392572) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 1080981567373705302) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 9298194943326812946490) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892553) (lf 855787289937690684) (lf 1892553) (lf 1892553)) (lf 3457325))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 11068532865974057385996) (lf 981896874993221678) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 12322920481182758551622) (lf 1144034160575987796) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175177937) (lf 6493992585651732906004) (lf 16175177937) (lf 16175177937))) (node (node (lf 9731956877) (lf 918833289090400308) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 1008905279020630068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384979) (lf 1022408384273760268) (lf 14564384979) (lf 14564384979)) (node (lf 17249001689) (lf 1153024869706203172) (lf 17249001689) (lf 17249001689))) (node (node (lf 12416458905) (lf 981896878013235276) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 9298239977124063477814) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465285902542) (lf 1022431475360464928) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3211529)) (node (node (lf 1335331) (lf 1035951066443415557) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1080976068271833164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 140754334236734) (lf 909387) (lf 909387)) (lf 3277113))) (node (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 1080981565829988398) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 8855419057754612645974) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 1153024868632461332) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1135006071204577332) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 9298167918430513791028) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 846754801915494414) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 7969822198936891752496) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 1008919575154917454) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 8486430117691059191866) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214162190496) (lf 1022421580158320678) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195157)) (node (node (lf 1368103) (lf 1135032459483644004) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 8412724216084984234060) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 6493893502061884063756) (lf 2056395) (lf 2056395)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3424599) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 819754091852234798) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 9298122896727891165262) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1153029266142167052) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 100064618266670) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1144052852273938478) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 9371972930014716657754) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566549) (lf 6936768493214165762080) (lf 8389566549) (lf 8389566549))) (node (node (lf 10256777027746147745798) (lf 1135007170581987382) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 833265998702641304) (lf 8412634131997808754742) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510305365) (lf 140754333892628) (lf 6510305365) (lf 6510305365)) (node (lf 1720444884832141374) (lf 7674692312553558081592) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 10805797015) (lf 138547391594580) (lf 10805797015) (lf 10805797015)) (node (lf 13356277955) (lf 8855419042361449857082) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 1022435874480783408) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1144014369366392878) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 9372081009808703979598) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1153025967741452302) (lf 1974385) (lf 1974385))) (node (node (lf 927820697673220230) (lf 126452763508782) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 99517816152213) (lf 8265060178308352278580) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569875) (lf 9298194966416557129828) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 7674728328156437577760) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 9298140897932261146678) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603727) (lf 846761398985261082) (lf 17114603727) (lf 17114603727)) (node (lf 1157564759124345056) (lf 1153040264479834172) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1237135) (lf 1026940570734198874) (lf 1237135) (lf 1237135)) (node (lf 8412634141899923931268) (lf 9372080998813587701818) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175112361) (lf 891816086956720188) (lf 16175112361) (lf 16175112361)) (lf 3457327))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 1144026463994478638) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448519) (lf 1135030259721961556) (lf 14027448519) (lf 14027448519)) (node (lf 17248952497) (lf 6789194534027151147028) (lf 17248952497) (lf 17248952497))) (node (node (lf 10805715085) (lf 98965106884660) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 1135006070466052148) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384919) (lf 1022420478901846028) (lf 14564384919) (lf 14564384919)) (node (lf 16577667257) (lf 7674638259462424887334) (lf 16577667257) (lf 16577667257))) (node (node (lf 1269787) (lf 1035940071326973957) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 918836584202731578) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510223393) (lf 1022408385884373028) (lf 6510223393) (lf 6510223393)) (lf 3326217)) (node (node (lf 12013838499) (lf 1135030259721961477) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 8265105227498765598796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 140752723673156) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3440955))) (node (node (node (lf 1187973) (lf 3473789) (lf 1187973) (lf 1187973)) (node (lf 16107577512) (lf 1035947767908483118) (lf 16107577512) (lf 16107577512)) (node (lf 53331750395921) (lf 9371954913417183887446) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007267) (lf 6936768487716607623190) (lf 2007267) (lf 2007267))) (node (node (lf 12013723795) (lf 1144013270459334708) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 9371972909123995729972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 1022431474152505358) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007675) (lf 7305757426680649449520) (lf 1007675) (lf 1007675))) (node (node (lf 14698373275) (lf 1080977169192976462) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044470) (lf 981886979388637242) (lf 139650796044470) (lf 139650796044470)) (node (lf 811043) (lf 1022431475763118118) (lf 811043) (lf 811043)) (lf 3326229)) (node (node (lf 56628540203047) (lf 1144039658738401380) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712329) (lf 9371954907919625748556) (lf 1712329) (lf 1712329)) (node (lf 7584194661) (lf 7231790286609372577804) (lf 7584194661) (lf 7584194661)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 1026919677798285358) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 9298140911126400680014) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 1153003977508569102) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 113258623778862) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 9371765743541136310324) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 9372026973210245202010) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852433461) (lf 1153018272367902752) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 918836587491065914) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 9298086854736732602422) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389353557) (lf 1022413882503069718) (lf 8389353557) (lf 8389353557)) (node (lf 17249067199) (lf 7969849224932702535736) (lf 17249067199) (lf 17249067199))) (node (node (lf 10805764239) (lf 139646903238740) (lf 10805764239) (lf 10805764239)) (node (lf 14161600707) (lf 8486511182484352008250) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 140754334122032) (lf 16577781959) (lf 16577781959)) (lf 3162407))) (node (node (node (lf 303109) (lf 3539301) (lf 303109) (lf 303109)) (node (lf 4093992973) (lf 963872580610506798) (lf 4093992973) (lf 4093992973)) (node (lf 1062963875027697804) (lf 1080981565829988436) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1657386792661942320) (lf 1153035863346249742) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473615) (lf 138547391594542) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 927840484922605620) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385237) (lf 9372081021903331885156) (lf 5973385237) (lf 5973385237)) (node (lf 2023607) (lf 1153040262600785952) (lf 2023607) (lf 2023607))) (node (node (lf 5973155865) (lf 927853682484691020) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 8855446061760190873654) (lf 8389107771) (lf 8389107771)) (node (lf 17114554583) (lf 1022408385615937568) (lf 17114554583) (lf 17114554583)) (node (lf 3260675) (lf 1153040264614051902) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1080983766262743130) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 8265069198701746569292) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974441) (lf 972880880249536572) (lf 1974441) (lf 1974441)) (lf 3359031))) (node (node (node (lf 204805) (lf 3391859) (lf 204805) (lf 204805)) (node (lf 91277957943850287122169894) (lf 1135020364117164078) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448463) (lf 1144039658134208596) (lf 14027448463) (lf 14027448463)) (node (lf 974965) (lf 7674638249566820237332) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 1008905281637974068) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 8265123228703135580212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134423) (lf 140752723214348) (lf 14430134423) (lf 14430134423)) (node (lf 2007257) (lf 1153024869840420902) (lf 2007257) (lf 2007257))) (node (node (lf 1270064576834265098) (lf 1135019265209892940) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8523341883) (lf 8412634134196832010298) (lf 8523341883) (lf 8523341883)) (node (lf 17248821465) (lf 1022420480512458788) (lf 17248821465) (lf 17248821465)) (lf 3260685)) (node (node (lf 6778429477) (lf 1144037459580928096) (lf 6778429477) (lf 6778429477)) (node (lf 5973286983) (lf 9298122895628379537484) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 140752723689542) (lf 1941707) (lf 1941707)) (lf 3350935))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 131953274978448) (lf 1026943867054456878) (lf 131953274978448) (lf 131953274978448)) (node (lf 101553901350691461298454544) (lf 9371981935014948159574) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 1153024868766679062) (lf 2023651) (lf 2023651))) (node (node (lf 7748434236364146507923) (lf 918834388602028086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9298239976024551850036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 1022405086275698708) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 7674701315354766327856) (lf 2056379) (lf 2056379))) (node (node (lf 10403094669) (lf 1144027564110495822) (lf 10403094669) (lf 10403094669)) (node (lf 4228325425) (lf 1080966172667183162) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 1022418282294476848) (lf 1859747) (lf 1859747)) (lf 3277079)) (node (node (lf 88859811120685952352403462) (lf 1135033558256893957) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996995) (lf 9371972922318135263308) (lf 5167996995) (lf 5167996995)) (node (lf 8389501029) (lf 7674566187574735667212) (lf 8389501029) (lf 8389501029)) (lf 3293511)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 1384613) (lf 1144013269854748718) (lf 1384613) (lf 1384613)) (node (lf 59928820162629) (lf 9371954909019137376334) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735119) (lf 1153009475066789902) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758472331) (lf 117656670355502) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 8264979113515059462196) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 9371972933313251541088) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 7969822190140798730272) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429905047) (lf 102263641767994) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 1080963973643927606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402701) (lf 1022424877619511318) (lf 8389402701) (lf 8389402701)) (node (lf 141304359002337) (lf 1153035866164822072) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1319055) (lf 1008923973335646294) (lf 1319055) (lf 1319055)) (node (lf 55531042054213) (lf 8855464078357723643962) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 1022424879901212728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309863))) (node (node (node (lf 1351813) (lf 3539303) (lf 1351813) (lf 1351813)) (node (lf 4093943821) (lf 1135009369000722478) (lf 4093943821) (lf 4093943821)) (node (lf 44535523139599) (lf 1026940568519524436) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175194289) (lf 6493947549655459119124) (lf 16175194289) (lf 16175194289))) (node (node (lf 5435957261) (lf 819754097153851444) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 9298086853637220974644) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 9372081028500401651824) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7231916400593078714404) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 963882479503720524) (lf 14563877015) (lf 14563877015)) (node (lf 499765) (lf 9298185933928534933558) (lf 499765) (lf 499765)) (node (lf 17114521807) (lf 1022420480244023328) (lf 17114521807) (lf 17114521807)) (lf 3514795)) (node (node (lf 1843361) (lf 1135026961187028999) (lf 1843361) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 981896874993287244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 140754334220348) (lf 1007725) (lf 1007725)) (lf 3522871))) (node (node (node (lf 335897) (lf 3252619) (lf 335897) (lf 335897)) (node (lf 401455) (lf 131948912214062) (lf 401455) (lf 401455)) (node (lf 1712209) (lf 1135039055815114836) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7231952420594004721684) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1035926879402246196) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9298140896832749518900) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 1022405085873045518) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105529) (lf 1153035864956862502) (lf 2105529) (lf 2105529))) (node (node (lf 1794203) (lf 113258623828046) (lf 1794203) (lf 1794203)) (node (lf 34638576148527) (lf 9371864826031473524794) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821409) (lf 1022413883576811558) (lf 17248821409) (lf 17248821409)) (lf 3244303)) (node (node (lf 1026913085091496068) (lf 1035953267681312868) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 8486484170782192386124) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 140754334384208) (lf 1958091) (lf 1958091)) (lf 3473729))) (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 3959873587) (lf 1144037459110920238) (lf 3959873587) (lf 3959873587)) (node (lf 114912858316945) (lf 8412724223781565628506) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 6936768489915630878746) (lf 2056403) (lf 2056403))) (node (node (lf 83418980840614172431630340) (lf 963870384875814966) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655849) (lf 837769591886659638) (lf 3825655849) (lf 3825655849)) (node (lf 1008925627905540248) (lf 1022418280415428628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153060609606975724) (lf 7969876242132420296752) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12684894357) (lf 119855827861588) (lf 12684894357) (lf 12684894357)) (node (lf 4094107681) (lf 8265105217603160948794) (lf 4094107681) (lf 4094107681)) (node (lf 13134604257418382426148) (lf 855780692867924016) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195163)) (node (node (lf 8486322021408760414342) (lf 1144040758115811430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 9372026965513663807564) (lf 6107553867) (lf 6107553867)) (node (lf 1024109) (lf 6936768482219049484300) (lf 1024109) (lf 1024109)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p33686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c82a505b8dea30fa82cc4b702fe343a82bc5dd0caa378c37a90570a9a145c2908c7f09162f723a5c74b01fa211c3b550578bba19546f186f50a9a415661f8c490a32122c5e150518dc6378c2d5865120a206040c18d4d0ace343c2a684b7189141462d58651209e09742d285b505f20cc42f39051086e0eca829c74910be201a828ccd91bbe1bcc2f386f7086a37442108bf116ae2fdc1ab8f4b0d7d413e6ef85e7008200ec21a8dd119b210844a5504d844209b23c9c85f0f25412e4f589ef010541260668082a08b41143798cb70dee19d482485a5195e1a9430c868115060dbc0d8873d03ce0bca824d0450de632dc37b8ba106ae279c4f283310bba412432a845f044a16d42d286e3195e41340418487184206c4825504da08a1bcc37b830906dd412e3798cb70d4a18642b586f5191a1b9c33f867507fe1c4c43d88510ffe20f42239015076a1384638504984ba0be43798cb70dee2e841ab86f5191a169465786190e223d2e7a58384a08f21ec8159014a08b1bcc65b86f71742410e1ab8dc6a083052c041503f88fa151a81ec22b067a0c6a81dc129026e130a81cc29305223f6281bc6f30d7218ac38c50358dde0d8441547118dda1c42819c861101d20064168800a0630364041502f8fc61f52816c7bd2057214441e47af8b9e1ebc3e84fab8dde0d847d5502984be0962388c3570e21409e43987cb204b1bac3868663062d408e24c8866a0431bbc1a98faaa03f036424e901d810209da80dc3bb1bad3ece2b58fb2a0331a9430c870aa02f178c341850ca02b0eec2c7501388fa1172808c25f0711403e2018430a01b0fac0414fdb8dee3d141968f4705220a4c7ed477d90c61df27cfcf9f00c53d1637b85e9045e08c47a247c58f12217c3e247c9904e1f22805c4a509851d0e3a187a0a013184c3855007908a173a434c6e90d4e1c3a39dc73b10d140162328634a0070a347de50018d1a3ffe3a188670df53ff60ae8fee903f21d440f4ffb8dd61c427fcc61f0e21309637b8c249fef21a443587da90571aa4387473f8e7e20aa7fac6131fe71aa43854fad8dee0a347d64ff189ca130a7f7c6f7051a0d9c1944273844609b2137c27300f209ba7f6c6c3023e0bda7f5c8490c693fa631086eb0d520d943864fe78f621afe37586a50c321c322c9c56b0b250f162b9862d078a1afc2cf4fe58e3a1c627f1cf510e1521063a188410b9d3f862e7886710ea21027efc5730aee07f2411c73f10453f1e37b8fc69fbb21ac4104fdb881e10340174fd9881210140174fd78bea21cc3a188491fab09ac3184fd39f6e21e27e8c5750aee00ba7e7c6a70e153f360b3816b005d3f2e434886b10953f267a488489f8f0d2c3834fc58c263f0e375870c9f8309ac31a4fbf814a11727dec6c3023e0bc23d8cfa710e51d063a087b08e7b1bac39e4fbb86fa0b5a7dcc7ad1f6f218441d4fb5845a095a421c8430b9d3ece1dd85929f6320f442888109f5f034413a473d84520d7439e47af90a2211239ec71310f61cf43d7825f04ad3eb61b383269f5709fc18b4fa989421302385c6eb0e153e9e43a88669f4b21443d74fa381ca04227d0c05103f53e7e423874a9f3b0a3c34480f105e13e6e1c783c89f3300fc10981cb03c10b1e16f830e857b0af433982c69f2f1d9c0abc8650f0d05560ab800702a93e5607580e90d113e4e14383269f230a141784f8f898e13343444f8d807a050c0414f7b8b360f947bd4f8b8396077c0ee8f898d460b027c3c1cb03bd3e1634e82c09f07014c1ca8403078d116622c8395078d3d0e7a18f81079a0f2c227838f08613e061ef83e108613d0e22c8f429ef701447bd4f7f80a2085c0414f7d880e17aa7bdc1ff005a0f2a7bcc3e1089e126a7bbc05307ca020a7bac7171d2d3dce2b986f30d721a227b8c30f1edf1a741624f6b82fa0604162479190ca1e427b4c21300a2072c0ff4f6580a2085410047f190c61fc27acc3ef0105215643387430f96215418b85cb0cd116f62de85c30cd20c5c7aac85910c21f3a648c07709fd05b625084e5098105a60b4816d005d126643a87ca8927124c03d849898e715a434a85fb1eb1316614382c4984b0ca419586730bb21c1a578c77510be1d7a3e6cc73197232ec3e68f5519211f36375815f184a21dc39d87cd18b2146c5fc8af11ed931ce2ff8cbb18e61d0c43386eb06863d9437d4cad8dea101c2864c73997621cc6568cb9184a144c6484c258dd614e429d8c73184a1a9c7b74cad8f9632ec3758cad15e30cc41a5834d174a2bc411583571eb532b665d86f110823dac648815f1ed23db45fc86010de21bac2eb85d90c123d1c656853b174a15a4612822b0c3e0fd42e74f6f8c3e1c2a7b6c6f10c1a101c38386710a193dae378851117f218347b4c6990e0d3d9e43f83890fc31d043f04f658d1e31627b1c6910bfe0d1437d4f5d8dd63d8a7abc6eb1eba1d0c4338f570f9a1cec43b8f638e1e1c4432b85bb0df53d5e18c865d1ead3d8643b8f5f90d61f327aec6eb0f9621cc18c86630e1d3d6e13e83169eb3075c2c04f578636170c37d4f558a1e31627a9c6eb0c4208a43868f518b9e21dc421c86b10853d3e1c783df0d360ec27a6c25f0c420d741c2870d1e971f647a4c87510e53d1e286868706593d1628684ad095e00ba7a1c395079d3d061fa83bb088d3cfe03b807d04ed) (ReplayFast.packedGroup 6 0x1e1482f81b89a1f0dfc6df48199bbe19b433a8f651a9a030c3728de307ba04d42a88477100e200c42f886310321d6c27984f1097a343c1e5838f09663742687cdd9009612fc693813d010603440658cd919ea021405544798cda19d42da85b70bba371c32a89df0e2635d47b285a50c5e10f46ef8d4d018642243728de307ba04d42a88479079a42146ec80cb0096020c7c6813d1a1e41e469344799bbe378c1ee843d0cfe19d425e84f11032217c40384791f36421427080cb211704f40414f9b88260f247cd80271ba2108466c80d10145422684484f90106032c2659084a11310f437a86f3079a4214065808309fa151a843d06b09e13d9682d8f650dc941e606f84bf09e2043c40ac8150ee3218c3b8505789fa020a7b2c14720ad35d62ee85a50ad2179c026805308ba35d43718f65210a41e242bc86b10ae19a2842cddf1bb2110467a50798cfe013c029867509c2258c6f184bf1bb13d960278d269aeb179c02685dd00a61174028804f0dea1bcc34086750cda1b941798f651a4e35d41688da49aeb01446ba4f6589c62454480890911f218647b284f511fe12941dd8fb09ecb144c4814dc78b6a41e433a866d1eca1b9432885b71b2e421404181470612371c6a6474b8e96018a82cc1b920b21dd26e3c6f30dee0dbc1bd8dc6a10b378c6cb867f0cea013c026805100a6349c67a8d751bb2138412784bf1141420e83e80fd2103205c3b3c8650ecd41fe28b8c86a0f316d44ef8f6501a6035c248848d20f141f61ed84f2a0f315e46f18d4d20f2336283dd0630e8d41e61d98dd1096610942a68bc09ecb19443718f6501ae41ce6d290731b2d40fe289903e9ecb1b8c32885b71ec941de28c851312913d966d28d971eca020c0a4907387063532821cc3d0a422f6a81fc5190a2e2f027b2c04d00a2013c33a868105e636946cb8d2719ea35d4168824f111d203e06f810e8e2716942db89df0b6a1bd437986e70d0219d42ee866d101e195438986e51eca410c8349077010613e481f9072a0ef1234839c6f50ea71d4c8398bed0a2a313a839c50f0a222f223a9cc8517c6146c622415782ae1d4a834c4fd208f124404150438ad2013c0288a0d13f60bcc30c86a5117224440f790470b211c4e3898f658de61bdc7b28baf06ba28fa7b2c35720d135a61a98b4a85b30b646acc8790f7721843dd47138b4a16dc4ef85b51ab241cc3894d598bba203c32a848709221b8c2d285b713be15e42b486f50de61b9c33f86750dee371c6b48d59060a0b7c0f28f650a8e410c5d78afb151e0ccc12f8d7c9ad3203c2ee865501ae371c06986f7069e0acc0d581848e271b8c2b486f50de61b9c33f86750dee020c7bb8f7f009e2704506893113f6138430c86a5135235a425283050e26239c43c827d20eb1a5442cc86110b219a2839c3091ab141c642f8818a0df1e14836c8630eb541ae40c905990be1e226acc6f30dee4162407c9df101e356282cc36f1b8d2c0e1ab835b16053d9637b834f174e3d9457950438d4a186482184e0a08f3f4c3895043876a1c4c7e9858e9ecb0ccc8234d598b6e169433a866d0dca41ac37b8d59060a3d946b49043174e28fc581835d20b1410e37986f706de410a6b4c6f30dee0dbc4fd88b912220d746b45045a0561f426acc5790dee0d3c0f29045154a075c19f8d58a08b1bdc1a79044a0d715e437986f7175e0cd4836830520d541b637986f7175e2a3c1aa8cbd141a41645a5506b869e079457d904783ae3562407c80f208e41aa7d8c6ab09823ec42c7506b8de61bd464c8c630a1e32aa834c355151d411e2da85b70de6203c506865109fa020c63180d10de61bd464c85e7086e2c9e28a8c00901f1b8c32885a50b6e277c2bc85690b6a179c317880f0a9213f427a8b2720d21a9c37385e70bba1bdc0268053126227ec1ab845d0c321c4c8238974a0d3020c05880d1019610dc1d98ddf19b233d46e88033084602141ec8479013a419e402906390ca1d4a593c6810cea31d430c86a514d21cf40f781e7164e418617981b105dd203e37a880f190a2704831480f8dc616942da86f30dce1a0433a86f720ce328c5cd835714fa1a9430c84e30e7a1c4c0f381ef10f22ce443082f305de203c0859061201631b2833d05520c541962878b78a0c716d432885b720b6377c2a78d4ca0c313e427f836f20bb047c179505b8292415e06a8082a0ab143c4c950518a2a264a6b4c1ef1ad1277e2d589dea09f035c04149df93be413c1a18dbea09f277c37b8ba1208b0cd46df49df8cea19b482886e513be41140a48d4ca08b277c2da85b70b5641146a690550bce177432a8ddf209e03540418f77009a376422e8cf5088225aa4efc66d0cea41442d285b50b6e1b942d590450dea17746d2905d20ae19546ef89df09ea416a4efd04f0bce177483080831eee01344ef89a11bb211741dd896aa0c3034466c8ddf0dea179c21b842317ba145c5e1505f8a9e377a82bc6510706365a82ac6f520aa1bd428b851d20ae26c282ec66d0cea41442da86e50b56411437a807109fa13e40a28d0f20ba417c23e83b31ba212ec82ad0550a2630fa82fc6f50de6151a82ec6f51bbe416e2a78c7f0a2e31224d8c9b1135e020a82cc1ef0de61bdc1b782011ad1415e37a848d09222f9c28c8c7ea0a31b8c6f185ab208a1774828865520ae353482c86f520b6)) (q (ReplayFast.packedGroup 6 0x1c1a382c6f10e091c0637887008dff1bc437f50958dd24252847c6e9211d400601f9000a02f1bd480b4fdf80a23f7a7a7c0411e9d37ee11e82391bf51cc63988010a14b156427f467587aa19d2851c06301f61d9c3a350a185a239d284fc26b04be2a2a84ec3cb0aea0e5c344509b8d1203dc84c44a98bca08c41178689095212ac01750998bca42627b2c13100723d9284cc5e301323f4284bcecd1dc20b4473744119d523c4c1c18ef487330e642088023096116460c681870122028a225c6190b210e5622583950791425637686ef1721424e2fd81d70489424614683671fd9423e37686eb193142362b4856b195d422635286a718e941ee717824f1db1409e1849026a0af159c27d9056a0f304fc09e86e4a04f0c1c041500180d6007c0f04fff809e014417b4fb98c5211f432a4f558d6e0c2408c82f08fab1f543f18f549f4f1ba47ff4ed38ad618743568ed2937b0d8c4de4ed383de16424dec62112871ba47d347cb922e148448e47438e861f2a494cfb904ad21ce2b4882f0afd20f634685f70df71ba437d47a78d6233623a4c7b50e1b21443d345cf9d8e399c14e8f12846b00ec020848b087507ee3a485ab08f208d42e7883d0e12019400b807320a6250c6e381fb06de169476c870d1152224445785f70d1a0cdc7cd470d8e1a0cdc49481ef11e11c3631086e91da61aa40f7870d13ba21cc2fb90009287414c37488d9111223042fb868d0c420cdc81348bf868e421241ec5cf0b5641e42d2883d06b60d74446483d80ca01cc00b81fb107a22a445788890bee1a3484283311f3520f6374803d007e20f446e89070d3a0a1c84286a905860cc44a1483d8c421a9435f887b10a220f445f9085066241ea45fc8d9117e07bc4de5085807a00fc34e8c58a0f71afc43d8851107a1a943108ed303de26f476b834711b13b4e482868d1da541e66e390790b4a237283cc5cf1b8e22241ae85ab11b2411634685f71d970d0c7cd45cfa0f2173c2d285ab208a1ac466c81ab03423b2a822c913117627ac4ff89330ad2187435681ef066e08b481090450b2141e683c86b106d633627adc03d007e3d6c45f5079807a00fc4758f5b8d3a3ae22e7c6b71b8e422447542358e9216ac11a85a50b9e1a441a08f5b1152223445785f706b63e6a7adc3410d221ba41ae8ed30d520bec7a64ed3920a241c2fb8f9a8b9f08d42d285ab08f2173c76986b121093b4e48988bb13d627fc1ac827b05f615a430e86ad03de0b5c3df85910fc620fa2e7c06500e6005c11a81fb0b4a01c414a830f08f2173c7ad891306de22ec4ff83591da53d6e3588cd903563b2e01e803b03093a2e1169020908b08b47ad45cf8b5611e42e786b119b200f401d884506420612422c03d007606322e7d07b13d508d674587490d2216ac2d28235115227741a0835d0bfe3e6a11ac5f703ae0d142b4806f00e609b434886e9007600fc02086fb1d9637ec761886f046a097c42888af108a18642e7842507e610e444a4e8b88f21adc74590850b5641e44f550858342336283cc2950e9200fc23c9079069e421283cc6b700de00fc039905f117609b483c4e8b8d6e1d2434885ab08f23a2c4548341211227ac1ae85a50bfe3e6c4ee508986da3362745c6b70e920a5423c85a51d160d3c01f9085868a075c7634e8b80de01cc13685f70d22417c83d834503ae3a2a841c62909061952745c03f1d163b0c12f837b1f3622ba83dc06f00e609b401f88bb20f3097c0eb8ec2a0bf0da466c5027845a3e9e37d8fa7204d1ffe42887fea0a70d741ab88909fff3ffc3e54fe790e21f841c24f9b8dd23f9c37d4f658972420a687c1d71a1d371e34e8dc69da707bc17d8ed29eab21fc35f4edba05a353275cc287068e0b126f1c2a5106b20d442887b49bbf08ac19a90208e931d2403980650b4a005c0fe88b713f200fc6ef88e50d3a371c48781ef1d71377e2d589e5116e1d24687c6950ad217ec12f8229067e15fc122883b906621843d247498b4a27e445b861d0b5627942b484791a1e1d2448786ad03de164441d88610f5a25f612f897c9a9b09ec17d82d69a4f178432a47499a9a1d246934dd99f4a1f423a4c5ab13ca22dc03980650b4a005c0fe89f90cd619cc34e86d9131e23941d089570e92243c0f782fb1da91d2603980650b4a005c0fe874905dd37467aa86689a9b353403980650b4a005c0fe88b713f2010476d81ef121e349e6e38d268e931d241b68a0a9b8f00f401f82851b8d343e1ae8d0f0d62282a6e3c305058536960eb8d569aeb41ec0314d4d8d3a349e47285ab03ae2792687c35106ba282c66cc6270e31277e24c87d8937b15a42c8497d8452095a4a1c2f91e99206641d88610ff91d263a483f30b4a20642d589e4903327e43528569116e0d742fd8f528eb701bc039826c8e9300ec020843888f311e401d80410bce10e437a875b0e9226f428a898e8e931bd429087488f1b214441a475b92ae250c28b8749927214644be47138c32163a373c85f0e92018a340c80b03721f5c3c6467588ee19b6829806288f311e433686750b6a16dc2ee8dc70caa277c3898d751eca169437386810c5e353440c86e30eb6020c0a28d0f19b23692687c68d0bee15a416182c103aa0cc42bf86fb106621844364cd98dee0d3c687475b9b4a04cc6ef80c301a2032c66c8cf5010a0114055875b10c6) (ReplayFast.packedGroup 6 0x46361378f08a3173cfc27f518981a6126a8c3c08100fa13fa8c2c10d001a07c28c1c7d70edd4606317826ea03b036480e849aa2ff17c4348917d86821bea8bdc285227545e640e87dea2ef1a84383442d884e10b42f542f5841e00dc02381291f3d0bb617a867b05d945d609880df097e04428b9c2230ca209c28b8d02b0e9944ce0639132a2df037c07e516d839e078215dc21f00523e5415d916b8b0e0782884d10901f945a62c483b0a2cf038407e51658b460eba8b1c44f09b60f1a8b0c77322bf1d9c07e515d800e02728adc0df22b303f43b291578ee2203a8aac1f30e9e1e3a8a9c2d1039207ca8a8c38f10ca168c1d8514d810a4532889c0fb2226043a8a6c0ab229a1d728a7c0e302a6043c3ba87808b0b16141d8514da0c602728a5c77d0ea140967a48499204945263ed87d91ebe3d2481251478d0a19dc17951458dde197c41387d110f6409232fc65f0cca450e7e191419ec20c5a89fc21b03c144f610e81de854b09ec17d82a4a2771adc1775139824e4494071875f0eea043a806c041201944de7cf80630eee1f9c088800f077944d62c483b2954b0cd45525133811e028a640cc811896144c6204c818a3a145c640513189621a22897c343173544b66e88832a257198c18b512981c60432893c0b7016a3a4a892c08b0155448e06180b91c35392601a8039006e3922890c4b701f9447e068904ca23b12942508c46a23717fc34786faa2331a9435f8fd30e2521961ef886495b31a4456c5117808200ec21a511581f6444e3b38772a22318847e1510f88c62f5287ec28d05e143ee146836921f643f2886c329065619ec2f08718a2170a341b48328a1cb17e487251098eae1daa883c69310b144162548326a1d71adc87551038d4e1c3a880c30521dd43fe5b4846316b543f635e83690e3143ee2f0832ea1f30a3434450eb8d3a43aa87bc1d70d2a15fa87ac5cd063d43ce19d8832a1e318847fd50ef850a3e12876c6990dc943ae18286e4a1d30a1418282bea1cf075c15250e5874216027c9c3471f25438e1a390d2a1c312a419650df811e00ba86ec6b30b3d436e13d869121a943660f78256a1af3f4c769502da05a0b5a86ac56b0d5a2162869c287065121ae311886a9fe312847f850d184be0e12867c0770939433614382c0a1971d9c3a250c98c160ec2863c1651fb543160b28caca1870cd4115831aa183059461250bf850e1a22336c66d08e930961a58c24a17b0e4c1d650bb8bfe0d0c37d50b98f621bea85bc38f078d0c6637d9023063107160e285669d633ad475884411c3d42d610c8fa0a167050c18750b187461f5c03150af8c121a7c37f50ad90ae21da834c6991e85417e11285b8a07b0d1c196501584420c3a803c1d710c521ce2fc88729fcb1ccc3ae4fb182223e2e3b88736908f118c4234f4d8c1a1c027a3c60d0e093d0e30686fe9e83086c0f24875844616e2439c3a10af91ff63fe9033098121ae114882690cb0e3c1e548638d2a21ca33ac04b0ce921862b58fb090bf123c83445bf807e3e2a2dec5bf0b7921763758f4c90b71aac80a473d8c421cf2428c0531e85213e37b8f46908f186c7a0444b8ad6112a422c6f320bd20ce3778844901f011c40747138ad61c4a418c6ef20790b1e09e82c6905b1bcc7f2482b8dd620aa18dc6ef063515f62b4857c81f700d407d458f8ad6163a0ecc03703b10e9601c83a4874700e41d143a780720e9a04ec033013904460238110821f011c0874115808e0452089c04702250436023810c81ff00d407f40a9808a02a2055c045015502b602280ac83e701240f941f1809207c20fbc04903ed040601a8100875300e41d441f5809207d207ec03501f90efe02583be8783012c1e043bd80960ef2387c6eb0e1d1e8e43587a2901321ac41847b790ea1eda008c84700211fae42387ea8f3b211c3ce4795908e1e523abc8470ead1d8642387608feb211c40447f3908e1fd239ac85f0e691fa642f87e88f37217c3cd477590be1dd23b4c85f0ed11f8e42f87f28f7f1f8c3df47a98fc61ea2409c82d1025209e4289006903b214442747b390c21eca3f7c86110651f5e3eb87ee90171f5c40e47f98fae202a3f3c7d70ff11e7e413879e8e672194399479790ca1f9a3bfc8650efd1cc643187308e9f218c3cb466990ba19a23a6c85b0cd1018e3a780628e8f1d3403147458e8e018a39bc74500c5004639b80108e731ce400847358e6a0042399c733002142ae43f8fc2904321dc43588210a0d3fe63758ff8862f1bbc18b431f8dde0c7a18cc6ef06310c76377831c8a0f1bb4283457f8ad215fa2c0c5690b010e5602983948f4f1bcc3d34cd98de633627dcc6071f7108d6303823488f31bc423c50a984263e827d1c03d1f45429e30f8fce9f271bdc7c9445980a611627c3c2131f0d3dee10c8f7a83fb01440fe41ff80a207fa101c05104050f2e02983ca879f014c1e743c980a60f221e3c053078d0f3602983cc8e331bcc38c420180a208020efc03f03bd0cbe37b832e8a1b1bd428647038de21c0a057c04d015d167e2b9859e8243013c09040a38076028a084c03d0211077601f81dc83cb00fc0f241e1807e07820f1c03f03c50ebe02083ae875b01041d643b180820ec21d9c04107650c9e37b832686531bdc194432b8dee0caa196c6f706593d8e3748f628b1715c42c547078de2))) (q (q (ReplayFast.packedGroup 6 0x4540e381ed0b1a0b241018ecca5674adc3aa80df024a03e425e880f0ee61d9c07e84b709763bcc77692b32577067c71252b389963bbc2ac92b3257639fc0b98dff0166027494380ab08263bc421e9290a5774acc2658eef07d215640a7818b019e4aec05c8ef10856150494852bba50e02ac778843d257310ac24a52b781be04943b4877501fa043c25b84bb097a3bcc77681490ab24ad61f484fea56702140458dff02e639fa958c0bf08420272957c17d02e237fc73f80bf08464ab6043809ca53b04b494e52ab824e41640875253844a020a8b0c12522c2494a954c41d23054a9e1708217061d4a9621e84571c4a4a8e04280b301551e9e39087a6a5431b8c36e8410a53f0f8c1e3529d81be3e5a94dc41d07454a668318797084a0e8c005809ca52f005400e8082a52b004c00d8082a527109404e529187da035c24a528f87da113c26583c6a51b012c1c690b0856f042415582b70d11025609691668127024c04a85eaa5170fb409f84cf09fd45a61f59168a513095405451f9842647e2943c44101554a1603c80810146009c1d6474b806a1d2a941c03502620f743a552818076033c041456187da158424e527f86660d54419504386ae08ac812503f8d520d6c17d8f4b1f851d4e81f87532086147428f8bbea07f40fc3a9527d81c212ec8c1506b897e043a213c0d3084e0254051424b81c20a7407d42438486170c12544eb8a9a12dc0dc906b09d549ee09380e320b20432840c0fd210213aa93cc45b078d324603d8c90a4ef081c0e481d8a2b704948ad40058fe63e7c00283bca4eb126c24a92738c0e10e27cbc1b91f2e03f2938c3df08b642da937c0d91eb149b601c83db1f3d49ae04580a8a4d30dec1ba8d7aa4cf499c6bd83831b35499e1bf83811aed499604b8fd0a4c702d489c5261860a484a92fc04f00a2451a92ec04f01da33fe0ad8fd085330a646a98d9b053e33fa92dc0b519dd496667b81311a91495e14d812f01f54956092925381be0432928c135025a342a89fc5710aee44fa927c0c5016e33ba14cd24f1a060a6467c524f85360a746ab524d8176030c669524b806a00e46835249856a484a671c049008a338a923c08f015d48a61f19228a48b194482f524381c23d92920c8270fa20c7240ac10f102a13aa91fc0b31f3d48f60ab81b8a42715c42bb9212a477049c08752398fd61dda690c04b008e348291bc6770d0615cc2ba84e1089e0f2290fd235243e352291ac54f0a9a376a919c5710aee078a918cdcf09723782917cd4309723522916c5710aea0ec2915c5710ae6417c43a920ea45315cc2ba84cb0795489e0698654a44b3d7c18b522385f20e1276dc6ad06b23b4c0f78edaa44337846ee85511a95487e2a58d46a42b19dc34285730aee485290ec3e70761486e1f380d30856127290cc5710ae601b403585b8a42f034c24a521583fa0bca909c21d03c1484669d8d35053a33da907cd4b1b460e0c6c9520d842a07f2905c5710ae6482603f807d0b71480e1f7865101b2126a67ac69f0e0d074e0238e1703a61a740e98cf50dae38e267acfa31c2a01247118cf505c238ac0e992090972480c71952098092388c466829d1c42481e34d8f98a407074c0258f4f1c6947fe34e8fa2a3fb0e3c1d84cf5809638d426d80491c46012c7bd8e3483a70124711804b1c6a33d467981d3027e134c1f191fd024200ac8cf859d079547f602782eb05ce166c84e41d3a3fe387c0248e23009638d48fe859b0092388c0258e3519ea33cc0e9802b005203bc0ff84df01020f2a0e9c13b0092388c0258e3519ea33cc09084df0332074c71781ff042a085c71483771c5547f602491fd1c4547fe0258e3519ea33cc90191ff09bf136426f8688a40701247119203009638d417381d3240b166c0ff5203842a085c71483831c5548063c3876701f547fe0248e23009638d47bd91fd85d60b8437251fb842e07fa7d1c1391f4547e60e581dca3ef0a441178326a16b42d42cf51f5843e162a8f9c0d101b210d2364c6c90daa1a228f8c4a50a0d47be3548fc2a3db08740f251eb83560cb28f4c7610f05479e35b82f0a3cb141c411887d214d478e2ff91e1a1721c2a42dc56b10b5142e343850b1e8a0cba8efd0bb1f96472a8eec6990e363d0a8edc50b1fb5476635b90f8a3af0e6c2be50f98dee43e28eacf49203142ae81790aaa3a707f417751d18c22472a8e7cfc30b920c5a8e6c26b0489472e2fa8fd4a393106c12351c790821e828e2c8270e99470e10f81e4a3830fac1d951bf8c260d5c8a251bd86ae08ac8a151bb8776429c43d87ff088d21861dd886093bf277c1c251b98de61af48dbc2850d1146d61358384a36708ac18b51b18d821a22807c47b201d2026404884aa35f1ea442951ad8c1610c421c80d30b6616c40414f918d6e0c147c851ab8d220cec37d51a99f921c2a8d3c14509fd46960b28ca1894e32b23e6c7cd1941468e2db81fb0105468607780f10d971b5c3658688a33f03c407786888ec71f9c3b1519d8972037c07f443b8ba2177c21a44338876175c219468181861a04239519b852208bc196518387a60e3407e9183074546663c481b88b071dc408644298b0610a41d744d18b2e13441e546478bb217a421b463d8c8e18f42f55197856a04228cac6a30b15464e3f3877aa3230d741aa83591609463e1d187d70eb1) (ReplayFast.packedGroup 6 0x1dc47ac8eef20d61db28cfc02b007200dc77691691d753d661f280dd051e045c0738e7f01ca39bc2428e8f005603a407584d11eb237fc0618127003a00a48368771021a043c16484bd240a0f1c84b843d1f1a44940638e2489a30f441ea84d11ddd3d6604380330186049c02387371f3e1d143be878b20c6054c0dc85858a220272268cd7b1afa0f641ee8eed09a23bca242c11701d603a400e802b1af635f40a08f591de2467c94b92811bfe12141ec83dd07aa3bb47798eef09a316142688688890b039c73f80870066121293ec423229912160728e6f019238940588047051e4abc3aa87510dce41b409592871de61214777519fa33e0fc477951b18d9e1b6c7ca519f87a23d64778811701ca39bc023828f005604ac8cf8eef07be3bb401c927d097a161c8d88744a4fb0394737812b2473037408787732363418c957519f822e0394737812b1eb23bc406e91b10ea24aba7acc1170282007400a80d71eb145d691e809ca2cb06bc7129157816a066c74750a587c2114c1e347c989b6161e3e483e11de2030c05c85869f1312dc8ac4f7787ce10ac1d64d75a2ae1cda3e4c3c7089e49e477880b91c49165e7cf84ef8f1606e2276c54f037112161f18149099642921d4c087017e35d495842bb8d9e4afa08bce51003a045c1d4812d02623a3c15d8ef28753045c72883a9090a007427643a9822e00741d48ef309db0aec95043a981ba394407e876f1016045c0158f771dda0fac1d484f309da0f5c1ee84bd1dde3bc4962842b22c90ea67bb8eed07d6045c1d48e51051e0374015854909de4a0c778842b243616ac1d744ef9ca2037407e876f1016165c058805d0f9213ba7bbce5101ba03f43b7880b0b2e1dac1d4828f07b649b483e84ef01621f262a48d7b1afa152c77a8ef10d8a19348cf8f791cde12fc7774117822e165e3688ef4822f394495e8dff022e02ec0598587a5763a3a08bcdff022e037472883a9051e00ac3a583d10b2e104c2c383db256d161e7288dff022e165c20983a901ba0a3c3a583d101fa1d943b8802b1de64adc1e8802b1af635f41e983d91dde3bc42688f89233e3a3c73786e30b0d0e7620983d10af20e741d78eec8b2f0ea406e80fd0ed61d5c6bd8d7d013a021c0428e7f1c4a03b407a80f31cde1a242cb876d8d963bca2cbc0dd051e1d2c1e880fd00564a0c93e8ef11dde114c2cb83c8822f394408b8485896e3bca1d4c04722ea39ba08bc1171d7639446bd8d7d0752468473743a987e20a3c06e80290216049437186dd1dc20a7407d876b0eda1f2418082c92472425c208920505ea3e2477783d51de10aee1f892d0822f394415d8e6f022e00ac6bd8d7d22d2121477641179ca20aec73792bd22ea045c747813b07520a3c06e801d002a19ac3a58eed0162020c7bb83ef25514af6098812f1de61b8c7705175805200ac0258049259e3bbc766811d07ca166c1e5411780564b1c15d8e6f003a00548ba92bd1de20fbc08b8082a59f012c0248eef240a3b3295ece51257a4b3c77952bd818604b406e92bca2eb394415d8e6f025a0ea406e80b122ea3bc49678ef3257b12e495e52cf85764a3e7378d7b1afa46828bac0b1025a0a3c06e8d7b1afa033471280450e96121625c91a11de50ea615d8e6f00560f448ba8eef0cd63bb41ed83d91de63bc409f84d3252e0f1c24284fe857700ac15d8eef0cd63bb41d483db07b23bcc9478ef09f13052406b9296875300a41d486e303ba077c1458f888b0f0374085923b021a12f41648f7b212d0ea60148ef303ba4b3c2c385791ca20aec777866b1dda12e40928047006a0a3c0118015052a0a2c8ce82c10ed61fac7cf83a90162104c7bb80a3028e37fc05d8e8ea59f0aec777866b1dda39440928047006a0a3c01481e1052a0a2c8ce876b1f3e3e1400a80b11eee00a418681e085773944015917505763bcc963812501ba00a41c684b924fa467414a81e10af20e9c8d887e4a4fb03743b291b18ee241aa15dd17505760b2408580290dc646c291cc2c90216007400a80290162020c0a591b19f42425a8bac3d30cd63bb215dce51024a011c01a828f05763bcc1f8866b1dda0e348d880630fae45d42bc84bb074d45d6014917503c146c600e80150162020c0a48e8f0176030c05a8dff1de238942aa8457242e06a4209927d1cfd45d61458e5105763bcc3718f848cd700ac8b442bb805200ac96391750ee61d9c0929239233a15e414a81e0851f4b3c770820f1d76082c76682051af635f48d880eb057619ac14752d5803a00540638103010546c69678ee104163b341028029236207f2969caf1021948e625c838d22ea48e41d351b1a59e3b841078ebb005208148d885a303c14b460a49280a3634b3c1458f84851f00a47d081fd051e46c28afc4ef22be205a967c6df1de9480690081b8a59b154477883e1089e0f1a965c4310ea54b261f583b0a58f45a477652c587ca0f2a961cef30dc23bd2960c01d002a0f9c82752bf8db6467a95ec5511f2d4ade1d68eeca5670e3c1ef83ac8e6b1cd40cd8e6e8e6b3bb40a487351ca24acc25d812501be13fc1f683e325533bc49548eee8e6b05240be81711bfe39fc043873509fe0fb41f18ef11dde02fc94392ba8e6b05f46ff81711cfe021c0718eed084a00e425e84cb1dde0f4c1c692bb008e02cc054809d0eaa1f8c3ba87350782)) (q (ReplayFast.packedGroup 6 0x158c94851978286465a8bdc30522f5216e30d885aa2c70f848b152d98436077a893c0b9224d448e062912288971a94225480f824a203a389c6a50e2520b6313882ca5af08847d748458d7a211296ac72920d1074e02281d2a3fb0f7c8fe5247818e491a85bc3e9245942ae1ef90b6872b0f841ca44798baa11e2854c1cb21513e1e01f8f869f570d848558faaa5a708ac1b08316a59f1ae485a4f518ad63d4435f50c98682099c7f3917e85170a2c86452cda17247ba95ed2bd0bea3132840c13121014b1e1aa89df24fd4b0e0de81bb01054afe24c8316a57b17fc62787270bf631242ff90af189d4aee2dd85c322851b06360859ea083088482052b7875e009c05152a984360772952c4d502411ee642b87b905ad4a861ee80c50e6d44de1f0844f0799001625f80e30221000e02584bf226e0014001877702214a3e2cd83c8a26b0fac89a52818b120782890c0e102624482000c0010006054a93cd06301e949be212914ca473093c935519d80420ec28b9c04101a610ac0418021075d45be0a480d7201912160698484a2cb088c937516188264aca2cac0d922e511462ca84510791455e21592b2a27308640fe50c9851200ba85fc0d904e1425e0668494a09f18a420186070bd504ee09d904e9f971bdc85f416382c63b360b08fd09ca309ac85d8d7d9f9618d26bac2670c6133d633886790dc91f261f083c88edb449407192d28eaf185c12c473586ce438a363c60919e916762ec87068b0f21fc7fd44d1a19210da1cec5f123550aee0ca850c851f075c75d40f387d210c2078c0df22c103be092916e81d30aec0798e6f01ca394401a80e9051e037401585871dde03bc10c821f044a3b3475d8ee100920a7407880ff0ed61f247cf40f18b3a3bcc0798e6f01ca12dc72840ef805603cc73780f101de1344778805d0576039472880ed1cfe03a403c80dd0046086410f82251d9a3aec770829d0b3a3bcc25b80ff0ed61d5c3ca9277073a4ab41ed8dff090a3bb22cec0f3251d161e0798e6f01de03c46bd8d7d0b0e0f5c3b6458781e639bc0728e51006a0a3c02582bb01d2161c76682131d76085c77080ed1cfe092c3b591651f3d161e2c38e2501e639bc0cb80f31cde03b407281868b0f03cc737915701e639bc0768e7f0116012c15d80e51ca200d414786e70ebe4a240d88eea890b10ac05142bb81e639bc0728e511af635f4098812f1de60aec77040f39af635f40798125025204ac7288ee123623bca079c0f31de612143638ef4890b121477080e901e63bcc085828f01ba35ec6be8219043e1b5c84b8ebb1f2a394414e85838602160c3e04485a58603ce074822501e5040e21180f5810a44e2079cee1020612fc777802b01d2020425e83c7089e3bc41ee828f008e161c2428e7f01ce394401a8f9f0eee1dac07980f50796042c06e8d7b1afa043484b82130b3a3aec344829d233a3d3c7764485820612fc777802b01d2020425e83c7089e3bc41ee92791c4a10f42c3804702160a3c06e91250ebe1dd4373810d006e3aec10e8213212d040e39a8ef3025612140818e8f01d201e404080dd1aea3944073817d1cfe37fc043810f0ee61ddc83187610aba4a9424a841322724aea6bac7351de604ac06e84b701fa1d943b887351de604ac06e810e8e6b35d4770812902063a3c242856301d201f404080dd02b213fc08787730eee418c3b0819f1cfe158c712808b0a824a4420991391bfe10ac39a5139816602726bac22501d112167788485024a04a40958e511dc23bcc6be8d7b236112162428e51020648e47474485808e03a4147802b22721e5424281171dda086410f82251d9a3aec77081c9053a07642bc92c8890b02e47128103033e3a3a081c047051e00ac09381031cfe03d407980e71ca200d42428ef1018613446ba51398eee203a242c1031cfe039c728812701d2020406e802b24761dcc831876701fa12ec77683ad082610ac6ff80bb013a02140d48e248207040c71284851de2115c0748079004602ba2c2c1c903e1121606e80c30a9e4aaa08bc03907b23e7a081c0b5227210f404580dd24761ddc3b087730f2e418c09380e9010200ac8a792ab02063bbc1e384cb0a9a3bca081c549011601e40408f591de21254209809d1bfe10ac776838d07a6143c1d140e981ba045c07380e51cfe39bc2428e8f024e03a477892811c4a02d404581031de64a840698dff255248ec8a792ab0ee6418c2c252a9897a15546484103a552121474792811c4a045c0728e6f01ce39fc0818eef016a049c06e802b0a9a06e49558785097a41b41e392af887a4492081c4851d1e4a0471280b501d23bc408b80e51cde049c023828f01ba41ac1eb87771f3e49b40198eed1bfe034c08152a9890a3a3c9408e25016a03a4778811701ca39bc0938047051e03741f083ed07ce3bbc7798eed20d649b43bb528181d23bc408b80cd250237fc1f792d4a503045c0748ef125423bcc0818eed01ca39bc2428e8f024e011c14780dd005602ec94081b924da1ddc087906b097a4b3477752a1803a00540a283ed01054a060818eed0072045c0728e6f090a3a3c0938047051e1e243c586e724da0f447798145252d040e0748ef1022e0f9c0819296a33f0f8c0414f5981164a1a074c02b022e03a407584d1090a3a3c06180e51cde049c023828f01ba35ec6be919f0e6e) (q (ReplayFast.packedGroup 6 0x1af41b68cd8a6e712842de511780ea010401d806f24ea445a9b8c60708fa3b9a9b7c34321a14db623e840308694dae1f383b2a6d3153c78353678e2e06d2991c0df024a4c8a169c2d310b11ede3db87d89f7b0db47de536588d24532181c285020e0c0c1604f9d84ce3e729b1c3e907654c6698c810ea6c3099c30b8634a35b010401f858a9e1b46b4786535f86d64d529aec26b04de3bca1cbc72d072d4d6e2038436a337050c08444ab8bfe42ec12f8229233621ba08ec11d095603da82ec6c320b943461ac90d09d9b19dc146836725f605ac7ff8ecca6b31b0c254535784be29d29aac15d21c52156290851717c90e5e29383968b7b0cdc374835304fe1abc2de88550df54d1e24c8664872f4d1c1cb87230a2e325a9a9c6b50d3a0a1c254903ca6a30a2c344534f8942403a332c5cb0cca0c5a9a6c7310ea14d2e598835914e94d2634d91f4a68f0e5c39193470a4617c434783430df621bc40e8d7514b218548e55347872e1c8c3478517268d40f6143903ca68f42ec437881d1aea29d29a2c6710a194d0e11491cca68305bc97d533f85f646d212dc049008a096a99ec45f1ca14cee81190baa673188c413533783aa091299ac05100a6167a999c1f10f3b1e743bb533184be286a997c25f14e1419e8338472a65b072c0fe532b868e431a8dad0bb1fee46d2993d06f03714c9604380bb22e94c8e88a810ca643038407d520181c204b49004807900e1fa41d251b5868646d21cbc72d072d4c7e993927e872f1c8c39483970a4e32621cbd3230e464c84394826b072e4c9498f53298c2a18c2992ca8f264a4c9e30b85f525fa1f42992c35504561bbc18b86650c2e17d42988c2f07fe4be2991c723072e0cd498f500f8ad6403a990c729197d1ce63cf87389ba31bbc13f8ddf0d5e3742874c69d21d14c7e3948bae8afb17ec3c6870d0afa091c1cd809b08654c768a68246a63740ac42d457d8bf615f298cc0110eed4c5e2b5861b104d129e2538688a62b186c4205313876210ca988c60d22ed466e386824693bf0cd44ef91b2a1c3185c40e91caa01f1aac42c500583ce0be41774fcb81ce042272fc3e907592c9e72f8b269efb09ac1c44f1b882e18d2786d19507d60eb2773c403086d3a6e3038f7c872f1cb41cb4e618c02209a1cbc723072d397e25b84bb1e352c9e72f84b31cc124a630a9004906f15ac35681ef0f711f7677384b71c9d16067868ee307023a6a1cbc7dd0e5232fc2c09311196e20dc57d869d050e2a3c1148397060a0afc7c3836722f50e5e5478a0d1416431c64c869d050e2d2c4948cbd0ae61acc7e58b2702ba466c19690e10bb217842f490b523fa3e041cb900f078d4c463948cbf0fba32dc41b834715f520de2f7883721ed4c3e2e885df086120de41b87a925d22a3a983c3e9076116762ce832c9f3b185c31847dd8b023e7436387dd197d46b60ed802e8fbb09ac5068a0b218e05740df908f19323fbc25187dd15f6466c5068a0b030e062428a8c01013e04140838fd9005e0eac8d647dd8d2e0cfc3ee50d5a3ea4c1c1d6439187220eb27cec3471f391f765a582fb04f60e143ee90d50b4632f297fce53096e3be27cec3310b020d2c65f8afb1f3a2d2c97f8a8e9f3b0d9c7ce52ff8c2e17d413582fb070a1f7c97ec81d0c61160639185810e524bf287cc14502110f0e02983c3005d0a3e135833f051d1606391834b197e4bfc1a38cb715f643e45a58581151d20262f791d1101243da2c0c1d704d617bc349861725d21e943d487ef10a605742c0863525f60e6c1d0845f0bb217a42188c00a61b09ac12f8a8ca6174c2c1bb83791d294c2e773837b1d3d4bfe97f930986961b1a983c3eb23e94bfe97f872325fb3ff497e432b82ba0caa982c5f5048d4c0e25b83791c814c060ae92faa5ff1c8c1a88f9d25fb2d2c87cc359151d3e763918a0d141615c435b869b21f21bdc1a3815d25f61764117823123ea0e4c01786df1f3947d62c591f503b94bee1468367065d4be68e592f7908221223dec2d704ae3e943de52f59d9208fc70652f3a5e60d5c1a98b22a5e72dec1ad8afe925318741338928a5e317dc346857e9aeb185c6ba492983de24a476952efa336077a920c6ef24814bb619985ef25c61d0c8d952eb8c260cfc135903ea5d30cfc12f92e78452424a972c337045a20f48119020a5c7075c11591cca5c30cdc37d886709320d5c35490210b92411a95fc8670b924afa96fc3e5078d4b7631082671ece3fea8e3c2610452471c12350b98f5221c2823d0b91f85123e2479046a36709f419c91b2a5b700443c18152a34716d48d150e18dee4382882c6f722093d463758f50a59b17c4966400387ae000a275c13509d5457e098915ea51b0f4c94645838252160a15bc143056d3e5e0968f9689531bdc254509d80a642727d5c6a91f554b1e19992c6a4df02cc9374e518be239426bac5f11ae9410e19a9042a557038c955527d817249f294cc0bb253146ee09381b88cbf187c8dd45c58b8a197a2dfc2130b7d4b4e13f92d2a59f18ac96751ef8c2647ba002c12b000945ce1f391728277013c09d424b825e092a7acc0b91eb14a1e05c9286a0d704ac835514d816645328a8c3eb22a14a9609f92a4a51f0f949475281843e4a02214c3ef085111461f28450a2ef0d348bb516b843e45aa945c5552515481610c9204a523) (ReplayFast.packedGroup 6 0x247a99ac6dd0d32382c034806d09fe247c29c89230a2a3d0c48c4e0b9c16149c4914e0b8aae382a35cc62b0d724cd2705c91f0a2e145449890691231381e2ff94109bfb37f47058e0705ba085c7d05029845240a2a26c6a906b63532a25c25f207d51264b8896f005d511e7f280aa970b14e45c2542d8d2250b28cfc38106f63c8a7ddc2d103e53a2e029919e8f7f188c13f83530d5e07bc7d98839107e3d7c3a087bf1d163eec7da543186ae46ca3a1d27f0e864ba23dcc27b0d2e0bec3dc50f58c3a50c23d6c33d0b9308ac1b186211285171e35385c68b271eb47db8592863f12942e390f5063e21dc2e48fc2a88b0f841e554438cba1bea7d9c6ab1f654d4634e86f50bc6103c9a8544189421a9c334543fa3663d8488b53a38ad24e8aa1ec3551df550ee04f8438a68f1294377900f062a4c527f0c6ef0df621bc433934728193e9e2b485f71fc220f218ecfa7063950e6437878d109d4506115833d06ae250e4a194390cba4502a1ccfc30cae250aa1bc33d25a550d62f886faa86718149d6543186be3a2c0f78dd904ad50be10f81de85230a44117832ea85b0bec7fb542b847633127d9c61b1f6543261ac90c8a853024401744a78dea129a9e7c22b0cc30cd418b465b8cce198432d8337257f0d5c95d93cf257e1beaa13c69d007e00f4161542582ba40f2792d02327c5399673284bb1e49402e085900aa8470f941e454198ad250629d5c6ef275550860e68232a83f17a4218541d81964e02a0dc33706ae411a132c2651f3d50662fd886aa82f184c3108a5ea82b0d6c41554138c420d747fd47b18f623feaa08c2291085503e3539396a2573fec38785c9225550361169338a817122c2b3540982be32b288ac0df024a4452a03d02f10fe3fe2a01c6131ff51d5e1308756a80317bc19b883d10de20747ce52dd84de0d0c77a4ff79fee42ea418c8312749494e32485ea9cfb187c3854ba790de20746ba4ba587c60f2a5cbc4411cf92dd61f7925296cf3f244944b5996ea2e9c5b38b97174a4b545ac4ba5974a501a5d4c729215d2e965b38527172d2e0e30292dc925309ac4944b6796ce146c5ba4b6796b22d9ca018ba528022e0c7a493b9175247745d35403974e2d6430692dd8d3250225b3cb6716b12e361ae92dc96cf21245d3860d16ea143c5c6815f0a7a32b429d8ba90ce22d9c37f861f0e4e2e94234938e974f2e9ca018b750a4e145c5c65401a80214b45cb5401a80214e45c654098e4e1bfaa03c5151719500ea018b96a80b0bec86454038a3a2dd2a00c50f16e946163ba879b23094ffe04280a8a7fb1a6437f53fb9e16396c25c8f00a7f30dec78c50cb8262038486553f7880611f42185377a6ee19ca9f8c0110f0605429f3c81d0fa14ea630393f0a6774cec6ef53158dda4c5274dc6f51d35445e35393d8846b08d488b50e58d2643929b6c6a5275143de303936c9d9b179476648738d2621ca427c5fb21ed19ce1a58165065a19cc9f3884e9bc717ec87b81d71bc5295e5348a870776295a3d7c22d0f5e3a2a9fac3ed09294fce24584370866101496453f1891619529f7c45f086d4fb61a686a0a7d718248d653e98e860c5a9f3c5d70e0d453e045914ea227049406f9112a7cb3d7c9f1c22d062d24a62f9892895a72f549888ad2a1eb3d7c7ee90f4a7c318a422e53df88d218d29eec46d0be618d28ebd1d7086120560958814a1eb43d428346a18d421c0a98cc12b26314f6e2fd8aea984f06ac0c347d39f861afc30f8c268b8f40bc43f87d3104612947e185c70a0d432e86580fea7af08ac9eb53d98c3e3f0a970c27f06c24b829ebc6131f554f5607390f8a7a715ac8b88ed2a7a30ed42234fd9813e102421b43ab8c163f641d5802e9e1b04e409043ab875610c2351c6030d463c329e7d2bb208d4f2e00e93ca83c3042403e81e0a59b184c96651178c0e445a9e6cf63153d445e020803b26da445a9e5c06902114f261108f8ca78f184c30f8c1aa78b013c02681b4a78708ac7d553c18946128463253bf827a04829dec3ef09294eae11693aaa77708ac19e93a520460c5a195c34b06553986377822b07ea39829dcc6131f9d4ede7c382f2a76b17bc13090f7276720ec849483583ae43dc41a82a8a763183438350d5805600a486a514386c618841169142a38b1bac2b5861923894ebe24c882ea75b1a841a68700a757188c1fa8840a6730ffc99c53a98c32164a4dec33d045617fc4de53a7a3ee07f29d2c33d22354e8e2f7882695772aec5575239816e48e29d0c0b503713d5e1ab8f5695772b942328abaa73f410c3d04831a04620c29b7c60126dd4e769858f169e1b46b4786539b9ebe199442150d98452097c86c4f119e921e82779cef307063c42162c03f007a0b129b7c61f07ea45127fbcff726dd4e6624c91b2a72f0d748884f518c323d429cac62114d94e4e135825f14f544be19a912e8cd31bac33452e1a5764b829c8c34b1ff94e3e2fa8fc094a3188452851cf867e2172334c5c50cd221648178879239d17162e585c4a7074e0c5ce835d14754e3617c885c94a3187c528538b86860cfc57353899e5e3c9c25c8e66a70f17fc1a190468e6b057439a538582b203da9c1c35706aa29fa9c0c21504d94c562b583ff26294dfe2598f26a6fb18349bc537b89120ec29bcc34b0e094dde0b28f44a6eb0db435e871899b3))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec36f86e31f26468c5354b299af61b7c371819916762c8c7c991a3165131de6bd86df0dc615cc0cc8577044a07fc1b78d571ae607bc62e8f9318ee468e2728de09f271b7c37181a124420fbc0d892369aaf06642f28573284a355a6bdcd7b23461b7c0cc85e51f2648c68c88dc4a34735ec36f81990bca28bc7c98a4106a637126bdc5750ae24b2436f86e30ae606642bb822503fe19dc337830f00fe41e40a381431aae488491b8d73234635ec913cccb14c5468e37186df0aea15c49648199209b332c5914d7b8ae607bc62e8c7706b213946e14d5795d2329453f8edb16750bc642793af236506660cc82f10cde1c9c2e986fe9a5b33442118dca847334e411c8d3e860f1cec41e41999aae2834183819905e2176c2e986df1a5a03449134d57860e00ec7668d5703320c141a74d5783320c1c17885b50dbe35ec0688d569af70664183803b05e2176c2e986550686034c6bd9465204d3eb66678dad084236d2686c5e30ba610d46ee8cd71b9e3eb4665d2311a190c1e0cc830724c20c146654d5783320c1417886770bb6178c34185d30ae61b8c6968651009e013402988ef140222f449a845d09c249fc4bb89ab26361f42665c34f1aae0d0c36f8dbc860f0664665830724c241346c986df033141362f185d301b210dc36f81b70dc6159c91a8cab17de1484628430783320bc41848307117622f4a29430783320c2418382f10ae241342da904aa09b066418282f10ba6343c4778d2c9f5b10845e54d2d86121b7c8d14ccb8bca3eb42f28ccb02ea4bea665c1990dbe352a65bcd2b1a5a0e0c69441998ae251740cc9381220a1a1433782f124be51c41618ccb01360cc4826941d196e343c547541d9ec61a4443784ab0f1a213c542504d95de2bec50f868d0955332ea2e86850cde0bc492f8199270251c41619105069e332ca0e8d3906f20d9c8265471a20a00f40c18325241e178c2e98ccb283a332432684371b16108c600942b90aa2f2aa0ec383285634d29c0c19905e24e04a0e864f1a955076a38837f0c9e368a9c0d14728ba497c33b86850cde4e041a79427058605e40828183213250740d682eea703179497d925f0cee1a14190816305de01bc9c054718c9e36f26abc5711aae2bea0ccc2f10ae615dc0cc85b703f9066633b8685033151be21b8752a8db035c8d14ccb9aee354c11d8ccaa877083c1088d509aaf2ebca1d8d56a8d719dc337864d0dc906660cc82eea8d30d0c25544d38ae615d426983caa41b15cc2bb920ca8cf058c197546584be22f27f3cfe71079518e85d90b925d1516e0b1832ca28f15cc2bb920d228d06660cc82f29aaf0ce46ab543b83ae32da933c5e30ba650ea192c5770aea499a178c5710ae60bc482f86e30dbe0c141f58de11b9e15c42b984b30649474e2e9866f0dfd3ede67e84b91b0533e62e9866f03021c1a178c6770d0a19bc1788cf89b2735746c9823b19ad20d610c8fde85e315cc2b886770d0a0bc42dc821920c10bc633b86850ae615dc040921505e206b48e942f18102485408f83e507de4d642b9945b0e52174c3378707106a214c3f0884d1f6e0cc436e85db0bc61174a31930d05e1518e6378ca510b6307aa30c5710ae601ec03c85b885e319dc3428d8f0a9a34e41c4835103360bc241ac571106a15d4a3192c928c1518e2b8857323a232c2a30c5e30ba615cc2f7946528c210c422f9462a8cb17bc8e88ca508da518e1358638a8c347445fe545b8e5e508c2b98571106a0e5c62b8c5d0d1a516630891dea8470e5c63153e98ae615d4a1153598ae615c4111887500f609da933c169202d44169338d3f1a760df469c4d1384d6364a546c5710aee4b6241ac835175a2a3457c8d1326b244142e9866f28c20d2438351058cee15c42b9866f043e44129accd13151a2be441a8bad0d0a19bc1a382be9a27516c546c571196a343c54648358cee1a143379459106a33e69ac86e505de0bcc1f88199245520d641a94590592518414a83350ae232d42f186830aee078c0eb8d531aae1ca49f48ca91a6a05fc0ba8cf90a1a325c28780f10336344a9f4c22b04fa0e0c1bc93e9212520d657c883528b21a14337945d0586518c1f886dd02fe48aaa31caf9106a0d3433b94590cde1b94a30c72f28bf0e5c630545d8ae215dca174835a8b220d2a2dc30515f151662b88cb5060a4ed657c93a78e862a329b6c6e507e221d2932c0ed24c94d6633b85710ae619bc10c91058dca42461f885b8906b15c465a8577285e17ec8748af90d2a0a6413e833901f220d2826cd9d1b020e0c6a05049872e1cba801c3ed09353d3e11493b48db7035482643c387da41220b5d0191fa64db208ed3910239059e1ae82671df504760b3832906ce400c08f828d2122085c3618fff0a720574148832f02d617642f49359046219c436d84e10a5a3d3c1e1811d030651620b3c3290d860a341b38fff2006047c7f78fad220a059c33886db09c10c965688c5d18c2202462b416b852207f20b3c16702d60ca484883672006085c192822f07864e9a194c15d06513cf62a7854d1e790ca601d804106ce0a3429c8329065e17642f4852d0696516621c8752a8af097c13588b2a8ab0acc18754538b6a16dc041545183de224a8ead1d516b1513e036806909fd404e3148053009a100c809533587ea197a705d3351262382ca08c9250a3a) (ReplayFast.packedGroup 6 0x1246b583c901023f7a1e4c0350582372c2698c771b3e04bc7cf804519d6012c6e485730aea116c1e444d387a20f741ea84d31b990b0663b8d9f025e03e4342866f058234cc0708b45052a0b0c07d8a8d0eca360c8368b4b19d615c491c8f871ad52d2e63b80f90d0a19bc5a282c3151a360c6cf838306ee350c0ce8dc0968b31dc6cf8b4b168a350a5a5cb4b2466356c6c18da91b8b08ec6684da99b0631dc6cf818106fa36b26d2c29d03c6356a160d07f19a20b046ad8da91b490b062b8857703c631dc34280f90cde0b046d4cdc51b5141fe6e281731a85371663b8d9f168b0e0c6e78b451b0536a60ba8d4285bb0b746c94d518ae215dc11d8d50952f038454b4da5847e36b26d1cdcb017202fc6758b0519a1367625e855509fd359e05993fe9acb350c0cb8cea9ac3030c0dc4d51a27a356a658cd5b151a360a63bc6df1b9d2d2e6cd8dce89a7134c6e44b4981be428a5a2c65304dd2c162f185d3086244ca54bc12d01f528866c98afb1b3e0e0c6c1430786b62882101c5730aee09541018d6a84cb02d40608ce483330664132835904ca0d4463b4199833228bc0cc8913122a09941a885e50d0a519c8c842658ba619bc54b86ff033215c41838b4116962c146588a970d1a09949078573168a245433b866f0dca05246b2945916912c1654b8199060e244c48a85d30cde0cc43808b05169532c654b8dbd152e06642b8830716822a346e28d5d1ac20dba54bc1990ae20c1c5a08d51169632c4198883d10de1e3497881d50d1a15cc5a2891504ca1a143378d9b28b2213c5a48a97058605fca384d51996206641838571168215dca178d9b1b3a359c6a84d9d860e066413587271691366e32793589963066418389150ae22d0413286850aee19bca1782bf152e32c46d24d6783ae0d3454b4d61868e3582582c33713562c126b2c5db0ba651b432a4d6183ae2a5a6afc6770ae215cc337936c95f715cc2bb821503fd2bd6a1388ea93ff50e441e4097807a15dc2ba809701ce00ba183c30713fe2bd41a38571150a09942bb81e315f6287a57ac30715ea2a3c2b88a850d1a4cec5204af593fe0d3418382650ae215dc0f18af51aa6357c0eb8a849abf2bd41328d5f0e4e368a6afc26515f209ac9ac8d7695eb27fc2b98d5f05f62bd26afc5d30cde1bfc17d834b1abd34de2b98577040527fe4ff8da91a6e06641b74d5f954e377c39387d115f220748e84d3793fe09946cd8d371abe0bec47589aa9abf1a142f2832d1b3634dca1381629a6f013c02890be93ff09942b889ff1a6e0074034900111de042414c4d3793fe32c619f88eb066a26ac55349ff860e22f434283070bca27fc1968cb1066e2902658c66f0ba61c1c1838a8e93ff19bc2e989ff0e0e2a3a4ffc2650d0a509c19b816314810c1e0cc85730aee080c183836f1ace41fc4ff83351b5127fe2b985770332080c183836f1ace07bc1328d9d05f62bd44ff834d197927fe2b981990aee080c183836f1ace15c40f78cb125ca41fa183cd5f13fe2a3418381ef0ae615c465886850bca0cb4132834715ea2bee17d81d71aa50c1e34285e513fe0cb41988d5f04ba15cc2bb8199040609942b88d6105f60d2c1a38af515de2bec114861d04ae0c1c3d549ff8ae615dc0cc820304ca27fc6b08d670642064c6b2837f1a6d27fe0cc85731a1a07bc4ff81629abf357c2b981ef04ca179412f8d7705f6509457a4d5f8ae615dc0cc82031ace357c2b985770332080c1328d610706068469b50bf9a3a0b446b2507f96b207bc520504d80fe02041874fcda0fe31427dbc4b30976342a7c9c14328a9364e2b9857723f5344e80b87529a1b245450081ef1179332e11090be965348bc67b4265833215c42b982250dc61b7c59482652416417ca3083ef061e332c15a8d0d0d0a19bc7b585669a1b09dc6c94ccb999608940cc8265241615c42bb868503be3dc2665c22503320994905830f0ae215cc82f83ef2432518480686df0dc60acc66592d71a19332e13282252416066418782b30dbe344c6654d7b9f6e363a665c26524325184112920b201a1b8c36f8ccb18c1355e9218d2a93571794342945a84cb1b7c37182651aae35ec33b85db0bc61a0c2b9804f009a014c500845d09c225dc80d89aa9af71b7c2b981990aee08940ff8d731af63e4c36f86e30ae215d496492269f271b7c11281990bca1a142e9866f028651543808fcd145e2a3c193834314820d4c6d44d7b8dbe08940cc85e50d0a35ec03b8f9328aa3f3419392309f9b179434291eb06dd3e4e37186df0ae606642b885752592332c7c94d7b8ae606642da82251f1a35ec7c9cc5d03de2c8a6bdc6df0dc615c42ba92c9199509962da8b290a921b7c3718573033215dc11281ff0bb615c42e985750caa4ea48418491075e4fa46bd8f8d04ca3e4c7e681ef20993f362b885750b6a1b7c59485db27520ebc11285d30caa12442b981990aee07fc371908327d235ec7c68ccb18b93e4e2b885750b6a1b7c59485db27520ebc11285d30caa12442b981990aee07fc371908327d235ec7c6922684cb492c6b88d5f1ad635b467d83db009604c425c8a6309e6098c132881a9af706642b9804f122a280445e923703de26ac6b88d15097e35b26abc5710ae60fbc9224c778332179434285770aea22ec51788bd06a629047e6832e96532ca463b8a6314fe)) (q (ReplayFast.packedGroup 6 0x2c1407c817d030615c42bb8d39016e337c658810503c608e469a4b058a5200ec07c8b0502e62d2c69c80b719be013443a4b4b81f22d2c6644b058a5203e4341868501ee32c45828cdf017202dc6b58d46960b1a0c34280f7160a14a402c814919f2336c05b8cf10ac60fb427f84bd079e03746958cfd01c612ec8ac4cdb8d0a17940c0832d01ba052465885710aee336c25d8ce125b23394927856307da13fc25e915a99c3037465884bb030233a467c86850cde3dac670829f15360cf45674b058a522c145a58ced19de33e41e78cf18d06178c28680dd0736174c21881bf0ea533be07c805901ba352467b8cdf0972037c05c80fd1a8e1d9466182c10ee241ac6a24ced81f205cc664ccdf01720f3c6a34b4b8a5200ec3418685009a2d2c6584b0581f22c1469c8d4919ee02dc06280df19be351c6a18d45097e33ba582c5290bc61a0c342817319f2143407b8cb1160a33b467884bf199133b625e80b9016e362c6c782c1097e361a582c05d1aa2332405c80b71b16330c5824cc999ca33b4664924e9aa31a0c02e8677076a138458280b719b6037c6778cf0996300ec2bb8575196133be02e80dd0972457a582c0dd0736363c67e8d7b01be420461c8513186114a658280bd0a5233bc66182c11aa2361c68b8d8f097e03741cd85e30ba610e46b24d5b897203c26a8c3cf19dd330e33b868319861382294c52919df2c1405f80b319de03e40cf8d468a532c1405e80b30a520f3c0cf8ce48a530fb42948b05017a02cc07c80b119be34e422b849b0ca6352a294cb050a52155405f80f91a8e15946ee4529960a02fc07c86770d06356c27085290f9235426adcb051ada356a6c1c5e30ba610e26b6c0bd01f215746b5c3cf1a71356e6ad8b05017e03741cd85e30ba610d46918dd31bb612fc6ed80dd1acb10942598bbc9ab72c1405f80f9058235460df8d4699930b04661c3e1246d2c166648cd301722c146614cc9960a330c05b83cf19912c1607c819f198903e607c8b05079e4932640c3ed234d2c166a88c8101ba0e6c5824d51879e03e26a1c4530f910c7e354827f063d1f262b985750f910f3e1f783ce9a6702c422b80ae9a0f0e341de4265a666043207cc0c104ca341c699804d0076023c7e880f90366360207cd26901f2060c67e40f982161a0c34280f9270934ce0d78d169a5b193424d4d2187aa3e7a578caf124a90f265f483c91a41347e2b885731a3d3496112900c9a3f51ac2dc44d3809e134a06ec0dd0ae215d49644d07818202ec6644cff826a049c6924be9809601246b6480997d62abc5f3880917d133ae0998da099a34c9c9354c818186496a40ac0e3102931de14a8fa2969721d407b4b45844a3e32510c2b9246521d60ac8cfe879f15c42b9865110e90f261708d9282b717dc3468f9a81db013c0768dc481bb056c06e85571b9d07fe087877b101613c206ec15b01ba156c6e740dd9b9a07fc6a1813502b6152406e8d071b96030c1e48d33012e05dc6758cd11a5a48f407a43c983fe350c6e580c302b6373409a85490ae615d40dc878520da14b429883cf1b923d6467581af1a3e12fc95541ff837e056e06e8d0703fe039409c815b168a2d2c01e8325144107fe0ad8b45169619dc2f186830ba619bc68f84e103fe0f24383875308623e0491b43c9968a373406e8d0702b62d2c0ff83c91a86153425e8179030634cc66880bb25552d2e33b8683009e014c2704b458dba373a1e4c5e30ba619bc1e44a21807a174c7e8810924ce45dc3a942039902328c62d850f192507fe06e8d07007a0c920adc0dd1a0e00f42f185e502b6013c072819b034e06c40d78fd11a86370404c818306ea36b20adc0dd1a0e15cc2bb85751a3e056c6998a2100fe01f40a18141028a0f2c6cf92151a8637346e481ff097e35ac168854d1649056e06e8d07007a19dc34280e7012e056c0d58fd119d637040288fff1ad6080c16a888e94432d1406e8d070bc6174c3378a21079305f40bf8439079128865a280dd1a0e178c2e9866f1a8628840c18dad0e0e2d2c63b92ca9963013486f4c778ae644dc6e48cb1255612fc63b4cb18a9a31de1bf8dcd1b9e1b846cf4b4b81ba341c01e80c3018202d46e58d8319d601348b24a219a86049c071814f19a2062404380bb1442043493d877320c61dfc04e851102a528861648b4b1b3e0b445108d6a969703746838d511b060884a2a4b4582be405a269c0e51fa10f263838752812f013404b42c18ae615d4a2240dd81ba31dc6cf8211041e32c206ec2c118ee367c09780dd1a3e037c26980fb1b460f22269cc771b3e15c42bb82951b490f2606f80471b9631dc6cf812f006a15cc2ba87650ed61dc47cf83d107aa37241e584bd02220b241688d371ad503761608dcb18ee367c0978035009e134c1e4876b168a2d2c67580450e8a418c6d48d5b053a092c07d8d3301ba35946e2c5770aea00eca144da98582372c5a2803509a631dc6cf812f169633ac022874520c60f243b5804f0aee15d401f9233052a03ec06e80e1005e34cc0488d6599a234b407a4b4b87921dac0278c771b3e04bc2b885771696356c01f92651a66038407d829503c52d2e1e4876b1696360c0278c771b3e092c6999265007637125a5cc771b3e2a346ad824b034634ca5a2c0b9018635921e4c2c11b460b046e584d318ee367c09780351f3e) (q (ReplayFast.packedGroup 6 0x17bc7ce48e180620b14310904280630b1444d81670c4200c46918dc711e23f5c7f448c18d32241a018c2c51136099c0b3869900de01cc018827511820cc419f93b111c2241e394870291c32314037803b007e01d446a849d08da380c11f8ec09183226c2fa82c50452099c0378073006209d40b386210dd600ec01f804111823aec6ff8eed1af223840eb92f907e61064462860d087123860b3806f00e600c413a82c51136099c460835d1dd62d2c11a8cf111b24bac1b38cee9183059c11a88e111820d2c67848e19aca059a460c89b058a0d7497487a11e92500a44dc03102ce2d2c16289e1113624ac6918d0f11c1226e0b38b4b00622784162889b0e86238244dc031058a18846e3890b04b70cd49e1416782ce00c4037803f00e6226c13a825b1d85226e11a80311406099c1624167846a00c450182c504ce096c11a8167113623920b3c06f00e600c413a82c5046a280c0b387091b8e22fc1b7489b84b608d40188a03058a1884375806f0076010403982290bea075c13889e51e0238146c8869b1066368c42589570832210a419d1ad0bda18c212dc2350062280c162806f00e609d4133825b131e010401e8e550dba12cc72c425b846a00c450182c504ce01bc0398275046a263c36e84b704b50e7e84381b884b7010425d8efe848309f48a14101858a08a431088c5122e424c1b190250f4100c611a82c510660d74114862104be226c9cb887b1f4a095c460825b20521d6c01e803b006200fc020868b0e4e0cc47618e5b1e0238146c8885d041e09040598085025e3d4c20c809d0eaa1da43c986e702020e7c93b48c191ca16946e389f903de243a44dc6a50d5220cc2d288dd1b8e241a419c2c504be08d441986a511362d2c3ad803f0e4e169476181d713b9226e2d289f890670b1419f835d0c5e08d49cb887b10ee1c347af92e9106633c46b686a386961a2e302869911350b1611a88b70d160b14351889f8c0a1a7444dc7270e011a8e11a88b7069a1a2a162c68b113608d445b88b30c260b141a4889127861a8a162c68b1166184c44d869d007a00fc1628c59111a4f0c448489b8d3a00f401f833118b20cd4448468b91120cfc34588b3046a22dc5a588a90082227c44d87271e4e0e847a38894913f08d445b834b111208d445b8b4b1152075c2fd88912862218e24c88628d17226c3178889046a22dc5a588a900de00f401f804100e609d40eb832984d63afc25d8e46846b0ca434582350c2600ec020933d08651f2e19d85c88d171a2c347868d1b46260a194c8c106ba1f2c11a8329113e0a1c842942706620be449c868f1b4a23ea49cd1b50469227e49c8329046a227c3488521127a23ea49cc329046a24e447a868f127b0d0c96643298f9608d46e38979118a262443b8fc50d4e0ca449e4989846a1cec8bf49799b8e08d44bc88770e7614848bf88ca92f308d47e286a7131214844bc498986521f2e3e588c1912a228e290889a913f148446547cb846a17c43d687ca8d47371c4464235913e16ac11a889b0d4608d44c48983068608a431088a3046a1bac41e8fa710de1e34255841918e6232a351c8a3082608d4460806580ca005400980190d4526f66e388f093131a4446548a3846a26244514943867a250a4c4c69d1272368c460c9830d1a226c1a1825f06ba26f47f3891d05f20a1ca1348a38bfe08d444d88cb0c4208a4348834504be0d744a1903f208e247447d86a7065225e244fc989046b228c11a868f113e22341ae86210b56169448289070bee1a940ad941b06823d6c478489f913e371c4d2886f10ce1c3424c9053118222448d988889183414c31088c1045a0cdc81248c18b56249c97488c0913f00ec02089a510ce3d24a09889f112e43dc2908894913f429c194889e934b1a3c85d48a3846a22cc48588a310ce3d2424c93970d4e26946e388e11b3e0ca44954d9f86c643ca451c2351216371c7b188e0846b08d4459862106ca1aa43479386846b08d434785a5115e1864354835b270d08d6451868f1fd221dc39d85211b9216ac11a8d9f118908d620382349b3f1a7401e803f1296367c41e8917066231626e4cfe910f21eec31083650d5237242fb8dc51b9707bca264dc98d1e0d048234dc58b5616944ee48a38d521a3c1ad8517114618849c3495393c233744a94dc18c0e07ea6d6c2f91fcd36a639394329b4b0d6c1358f4b1fe9368e01f80410c16162a6cfc6a9066e4b826c9c29710b1362e30986309b0f3c042108e049af7184c8e54d6d93ca16ac5014d6b8c26472c7e48ff49acb0d2c4604d51808e3ec2695cd2b0871350e2b490749a83108407a4d3f869e063269ac68f26e534ae201849a9a470d248424af591d60a1457a4d1787763ea2678c927169624ba677c9051696243a676c56910821e848494ce582ea4ec43974cdd8c163372670c84f06724eca66ec69b2359336e361869d050a129a664c3a118e52d2e34f93ea960b0d3416247d58faa46ca162c69d050a0b12554c0f50882419a294c033008a48fa11cc6ad27a5078e07c86830d0a14a40f18d1102fa05cc07b8cb119ba078c05c80b71a460f3c68b41e38a5203e406e839b0bc61a0c2f286850ba619bc582817d02ee060c69487070a1a34fc19681e31a8e10c405c841d19be32c4082823916ba0c4c0d98d40847334fc1a08aad0a2e2aa20f1c3cf0a52) (ReplayFast.packedGroup 6 0x3c4a2e1c73b1ebe09f48d585c3062d228e35392be913f1a647e3489b8d321c1a44bc8970a26415244bc97f0a3a270244ac5ab13dd2246033801b014522362e885d708b922264ec88638a3a266a419c4bb01be04948c148198c1245da3adc9d91386143c4cd42c38d3a0b0a367c1350a9a06e2324c4e3201516e630f84a507fe13042a584468b1f004c5ba43bd816a3342005c7610fe602ac00583bc8a57083412685848a4b0e341e983a68957085c0a182ab061d10d61c684bb25350ce60a4855909fe1b3c8d884c7056d09c6361811f09c1096e2c78819088d07ee05d92ac815f17d49a1407598ae1d0c53140738d2a0ce41158ce11bc60ddc178407180de3ab41bb8ea080df0e0c9fc406587b60e8a020c12b021d00fe236846516c900f60098223010500ee0099164806305fc0bc81b4802f004c027908a802b009c2048fd9243a10e2009c03d00261a7401f8041002e224401d888d002a22a48ca860328ae22cc6ef85a30fa222bc40e86111065005601e8017112200ec44680150d1a4cea00bc03d0026005c1aa83591379005e032875b04be00541a1803d002601bc493868d1fce0be4a13828511e2005c495861723bd005e039801700260be4a1382851f4200c43d3872103624284768406f80ca08a412f80150686004c0378071107a27846e3890505ca3712038c01310ce21c424c87e1062e0e1413c82f9284d01be1148015068617fc009806f236a1bec17c8867284e126413c831680df019400a868f0d1a260a032c06f06aa0192037c03f0082004c34e91950c06368c114825f002a0d0c2ff803d0dd224ac48b86171066477c42586590f4647247034065807e010400991950c06097c00a83430bfe0194037933b0df6242c43882850fc2488ca13406f807e010400991950c0619749f187d11b8e168c815890b1da627ca032c0130d3a097c00a834300e100c601e801500261a7401888bb12660cdc1aa806f0826097c05789eb00ca281c038c6171066477c425865d27c901be01888bb00261a74038806f00e601d44ad8da32096097c057c031117600f44998355002a0cdc0098295015e36b457a40af802a00f4018893311764b94489403d917e004a00cce131c960954729401580261a7401e803f1d7200544978335015e0054497803b121e22dc17289f90b46169400c8a02815f005412f88b68077371c0094019802a22dc133862f00de01cc13a80150026371c0188a0b0d6218bc00b807300ea16e431590b5002a00c45058545002a00c4505862f00de00f400c804100ea25cc1e3898f0a56126c4e884691dfa395c78484b90dba3c1a009c1fb0026096c01d80af1a1e254a057c03b0026096c00a841912ae343c66e89e4807707ec255825b002a22dc45988970d2218548ef4013807612ac009889703f625bc30b801512e617f412d803122fe099c437881d0c6a11b44b3839712bd00ee0fd806f0076010403980af04e209d46c342718956004c0fd896f04ce225a057c4ab002607ec4b7889704ce01bc0fd807304ea12ac0fd806f00ea104c24b8f088027004c0fd88b30c2a096c00a88b70d221194728401380de07ec039827100ea12ac209849704b6010421a8013015e097c2128efc886b10d40fd801508ca118c50189cb0a4a14644db40af807a00ec00b803f1be237e4701829d04a2093c6fe401380de07ec03a84ab0826125c00980af0076010471884251bd114be13092e68957151421ac03103f6281c00a8a0b1176096c20ccba722fd096e00a88e504b6235428e88ca84b700c429988ea83f7005412d88e50dd2222401888eb008216ac39085a511b207ec46e868d0c0e192430e88c50452097c1a184ab1f4e1064780425b802a00c42d5825b141622dc4f287a70d2a1d0c97481d7067e24bc3d283690f660a94487425b8b5600c4038806f00e601d421a88bb04b6412a21ac5ab086a260c28b853d135d10d621a88a30f4e0d04348874325d2075c290891d0f4a0da43d982a511f510d600a872103f6181c3d386910b5622544a583410e864ba40eb89170f4a0da43d982a5002a00c448988f50e42370220bd1b303ae218a12dc69128c500560378073002a105c13a4015882e515c12d8015007600fc20dcef51c0a08fc7614417802a1a2a12dc71b04b500561a6801485cb08b487a401584b61c6c5a5807300ea00541b68cd9206e16e2162c69521cd005612d871b0d621a640398071061e1b9400a80750a8613fa12dc031002a275c5a589eb117601bc03a875b04be0b1412d81d711d64c44582889f210a256c24e836f2322281c2368ef6858b00c45a589eb11760d341a588eb0e8624ca12dc0311176097c3ad803f1d760cd419f89331a4623aa00ac729002a08d630293fc82cf07bc7d940158062005445d8a070c2e08d496a895b0bf2059c394869900de00ec02080730e060cc4138822904c238046c2841b19da4fb4475401580e62d2c03a86990e52149435885b90a5e005400b801900ea18ac81b852b09620f1c7b990b505ca167a11acb4b006201cc038806f00ea14cc82541678062256c1d08996806308d46e38030820340bc43f940280630b14018822d0622226c1338167169618842fa8335208646fc3d0884907e64c149b0841708be096c080894a84b700ec020860d086908d601882c51136188411a88e11092241c12d8cee920f)))) (q (q (ReplayFast.packedGroup 6 0x386c0598df29c9f3d347274e6d9cda0de47384f4d86f2394a7a2c133024e38f279cc04d018e020a78fc0b51c6d3c6e89391231c4d390672b854f1c81379e2a69368890b0f9c2424639817602d46f34637859e4c8a2ddc6390b7618da77ec54f1e113bbe7748e9706f23bea242c0d3090934ae695849c8bab17542f384369d430974208838106fa3a8276acf1f07063ad270ec0b71c390f7e02983df01053b4e09e82e10241379605b80bd1bc93b3606f8110890b4a542424ebf86fa3a9275dc0d309393ae630393f69d5f00e48584e8b82924ad21d4c3d9075139662208f590ec6242a72ac0bf0e6e1b9c83687552546118c04e4e4b8d3a0abc3444e479daa08247744e1185be4efa533c42d0145003e01691f48013094416a8008800f3d9425c8007001e299a707ce11084610747074e119e7210947084e4583421c62718ce2908823c126fdc71b0d321ac40d087190ba21bfa49ec20f04223b0a20dc41b1bf624f2709cefb23163cda703c6ef045a185c97b93609c0316945ac48618c36218219ec33d045617fca2183169bff051c06b858e928708ac4a14dfd8a2203d26fcc5ff0f5937c686b8fe8878701341e14ded839a07720ffc0e307ba07fa6f4c5e30bb611726f1c4411eb21d8c1df4dcf81a60f9c95c4d2d87de34b2403c3d9100e11ca24bc0d90ca20fbc24b48a38b123e1a2c5c14909fd130e13e83330d22228a1c3d03b070e049c09a84c2839f15c42c593490052073c898483b83ae424c41d90e49b9b0eec42b880d1f51372675784251bed371e1ee84f29b8b032c0414dc19b8237c40618dec9b8302fc05d8e449b5b16248e14da5809e01441764b4d80a208640414aef8d261a5c57747b58f6a0b1201fc03f21fe2e6201fc03f16aa11a45a6407595a201d45bd42d78d520b5a6d1c5fb200d367e1a588c08b3b1a7414383490b39361e306889e9b0b491c0da4d6d8d324ec26b2c28903bd1ee625187b89a8708b41b1831a9a4709f4199831693d710344f54d2186d21e9a68fc6990e363d32683c077061d33c61428305058501ce13e807299df075417c82be99db17cc236863899c3184c115826b06ae0cd482189db228a212478d4cdd8d2e09f4a204cd180fe433a63ac21f044a0b0a62cc88d0ca92e9e3008fc096eb09f46a14b4b87260ec2582c0a9057e0a247d04005808e00141eb8f8a95eb04ac1eb84bf09e107fe09581fe8b870cec2e14a67a56210848c74a6581c6054a132c6a70d4a0474132939118e9099635286a7023a099432b90bb10ce3d248788a6484cb1a9c352811d06ba2992054c285057d002610491850ebe02a4003800904c929560a292b494170b3c0894a0781664c9c6b349f786c64442409c21b057d16e64f8881310020eec2dc49f190fa1c3c43e8ffb10fa500c28989f70c3e188435389f093fb0f84229909693ef2e0c43e86bf0b4a2a1c43e90f093e329542a08a6693b708ac309826b273e4c124d9c3551365271e32e943493670cdc7f0421384264cb24c2c1070585253e04980a28b3316647b44939880647cc065886508b9236e35886e4838b087418741c3892207120e0c1c10386020a456c85b1fa6429a442cf9521f11a861b28938849322144a789b3140e27dc4ee8b59006e1a844fe824911b645dc30289f104560cd446a8613273d092635089fd110a253c4d98a0713ee27745ac833304911a86442894f1366281c4fb89dd16b21a8446d833311591a8650389f7130a1c6c35047b58f6a1e346394985910a253c4d98a0713ee27745ac8331069a236c12489fd115b281c4fb8b830e3627c485789db1e9e22b2124c22b04fa00cc01b803528620d5c3e887cf0e1a1ecc12482a90cae4aea4a7ca0713ee26142878515138e4b544a74a07930a0d0c50388db0bfe00cc01b911b10de1c341248227045650945ac4a078bfe00cc01b83451ec621bc3868249045222b2501c0e302a127e6128890690eb0b4499147fd81c641b43b8926b00b20432223c6ab0776186c1ff84a50ffa111a009c01310e9134e00984d28787004c1e141638026058a4d5c01313550c96009832493e7004ca2949eb80264d424f2c013258527860098e8a93bb004c9bb43ab80260eaa4ebc01326a52746009932a9397004c766448f8026123a09dc01302750a2e009828a937b004c82049b78026431a0b4c01302d126be009925c8a17004c28549978026476a254c013095116460098590931f004c84d4989802642624c1c01320ad25e6009902692e7004c82d485f8026217a4b7c0132071259e0098f4492bf004c7ed495b80263f424abc0131efd00be009802e8107004c041495384be29ca49cc1ef1271252e7788eef0882389249ece0904763b1a49ccfb31fa6445a499c5690d2a09ec42b47b18f6250d2497c01307da40c2495c129021923ae30b88ea9167012c45949278dd2381a48ec6e91f4d245e376940c91bb17ec46e491387de347a07dc12501f5243e070925692170f4c6834585840e1612483c0b524d50c0e34e8302920b1a7486648fb8d3a46e215fc69d057d23d634e916a91e3181c8eb48eb8bea471a472c60727e5238635291c491bb0ccc97148d98dda4ce246ac5f52399000e0958002919700e494648c580260fc4111905a81f7037c07d48bf87264b2245dc59b213922de34e92069167030c69048af884207ea454cea906f2) (ReplayFast.packedGroup 6 0x31345e385111885105e013834d209623845c78be115ba0d5c3009431082e40bc645887f0d7e414a470c34d0946143c5cc8beb15ca0d5c1fc827d0d2e1804115841711c2326c829c5a30f99412e6308bff0a3632a2820c5390ea53f9e36e8fe6a00732a42878c969fcf14e483480271ddf3bbc7f38e3f18993f9e28b851d19053f461ab835d14793bbe6538ec118bd3b362d5919d13e53b062878c949c7f144c6214e1b97322b941788c9a880b101421b4df79bee04bc2348bba880b101498940278c5e09bc0134df788da04ba126d07b049a09447114de387aa378a6f9c80f021e038c71f4ce58fe20f02005c80f00161dda670c7850f0e1dc4831915d021d2aa6071923a85cb099c17247b1864a1d4a04fc6130f61005604f8014834b0f540d24a0b824e282a4c4c5f319c110d61e984348da7081c8a946bd824a3b322eac6bd1d8114d60df8ce4855b00d4865425b8c36096a0d2c0bf155104be60f846517dd03ce29a875280e340ec03840278dc6009a038ca5d14c2144c52d4027804e060c0138181004e01c42a0924680e303cc03886dd0996133c1358df71e1103ce317802707da15048c4402781e614e43a986b50dba009c8e986f11fcd03ce0798027086617541f4922d0d6a131c36b81a481e718bc0798541092503ce01386b501e605fc09784c70dae41cc0d2c6cb055a2212097c0270c5e01c409786b50da605fc0d285412095069639786f326ce013c0728fa3099226247e8412f8de21ad47f380f3a16e360a013c027033e0692013c0270a721d4c27b80271be61b740388539030a10cc2098ed513ca16cc8fe826b1c35009e03886dd1be6061427b814901e606f45a6826b1cb63c24774812f004d37ce03885410c5e37cc0c24ed5912e26044ea8517135937ce1f680d7093506960c280718352057c2a081a702ea069427c84f70dba132c0d5817b02f2036c03880f3169a09ac76a8df280e31d4c20980711c373c247188e1a9cdb06ac72143239df639d41678ee8834b18bc36e900301ae0c8c0d28e4380e23bba191c6d70dba18bc24990692006035c0338179097a0c8c1a78295035641040378e43222639b2825c0cd20053e3e0bd8d2a86471bdc19181631f1d41060388e969bef38c46fb4a658116299281dd03b0a1e1474539503b94da145c53e4f4fa0d20d3a6fbcdf71c3a3c247418e291dd2396c73a8f4f05f61db26b0c54f1ac103ce85783e901e64d8a81cc35d06ae28c2818cfc51beb3f246c54dc99bea37227d8d1a90c6935966b281e49f4f060c7ad4f75817203147144de5837e162a6bec5f11afa50d231ccde50c713dae1f884fe9beb108c20e8df4855f0abc10f916c9bdb37b42f540258a660092745c14b09fd384e05a80bb1bd537ce77d8e751da23dac72d4025804a1b740d581950dc60fc4271862f230e324413a862f1c250096299802488770e4c2584411a0de3d62079c4330c1a42bc21b8405076100963178c91004a151480140258dc61b740129069087618bc648918704ea3ec474580f306d637cc0c184109be718bc648918704ea387436e8ea1052a37cc1358e5b1e9f3a5c741854f240103ce35886dd0e3206d42e885df027e03cc27f4e8b8d623a2c9878e44887710ec0124e1380e2384c74b83791dd1009e0138ed088771b7421d843314aa061221dc6b11d1610ec722498f8cde1a14341898e9bcb03046f24ea1869e061a208c62f1eea10447508f4e9eeb3aa47d38f749e3702840de81889c3b3c6c70e4025804a1b7429e85330e061d4a813c2fb258d402e80389590a222702803c94913aa14644d647038d321c0a7adcea11eb500f6068803c8753153c2cb4025804a1ac4379853d0a66461c1d487531fcf1a641a688849fc30344448803c9dab396c25d8f009bdf453471443a98c5e15cc2b89090804b3b5429985450a7a3f841b68024804f01246f78e051e023ba4741820b0751009664886dd0c5e06141f884ff0ea642bc0519209004e009494f92ce9fc31b7435887190ba23f7e9fe87529dab14cc29e8dfb0ea537ce76a8f0890eb37cc43a4fdb9bb23ed22d4c5a901053f4e201860d086d3f461568688812302440514fc799e20a149db44d1a16e3d12204c433004e10242684fa98a7a1d4a7a2c5d30bc610c2790c3771d1d35967c28d650579256e342868312b53c360728f0c9e2b06540c54f0f85120b0a75fc2231b8937a69148de89d3b3afc74e4df79e8a37da1e6c3e307993b9611592409d830da487e4e6b967211a458b4e4f85f60d647714e3b9c763c541ba8f0e9c873ea47274df39cae3b9414e8ec09bdf00d401c80331bdd02f66f980bc9c770de41bf8f209bef39ac71d81291c8537ce0608df2817b37cc06280bd1bed3f06201845c9f6315149234f9b8bb2507a4adc0f712b513be0618047024e045c2774ebf9f363c3c1c08ee49d3b3a4c75f8e9c9e37030478d4e1d9c3a3c6a7d4c38306f639727d3c343213d3d160968f449c3b031470e4f9b86fe0e0c7784f8d8f2207627c5c1a71d053e062368469126d3c7e0618f1e9cd704bc09681251cd521d643a8e569b8b01346e248af9d0638144578f009eff4a540514f7380a2020a7b5c2d501e13d6e74b8ef51e9f0dfc7744f4d8a8a1cba738c2d1060121d67728e7310ea3b3a70dce29229a38126f9cdf30176030c7014df39be602fc74946398c72)) (q (ReplayFast.packedGroup 6 0x1c3c43d881d0a1e35ec5e34b6796ce371c28d89891885371e5df8be109ca0cd49ae4c9b96ea326c2888b5099372dd42888b5716b62a649dc887b0e1a4ba45184b75971e2df45a98613277211b47e48ba696cf319c4c48bcc87031bbc5ba437386e63a946e38b7b0a362d7a1b9cdc71d4a1a2c64d8e8d06e62d4428d8b6c86e71a2c64d853b092600fc5b384e51d660dcc1c0830b02be3ebc0c44b6796ee2d3c5b08b6727713a3619f8e8c9d4b371c345833519353a460af850c9d1b2a6c28d8a989b8f057c7b64c9b8a76124c4284b65850a0c1487486b7276d16461be8e9480f701ec03f84ed82121642246c68b06070c0c4db8b65091a13b418149438d1e50d2276c72f02be14ec0c4818701363a348978ea909da502478d89431952307c62886150d1e477a4a1d3c712862dfc5cc8b710d4e17d464d49439e5e0d5c67a8943028634949bf44ed9e5e04d42498f2d07ba030c276839f0f1241c473084931e5a00fc79793c706ae1a9c7e188770e76371c3478521286a2faa746cb9b1956329c89789da9cfb17c430991409cc337dc6544b65891a1cbc19e83030a76057c249901d030e3c6c7ad81430b1d199619a8b78891b0c0c4db848c8ca318642ff9140891b123418186510cca2dfc5ce86a7173617fc29d8b6516e2187c64dc68f23c11996328848d06061994528815f0312026c628868f28d229fa528c53b14a1250e95e8c050c3e250a528c35714a22a968258ffa8ccb31b465586650a763072332c22b06ae1bd430f943f222e2b9c43d88771ebe19946ef83171cc22ce413c8bed080e2a9487549eba15a30ca328c48d225d14261868c9a891b0c0c4db85088913123424480828a13142419e830302be06240c380d30ca216d45a245098606142432688508a13057c37a886513d61a1c2848aa58dbe18ec32285ab057e17ac0e6942e87030e046f349eb8a1a1b144f549539e1a0dbc0da48f18a9a3bca432c343067e2a92428cea50a9a153c795465b9e6e153475643738a9a153c1bf8f1c86e3196c1b983711d19196e2c0837d1d2119463288f5a867b3cf475b854b1d690c0e19e886506061cbc13793931de90c0e3a98303067a219442888f118ca321c353865b0bfe1a3c9ca91e091e3214428b8303067a219485f8c330cb71bdc3538547209e4dc4113809b257a01c412f865a90a31d4c19e8cab190a423c6368851183a0ffc853887b14fa506483948658686219419e8c6d1956329c3098fcf10f620746bd8caa90cb0d0c19e875318da32ac3538c85094a4e2c4288c1d07fe39f443b8fdd0a0e053c0c3810711c1214663686a70c52100c23e8eb910a229f22dcc3ff10424f6219ec3030b7216f4397833d0a8e1d4c28e85130dee413c9b88227013630c4623909b00e21a9c2ff865b86ba44447888246867b0c0c2dc85bd0e5e151c0ae818901363fbc19e8a73165e32647f486a910f6254c38688650452091c3008be2867b1d4c28783030b7216f4397815d1fde318c84d80711642188481f8acf067a30e22dcc343216216e4478872f192a29cc133865a91e31d4c2dc8c990d4e151c432c629080611f475c8a7310a30d749cb862110f63e942d2902910ca3efa2dcc5b90e5e427c32dc26f1d2e153478545b98a1e318c3a983030a1e0cf419f8ace867b0cf41a89354867b1a9c287870f10f63e9419e8c090b72169462d433d8c0e18a4201847d00e2188481480a50b4a214422e43038cb60cf4181906517210c0e19e83350cb616f439790b10a8e23c464c83570d4e1c3c43b8f5f06062b7c1208a7286071d4c9b88eb90142377c59783031d9b16d476648f18a8e143c8638c6306ae1a9c387887b10ee1e347af8753080611f42d58357045650c418b8aed0cba17ec4784ea59d4e152c75250c78a1e318c1ab86a70e1e21dc7af90c3029e061c08388e10ea542c6634850f1871196e19e85130a3a2dbc28e8513188e147428990b1186116f679784b58a9a3aa219ec33d063f42d42de8c6d173632ac1ab8c85063e041c6278753219643ac7978b39096a09fca2045bd9f9a42dc8638c650cb630f43a9868f0b7a2cac875830321971cbc470c5b511c1431e28b8c3321630d5c434d04b10d10cf685a833d216e2e6a19ec33d18da2b9c6428cab0d4e129413e83570cd21a5c627433da162145c85f8c3306ae1a9c19e50b1a1622b5a85fc51718a142de5c4851716e142d619a8b9b1712145c85a431fa202061c59c814f063d42d619b8b70a16331942618c86a15b130c563442d885a1952851cbff08c630b2850c641261d334e06e8425083a334a84dc25f00e1109e213864b0bd5299e0698a66867b1c3c43b8f5f0e76426c19e91b315cd426e9e68b9aa13326044e283a11291425e287851b17c10f0e75f83c30ca9161e8178586a1230344845c5b704d9421e3148fc0a10b29d43a18ae0a10337e452d507f80d6019c136507ba80e50c271fce3f18bd41d62878b8e882f150c20b4ec18a3a3b02839c5ab1939419e3488ac6a0b70d6c7f486bf14f1306637586a5215a406220bc4171706306282bc5c914b941561ab8ff9209721dc7f3cf5f0e760cf260cc5391fcd2ede5db83a11831410636e8fb89fcf105c3a984f909ee3b54470c6070b562382777c35527c5326e185808291c327cc24680a10809105e0138417069614e477744179fce410429c8027082e) (q (ReplayFast.packedGroup 6 0x33fc68849cb81ba00e42cb8f9f1a92206c6b844358306001a07ccd3b19d63522003c549086a001c6b7945d1b8203e42b38cfb0e52272c69b8cc7009234146e080dd0072165a003cdc101ba35246a3800719ed341610582071aa510d62b3872d1ade1c8c3948dc10a923ebc0bd89cb086a34126e0c0dd07b20f6c6ed4d059a0a066221acd370a9233ec06e839b0bc6174c21885730aea0d1c91991331aee387467184350a5a4b124e5c6850ae2272c6858f8705860d3a685c6770d0a418221ac0dd00721d147cf8797103635c46ed8dd5086a342a6b8c4b320f935be36f85669a630d1c0b1806b00d20c3a190c6770d0a058c1908ffe9a0b0dbc1838d0499f7494492c40f981ba03e46e08d491a8e001e0038cc4998f03746638d711ade001c67d4b2981ba0e6c5944d0581ba370c68292431a6135de6a78d769a7704dc09a8d3a9aef50ec6bb4d119a9204ac6884d158092011c68a4d4f841a08246a7509b80da019c24e4d199a3234ec0948d109a33049c0998d18a07340e4527835516bd19b6220866ca0e73cd42a88f368c7f18fc9294f0f89ba3c32723d4211e1e08ca6e3cdc71c8d10b6313842c9ef3035c7bc506f9e5e152c79646ffa68a1bfa833c3d307b63752827c60726b53fce9bd8df6804f009c0124009816e002272ec6b509ea43b272cc6b50d321c1420b86e49c9b06c47214327a3d60c9a693cd271e1109663108258849b093477d8ed104aa38a2693cf051c523c0472c8e8292df176469346478b3644e221bc647086e25bc1974e3d9c7a393416a8e5c9f5f088c7d74453819a114c82742d986b61aa416c8ff28b53169c2d4430786ae0c1a730c55103fd0dce1b98e60a0cb09ac998504f87c2126a825c36b0f4d341e03c8d069bdb470c10f860b1bd92b2e3508aca941f0d741ad8a0e9a2f1aac68b45878b0e2ecc2368c0c8b0f11a4887436386c6161c9f1502d88c64cd280ec9672681404637586211fc708a47f1466d87aa19b2410c4a510413fbe1cb8c469a9b026c79e47b785f6099c1ac81ef070a1edc6a643cb805a0f2a7e7c35d06b6289a7dfc39714c53d9e1ac861d21b1003e34d800e9e8309bc77d4f3f86ba404279ec5f504c208a4123472b8c0a1cac37f4b159ba22c5260cc56b18313cae1ab8cdc9e4346fc31a809b07e64fba78ec72b28bd3c6e9f393609df308b41b191449ad32c0c6b44ec58d3a3b12779c28505851d5e11683550ead3b1628486e4860f0d741834ec189421bbc13e869722593aee3e88eee9d731efc52d4eb78d1e1a345b94eb5894a08e2319c43f0c653ace35781ef06b240b47d94eab95ae2cac753c2fb21910b961728c4a9a870d8c6a14e9f85f6473a74ec25f06ba4e5c0db8f669d334bac5954e959e224ba212dc3bb04b53a4e2ff86fa898b042c2624e65894245c2731c68f20cd2b8e348868d15c520861ff8820906f0bec13d8359106d38fe347941a9c3722a47914d43a2223d846a14df7880e49ca6f3c28d23cd3786059876c9b8f082c1088ed09acb384c0598e1e9a973b0471f450b8a1614320e7c21d03b9003e00781ce8b5f087c6b245ad8b5e16b40414cd187ce42f264dc087011637aa5bed0ab1f0649ca5bacac913262b2428d895896cf169489c4b258d6e0c0a1f5c3eb16992b2628e851f12752aee9ce930b1d560e0c77c46d991361cba366c6d90d9a1a221b8c3711d463c8474c4a67a33e3bd41ba8efa93d729948f49124859f0b3c495470ba78e1c2a4a9d06f224923c673284b3096e398a18ec69104fa0c72428c4a507fe4792363c60d26b519ee6f38e930a963a52246c6d10d8a1a221b9cdf721450c7e348868f15a10c0e34e91b68123034c048428f8d1e1a343488ac883cb30240f28a60812717ac049942083cb30e459086a118b5008e01189ab03ca0a3c011866f0ba61c1c0cc80dd216a36e418f84b3189e27ac5b8428f804619bc2e98707051e079406e839b06063ae42a34303804619bc2e9870703ca1d4a147c72f00f50796192802280f737842a68d4a80470c0c03d80231136183414781e50d16226c30685ed0bb20dcc135815d184a0cb41a8828d20621a9c3548b2483cb226c345860d03ca0a3e6438c510a2a2fba0f2c28f066a07940a783730312026c4ed437399062fac28a8c4c851f2e245aa851516e107961ab90c3205e21fca018c6b0b8e320a011c9b70606008c0af889b0bae1834363850d0cf21a1c0c481872266254c097c30521d23e1c830402386061b1c03d868b113618342ec85d70ba21bc40af850d0312061c29d84af0136008c8998fa3021206d403e8f3f02860d440f28e9d051e2aec70d833313b604ba147cb99172a0a3c54f407b86060dcc246889b0c1a17642e886f102ba50940c3832d04de01ec33d868705260adc0b0ce9d0a9605822c8c69923b1058674e88510a9e164474f407b99a2008c0c4818d02c20422011ca671d76008c03d437386060dcc5b388f117262dec28a8d6d16bd23c65b388f116ea1a74383860d0a1e14445a74b7596ce1b1c44d868b0c1a326a478cb7d16de1394478869d0e0e1a2c3068b7491e31b1c5c58a9d03ae0cfc7628ea723da3d044784b6796ce371c759869d0e0e1834287851117953ace5b38dc70a1e1b1c03a4dc7988e146c6b68be496cf35b43458b671b8e3a3428a8ea5931230da746c50f1779371e1ab86a70a22) (ReplayFast.packedGroup 6 0x37fc372416381da15740034097857e025a076c0bd064a03741cd8f450ba6226c0488752817b001c0c0817502fe19dc33e819f0336263a048c1bf000d004e7db80dc800f001c36e8091002615c42bb80bd0d0a03b496c82be81ef03741cd8ddd1bae335c70781a519e503b60768007003a43e4009913f017a0f3c00380ed009a37a404880dd07360a6446480f711ae058c7a288c682c7004c1e784631bb903de0768013079e001c0268de9119215cc46f805309ea406c46840ed80260f3c04880ed01ba0e6c7a285d30cde1c043d840ed802619bc05e8223079e001c1f88d5f0122174c38085db0d0a15cc2ba854909ea13f45d283c3151a00f415f8cb71356219205ec6e3000d026606e857116ea426204bc8651b79024606e839b01da09a407680070122025c03d80bd1922461c07b4097800e155c04b85d327fa02f4076409781220f3c2b98575000e01ec5d2816901da051404884fb1d7e025c2a48cc502f217942f1809909a6078c16e8a8d0dc634648a38afb02c505a606e83d307b2374a0b1c0dd0072206c2cb40ed8122001c07683cf09a103b6003807b012203b46489187289e1ec407bcb8304ed03b604880ed0e5a09ba076c00700f603b40038091012e061427e84fb1d7e174c9fe85730aea01ec5d286e3079e37a45468685058603742b980f70616334c49d893712a212ec1dd8d0881ef058c1a7409789f613f47f04091800e01ec048809707da469c07b8007012e0fb4048807b289e13fc09f82ad0e4e05a43d842ad800e01ec048809707da13fc09f944f192203dc0b4856084d3060c6c140f781ee001c03d80911902025a07bc007012e0fb4048807b289e13fc09f80f702d303741cd8d8302f6499c4ad40f7800e01ec04880eda89e174c9fe87b0817b05e468940978122001c03d85db0ba60fc436e8655241613fa009c0070dc6004a048c0070aae001c2aa85db0ba6195400384fb245501ee27a841680271b74907400781ba0e6c2b885d30aee15d4003807b0122004c04b80bd1226226c7a2921f213205a43a940bd8d0a01f410f82bf1f95025e00981790121004e03d82ad0026024403d800701ba0e6c2e980bd243d004e048807b000e1a1404b8f8524660a6446b8012812f024403d800701ba0e6c2e98097017b244ca3583ef00f23e3a04bc0dd073615c47a282c0812301ec05e83cf220a001c03d80bd122651ac06e839b0ba601e41f78d2b0122060c03d80bd1226087c10283cf01ba1a1416180971a92484469c83db04d203da04bc3cf0a9a025a048c0dd0736174c05e800700f651ac489807907de34ac0c1807b017a51ac1e78090817b19bc33b807b0dca366c03d9105000e03741cd8f45202e02f4076834d0ea503b6003921f01ba0e6c7a290170ae215cc07640bd800e487c06e839b1e8a405c0c18753017a2e0c9c942dda41a2fa2156d10500f619bc33b8d9b0dc903de6a48cf71a522ca446682ac812f36841c18d8e8123001c07b407b812e024406e839b0bc6174c0bb8439000e15c436f807b0583426400940918dbe03741cd85e30ba6024421c9017000e3f7a048c5d3012e060c44d809101a6405c0a180071daa163a048c097000e03741cd85710ba602440bc8f45243e226c16e40ed8ea6334c5c18808812f1b7c04b800700f60c8403d8097000e06342b885d327fa15dc07682c1285e1a147b7938a8643174c9fe80dd0736178c2b8817b08720b7684c87b08583340c21a80df1a39025e04b86df00f506661b58546812f025c00381850332474c3938faf01ed0666069901701ba0e6c3a98ed524ce256c09e858e81ef4e4c05ec0bd01b9025e00380dd07363d1490f8091012e334c7db8bc0812f03742b89099064a174c0bd889b0ea5024600380dd07363d1480b87530dbe474a003c685000e03dc048891300fa087c04b8fcb02f20afa04bc091000e244c035866f0cee1b9439480f70d0a31d40b1809701da34fa04bc091000e244c10c82050a92078c6618d150582333c16e4091800e0f3c04880f70bca05e49248177000e025c31c85730aee050c7e5830523f626bc66182c1199e331c67185490d0a14cc193819885bb33ec4e5409185ba001c1e785d301220634a2e822507de15c42b9905f0922005c0f190830f92333c1e491d319f603dc2a48321069e0c341828b4d0a6606660d589cb0332353c1838d8086430c846984091800e0fbc2b8857320be122c04880f6861703742b8893f12f60e844d040f7800e19dc337830b000e03dc0a185710ae60fbc112905f091e20d40c48cb185664f2a41ac225028620d207bc0070cee19bc07b830b8ab61b9207bc18501ee0c2c1868007106b034c2b8857307de417c2458f7e81ef061407b82dd8ab6001a07cc0d3014503de00380d324261a0c2a486850ae2174c2b983ef079e089482f8017210603dc3e48cb10792333c0da883505ba03e2667d06701b9331606e839b1a8e33146e48d45034a337a65bc0dd07363eb46da8ccf19d206946d840078cde19dc6b786e5000e366c8824a218a5a3c3241ac1e3198e272a40dcd5d040e35ca21ac0dd1b723d9468140f981ba353c05ecd8f1aae33f2003c00702f2159c3969359106a159c00384351ade2884396920b0a92342c05e80e50a5a048205ecd77017a03e406e8dc10072345466987451f3e32dc831881b1ae235240fd8cd4998f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313a080c1010c5608d4395462ba57a18ac62887af189e1f2c52e47af8e4e04063158c5106ae313411581011a4518ae315872b84fa4af4627833b2356219c24c8eef14b918ae199827d0dde4af438d854520d229746028bc11dde188c11683f50fa24c5c4138c4b0ad216943158c49189a4dd4172471f980a4af452e8507866e08b44d986590cba236475d42e594ba2c6c2d182e482df05bc80e4315862a141a341c337128519ce37787ae85a719f438f82d28cd319cc2ec889e85a70b4c1a5868b12aa27745f08d9f17d6143c5e342d385a61cac36687c90cd20d343458be10a1e1ec45f546698f921b341a6868322ee20642eb8605066a19f425086a717e61a4c33482790ad23744588870f10ee3d7c861814f0a1a19e409747c98d9a0d343458bc68f631ca49f6472b8cfa1c7e35386830e0d1b36341867d0d4e1b345c18ab10e0f3f14380c87b103a35ea366c6830cfa0ccc66e86a70482290a169c6830cfa28c435386cd15320d34460868b169e2d545ad84a1277221e48198ff102160d345a786eb10322d5c5b285690d261cf41698afc8d9b1a6435386cd16aa2ea43958b5716b63a547e246cd8c421a9c9cb887b0e1a3e9440e8b8316b60cfc2fa902926c24d9479e46838e120d6c1ae903906963ff4511467d8cfa2f5c2c387290cdf1a245ec8a450c421a0c5ea86cd1556099c3808b51066640fc3378b088e0319f45eb8d9f0b0d1b3633e93ed17ad1a0e522867d17ae1a0c68785ab17a11a2629985868d074fb4555467d8cfa1be4344467d8b0e14cc5ec867d16121cd43668aaa8cfb161c2998bd906b61aa452286210e024e1a33bc1a71f21161e5e7858717b21a0c522835d0cfa2f5c1a6868b17aa099c33b8b510e6a2c2435485f520611c063478bbc8d071a0c5ec85878b0e2912341c6830d121a0c5eb8aab1ec6219c7a486cd16123fa452246cd9ec6219c7a4886f0e1a29149cb92e904ca168c5e846cb8c2609ac2fa83570456410c8a488490d933df42a786348d072f3c3648b510d062f6433bc66f0ced1b2649f89dd1d1a2f322c3c6c9179e1a0c5eb85870d962aaa2c3cbd50c2e099c1a086911afa15142c346cb8df24d7c34446838e361a0a337c3110d122914365866f17a91b2e34c82670d962f6438d802521d6236c55582f9258d1b2e19a85f50c2e0d54116902510923e72337ca4506aa1a2c3658bd90cde49fc1a68aaa8d971c9c341468996a229145eb83370d122f442fb85c917b25004341872117a91b2639086828d132f5c5a88a45066e16ac5ea8d7510961a167af873b138e3bba337d02f10fe1afc33746838a8a2ecc522853d179a1a0c3d38cd90b560dac5848bd116a24b945eb868b045a0ffc3768331204250643e846838a8a14cc5e78a4517aa124c2c38267231919de33b8b088cfb14745de4677866a4f0c9eb861917aa19be2d28bd28c7f0a148758f551ed518f643887e110de1c341228cef070918e62b586ab1cca216a2f5c2eb1e1d17961ab8be48aeb46442ba45e3a1522c122edc615108115d618385748ba704ac06f8f888b2331046188b1918063ae45b7458f84be08a441d457786b60d745124575945e0d4c520457394b6503c6184571868e24122b2c26b265d15861ab833319b9003e3788609001d001e003863c8abf001c31f442d800e10b226fc0071bd9134e00386cc89a3001c72544ab800e2c92246c00709190c0e0038302894f001c3644093800e024a248c0070b21109e003842688ff001c4a74439800e221219cc007067110d60038cda882f001c25343cf800e3a6a15bc007056d0f2600391b08787001c26f439f800e23ea1b1c00723b10cb600391a0864b001c3654321800e3e5218ec0070bd50c2e003868885bb1ad476242db86ba4e1a160c38d07810aee14282f2855b0cec18e42998c423be2134c62106c5088e9b88b7c82c7058c72c421f8e3e3c720f1c09b1ac9069619b8f56817b04a405e4169866a276a0b1c7291cb9056e16d84aa81ef011472a40ed826a0e7a06ec47f127100160958004817b082c73840998a262b1204bcce50e6d02465e1815b1789004e06c83ed1379001e06e839b0bc61a0c2e98007012e004c0488565017a226c076843905760262076c5d3017a226c04b80130122001c2b280ec8133401c80590770a3e251a048c0070bc6025c06e839b002602442b180f70ba610e49fe809881ef004c00380910ac6174c9fe809701db05cc0764091817a174c9fe8007012203dc0b18171202e3b5404b41639e2a001a07bc0dd07363d144488096817b004c03d809700da37940034013812e001c05e801302e633e4076d0171da9004e07680dd073602f4009809700ce01b42f185d3087234ac393809881db19bc06e839b017a025c2e98f45013203b438340bd8026157c0034013812e001c06e839b0cee179434285d30cde1b949fe80130132360c0c0817d02e602f2009c0070aba001c2a4809700a60134009817d01ed004e06e839b1e8a025c009893b083a3772076c007012e05fc0c0801319a624ea05ec32d0d0a025c03585770ae2077c7b78069009e03747b88865059236e46818d5b1a39025e0b186dd017a26ac0d2800702c6052407680d707da020c2e9889b0d0a087c04b4163817a174c44d800701da035c0b18169034a51ac7a68d2c834b03b46ff800682d303b400386770cde) (ReplayFast.packedGroup 6 0x38a2063c1bf018d15ee2718e5b01be030c8dd878525563e5c83684bd097e4fec2bd8f04901b020410283c707163aba2e9c1811de915ee93890ab1c523dd4957450da5663c02281c1711cb50e468848102818f3a5c06385550a063c2c780852d119a0e447828e5b097e174a063c0c70acd140e74b81270a92155478584b30a0638a405a81b90f1241c483e45038aaa3c2c74b81a908ae3a0c40d92471c090e960c18a66818f3a5c0938f091ac21e143c3877120c61d9c0638e83035238a40818e0502ee05ec72d8ef501be03ec92a9257052a0a7c1648ee91d86052c0e240c79d2e049c78480c30a92053c38c927b0a1a38142828503074a031c71443a581864aac93d86af097a038c0938d610f0e1e5c3c2877d20da138c6ca8d911eb2022c1de91251e0a13040a88623045a10f41f190ab078e2044406827f1e020e2c4138857083a0f642bd83a4818f042c02680c703663bec19182d51da2085c4c1450d9d2e049c2aa8f091ac21e143be85491d06030c38c8e050f16011c53280011c52013406388711f3e08144c1439187ce153446c8e05085605dc74188cd1e0a0f5c25f88150cfa148428a90bd07224dac28690af18d123662a681350176206c0dc8e830f0a1e240d4906d20e238a4951843d21562bd4782481b826a153405d81b90f0e236478087670f0a1dc40199121010e4c9472d8413103639d407192ab20d612f478288cd889e42aa40dcd971442039409c881b11b6135c26e88cc91b7039409a81b90f0a41b40d88efb035e074c714859725123b447698ee9226a24f246cc3db09664a62466c30302110566785854d02b205dc72d84b7035238a405a88cc82b3381478581350a9a02ec0dc878720c61e143b8906d034e06a40d58e751c523bec0ac808525463ba4949843d14163c0425e84bf21563c120acce051e1604d42a680bb03721e1c3b38159052a069c73a80fb1cb605e415a841a82b33c2c2a68e05017606dc0ac81791cb612dc466d29d1157069c73a415982b2466c0c6488583560fb42aa84ff00f6299a438c3dd07aa0f647858f051e02116c26590aa908302d441ac1af1c51206e1ed83d71e023c141c791629013365c069842b07ce180e23f8603256d1f2614d93228f5f181438e93ac8eaf1a9c39e9005239d1d26299823910a918e6290897e896325744cd8515138508e6296872d08f24b5424585a50b6e16d43a487570f5e1f2427e85ab0c0e028429388e10a624a5c7668021096210c419283f304f2423c38f8639047225ac47c896d12ca25844b186931d6908e611c87cb930e145c4da42398f9626744d088ff12f61a4c25182388f9715ac311885b124e20e231cc8ab11622264450889d0d2618e23e4c1bf28151ebe3968627275242443ab47498e921d5e2d588e48e931adc96a872d08f21d243ab804f00a2502c37186d71b4a0bcc146828508720d3c61347578e9216dc245872d0142260a3a4c5b50b6e070439680690e924ea4067848b1d9a4c3a3a4c0cf21151c7e4d488b9141a25d44fd86a112211c66211932480bb01740dc47058116037c3c2878720da1dc43be876724d6203c0a880fb01de1abc76046738626280a2f6c0e305aa043207bc085008a02ec01980f70b2d178e16a8af1251113d671182d11c2d009627a80248ba308542f1458f85020a0c96d449381be12ec07e4443868a0b12122c5ff1d2642e4122443f8c6603a638d90af02021c6c83491c10d621c6c834853d0886150c2a28dfb066a163c3458705092609bc9c985d10bda03a47ad87191c2206cc0d5843e88872d5428a8b88887f0cd470e8d791d1e3bb47788e6f1c4a39fc5db8127087e110c1de867324f5163e38d90690a8a0cc41a6858f0e3e31fc28a8be68e3f1c7c557874314911c7e2b485150bf22b5c6098a6d2756368a2c7ca3b16aa2a7c2c78b948b3b1c6c381410182022dc411a8c510b3a18ce1b5815d06961c6c886462b867e4ba43a482c48b3b08d46288c4f0b3a313452e861704de0d0c12f810116e218cc3158b1b0a7a4d7c9808e630bb217a4728946908be026ca37462b94ba04045b88359280a18ac7754633846a314452e810116e20d441b4871716363bd4a02862b868e2b1a2cec23518a204048258b70846b18ac627859d1cc62974310835d270e08d43538c328c5729742ce810116e24e4458d83650c421aa47e188790f762b1c9758dcb189a1694625459d94ba18840808b71257a057439a94250aee2c6c11386a91f8621ec3868fa5205218cc61e862b0e3e1674627471f84be14641a1931c8c6704045b8834702ba26044af462b82022dc40ae8a5d0e6a2c6c35485770c423f0c43d9425044e4af446c86590b3a4e1c627423594ba04045b8811d16363fa443b873b02ba26044eb92bd04690b9699b82be846b2b1c731917c8203040458d82e518a208d462692bd1fea21ec40e8f9d14b90b960808b1b046a313437792bd0456377c19a826b0fa23e9440e854514ba0b9460286170eae312431993a2820304045638285060a18ac1b685451f7a18fc38d8c4f0a7a1c7c61e462b98a208d4626862b04ce2972315c235189a184c95e8d8b2086212211ac62b18a21c8411a472ba20243ac2da91a6846b08d419b862b18a2189c95e93750a7a2c6c61e85ab0a8a31246028a5d0ad20ffc31186728c5708d495e833720ad08d60808ac71b52)) (q (ReplayFast.packedGroup 6 0x3a5c05a890720da1e1436786e31e1504560a18001061d003676880051d2e241c3af879b0eea1614761807d1cea07f408a800d01c207c472d81f51b8d07f60028e97120e1d7c3ba807d1cea1e6c2c28ec3025a04cc72d8ee903eb0ad47d14115800a3a5c483875d0efe022c3af879b1da2161476181530eea01f473a8769022a0d441de8e4314ce0ac47d18e5b038f143c04a41b78d9e3c2a08ac0051d2e241c3af877500fa02b673a81b11df501f60939128800b066c73a8195033e06847418e291df6022c03e8ed105aa00143af875d0eea1dfc92a8e5b0ce605fc77a4005833639d40cf81951d06068477d800500fa3b4408a8f0b029238a412a808b0002031c9358d67015a02c47ba8e05087a27847848f0507da126c1dd92d10b4a22c208ac2d51c52095425e812b097e17b478287790eee1e7c3b0926b00b63dd40fa8f090b1a44da03ec051033e38a40ca8e83000201f478581b703fa163408a83ed07d20f8c0ff41b780fa3c2c0288005097a066c73a81951d06038c0cf8e290342011c000802d038e0a440e58ec3006e06dc0fc8ba51e0a279404583ed07d23c247808f59071a3f920dbc1a11df600040db820083ff3c147848f01071a378a0dbd0370ae901f600284bd033639d425f807d1e0902063bf85470a02299203ec3e50c8e166c1e54005832a3a0c0cd8e7501c601f478580410ee6001478481ff033e38a43bb876101163dd40558463053500160d08efb033e38a404081b700a200120dbc3ef022b00044f2408187de150406b819b1cea065474180e300fa3c2c0208773018e1254209829a80fb066c73a81951d06038c0d08efb033e38a40db8001018e365c2718149010201f422f80d701063dcc768825505aa229c45087fd111e04542a98539099a131c3b28da51fda047418187791052229417c82791c16222c3cf87b30a1e0c4c0778585054501f60ca819f0102000403e805313c901f60cf8f09033639d40ca8e8301c6068477d8e291e0a239403e8777059e05d63718ee881030fb41f483e31a4d01f63b087f325463d644858e051e12202478040059da2095445040018002066c002400192b600040d58e8280f3056474b40059cea000474188df05f2064c0b881750646396c3e48ef48003000446f80790102031c002841300fa118474b819b1cea10440be8e0509963e0c1118a55086649d4229843d1bdd118603e88df05f2031c0db89128823031c72d9187097a01ec420911280fb237c17c807d1cea066c726407d91be3c2c002841305f201f474b841120c61d9c0fd8e0522423e9c72d441191be038c3b9892b05a20864768407d81c60a6c3b9807c8537418c3b384111c0a03d414d441182fa448472d400588c2381446f80051d2e04cc00080790102031c20884951e123bf438c446191be001474b813300020be41028081018e104490b8f09018635843c5893f03a6045c28644119d2e10f4227845b1e1238a470e89531ac10016002829b833e38a2002c8df033639d4094850305f2081403c8081018e001470281a11df60c8c1678de10ee61ddc21e90630a52125407a84611e1100160cd8e7505f206040be8ef51cb60a6c99181a10645000646f89271d06000474b819b1cea038c20887730efe0014702819f034238a477d808b030219cc77a40058066237c78280011d2e249c741819b1cea038c20887770ec2174c17c8205033e06847148323016644947ac8005087a3c249488f0a8823066c73a807d859e2362000c0011c0a249c46f81331d06174c782807d00f201ac04080c7102a38a42088f09092a127421e926f1e0216b48e0481591be0de40d98efa8003000440a8e74882310446b0481591be06dc4a7400191be04cc4938e830ba63c14000881512bd000646f8133124e3a0c2e98f050096081404080c70a0214ec90b8f091dfa0f540618d610b2e1e143be8000902b042c025820500f2020485792b7102a44cc7808e2900720f4c4a189391f3e14443c18a6492bf031c3a94927832a249a4adc8df05f2390a2e9c5d30336237c4a7c2f91c99250e025803907a6165a2e9cf050ba6237c17c84131cea04a474b89271d0624e4714893f8366390a49cce75040a031c05a89391552498c8a792ab0ee610f477e850f20c6232c0fd8f011b9e381249cce75018e12f425f91871e15249e46f82f91cd9174e2e981951d05174e0cf8e291cea104c46f80e30116068477d82cf0ee6418c3bf80f50ce6174c7024913a30e23ee03d8f5a91cb067c71848df844a3ba246dc1771d0520260638dcf243618a440448d983423bea281c19b1cea038c06f85031d05210614d8ef4903701ec2c544d59f9e4d2a063c81b018e3c2c09a81bf1d2d031e40d80c71cea365c0df8e97026604b47748e5b01ca135440d81bf1d2e04cc77480c71cea04b472d80e51c223e8c1598a6689ab1354264c4c9056d206e0638e751f16206c7858555108121c63bf8154908306fc74b881b1e16031c73a8f0901863584267878520da210421e81b1035e3bec7148e3124d64a7c12a802d0c8e3b42420c1bf1d2e3c246b0878520da030c0638e75224a20d240dc1bf1d2e15240638e751036396c51081a7036206bc7418efb1c520ef412a8ed105c2390a413c3ef1699206e0638e750a9212dc40d8e9710823e5c0708f8a9037031c0cd8e74902b02ec05a8e052266) (ReplayFast.packedGroup 6 0x4a04719415786fe38b205ec0bd02a70a5400f806b2796385414e815183ba388205ec15102a6013c70b80511c4605440ab87c70179055e0298e351c6e0f54028804f09ea220c70b84bf1c72388c105812903a622cc7cf8e1f0ab2240c235847108de23e4486908711ed054e71b80531c6a013c02882f905da385c711820b02521adc05e82f30f8e0a1444088b30342387a0a8c0531c6a013c70b84bf1c7201b40348d9c8297019c035823b04ea000208ad1150d79031e10582d11aa102ae25c80958dc638e2032c29f01f5017690d8629242d00a60928df322b61dcc2878870802340dc1e6400d88ce3e7a002c77b0ee2202c3c2805d09e100060028e97015600040ac8e828003003471480111e1203340028e9700ca38140009063018e07ec209845727790046032800120c602ac78580291cea003471480051d2e004474188af1cc212f425f92711e0901960558f0b000a3a5c0328f090aa20452032c00d1c52025425e80ab1e1600a473a84bf1e0a49c478080010f2e031c4fe90a508260e2c2598064822b003471480ab1e1600a473a81b303523a0c0028e97074a15ea075c43d248d025604a877b101602ac78580051d2e00a473a812700223a0c7308f0910123c041ed854d09e100460558010812b00a473a800501d63a5a000c0291cea001474b877300020254075c80f1552236c72d4095805239d400080ab1e16003471484bf1e0a116c9234001800200140754001800a3a5c70280bb0ee61e1c0148e75024e00347148001037206a40d98e831df6299c03e808705920d4c7c98a03012a1e02075ce43001a06cc71440ab800a3a5c0068e2903663bec1bc81748103464c5544029906a00360068e830356003474188ab0052003474180051d2e049c7218a67029605ec4428e051e1201e608181571ac100a60068e830023001403c400d8052071c73a80e3000a3a5c0938153001a022c05a80450002031c04087810f061dfc3ba87610f0e2aa403e80ab037212f416480eb1dd2050c15a8ec3006e0044768820103fa169c27f40eb887a0b2425e800500020be41688f5b1da20ae47d08ec3005a0bd41e883b703e102060148005038e39d40718e97024e056c1a88153011602d40228a6502a202040dc80eb24c644943b686af094a1d7c13f81151dd23d6c1bf82ff057207fc76140eb838e39d4071808b02a200a40a980eb1dd2045615983351de903ae006862300520a540e38e7501c600140ad835102a63a5c17c837f1eb60ae449e8583045a0b447ed9020810300340e38e7501c6022c0a8822d0052001474b812702b60d440a980b5008a1e143c5906d0ee202ac554807d0c4609fc0db86af0c463ba43de82b5002200dc7614029801a045431180c7000a3a5c0ad81c71cea03ac04080e3024e0d440a9808b016a00048598ee9005229940a88f5b036e1dcc3b890630f0a06e40c18dfd1c0900a60028e97024e00043c087830efe1dd43c38aa9015a06e47688fa1215200a476190f905ea139c78541b780fa09fc056837f1f6a37649f14115818e001474b815b038e39d4075808101c6049c1a88153011602d40229263224a1db44f584a50ebe1d7483686af0eea1dfc3c281510372045413f8ee9015a0dfc17f8ed103fe42a47614081824e02d4164836d00fa1db43b9843d010103ae00281c71cea038c74b812702b60d440a9800d011602d425e854315524aac931914f0ee61dfc0a8831106de06dc07583ff0c46001474b8d9703da07a41e488fa83db1fec4008f5f13e2143c93f8ad0836f00140e38e751d2e12f455480b50ee21e140a990f9036d07a678582710aa24f420e3c1b102b7054c006814f014a00146cb8efb036a09547688e430bd603940ad4153801a022c72d80e102a639d40e387650efa05440d8943c838f001474b8e5b025a4c8414a81531cea00340d8800500023bec7218255027a3b44170830e82a7396c07080051d2e04b401a814f001a022c05a8045014a364408581b506a2054c3c287870f1641b43b8877d0ece02ac554807d02a2188c357870504fe0044116890f0f79054e72d80e1000a3a5c096808b016a06e404a875f0f0202ac0a8815303d21dcc3b381c683d300341168623029e0294002810b036a0d440708e97025a00d404580b5008a2aa403e86af04fe409c54b876b00223ed43de87ab06fe4892008c4bd087a07a40f68f9f00220f441db838b03e30f1c7824095800a3a5c72d812d018e1da43ba809526422aa403e84e5052a0bec25e82c91e163ba40a5904d09fd00360a780051d2e02946ca8d91120e1d7c3ae87690eea1dfc00681e703ea39d40da8127155201f41a886af03e2396c04a93210f7229920f8c1f11dd2001474b89070eba00341bf8ef5044624f476181f51cea1d7c3ba807d05962aa4357814f014a06d41a880e3024e1dfc04580b5008a0ef45328151094a07fa111c2b923f107fe25e80c7006e08ac373831709ce1f3c785903314aa13041e98f0083fb001474b8f0b20d63c142a88f090b3644da0fac1b103ea00340028e430bd603946cb815b82b63b4c26b91ff061507d600680051d2e241c3af87691cb604b4990829503ea390c09e92a683eb001474b89071cb604b43af876926420a54006800105d20b1c774824b1d863e642d18f68815b0b4403e400d801a3b440f88ee9059a0b4405641f1800a))) (q (q (ReplayFast.packedGroup 6 0x4ec4018c031129100a638d82f500ce014c028801f009a013c035869902fe2234014820126224ec40bd8ee703ba09d40d0818304d619ec3708874805305fc29d804d00a6223421e8699058e270c288895d05ca4ec41a8889f066206dc014420182fe019c028801b009a01ac3098277014609ac7138ecf1c0608049ee88491e924ee480c940304aa22c41e288a0840310f48a6417f82fe08044bb89370c2626245d3891b10924e447a48ff511f108060bf8201046e00c61fa8067003601ac13b80a3006108de16985391276143c4a340318be61bac30a805300a20134027892904d6212c4248d891ce6389c7678e031e92210c0598085280608dc2f18351129600c472b42018c2a019c029801b009a01ac4ae85f307ea09dc0518201125209ac49a884b1b1a3624701834b108608dc4a542018dde0fd42f9861500ce01ac13b8929045609ac100417f8d32019c029804d00d618349d8889f04ee0bb430a80290dde09ac2fa822b1e063624713824b088a4bda014c06700d609dc029804f1c1609ac33d8f031e0e39cc29a817f097e3a040148e5685db0bb44bb42f58e3611a417a835105fe25dc7c094030c1a4c4443b889f11923d7c8d9891a85ff0a8c17a806700d609d413585410342513c33d42f588da11a417289771f02183444f82ed82ea246a172c69902f625742a082d282f70134029888d27623b9c0c0817b27890b3e16682a3140a275416786b90e2a27ec29e89c105ca15142a189751352111c272899285cb014c026846908da25d47e08958859f0a8c39742cd85461c9c39082b3932628342d289fb13aa0acc4d4850f0a722702159d01910f240cc2728d1712ea404c5ba42a385660a6c394872d059a2814151852713710b3680c887b20560b34167853112e90b3e42d852d13510b362f8901910f6207430c8fd485371c8c14d42b38e5a0acc3918729058e0b344b689fb0a461f2a166c05300a21acc2cf862d12e225d444c82cb86ba35d47e49402858f014c028897714020ae631690dc85670ae439489fb0566261a15cc55705710aee82188491af50ae635c805300a21ca439686b30b3e183c2d186df05360ae415d82c7116a35ac44742c786ba3fe443d881d1aea24344f186a90d1a4e1a15dca0513ce24441ad88b90bde1aa413390308573014c028804f1b4a0bcc1a88687050a0a347fc84e110f621dc40e8f5f0e760ae449888b924fe239a15cc2b9134e24b426188e2857335d48bf888a8567145c29389b4856328344e1851713350a8e28b898a853f16944fd429b872e266a145c305057509c602980510c4a1b02125c61527bd0096317871b1bf6092c012802704de3d6a125c6b10e3643b211fc18927aa0632111c26f261a0002100cd8925ed07fe1a989de83fb348c810830083eb1a74145830a83e311b41fc8e0683db17cc23681e99e3649fa0f1c697269d074e47383371185071e45b830a836f09ac2fa822b0ad618440db87db10961b220dbc6ed1ebe210c282831a82f3184423493151fd505d630985f504d608ac821833502d22124790415984d602f20abd0731d59055679286fa82a71c34172414b84be08a412241158a2e0402088c267017b09bc00040ab8b1222fc268409581ca048495284c880cb02540278e1700a2388c03282d502e901960328e2d009e385c0bf8e1500da03c425b8e390ab2206a04ac0651c5a02f47158e1f022a02546588e14812b013c70b80df006a049c04a82c901e24c8c086829502221dda04ac0bd1c56014c71a804f1c2e01a4035830f052a444c25f809480cb0d0c0328e1f015605f470a804f1c2e052c9f6817300a638d4034806700d601b47bf8413106638cc2428335126240f4136896f02a3427c000414b80ca387c055817d1c2a0cc405e8e2b00d2019c00f806b00da073c7bf8e211e8e0a7c1a188e6815737ac11f8e2100ce007c035823d03be00042d5827680cb007c03580ab02a202ac0278e17024e014c71a80511c4601a40358037040e052c719815327963854032876b090a22cc71b414b82a6052c70a80ab2795052e0278e1700a638d4034806700d601b47bf8413106502ae0298e35009e385c034806700d601b40a58e150156384c78f84851efe104c4198e3281570a540278e170296385407d876b0fd602f471580531c6a00840aa8e2122d238cc0ab8579015614920abc01f00d6077a0aac295009e385c0a58e1501f61dac3ca8035024e014c71a80511c4601a403581d3040e072411f81d911663e7c6f585791c6e0f4c8b98e32829702f471582b51c42052c0a9c23f1bd5052e08a80511c4602f471582b51c42081c01b804f1c2e049c0298e350042074c0bb93ed1c32052c20981531c6e3ddc71983d31196250c373850f066a1e040aa415387aa0ea20a5c04f1c2e049c0298e35004201b41d68b75128638ca08ac0c120fe0002088c0bd1c560144711801f02221b8c1038e391c4212e40ac411180a638d40278e17024a02f471581d31f3e0f5c04a40bd80a2013c70b84f5017a054c08881151c2904460ab8deb0066014c71a80210222387c0f1817907a638cc8b492c91c4216ac0a54179817a01440278e231c2e04a406380e306fe38640bc8e2c822302f4028804f09ea385c094817f02e238b470c8c9b01c604443b9877f0ce605d60d08e2e82af05f40c181571c3d056e1be800082b3) (ReplayFast.packedGroup 6 0xa7ea08893080cb09ac03241eb80520d5c063814f0006019c029805100da07ac861902f10fe0a7c30682b109361afc15c817513e90ac65c181ea853f07ac063829b000508d69f6931122ee192c84d41eb80520d5c063814f03d60a7c4188234853f00a40a780c703d60d5c02980510a262a94307861921ba057c4da41eb86ae275419a90c30d9640bc502887f0d7e0a7a0d2c1eb0c72251a063c14f005214c40af815d0a5a031c15882c706ae06944e082cd12e90b1e49188511235031e296815d02be14c4001855b029e00a49f690af058e031c1678965124650fc46942cf8b8e430c48d82cd9042445a163c99d1242258c46889a107fe187c13e83330ad217ec77242b392362324178896a856324840d289a8854701a4033801d06964fb49be84ec85372e0c84d428b8de2006c00f860d04660c72063c70906ba0a2a014c029053600a406382a30e4e222450642a38006031c4ec80670036007c036849d0936100c22a82a3141a1bc4306831d113e08ca151c863018f00a43918721018d09d64e48f67114d031e033800300da151424d4029805214cc063425b80d6019c13a800d13ea24344718edb1169074e0e9825b066624c2138ced705a23c4a12dc34103a507ae28c85171275031e034801d004201b44cd80c727da42bc4778109076227bc80081d71706019c0358a0904ee0ca20bdc6b702f5031e0148527056100a60148545018e000c033806d093607244ba86b913f6014c0288cd90a8626a41dd80311db90726001806700da2e0c24d40c78a86031c4cf86b9139215144b480030d56117c12d83ff0a7a26b2063c6f90a7a225a046c129018d00a63ad89d9000600a4046847d12ba146c4cd408d811a2822014c00300ce01b424d84950c0e101c4ec815f0dfe266c28e8a0c800700a4001807d80fa0236033806b04ee003203ec06700d609dc000806584be22d2021c517137100c645c89fb03de2442006c26b0001000e014800d0566000c3d38053009a0a8c4bb835d1131000e159800d0c5e00a40298021009a01b40328f351e660f540018e690086104c20e83ad1e61000e0188295001a00a479a80531e660f5402680650172013c73c8003056618bc07d876b0fea11dc28f8474806300340148f3500060acc31785ab0061010e05c8475100620148369063224a03d474381771c1900c68008ec900a23b64103803700a63ccc0268065009e39e40218031279639a2018c0b9024a19d428f866c80070acc006862f005201a4029805100860074010804d009e01b403280030c0a4eb43d390af021240041d88e49006239e479a8ed91e6639a47648f3101720f5406f81250392081c1c6874b00c61d1433687330fce10541d0841f011a0efc7a889ee8063000c3d382c706ba226414585310a8200c2001c07d009a019479a80b900a63ccc0288ed9009e39e445c82cd122209c46d289fb03d6000c3718f36859b014476c81ef053d0b1e45e835906aa24549c8893480fb22e41ac835d00fa2832159c053005200340268065046e0acc16682d504aa0b1c45c888f0d46336414542cd809a0194029804f05990b1e0068029058d0b365cb8e7a858f1e9c159804d00ca014c11b825504a606fc9e2815d051722f41ab889284a7229c28e889c846f3cd42208f3282f70144027828a80fb3364488400d805205ec006807d0c4e019c03582370c0e09b432a4237805200342d58351046e25644a68605275a1a8c46382f1123108de034806700da01ac7bf8021075e00a4707407d97062832006c5a5046e0d44014800d0a8614f42998cd906d616ac03e88f912362264972896a80fb0acc03e8b5928a223ca03ec33704a615a42fb883d00fa21bc4808917111d094e034806700d601b44e28513136101f613f83370bee20f434692e5063221b443388a1114a4d1c458400d846e05ec4bb80290566013402981a11d623c7c0d585a51402221c0328043009e22f468681eb04a607bc1b38935066e0b1c73d8f3b1d12049c03e927b001a1dda163c5a51402186c0268065088a247444a42b3809a019402980511dba110476f423782f6013402993e10816404c2a284b0840308dc4ac417b8e1200a4100906904720acc11c817a840300a4100804d00a60a8e314907f18b108061008b8312b200a4010806d11220eb47074237a0a22702100c02902f614b42d28351036e21ec81582010a42261c4b088ad12f50806337895110b624da0dbd0191ff225b20bdc6f91daa06dc564894902d714840804029854600a437c817b0e5e3b5444485a50dd214ec29c81b7159227244a4899f12d215ac30c90190bfa0fd41dd887b10ee210c0b587ff0892094c45341b780d2019c30384071d9a10c20bfc28d1ffd05ee29e802905461be476a4031a182014c0268547065617a49f04029803a006c00f8021059a0b3c38d8029141205eca248031054627345048021003e006c00e817b2892187c4aa83f50c0214444dc8669125a0d5c1158335228905ee504853b137205ec4aa8515131505ee0268053111a1a6498893b1113e238c19888b5125a09f413440318c1a4c4444f88e3125a50c41ab940680530a8c38d802913b21a640bd8969006211944a4860d113e05d4492417b80a6013444686d9009a014c44689d9069a0d2c4928541131205d4366403193b225a40bd86fd069624940ba803082f7)) (q (ReplayFast.packedGroup 6 0x311a156c261188a054c5b782ad0563310c4c48065177d0ab6130868b188909860a98b6f04c214cc8408c4684eb0ac462142618566310c0a98b6f066e17fc15682750e420982156c15316de0cdc156427584ea311a159c15316de0404158ca5b0be20cdc1aa8267053e1f6c42583890547153c9b0429f866e1a12130c10104c231142d58c3f0d1a054c5b7943926762b1458c839f0e56131c875426182a62dbc345871b1a3e310c5df826b08da0cd40128ef519963cb20a9c2a302a61a2c0a98261053e311a130ca5b1886099c30b81530546230434c810127622efc9ee88491e923fa47fe8b1882a7054c622826126be0d0c52d825f050e17fc11482a3188e0d7431e82ad907a0ab2130cac504c231141a286910296296a130c1d70559054e52d8c451886185c0a98261158a09de34891de84c33114158935f0e5d054e52d8c4304c217fc11482a305621c8c623834306ba09dc56282870c7a50d432b8153272d09de97582768563296c621826125ba0a8e52d82a3188e1884198834b068e3114562825f207e09de13b8b1885470a8c08082b116323484621829f056611a42a28c028567311452d82670c2e0cc46be869105650ac652d904b18860ac438d8c451d4e0ace1a38ac48563310c0888a5a8547296c1a38ac505461c944228b1904f60bec31582ad8b5630fa151ca5b04be09bc391800085370a7c2a2829a853f310c52d82670e3602f214dc6270e3a150c9ba85330b4a1e9c0cc85908517197432b8335237909de7b188671e921264a188b6f023a15ca13ac5c914b5044e0939059022509a624683e50da2166c26c909c84b709f4199826882a7217443d82f902a507d611682ac82b318bc0ac4003800607d20b7c00302dd004e001801284af000c16e425380063b1211ac003086d080600185a883d7000c28541d380064f220e4c0030a11008e00180228383000c24441b78006238201ec003007906d600181c0834b000c692418b800624ba0bfc00325a105ee00188c481f3000c5a240c7800627ca051c00313c9020e00183aa80fb000c4eb406d80062742035c003091d01a6001916e80cf000c4de4053800626da01dc003007501460018996809f000c806404d800612a2021c00312f100c60018972805f000c42f40298006259a00fc003005d007600180828037184c7d84003803e000c00e801b135225ec293851713390076296801e8007007c293801b0006069410040038036007c2938003091600744c5804314090076014801d214e21ec40e80030c3e117c9c7401b8006007c2ae855b0036122c03e401d803e14c4018401b818e000c034801d00364fb408480f9030900c600f80030aba156c01880c7009a013c4b089650a2e06d44ba835127da42bc15182b28063149c00f402190924e3a00fc031003e031c0348067003a006c11a81090042014402988f280a300a4001806700da05ea010c051005200c4384802106220dba010c0290d52007c11a8021119e0bec8e7889c80430074034801f046a042406380670036008402988c2804301a400f8235003a0424063806700360084029c34b031635b4051402185f60144063801f006201ac0348235061e00740848003004201b47058b27075a10ac0d0818480a3031c00f803100a601ac0348235061e00740848051009e30940bf81b71186247c70582fb1e2e12dc71e41b782fe00a46ef902f10fe40d20bfc01f018e309401880290006019c03688f302f72e0c24e890d00cb18340ba405380520d441ad8357184a23ca018c01f2722000c0e4844d08aa0a2c14d401f8006007c032803100a627ec01486a511ce22e49cb88771ebe49fc49886b702fd00c6001817b00ca00a4488835b003e239c4fd86bf10f21eec018944c80cb007c0328029003e06dc0e9800302f6117c348834103d6242430c86a504a6095c47c851323c224042e085390cbe23fa12bc00308fa147c47b4253800605ec0db801f00521c24397825a82f7019c03685a502f609d20f5c029282a21dc39d8f6283a7235c481869106820d6c96689cd0b4a2724453905b1ab2372a0dbc6b7036e50440bfc36702fd06de0018053003e00a403281b71392130c28989a30a7226d20dbc029003e019413e86910622074c35292be80a7019c029805100da1b042d2817b8c5a126a032c8d70a3a233a00fc17b003e000c033806b036e0194321827680cb177c2ee8003000e00a4384872f00ca00020dbc01f036e00a4129893111e6224c7f481eb10ed094e14f86a904fe095c12988b884af08b48a1833704ad0a7e4888903111e144c3d689010be217f448683cf11ed09d6029805121b9095e183805300a224c445c891104fe1aa47f4914310f621e47d287bb0466437401842338c42095c1be82d6803f06dc00d801f046507ae0148f5f286e0a7a0dbc0c7207a3b54871835100ce17841a380290e12000c029805100da14ec24a8ca1195a3ff433c859f036e1c7c43d8fa503d6147444e88fd130e2584350897a83d709d448140c7818e07ac15882b9046b08d400142b183d6031c15888d711860594469850f119d0ac615882c7059a00a40f5800308be014c0288b83125a184c13585f525d618d4479845510921b048ea42cd8562031c001806700da227c5c1860d09390b1e15880c703910ae615c829e8563031c15882b982ca3b52158c1eb018e) (q (ReplayFast.packedGroup 6 0x15a4051c3db09660e9a02dc56d0ad212e41d3404b823e016c1708d9905d60b9c1648055198215bc2b4804b06160c0c45b8fa31aaa340414e81d90f221f0c180404b85d60b9c66086710146012c6d783e51175028e0518db300af030c05c80571a79028e0588119104d012e02c8db707ae012c02d82e11b3201542b78569014636ac45180a91aaa3e8c01b8d010e8a0a747c640a380b236dc1eb804b059201542b68569007249b403187c70fae0e9c25c830118ee340202dc2e11b32083c6aa80a3198208446bc88a31b5619c402d82eb05ce01646db86e504d236bc0e582190b7e077c09c85b10ada15a401d8ebf003a36cc67380d501a2110469e8ccd0aa21084403405980be01640c78d6305c23664877820f23f235520c7c0590416048e3718d9880b3017c6808035027e0b2402a856f0ad6048c6b1804903e61d3c3c280591a7a047c0c78ce7016a1cdc1e884ff0a9201549d0418f80b2017c0d1818680b30b242b7856b0246358c0f987990092017c68080350ada063c69780e100b21cca091c2e105d236646d381231a7a063c697813f0ada15ac1bb8d7901aa08544f0818b032e36bc6d98de319cd04de10a803082470ba46d382e106f23662082c0c3018236cc6bc82150315028e660820b041e358c6aa82e705d6071a04ed1671a5d017e02f819b1a7902561bc8da680bf017c6cc83790362369a02fc2df05c245ec7d140558ade15ac02f80551a7a04b409981271a02366468d809505920b847d18d6322aa04da04ac0551a7a049c68d812d1a0204cc6cc81351b6e048c660809480ab01540c78d1b024a05c4680405580aa3664094819b1a35015669780551a0204c43718db680b3022c02bc19719cd0156051812300aa05f46669015038a35e411d8d5480ab05f466680870146016402b805500be15bc2b68105026e1e3c3c987310eaa038c04e8f0f1a3504de2b785690325028e02c805f0ade15ac16480a31b6e04c409581371a02346c6cc817101ca0b841718d2f1ac607cc3cc90630139064e14a82b506250276660817d199a021c04e92930826108c6d58db319a20ada051c19b1a3604a46cc81251a020b2402b80550ade15b40c98d63042e028c0b8817d07d20fb46978ccd1b5636cc0718087269a4ac20c9c1251a02015c02a805f0ade15b42b581f30f321e6c3af819319ce064469780e30e660cae043832982fa33320c9c1251a02064c191c08b063305c4697431383b235520c9c05900ae01542b7856d25121ccc6d380e3032634ba183c51d02cd0bfe38d8dfb0b3a009c19e40ef896e03ba17ac35704560cd49b7426184960984424421f80e6087c11c814a85db09cc7dc414b8296087c28b850f170632aa10fc2ed02aa087c0a580731b0e143c5ce42ed80e64b540a585172846088a154c26b1859098637683ff0bb5087e0a593b5043e0984574839702b10986287814a843f0ccc13e814b276a15e457781d711ba1e943f787b3043e31ca0aac72f0445052e2bc850100ea052c5bd8ad10d2a17dc19d827d14c60d540aa414b95a214041308c63068a075c34a814b14c501d603a8c62843f12ec154407380e60bb46878a4e80e7145403982ed0a0215e403a8c630832298a039c07302ce087c28c8c62843f01cc2bc850100eb0b3c03a407385ea14545ff82ed0a0201cc3a48c0080e72ffc302821f26f201cc5af42f58a2a143c5f742ed956a145456842e5845609f41d08cc910761ed4417837727310b763548e9e859f0b3c16b426185ae098416e935f18c10b7616b83490d150b5e13086330d463184566939114be505c58f833f28950b3638d815884c3098434c81590e52040416b82cd02cd0b5e2a482a0859f09846cf8349113618341508166859b0d2c9d842a18a220a5e28a810084a7121c0e4424384a601fc063400d801a28dc16b8a3b0a720b32006c2cf14821a9c16b8a3b001a28f49dc887b10ee1c3440e82e5147212942888a3105ba0b3c5208a3d0c260b5c51d86eb0d324ec4988826f06622844135938f0bea092c22f8a331fa6026c0c08183260a090c72085cb05420a5c42b42e5859e290416b8a3b001a28f49dc887b103a14ec13585f5049628ca006c00d0e4e28fc51a82cf148226944338f492032380216eca3f0a3a28d2006c00d147e28d416b851d14750b5e16b8a3f0e5200365c1826f001a28f216bca350a2e149c51c42cf946a0b3c51d853d14720b5c29e851714710b5e51f92d50a2a28c2167c53d059b28e42878a34858f12842b586ab1b9907c60f88a6285770b4c5f742b983da29d2159c51102cd0ac61698bfe82cf02440b18bcb0e02058c5e58a4306ba500c048416382c62f2438d80910c5e044452141638df214cc7d44091978e024431381630e424dd20b1c2b1178a2c1c521809102c62ec40b385430d11059e0b3883f0e823d9a0b1c54501230ac45218bcb02c60d745e48bc7068616ac0484163978e290c5e582b1178a1a9434583310e4e1814159867d271a058a159c4bd05a50ac62d28bc6855b1a74143804d28490a6e353873c84eb184c15d415384c2054c14d8c4682a70ab40808261188a054c5b7827504c231140a98b6f0e4216ac61f868d2676336458c42ad8a66311c130829b988a054c8408b6e84c3054c5b7829b188e0d5c130834d158a46cc817887f0d7e31042d282b084c3098462282ad0b3a) (ReplayFast.packedGroup 6 0x38c043931880f312f402780491b56011468d84bf119a36ba019c0491b56013c0198ccd085615ac12483e70b460eca027c0491b5633042b5804f1b6e01e401a8037049234046aa86b30dae02ac21c407980f206a404e4079813a339c03c8d01008a346c06f80851a7a339c6d980491b5601546b087850fe21dc491d84bd014645446d740a387aa03da03cc0851a7a36cc02a817700f2333204ecdb3008a346c69780e3013a339c04580c0813b021469e80451a3634bc6d980c3009236ac04e8087199a153c95584bd014636cc0428d3d00aa35843c287f10ada15ac1ea80eb077d02760228d1b01c6011c2b7856d0e661e1c0428d3d1b6601546b04085809236ac0278db707d236cc0228d1b008e01542b7856d0292021469780e3013a333401980bf010e1ccc3988751015a339c064801d040a1d141ea92ad22c236ba056c0451a36038c060409d809236ac0278db707d205fc94280491b56013c6db83e9019e02140a4856b085e15642c58ca1113608041014085809236ac0278db707d2021425e8de4810b011468d81711a02037c01a80470ade15b440787730e6605cc66680850322339a027c09d1a7a36cc0278d01008a346c05680e3063102b66d9809d1a7a013c68080cb19ce02b40668171065634ba066c0451a36011c2b7856d00821dcc0668732819736cc04e8d3d009e340406580c1019b00cc19440c1817201246d580451a36011c02a856f0ada1ccc0608773087a11040878daf097a42aa065c04f06463402027c0491b56011468d8047006a037c02784bd097e02b46d78ce7215602e421e80c1010a022c66681731a5d03062b7856d288d013e0228d1b07ba203c3bd880b0a96013a04ecdb30186154404e8d01096e011494e8d1a815b01246d580451a3612f425f80a3a4e236ba04ecdb30aa2030c1ee80491b56011468d805503721e143f880631b5e4acc2098681087a42ac25e92ab19c2027469740638ada15ac25f83c08093012c6db85690ada0124051405f8d6a13fa025c6dd1b7501263f687e50fae1e7c836876f00920f4403083db07b20f4c6db8db31b5e012c6bc805f1a02018c06680d319ce33346b392a3049e10f46b1928f005a191a02fc77100bd018e0228d1b0ade15ac0a280f9169a36647dd8d6280bf011468d925501f60bec091404b80920f646d983db1b6e1f5c3b780451a36015401d814509263402024c0491a7a1f943b880451a36017c6db80ed1a02051402580c1018604140658d791b66358c6978013015a3662025c0390fae017c6db80451a36011c02a8063009603846bc404b808a346c02380550fae00e4031820500be36dc0768d01028a062c6d9804b19ce0fc46e2404b80be36dc0768d01028a1fa43aa87e50fe200e407b8daf009603446a08ccc81ef15b42b58441077d03b63eb876f008a346c02a849281c3084409140cb817602760bb8ccc80bf012469e8797102e0154259854d20f901263f280390091012e3eb80451a36011c02a83e313c2081403180b9018a339c75f8d788093011468d80470ade15b40ca819f1a5e339c071805a808b066c0258dab007215bc2b68d3d009234040d781b1034e339c6d38d2f008a02d404580e127e21ccc3ae835524d5012669e804b1b560124660856b01ca3c3425e84cf035e06c40d38f0f09ae136c6db8ce71b4e34bc6d783db016a022c16087e30ebe27e49448d791ac63e8c15b85d08097012c6bc819b0362017c69e40978ada15ac1eb8096812b0e3c2288429240a166c0e883950639017e1bd8da680b7022c39840578ece4482027c05509e1012e2ca819b009e012c25e8d3d1b6636dc2a883dd018636dc0768d3c8097015c673804500923c346808035033634f46d9804f1b6e15441ee80c30096366402a919900aa1b9c107820b1aaa01664518d6280af066c69e804b1b3206b404a404f8092330409f84cf065a0482025c13d034a36cc02a80d50196034469e8ce7199a1b8c6db83dd01ee01840688ccd0196339c04280d51a7a02c409e8db3009215440258d01202a0a540d392011a5d012e0248cc10ada15ac78684bd1f461a7415583c31b5e0f043b192868093015402c8db70096358c0c7813d05be369c02d8dab009208141048d79009e00ec06a80cb01a236cc69e8ce7199a154412a8a068093017c680803500b636ac0c7804b1ac6012402c8db7059201542b7856b03e61e7c04e821d023235e409d8db307ba015c3a3413b87ce036400b4119831e027410e82c90ade15ac0258d6303e61d3c02f8d01006a016c6d582df1b4e012402c8db700aa4a846d983e702760dec69e409d80b636ac0c7813d00b236dc6aa809d07ba36cc01d82251af2121408c4193a2ae046611d8ccc813b0b242b7856b0096358c0f9818f00be1e7c680803500b636ac09e804900aa1d1c05881a480b7063c0258d6300b634040728119040e465c6aa405b80b236dc1ed818f05be369c0258d63059201542b7856b0972016c3f687d70f3e1dbc0fb825519ce068c04e418f8096358c02c8db7059215bc2b58d99041607cc3cc8797031e34040c98dab07b6016a0c9cd990096358c10582c90ade15ac0f987990f22063c68081931aaa43bc6d641938ade15a414e81d8831f36640258d630416330408c8dab1f4604e605486b701550466164856f0ad6012c6b181f30f321e5c02c8db70ada))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c889829500ae39dc0018e67024a011c78985cf006200040628211022e36b47934009800a3cb402b8e770006399c06f81251d5235843c287870ee21d9c40780fb097a3a2c02e4005800a000c0c3800903423c8a004c3ed01ae052400e80571cee000c73381250022004c0218957039207140008ed71d8e00240278e2c8023015c73b80031cce3c4c31b85cf043601e2002c005097a000c73380571cee456c008802b1c1210ac04e402b8826015c73b80031cce037c092810f0ee6418c07a80ac8023001425e80571cee000c73380df024a043c3bb87610e060fb40158e09002202b2015c0f3242d00469518d67087a097c9fa80d91de900160ca83ed1d1616547ad4003800a02c402b8e7701c600ac00180371e4d000e0088f2d0006001402b8e7700723cbc83588cd1e5100e62b18a54806f001401580571cee038c0088f2d000600dc0088f2d000a05f4704842501ae000c0a080571cee011c095906b07b612cc79483e1089e007402c880c806f0124797402b805600dc716402b8eee00140088f2d028200ac01d8ef480571d8400280111e5a035c0a09239104e3b5a008c0371c5a02e405d8e85011600ac001800500ae39dc2ac8a551e4e00440558e092526452c5324011800a00dc7168501002249f40424011800a00ac2ac80371c5a000c21e84410a8e3ca40d08010806f067c002402b81563cbc1ee8e09017e108c22f906f01763a1495687590ff211cc21e80571cee1d543ba80e3000641ac79490ab1e4e10cc2598166800700140b880571cee3a14071802b00063c9c25e800502fa38240438f2f00ae39dc020877320c60164949402b89ee00140b88e8500063c9c01c84bd00ae39dc0238dbf02fa38242128339012e01647898037255a04a476387550dce00c410880008007001405985591b7e001405983e90282017c0be84c7000600ac87c84d102f6106a001c17d07d24c1c72f869b0b6610e40348409000502ce0558e091e5e12f400280b100ae39dc071808700821ddc3b080050282067c0d08e2d1e4602cc6b3928904a23b5c77a80d5042a3dcc1ef83e71e524a1c79640bb82e20012058c1711d0902ae0be8004812f0f6c1e98f2f09963ca2040c8cd1e4d001602b8e771d52049c04b8f2f01023a140028549011e4aac0dc84bd097e1e2479490710ace23346b88f26800b3aa404b80811d0a015c73b8f2f024e153408084b31e4e02ac0028aa881573cbc02b8e77097a12fc8a88f288103025c7978ea9015615340bb87031c1202ec02b8e77024e06e40af81a90f0e1d4c0408e2c81573aa40478549012e3cbc02b8e77024e06a471681b90f0e1e24831907102ee382407a8413084a3c9c9598af51e51025e04b8f2707d2051405881890dc600f47ad40979d5202ac047854900ae39dc04b84bd25563a14058c1770161025e05585551e5a10741ec8ea9011e15240a280571cee049c05881771d0a49ec34084ef040a028c7948441012e38b2058c0ab0aaa3cb4754808f0a9238240c480571cee049c0dc878720c6040c056c1a91c5902ae0a28f6b1d5202b479680c30162015c73b84bd25563a140bb8e09084602aa056c1451b7e0fb427f805f098e03040a280ac816305147548dbf0a9e3cb41f684ff00be131c05880c187920ada058c1451d52153c79680ad80763d6a055c0571cee049c0dc92ab19c23a140bb8e0881470b2402b8e770dc63dec138409d89763c9a04bc3f11e71023e061808f1e59025625b8e6680c702ec0318e08811f02ec05a808f1c1238b423d9132811f02ec05a8e09248e38b2042c17d1c11015e0cd80568103104c93c40579d52015c040854d1e5d015e02b808183623c8c37188a880af02047548f2f026a015c0d88f0d034e06bc7918e851c5a0ef412a8ed705c222a202bcf2f1d5204d40428e67034e3a140dc80570f0d02060408e67099e3cbc26d8f2907ae3aa425e808509d502369c980008103137426b8dbf01ca0adc0404085816a06bc71640818362386a03cc3770001018e05a8e2d011e030c6998f2c80bb39dc7548f1302660bec0864037806e07540b8817d1d0a38240718059011a3b5c09b841a80b302cc02ac19f1c59013e0ce81911e463a1416a85ed0f3a14aa025c04b02a61484649404b8a2a146462d4031843600c2024c3ed0ac6162a022c42b07ce034c02e8603243500ce0228d1b0066340406f804b1b6e01e40208773008a346c0198d010ece012c0778db68067012c6db804900663332024c079009e01246d580451a36455c0be81771b5e34f469783d70102018a019c04f009236ac04d80331aaa016410e805480b3026c0198d5500b201246d580451a3633042b7856b1b3202148b48589005a0e4c1c782af03c223d46d7830b02720f5c03185990fee358c3cf8fba810b01243358daa80b3013c0248dab040a01546cc820b00b101560a1919701ce4b040c44033809236ac02783e7006608341078d791b3203640e940338066153469e8171010a34ba019c033009e01246d580451a36011c2b7856d0ad602746cc80551a7a035c0a0817107d634bc6b180e3010e1ce4369405580f200cc02780491b56011468d804700aa330405d8097022636bc16482d1012a358a04ec079006601246d5804f07ce011468d804700aa050c07c803b016235e404b81931b5d021603c8033008a346c023856f0ada) (ReplayFast.packedGroup 6 0xd1c73e83310bea184c5c086a71d6e478203cc2850d3a39f408e80791716145c5b940df845208ac0068229044e0d1c50b92eb2602008206dc34b0019035e06b8d871745035e2fa80d90a76035c61140d9812e034a06bc46903d22a12069c0d301ab09ac98f40d394c6143c53a40b3a15e09bc000826b0165033617d81fe812f032404b8b830e360034065c25f0179025e38d833f012d032638d8295062203247a78d1e81931c6c5c190af01922fcc288853d191503265c1871b00ea0bfc135901f000102be0eb870d015e0032062c515059d03061b092d31ec220aa05fc2cf16f502ee00a801e816b0b4c5af40b384be2a0203ac53300e9025e1a5800280eb2ea496a80970f6201d401e852d05a501d63d880970a022ea439486f9005e145416b80750a5a02c435384a5016605645bb40b393122b3462983810f9e50c2058cea516d902b61ab82f081570d5c1ae800c812f149c04b8d9f17262ea4647872927da4212051c74314e9025e6cf872927da025c5c18ba90a4e1ca4381833125aa14b4169815306ae26246458add05ca4bb45f040979706149c3948097171d027613785650001025e088800c812b2624047c06505a5022e33482ce810f0d5c3ea40858e362b82040cf4b0e1d01e6361841680e718549c7406b86861992034c2f906620dfc1b8406186e216041ba837b1dc100d612f8a5e803b007418783d1052a00d2010c021167e0184034402180422e0c59e4069966600840178b3c804300845a08069059a2cfa034c021168214cc0308b328043018c0108073160226240328b0e80c700840398b01152a2cfc035839c80432c740108b3f0d1e018c43390ba80434c445878069166611b43098063004101ce30980731666018459f806304d621249ee8d87161d01ce54a8d9f167e3d8c035c06310cd01a696a8d9f161e262458040639e92500c1ae8a2880c3147458e405d8c76191418e4059809a0164143896f064d0166143805902ba09b4068818880a308c400f404d809a0c340838904809b16dc34e80510d6a0132028c06b050e017400e848100a10176143848700a3017c028805d057e0c9c11785ab03bd017e2a381990f4d017614386f709a501661108812808f05140114035808e00d45a4404d850e0134193405582ba0622025c1431f9500f60398bf6805f16940178b83007a012c5c1852d005e00f461c8c5b0d5615ac11c81670dd6186402a85ab0a4631540a985f907f23f8c5304055970600bc01e8c09170614b4017803d187208e40b383f50dd6316c355856b14c24e5c300886b10f5012e2998c62807b00bc11c81670a32149c0a9402f97061cb423c82390a5a015427e84fb037e14c437185a50a4e00bc01e804b00ba0c9402c839916ce07442af405d850a0a3402e402f97061cb402a81bf0b6e00bc27e80c70dc616ac4b78f5b1c8606cc06d818300be4c041a78cf1050a3e1c02c405f8b4a14c4025405d869e08fa02cc5310b4a012c35b906080ab015402e83090e5a016202ec72d047201742b38483092e390c396805d0ace08e4241849700aa43ac5c18f5b06ce0d3a02ac05f09061694025cb83047214b42938533009619f402a851710aa2c2c5238bdf0d422ed202fc72d0ace01762da85b7036901660e180c680ab015433e4057846e38ba02acbb918022c4c52686a117f5012e28a8521009631a464c8a73182e1a84597404f80ee06dc3a940498932368a021c26f02a101061a78865000500ee96f859e807302d494e4037862235a2018c641084d00ae35b812e80273fcc82740118d5a1eda005c607086100265598b5d04822932002c6b500f61b92001c003000a018c754400580aa001479780571cee004425f8f29000602e405b8f2d1dea1574227920280070014004906f0012001479784b500121524005801300563ca41f080051e5e015c73b80031cce037c09280471b7e035c7bc84950826004425e84e721560f1c89b84591e4e0e2c312880d074600743eb81470ede03fc14a84df0b9d00ae0028f2f00ae39dc25f80118022004e0028f2f00060252005c0131c5a001479780571cee000c733843d0056113c79484bf001500ae00480051e5e000c73380571cee139c274915a802700240cf80050b7900260028f2f0006399c00484b70023015c73b800322b6399a004c0051e5e015c73b80031cce037c0928047097a12fc794800901fa1dac008928324da0204796401180ae39dc0018e6701be049400480fd0ede202c0028f2f00c213ca004c0051e5e015c73b84bf1e5212f400191512711001602b8e770006399c09280050a920024754808f002206e43c287870ee21d9c92a80fb05fa1b8c7894011800a0024754808f0a92015c73b80031cce049401a80470b2e00442aa8f2c802300140048ea9011e152402b8e770006399c09283d51e5206e43c28771101e495425e80a2801306fc002c009000a3cb402b8e770006399c06f81250022004c0c881731c5a0e447044013800a3cb475480c30012015c73b80031cce037c00940118012001479680571cee000c73380df00223aa406180138a9e3e5a008c009000a3cb474280571cee000c73380df024a03f4078876520da1df40cf81a11c5a3c8c045801106be280a008c0b924d500260018e6700120fa404e4009800a3cb402b8e770006399c06f81250012162c25e810f0eee)) (q (ReplayFast.packedGroup 6 0x1c9c351868b1e860cc415d80b100e631fc1728b8880e712f403a810100c2023c007801100d21a643938f430a2a0aea034c4bd00d202c4169860d00e501a625e801b00ea023415d851500d2320a046c0750d324ec46c383311e562e545cc93b9015e21ea008c01b00ea321c10f8c9e801f023c030807502021a6425e860917060234007807300224ec46c380cd195203545ce40cd866201d40808f2b1732031638093b8816b17d46fa4073897a01d457480b105a6361c076401180ea04045c186090d3212f400d82bb21aa168c21d8073018a02d45ce8363002102d600d80750a2a02d42488b88818b006c03a8c83018a2e62008c075016a329453f8b3b067e004205ac01b00ea145474c40b1803601d428a8ad680e70ccc34b84bd00ea006c9e086ef04fa3cac652856b0d561d3465485f500e5003e00d86c5001d023603a8b8304de0232047c075087d018603a843f00ea018400d8c87097a4c4414b82ba80e701d4135881d0b46039c318406180c201d425e93110576040400d851500d3037c536406180ea12f498882bb069a1a2c080807500361454641403f909e0082015c37100c201a41bc83831dd5006e047860d0a72006c0158073007e14ec33485f504d605d45b1824b10923d24a09800c811f00fc03a85390b0e00ac00d86691706146c05840738cd201cc01f8b83170901ce01f8b83005614ec039808f05ea14e4606408f807e14e433e407380560d5c01f8b830a76104c29c8ad320f6303201fc02b097a01cc05a808f00561a9c05a900910f62074494803e816b00fc25e802b016a0b4c17a8072816b01cc01f8b8300564c4485388771ebe02d4a188acc816b00ac01f90a710f240cc43d8fa50d324ec4198931100e619a4353801b17061c24375807509ca345c0b687cd0b4608ac7e88cdd20ca2bac50d8259088a5062039c03f0cd200ac00d84bd170601cc853887b10f21c3481980b505a64c445bb8aa309ca345c5ac85a3173e4ba400640b580362e0c03986690a362dda039c02b00361a9c804887b103a00fc2348072807f19a401586a7170614ec01f8b6904d617d4309900925fa21ea01fc699007e4ec419893110c1a12f45c1802b0a7602d40ba8f2b157902d65c1802b0a7602d201fc4bd00560b4c3348b83003614ec01f851b016b0254603403f8a362d8200dc03f00ea14e4015870926220aec5c1801b0a760bd405a403f8a7201d45c1801b005614ec01f80b5812a306a01fc07506ae0254572943f18d5006e03a86990a7219a4015853b16fe2e6435385f504d61c2c00d887b08be00fc38686c72762026c1988f3d001900ae03a80b50cd203a405a866900ea2e7403a80b50a76307c29c80cd00562ba45c18ca901ab035453f402b869a2064142802a819b01d459d8ddf17061f44654881d019a2ba498889290575033603a8b83195209ac0668b3a81af45e486840b5970603bc05a93110a7219a429e80d7170e2b5463d85f508d207a453540d782be02d429e80ef1eda4c4433480f301ae2b445bd8c6101aa298a06bd31101ae23b44748aa715f203ac1aa8a1e81af139419880f5175a01cc426884b20661e8c68b8b590b46035c297800c81eb1a5c27286ef04fa0b1c07a80f70bea07a454440f78b4617d40f4930d150a08ac03991af212503d665d85a3274e32d2079c15f016a1834203853d01de50242568f6d262219a422f84690d8e10c46308bad15f2060427286ef0d2e09f41638cbb0b464c1c986826f0cf503be0af80b50c1a101c7b683312812127c98885390cd214f429d8c0b18222dac5c18ac104561bbc61682a90d2e09f42fa80ef08be1b1c218809b0736091c3d287ef201e31cc61485a3184503be2fa81e914b102d629e853b016a302c28d8bba816b14e429e8075016a30ec28d8586816b14e4334853d0a7601d407780f301ea2e0c1b9851b056202d455a8bf711ba46bc03940f581e614f429d8b8300ea0dcc2d180f50ffe20740398bff108e32ea07ac4e51022345c28d8bfc81e703bc334853d15a2059c5bd8b8318c207b453140ef8a7219a429e834d22ee206434585d71d22127c343802b01de03cc4cc899518c22dec97980ea81e715a4349851b162a02d2077ccb5004227a45d189ed06a603aa076ca9f02ea2b92075c22b066a1bbc30a846904d64e3c2fa884b10a63d7c3d1939b0fc2430c18b930507ea0ff4200838905060a049a681fa81cf184465240518522014419740e58a3e147404840db8696037c34c93b10cd24e4451380c5144501f61ae870680f3057403e406384ea01e40318ffd01b601d41358613172a4f744248f4927722e0429c85111715036e03c80630d324ec4169811d16ad01e6031861300423fd443d881d271e01e403a846d172a0404334851518fd01e634c807527620b4c5f381670a72143c5ee40638c260cc403c806301b6008497593c315da0d2c55040db81b6038e1a5827501c3003406fc7012825036e06d806300f2184c1a78701023a3f0c3538c7081b701e41ae8a8306ba0d5c06d4063869a018c070807901be09d45d040e180f20d5c1a38ba081bf047403c86130e023f0c353834d18e101e637c80df066209ac384862f00f20d3c37b815d1ad60084146836702b21cbc0df86b71eaa0a3ca1a886f0e1a4c1404d81851f4604246f386d5064101e637c80e100f2018e6b5806281c3) (q (ReplayFast.packedGroup 6 0x3c55f4151801e329a0a5c00f1909050e00789d28283003c4e7413f801e2e4209ec00f192504ee0078af68273003c6314137801e298209ac00f167104be0078ae68257003c6514129801e32aa093c00f145904960078b168247003c5cd4121801e31b208cc00f17d9045e0078c1c8227003c53e410f801e2a3a086c00f18f904260078bae820b003c65e4103801e31e207fc00f168d03f60078cb281f3003c61540f7801e2a2a07ac00f185d03ce0078c0081df003c65f40ed801e2eaa074c00f182d039e0078c9881c7003c64a40e1801e32e206ec00f069d036e0078ade81b3003c57940d5801e2ee2069c00f149903360078be28193003c58940bf801e2aca05cc00f16b902ce0078bfa8163003c64640af801e2a0a056c00f1841028e0078bf4812f003c5764095801e31c2048c00f1741023e0078cae811b003c590408b801e3152042c00f18bd01d60078c5a80d7003c61c4069801e2b3a032c00f16f1018e0078c0880c3003c4c6404980520a440f5832f081a103c149801e808f38bc05c8f34808705040234041801e01aa01ec00f0081006e007872f0085004630386291f720374176400f802200f4007806100920d3498880750202006c0a98167066a00cc0318da918c1018e30081f080c3004401e800f0092006c03a810115a22e0c0698c608093006c05f400f8022003c00d82cf0a862db41668c370b561e9c3d78c3506a20bc4561403d802200f402480610036054c031902f10fe1c445c1941680c750c45c18acc80c3006c1678b8316ed0126008803d26220d34048868b0c02006c0a983f9059e2ddc19a829914bd00f6008827501160382008c0110092361c01e806100ca0382030c01100921c9c01e8d8700c2018c0348b9f001a4ba4788941280d31c9c0349431205e21fc00d87430c421c446454069803601d4538850f14f5018e008931100921c9c00d807500d10186008931100921c9c01e8d870e36006c03a806300c201a6572850f15b9018e00d807520ea2e62030c075010e414a01ec7270e36006c03a900326221c6c6c38075007a2e7406a8ae8807b4c4438d801b0a1e00f2024d069002100f6570808d012a0182012c3f707f6163a008cb83004a004401e80490036425a024c011004a00f400780490a36006c03a858716a614fc13a8be480930044012803d0036146c4a0894516a62ed407582cd0bc900f600d807517b62e246418989087e321a012c0110d46009400d871b0139009600886a32722003c00d8075004a00f42c38be116164bac03c8aac807b003c00893910d46009400d8075007a31946418b2b25d601e456b403d801e00449c886a3004a006c01e8c67165a1ad41568add05ba29c201ec61304d64f744248f491fea036a012c01b00ea321c28d8be48023004403a82a0802301d4008803d0a1e2abc5aa834d1b522fac0128b0d1bbe40bc43f8ff5010900961158075066a43a418281d5004a23545f787a106ae184c812403d8a1e003c03a8587002201e45574011801e01d42c380110a1e1a8c5f5808f17de4bac08e8b0c80231a5c14a800f00ea161c251801104fa018c0518069009216ac01e8c19015a2fc2024c6bb105a0d448d98049012d01a613e8697094602bc5fc8c1917fe01a404b40af859a09ac2fa822b04ea2ff40bc85411775028e008807517062fac13a8085887e2fba031c011052a01d403185a50b462fac5f392ed087e0d5c0a54063810a169406485a317ee018c5f940858b4a01a63a18a4b052a0b349768357043d004603a850f16a9003e5c1800f002202140518069015e143c63040af8036143c06980be8147003c00880690a1e144434c871b1e86058a042c00f002201a4287800f002201a4159931100224774568800f0022143c034c01b010a01a4988808d23ba2b82046c01b1b0e41a438d8c8f01462e4a034c08d00361c6c0348be4811b2e0c00d809c810b15e40468085012a02bc5c180b2815f1c6c00d8be50e4e0ae464b40958d3e15e400d8f430e361c9c06c8c96810b1a7c00d8095262202147a14095811a025400d87270e36325c5f28ae104d608ac19a834d015e2cc487481d511aa1ea44298cec815f0cd4115826b20421f4440e8cec812b182400d93ad1706056456e408da612006c5c9871b0b560272030c69f00363d0c984871b17250046007801b002201840469309170603145c7408da6122e0c28780c516ed01ce7eb93b880c301cc00780610a1e1a9c1ab870f10ee3d7c25e94311706025456640618036054c039801b0ac201845c18adc80e72064008c00f002212f46c382d3003602ba008c011001e01cc25e801b011a4c4416980af8a2201a2046c699097a006c54e851105a64ec45c180e3154501ce34c8011001e12f4039851105a64c449d88b83066202343098621143502361ab86a70e1e21dc7af8fdd094a1714375887905162164046831b015e14149cd40af8bea4f6a046c5cd062901ce34c84bd003602343938f4300e5023603084bd00362b74988807385a601a628d815280c31a9c1ab870680231a9c00883570e1e21dc7af94308023003c0088061003614440a94061801e12f4169860d0022361c5c1889b16ee0cc42fa93b910f6207400682a31719004625e85610a360b4c287860d0036361c5c1889b01c62e3a007c4bd003601d434c810100c2023c007801100d2) (ReplayFast.packedGroup 6 0xcfc070d0d121c21f7a06bc0270c2e03840928163271e0bec19f80d681c3009c0708d07209a126c77b8d8906b2038c0c040e181c203b4287808c81db0d646bf80e38452081a070c1811c9e036a068c52703ed003e017800e819f42dc091404b8de6012a05bc7231f7d029e1a18d7c81071c8c0f0408186ba08ca025c607085900d630581db0105009e0138081180e14c40254027804e020452f4027806a0ffc02580810c46029c61b8027010202dc2998c60816f1a9c2ff835d270e196480840a78a5a012a042c5130201012e042804b006902160408100806b00d40408152806b00d4040853d18c100d604087090a4e065c13780348103009c28e80810a66021405380cf0a4e009c1a1868f0df6219c7a4853101a202dc60a8c6720aa04745c740d1804e145c8538c14819f17fc01340b78a2e009a053c533014d021629380270a2e0212053c39704450216013868f192e2cb401386a906b64e1c3108a708103009c34785171906020404280270a2e320c5cc80b7004e020469a8b36810b2cdc013806d15ca0bec7fb8a7a8103009c28b8c830a422fac0408351010a31ac34780270a7a14ec65486a70686083a042c0270a6e469421a8ca9173201445724081804e145c641852117d6101c0408b99274a219c7a480851952029c05bc53918d5029e853853b1835021601385170a7a320a040c16503d5005e00b8002804f009c0a88081010a038a013c52d004d020629c8027804e02042a280ee8103029c07180b701da02040a7810306ae171c86140b782ba0202013c081029e040c07c802701de02dc42880e2816f02dc0b28080804f009c07f8019016f03e4040814f020603b405380e307fe47c44128823205e21f405b80ef019e04ec93f80f6819f009c07f836d0cee020205bc6a70c3e0d5c7e140a782be020604080ef014e14cc0a840a7810a038c040853d01dd02162878084810302043848549003502060a8853101ee03e405b80ed041a187c08186a71f8621ec7d28709035a40a4053801b0a9208b43538fc310ee3d7c33086670e7a0cd443f87e110f240cc79f8081070e06e410587c503f902de30f81030d4e08347e18879016e1bac01380ff06ce0a34148826f035a35fc35b917b22760bdc09d8085039e3e8c25086971d7a364c72940b783ce040c353873d01ed019e14286b709560c1424f84c505e5009e0818067016e03bc1b5854501f24d7c09d827b05f603dc13781ad1d660d64771802701c102de384801b02061abc05b80e301ee0d943108fc310f63e943758f6701c214c407c83ff2832168c07e40b78a4e1c2400d406780ce03bc08186af01da0d8438788771ebe377a033c5330a7a077c0a84059850e0afa025c50103bd00e603f801d82fe143c09b4017832a3ab41bf8f190096005c0bb82b525e9005e734801d032a3ab41bf8f1904420cc40c680d100b2019c00b8f370cb639e425b8039035238ba02cc04b032a3ab414a8059034e39e202cc12d01f6444c3b387871ac23cd41f683e11e6e12fc799404b809605c402c404b9d5a0dfc78c804b00b3074c00e833123ee016405b8f1906fe3ab40b9801d25524bd205bc331003a01648fb822103ba447c97a405984ba24147a086db00b10076000801d047a383200ec15b0662299c75686e31e6e051c00080cf02fa05cc7348e87096e04c4890876520da067c0cd8e2f1cf203c405b926b0592098c12682170039056e0ad8f18836706cc9f0420fa78e478a078ce7901e239a201ac035000108361ae80f684130d0c00142078bea09820fdcc9103f5081634d86e50b56065a0e5c347000506be1b487a70031046e347810080ff1474289815280ef01fc03b84f904ad01462e18877067644ac8118f5c804f1b7c81b4019840a081c1b4828d0a661bcc38a8209004e0574871832f0a8614f408d805103363d542ec8fa3030a006427f928b19220fa47cd847e803306bc0cd8fa304de083417084a70726072c00c84bb096e3bfa106c26f25fe1f749818aba804f0574104820706d214cc885804921c63e8c080826f0a8a066c0c281df004e19ec1f7918884130da40d685332726057402485130ac900d61358034840f175436f820582ba43ea101c27312dd08061a38058817302e40b3851d0a2e2d542938b5283ff143c0b340839fb2020a04ec1ff013a1cb464380e70a3a054a0ffd357013a039c0ff8b93066e00042d58c8f0d1a20f443781530f1a07fc5c9822b01ce0cdc2ca88730afa2f920ffc20103fe1cd4570420189aa07fc570834714ea0a1c12f80e7068617fca1282270c7a446c0a941ff840221bc38681ff013b05547f7809c84033d8c07341ff94ea4ba42d58c8e83f7461c13640bd835a02f20fbc53d0a72008a0f9c48104a507c619a8343024507b637490da809f057c024400f801e013a004c00f001107a6007904882ab003c0aa41e5801e1f4a0f0c00f284500de007803683bf003c6a541d9801e07920e9c00f10c901c600780708397003c81d41c9801e3a820e3c00f1cd507160078a568387003c9c541b5801e1d4a0d6c00f213d0696007908c8347003c84441a1801e42520cec00f211d06660078b02832f003c3974193801e32720c8c00f137d063e00789ba8317003c4c84189801e2d0a0c0c00f165d05fe0078a7282f7003c5434179801e28720bac00f14d105b60078c0e82c7)))) (q (q (ReplayFast.packedGroup 6 0x13c028809f013a02141a18055286a21b404f805115a22c8c027809d043e315c2d18c5d03da44742968c3a813f0d0c02a80b3013d0156028868f0d2202d402a8a9b1cfa2b4205ac0330622028c05a83ff0d221a3c32c865700a217c45689011017102d6347804f02a502ce05980aa814702d400181110596028c02881750a62302a05ac0a300a202fc05a80b702e502d605f82670c2e01442f88173016a0a7c4258630816b014405a40bf81460d0c2f880bf0b9214b429880c516c502fe73e80b980060032051c0a700a314cc2a2804f003217c403f80cf020209ac341851710de304c40e9328809f14f429380a6806700cc9aa4009809e014408c800901e614f40ff80cc80a3013c004853301e5013e004804f02ce014428e8bee80a3013c00485272855013e29e85330369002602880b910ee1cec02780530662002488d8166809f028c0da404d809a013a051c0a3005d02e602894130005028e02880a301670d7400140a382ce06bc004405180a202cc028802f0172059c00485f10c261a9c71f405181720d5c05180bf0cfa032400480b900a20c1c55740c9886a06d205fc00910d202e2051c0b901460d84004827f2776059a051c0090bfe02e43d68a228013028c064941510f63e940698009014603247b380fc80130024384801a8147028c05f80d50cfa042c05c828d06ce034c35b87568217035433e80a3017e15840b340d5814602fc08e80b904b6034a051c009050a046435b8305014610d4036867d0172059c35383570e1e21e48198ff102160bcc0f3873d01a5028e0da80098a4e033406980d501720cd4296867d0d4e028c06489f70e7a002443d887903ce20748198d7b050a1adc18280f705e6192487540d58a5a19f435380a301920a341b38ffd01a60cc439e81e7271a44ea059c52d0cf9028e2988527019a0b241ad86a901aa4f64296867d094a21dc43d902b01920d6c35486eb01aa16e4017814f024a02fc49980a30b46216c059412590ee3d7c0648ddf01720d1c01990d281fb03ec05940e180ba1b92065c0ff0b5d02f607080f90d62391204dc06309ca05b2008c0fb002101f628f816a809b0d1c026405580aa01f430b829f0107212c8e5407d9cfa298a02ac00d024a00cc02a8575016a032c57f40559f2245ec08f80b503ce0a6c5b64033817a03f40418033001a049404d80b50082015432b807c813706cc05a405586a2027a019c35102b20d0c019868f013e05d2019c06d0006029c133834323021ba40df834702ba01540a980331cfe026c28288ea824b044400640b582ea2dea041c0bd0106184c1a88125016a3fea0dbc73d03ce4182041c083003503f605e80fd003603f405e82750107020c0b941b386a206ba07ec0bd036605cc1a88fe7109617c407e8f9d016d06ce3098351154906be3478343013d06a69e18134817b06a438b80bc835b143c03241a986da006429e853300fe0404347851716564cec5c441a7845617ec7a84027a096009a027c04f004d029e31780a6803318bc00c401b8c5e006a0cbc1f3004d002e0058026832b080401340bd8c5e02f2088c62f022100460088026801f003c013405f80be009a026c04d004d017602e8026805f00bc013418d8486009a0bac62f03d105ce317822282b708e40134007800e009a009c013004d012e025802682ab37dc0134151a4e6009a0a3c1c1004d04ee8508026826306dc01340318062009a096d041004d031e0638026824f0f3c01341258c5e06b2087c7a7004d040e2d0802681ff16ac01340fd8c5e065a07dc5a5004d03e6390802681ef1cb401340f18c9e009a077c64d004d03b6322802681c718ec01340e18c4e009a06bc625004d0266303802680f716dc01340798b6a009a038c653004d00e624380268007007404c904b000600e41a1807114fe4d541a885a514f241142d58a7680e3026439681ca807300e403680028093040428b8a6c8007057404c800306ce00bc02480708007038c00e83430132412c03c8a1f145e1a447b1886d0f660a942d5800280f300742ff809900f2283c03d85a5143101ee06b8eca80f300742ff80991ec6219c7a4807906b6169480c8a2a80f3007434880991d9601e42d28a7880f3007404c8ff90a2601e429d85a514a501e62d28a6e80072a140eb8a1e8003000c000807b03f5013ea128201037a080a00ec01d26aa0dac0878351003a01e404c8347284a01342f485a502f644641da81b30389007604c801d2096043a00ec0e30226007403c817502f20cfc3538099009e05bc1a881270e1e09ec17d80e081c700bc04c4079813204742a18127021e01e40bc82fb067e09eca0a80e190f21ecc16285ab015d0266013801901320564296819681330064070809902aa02dc11140e18032043c04c8175018a009a04cc0270c26026407082771429038604c8343004e17c430986a723c21a4406bc68f142502669aa809906a2009c380940281971c048f740a7804e065c0ac409980320d9c1a88027013200640878347041202dc0aa4099821e28bc04c8a1e803314f4299801881331a4499f401980e209bc013826701ae14f42a2802701961c8c9af80190c2e03840718469014e1a44347809881c710642898ab881c3045475540d781960dac29e85450e46009c9af81af01ae070c097813505f6038206bc02701ae11a40e3816305f6) (ReplayFast.packedGroup 6 0x3436286df01f603fc07780e30106144c0d280890c321a9480c887b1f4a40ac38983b5012e021c80c887b0f1a213c815844b03ce02bc6f8803f051a4182043d01910f61e3442780870121025e04b85fb016605e47a9902907e60ffc052845d02c5022628980d90a26023c687817a8107020c1a185ff0166022456d89ff1911022635286190686411c8228ad88107036c0588d0f02fd01ce040800c809f027c02780730a4e0032039c0730103146c004403b8032026406b803b03f2040c05d40738032013c0ad800d0a72502429d8089093e01cc27280fb10c20202038c5110011013e041800d003201c40ad804e8107143c0384037833200dc0414027804e0c7a055c02704090276013809c806f009c01b40a7804e0672051c027164502860138546813f009c09c4089804e0432041c02702110206013810480e7009c07a4071804e039a033c02715a1017e0138c5680b7009c5bd4053804e302a028c027187501260138c5c8067009c5314023804e0dba006c0190066003402480fb004e32940118df916b1008e0118027194a0d7431080528047009c65286a904ca2cd2006c027004600cc001800d14a229fa024c027009229fc0198651017101260118539009214ec0114049804e00cc374802300924e0c028805b173a31bc574827d24fe1f3c0f1810080b71a9430e80539f8621dc39d834300a5014630e834300a21a947e188770e76014e88d810080a3009c0248b9d18de307c3df8b3b004e0a1463783bb0d56187435b830520c2079c2c9897c809301b4013861d00922ba4352835d1cc64e1a024c0270c3a1a440248c6f0d4a0b6a024c1010d561a4430e86e9094220dc024835d0d224e1a024c02702de2cea019c0270252044c1ae80230066048c029812b0d7e21fc3f0887b1f4a1a9412f873d1ece079c09a806d051a1adc0e1838505f20d9c1774033804e04a4089835d062207c411686212292097c1c28f3f02663eac0d481410286008c37a80190066198c141827d2222350c39e812f10f621e40f3820b086a3e9481980fb060204841408067205204ac3e083b900b500ce01380230252044c18881f10c420a2c080835d288214e40904023804e0144188938300460124094811300a604ac019813503de09fc310822d0d7e3eac43d88791f4a1eec0404033804e04a409586a5022608b418893830d7e21dc7af8033060a0a1482e81e70e79001608f869d060a001407f8b6480a7006407d4049804e01247e64051819e009c01186b5055a070c08e80b904be0144094812f026a188481f4051804e008c00c86b5055a070c08e80b900a22ba4a168b3a80a3097c1148621016603fc0288ae30d52091401081d71525008e011802700a60c4419a938300be01266fc804880bf048408986a713ee08b41208877025e3d7c8108317026a09e435b8305036d008e00c805301721884059805f0046052c63285ff0d4e046c823405f80a607c40e183430e6a048409a86a70e7a03ec0f7812a804702e412f822900a6008c08a8121025e1a9c9cb887b0e1a424c07f81928047009c02980b90202145c067812100e60d1c3538e9d0045014e0138fcd0251009e00c8543004d010e29d8531010606d2015c53b1b09009e013810e802f15240158043002e00ac013836e80870fc4745402b80a601ca00bc0190112017c04f8017080615242a3401780321524044805f0096010c0a4818703a615d400c8ea30a9e00ac00b80711c75027e2a4805f0032101c02580430292057c0c340898112032c15e404ba30e13fc0a383e90015009e02f81ab0a6614f401384130369009e00c80bd004e012c004405f8a8a0064299853d00be03e401e404b8112006404c86b101fe03e42998015030a02840c683f103f63a2c723804a8113041c0984085836a026407f840480e70064039802f0dba00440da4083803207ec0964073805e006402f4055803203fa028c5ff15c6411a017c019005d00ce0978d230245006e4398008803300640ac803302ea006c02880df017101462fa826b0c260d5c8218169066a08ac4c487d9109245141c28389271e022409980c322e9013e28a80088037013c00c854900350066019804f003214f4028813f0a66143c0914051809e006429e8533034215140288117029607c430a83ff0bea08ac08983552736020a028c033009e14f40288033009e14f42a2835500aa143c07440558a1e063c0c880ea80a3143c0bf40338066013c028807300c60154080813700d20194234826724fe1f4440e85ba80e7013c019805100aa0064053405580d2018c299813900aa01ac30a807280ab0154032801902720474975808c80ab01042a1813880a314c42a280a68083096c09b4033809e00cc032804100c6151413a81388083013c019806503160184020805102a6149c08080eb06ae14f409c40518066019411585f5031601841ff91bf027214cc08080eb06aa04da027c34301460154a1a88671e920214019804f01563fe2027c051009e027428b804f00a202740428033014617c45bd850714c5021604f8051009e027410f80b518ae2b4404280a307fe0d0c02a943510ce207c437881d0e1a1464004860b016e053c53183430be2141c9b08b7b08be0d9c6a68234816f17c405b811d16f607d453140b7a3e230ea05ac051013e05d40ac408580a2027c027809d0a2e)) (q (ReplayFast.packedGroup 5 0xcc3df804880230064027806704f60bec00880ff0886017a008c04f004e1ecc43690ba800f013c006853900fd000600c8007009a0064008800702be0004006801d01ca00646568cf5061a04c200ec019000e1a74008853902be007401b8009080e32b402586790376041c83c802b030900760118007002214e4875830519220072003c03d0022001c01b8008800f00640af86f5080e43140148127000e03fc45f930e806f01f4000401d803203ec35b828520c2031c109898480230004002c07f0019000600280010369001600c8001000a00440504005803203fc25e80050a8200dc02c80050002007201bc11d0079007600e804f001a143c0348063011a022c7fc861f05f609ec16c869510f2456c3d981d7054d007600c804f01b603a40c08ff910f21eec07d813d1b9605fa007c04100d1001600c8001000a01dc00780c6800b0064002801d032a000400680a1008643ac01b81970046055a01bc01921d606540068037018e008c01c8156806f041c0a68e4d001a165419e4005803200740ca8351006e001431f401d803206f40dd80c68003006407f800d009e000400e835d0a7643c443d878d0a7200640af86f5009e01e407d803f008e002404c8407218a00a418e8b4b000e4c3a023c04f10e6018c035902d00e9000601e8001008e43ac0114047803200040d885390dc6324402386b701fe031c0838fc6808f008c000c019009e14ec29c80fb0346057c00685010c7e00dc0f28e8710fa1cfc02e84e30dc60f3478c804706fe01bc00040478aa63ab422f819f0336011c717805713d639e202ec5390c7e00dc02e800d037a196a02ec0190a7614e4006863f006e3cdc04d818d0cf250240048463277a3cd202cc0b3009d00fe0478095115a02b2016c0a903063bca00dc0190036013c07b800d0043144c04e401b803200fc07b800d0dbe01ec07f86dd01e203bc010807f003604fc2b8834700b24bbc0b881608037006407d813d0c3203fc05885fb066a4f0c1459043030220bc142857f03aa017400d81528043006407f802d285e020c07d80f7001a144c01f86df014e01c402e8279050a06940d6833506ae08ac06083170312023401087cf0d4a128c883405d80322614098402d803203dc01f86df00f203bc144802d05860afc0c18084805b006404180f7001a144c01f80ff1f0e00b41a8917b006d00b600c81cd007e0a2401680f7001a144c03c80ff01de03b402e848d0bce0ec4218807180e2003202ec01901ee003404180fb01fe19fc02e83f30a1e021e0328075034e022a041c019007e03dc36f807900f603fc07782870ae20d1c15f92ef02ee021201fc01901ee) (q (ReplayFast.packedGroup 4 0x38407792c91f35000e03e800b00d6000c0368019000a002c2808055031601940308357220621dc7af80fb279e430c01280868007000c002800b001e0192001c00500160034001806905ba0232006c003000a1adc14683670eae01a2005c019001a000436f800b0d6e057c00880ff0102006437a80010132101c656813b002a1a1c25684af063a007c0e89060802300640af8011195a03fc45f4011803203fc8e0400b8022002c0e9801300aa22fc00680dd010200642038151002e23c40be80d080170034000801300aa22fc040801902ca1bd42038151001600a40184013a81201ca008c00d00aa0204003c01900021b7c37a8099080e01b400384ab095a004c45f80110059001ea04801900da000434384ad0026008c45f801d1e1a057c0be802a800b0034027851d000a01440038033009e0d0c000825f0452008403384350035008600c804f0d2209140eb80ff00bd0016003804f004200147b18867093205bc02d927f00650016002804e8043013c0068021003212f400380670e6a016c18282850d6e013c00686f5060612b425780e50a7600ec8308053006601240f383551f663f9c41c4007809e003428e8006803b006404c86f50dbe101c1618155002304ec04940078032001c027800d01460144008807f0a7601b4029805b01f6) (ReplayFast.packedGroup 2 0xbc001853900360002001c00100360064002800b00060c44036816f0a7602e42bb90f101f621dc0ec873b000e3d8c5618acb1521001e7b18ab68007006400080030012101c36f86f528121a1c257800d009605240a2815f03920614003801d130a011401a400d8032101c00086df0dea19c433c84ad0156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33686 : (runProg 6 (evenMask 217) (s33686,get4 s33686 0) p33686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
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
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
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
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h46 h64 h78 h79 h86 h87 h96 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33686 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u87 87),Z4708,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1887 53),Z5707,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6821,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3910,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1253 57),(R Z5299 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2062,Z5818,Z2062,Z2062⟩,⟨(R u121 Z2941 121),Z7337,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4340,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1418 u60 60),Z5425,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,Z6129,Z2295,Z2295⟩,⟨Z3206,(R Z7666 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z692 78),(R Z4564 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1620 32),Z5553,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2585,Z6458,Z2585,Z2585⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R Z5208 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z5741,Z1937,Z1937⟩,⟨(R u53 Z2821 53),(R Z6958 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4220 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1308,Z5334,Z1308,Z1308⟩,⟨(R u57 Z2086 57),Z5843,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2979 121),(R Z7443 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z543,Z4388,Z543,Z543⟩,⟨Z1476,(R Z5471 u106 106),Z1476,Z1476⟩,⟨(R u46 Z2365 46),Z6206,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3295 124),Z7735,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4600,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨(R u116 Z2693 116),Z6514,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1095 22),(R Z5234 u87 87),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1984,(R Z5763 u106 106),Z1984,Z1984⟩,⟨Z2893,Z7070,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z351 4),Z4258,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1337,Z5372,Z1337,Z1337⟩,⟨(R Z2210 u47 47),Z5914,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3040 121),Z7506,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4481,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),Z5498,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6314,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3339⟩,⟨⟨(R u79 Z791 79),Z4644,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1789,(R Z5665 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6570,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3861,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u22 Z1186 22),(R (R Z5275 u87 87) u106 106),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2031,(R Z5785 u106 106),Z2031,Z2031⟩,⟨(R u57 Z2921 57),Z7123,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4298,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5396,Z1375,Z1375⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u124 Z3097 124),Z7633,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4516 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,(R Z5532 u106 106),Z1566,Z1566⟩,⟨Z2497,Z6406,Z2497,Z2497⟩,Z3386⟩,⟨⟨Z914,Z4678,Z914,Z914⟩,⟨(R u68 Z1851 68),Z5683,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),(R Z6686 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z4720,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z5715 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R Z6847 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4190 u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1270 121),(R Z5306 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,Z5823,Z2068,Z2068⟩,⟨(R u121 Z2945 121),(R Z7382 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4352,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u124 Z1430 124),Z5445,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2332 111),Z6142,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3211,(R Z7677 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4574 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5559,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u116 Z2602 116),Z6469,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5216 u87 87),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u117 Z2835 117),(R Z6981 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4230 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1313,(R Z5353 u106 106),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z5849,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3012 57),(R Z7452 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4402,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1496,Z5480,Z1496,Z1496⟩,⟨(R u111 Z2432 111),Z6234,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R u124 Z3302 124),(R Z7753 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4616,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1738,Z5580,Z1738,Z1738⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6534,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3826,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1101 22),(R Z5251 u87 87),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2003 u47 47),(R Z5768 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u116 Z2898 116),Z7087,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z365 68),Z4272,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1341,(R Z5376 u106 106),Z1341,Z1341⟩,⟨Z2219,Z5982,Z2219,Z2219⟩,⟨(R u124 Z3085 124),(R Z7538 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4488,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,Z5505,Z1533,Z1533⟩,⟨Z2454,Z6330,Z2454,Z2454⟩,Z3353⟩,⟨⟨(R u1 Z814 1),Z4656,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5670 u106 106),Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3874,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z5283 u87 87),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2038,Z5794,Z2038,Z2038⟩,⟨(R u57 Z2929 57),(R Z7144 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4309,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,Z5402,Z1384,Z1384⟩,⟨Z2253,Z6062,Z2253,Z2253⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4528,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1592,Z5538,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6416,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨Z922,Z4689,Z922,Z922⟩,⟨(R u68 Z1859 68),Z5688,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6725,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),(R Z5194 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1919,Z5724,Z1919,Z1919⟩,⟨(R u53 Z2807 53),(R Z6873 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4198 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),(R Z5317 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z5828,Z2076,Z2076⟩,⟨(R u57 Z2953 57),Z7425,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z517,Z4364,Z517,Z517⟩,⟨Z1447,Z5450,Z1447,Z1447⟩,⟨(R u46 Z2350 46),Z6174,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7692,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4583 u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1692 65),Z5564,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R Z6489 u64 64),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3776,Z35,Z35⟩,⟨(R u117 Z1069 117),(R Z5223 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1971 u110 110),(R Z5753 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7010,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z334,(R Z4236 u87 87),Z334,Z334⟩,⟨Z1325,Z5359,Z1325,Z1325⟩,⟨(R Z2131 u106 106),Z5856,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7473 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,Z5487,Z1500,Z1500⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6258,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3317,(R Z7775 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4628,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1762 u106 106),(R Z5653 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u124 (R u116 Z2706 116) 124),Z6542,(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩,Z3543⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,(R Z5261 u87 87),Z1137,Z1137⟩,⟨Z2009,(R Z5773 u106 106),Z2009,Z2009⟩,⟨(R u116 Z2904 116),Z7108,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u68 Z372 68),Z4280,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,(R Z5381 u106 106),Z1349,Z1349⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨(R u124 (R u116 Z3089 116) 124),(R Z7577 u64 64),(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4496,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨Z2472,Z6354,Z2472,Z2472⟩,Z3372⟩,⟨⟨(R u65 Z849 65),Z4666,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R Z6628 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5288 u87 87),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2050,Z5805,Z2050,Z2050⟩,⟨(R u121 Z2933 121),Z7229,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4314,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,Z5408,Z1390,Z1390⟩,⟨(R Z2267 u60 60),Z6082,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7646,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4540,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1607 32),(R Z5544 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3422⟩,⟨⟨Z938,Z4693,Z938,Z938⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5693,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2755 53),Z6742,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),(R Z5203 u87 87),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1931,Z5732,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R Z6931 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,(R Z4212 u87 87),Z225,Z225⟩,⟨Z1299,Z5328,Z1299,Z1299⟩,⟨Z2080,Z5837,Z2080,Z2080⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7434,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u79 Z525 79),Z4376,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1470,(R Z5465 u106 106),Z1470,Z1470⟩,⟨(R u46 Z2356 46),Z6190,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3259,(R Z7704 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z737 79),(R Z4587 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1703 65),Z5568,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2648 116),Z6493,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3786,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1087 22),(R Z5227 u87 87),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z1975 u110 110),(R Z5759 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7030 u64 64),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4248 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5365,Z1331,Z1331⟩,⟨Z2151,Z5864,Z2151,Z2151⟩,⟨(R u121 Z3036 121),(R Z7500 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4474 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u22 Z1505 22),Z5492,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6302,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3325,(R Z7807 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4636,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1779,Z5661,Z1779,Z1779⟩,⟨(R u116 Z2715 116),Z6550,(R u116 Z2715 116),(R u116 Z2715 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1153,(R Z5267 u87 87),Z1153,Z1153⟩,⟨(R u111 Z2014 111),(R Z5779 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2916 57),Z7113,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4290,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5391,Z1364,Z1364⟩,⟨Z2230,(R Z6028 u64 64),Z2230,Z2230⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7604 u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4508,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1558 32),Z5527,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2487 111),Z6364,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3380⟩,⟨⟨Z888,Z4672,Z888,Z888⟩,⟨(R u4 Z1831 4),Z5679,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6652 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z5293 u87 87),Z1235,Z1235⟩,⟨Z2056,Z5812,Z2056,Z2056⟩,⟨(R u121 Z2937 121),(R Z7264 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z440,Z4328,Z440,Z440⟩,⟨Z1394,Z5414,Z1394,Z1394⟩,⟨(R u124 Z2278 124),Z6114,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,Z7655,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z684 78),(R Z4554 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1612 32),(R Z5549 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,Z6453,Z2560,Z2560⟩,Z3428⟩,⟨⟨Z958,Z4702,Z958,Z958⟩,⟨(R u53 Z1879 53),Z5698,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6800,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z969 u87 87),Z4714,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1900 117),(R Z5709 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),Z6823,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3914,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1254 57),(R Z5301 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2064,Z5819,Z2064,Z2064⟩,⟨(R u121 Z2942 121),(R Z7342 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4344,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1423,Z5429,Z1423,Z1423⟩,⟨(R u46 Z2302 46),Z6130,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3207 u110 110),Z7667,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4566 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1623 32),Z5554,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u116 Z2598 116),Z6462,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5210 u87 87),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u46 Z1939 46),Z5742,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2822 53),(R Z6970 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4222 u87 87),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1309,Z5336,Z1309,Z1309⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2981 121),Z7444,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z546,Z4392,Z546,Z546⟩,⟨Z1479,(R Z5472 u106 106),Z1479,Z1479⟩,⟨(R u111 Z2429 111),Z6210,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R u124 Z3296 124),(R Z7740 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4604,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1734,Z5576,Z1734,Z1734⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6530 u64 64),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,Z3528⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨(R u22 Z1097 22),(R (R Z5248 u87 87) u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1987,(R Z5764 u106 106),Z1987,Z1987⟩,⟨Z2895,Z7071,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z352 4),Z4260,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1338,(R Z5373 u106 106),Z1338,Z1338⟩,⟨(R Z2212 u47 47),Z5954,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3041 121),(R Z7511 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4482,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5501,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6318,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3341⟩,⟨⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1805,(R Z5666 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6582,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3866,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1187 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2032,(R Z5788 u106 106),Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z7129,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4300,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5397,Z1377,Z1377⟩,⟨Z2242,Z6050,Z2242,Z2242⟩,⟨(R u124 (R u116 Z3098 116) 124),Z7634,(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4520,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1568,Z5533,Z1568,Z1568⟩,⟨Z2498,Z6409,Z2498,Z2498⟩,Z3390⟩,⟨⟨(R Z915 u86 86),Z4680,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),Z5685,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z6688 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),(R Z5716 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2785 117),Z6850,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4192 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1271 121),(R Z5308 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2070,Z5824,Z2070,Z2070⟩,⟨Z2946,(R Z7410 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z493,Z4354,Z493,Z493⟩,⟨(R u124 Z1435 124),Z5446,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2334 111),Z6150,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7681 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4576 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1659,Z5560,Z1659,Z1659⟩,⟨Z2611,Z6470,Z2611,Z2611⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z5217 u87 87),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1963,Z5748,Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z6991 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4232 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1317,Z5354,Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z5852,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z7456,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4406,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1497,Z5481,Z1497,Z1497⟩,⟨(R u111 Z2433 111),Z6246,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3304,Z7754,Z3304,Z3304⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4620,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1744,Z5582,Z1744,Z1744⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6537,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3827,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1102 22),(R Z5254 u87 87),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2004,(R Z5769 u106 106),Z2004,Z2004⟩,⟨Z2899,Z7095,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z366 68),(R Z4274 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1344,(R Z5377 u106 106),Z1344,Z1344⟩,⟨(R u111 Z2220 111),Z5986,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7545 u64 64),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4490,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1536 78),Z5508,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2465 46),(R Z6346 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3355⟩,⟨⟨(R u65 Z840 65),Z4658,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,(R Z5671 u106 106),Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3875,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 (R u22 Z1197 22) 32),(R Z5284 u87 87),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2039,Z5798,Z2039,Z2039⟩,⟨(R u121 Z2930 121),Z7191,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4310,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,Z5404,Z1387,Z1387⟩,⟨Z2264,Z6070,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7643,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4532,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1595 79),Z5541,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨Z924,Z4690,Z924,Z924⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5689,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2752 117),(R Z6730 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5198 u87 87) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z5725,Z1924,Z1924⟩,⟨(R u53 Z2808 53),Z6889,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4200 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z5320,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2077,Z5830,Z2077,Z2077⟩,⟨(R u57 Z2954 57),Z7428,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4366,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,Z5452,Z1450,Z1450⟩,⟨(R u46 Z2351 46),Z6178,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3237 u47 47),(R Z7696 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4584 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1694 65),Z5565,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z6490 u64 64),Z2639,Z2639⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5224 u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z1972 u110 110),(R Z5754 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2882 u52 52),(R Z7015 u64 64),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4238 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,Z5361,Z1326,Z1326⟩,⟨(R u46 Z2147 46),Z5858,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7474,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),Z5488,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6262,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3319,(R Z7781 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4629,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1764 u106 106),Z5654,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6545,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3832,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,(R Z5263 u87 87),Z1141,Z1141⟩,⟨Z2010,(R Z5775 u106 106),Z2010,Z2010⟩,⟨Z2905,Z7109,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z373 68),Z4284,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1355,Z5386,Z1355,Z1355⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u124 Z3090 124),Z7579,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4498,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5524,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6358,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3373⟩,⟨⟨(R u65 Z851 65),Z4667,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5675,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),Z6630,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),(R Z5290 u87 87),(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2052,Z5807,Z2052,Z2052⟩,⟨(R u121 Z2934 121),Z7232,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4316,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,Z5410,Z1391,Z1391⟩,⟨(R Z2268 u60 60),(R Z6098 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7647,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4546,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1608 32),(R Z5545 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3424⟩,⟨⟨Z941,Z4694,Z941,Z941⟩,⟨Z1871,Z5694,Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6781,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R Z5204 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1933 46),Z5734,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2818 53),Z6934,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,(R (R Z4214 u87 87) u106 106),Z228,Z228⟩,⟨Z1300,(R Z5330 u106 106),Z1300,Z1300⟩,⟨Z2081,Z5839,Z2081,Z2081⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7435,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u79 Z531 79),Z4380,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1471,(R Z5466 u106 106),Z1471,Z1471⟩,⟨(R u46 Z2359 46),Z6193,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3291 124),Z7707,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4588 u106 106),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨(R u116 Z2649 116),Z6494,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3501⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3787,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1088 22),(R Z5228 u87 87),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z1976 u110 110),(R Z5760 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z2890 116),Z7038,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4250 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1334,Z5366,Z1334,Z1334⟩,⟨(R u46 Z2154 46),Z5865,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3037 121),Z7502,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4476 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,Z5493,Z1507,Z1507⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6306,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3331,(R Z7822 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4641,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1782,Z5662,Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R Z6565 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3839,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1154,(R (R Z5269 u87 87) u106 106),Z1154,Z1154⟩,⟨(R u111 Z2021 111),(R Z5781 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2917 57),(R Z7117 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z384,Z4293,Z384,Z384⟩,⟨Z1369,Z5392,Z1369,Z1369⟩,⟨(R u111 Z2233 111),Z6030,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 Z3094 124),(R Z7611 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4510,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1560 32),Z5528,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2488 111),Z6370,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3382⟩,⟨⟨Z899,Z4673,Z899,Z899⟩,⟨(R u4 Z1833 4),Z5680,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6654,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),(R Z5294 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2058,Z5813,Z2058,Z2058⟩,⟨(R u121 Z2938 121),(R Z7277 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4330 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 Z1395 32),Z5417,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2285 124),Z6118,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3180 u64 64),(R Z7659 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4556 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1614 32),(R Z5550 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2577,Z6454,Z2577,Z2577⟩,Z3430⟩,⟨⟨(R Z964 u87 87),Z4704,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1881 53),Z5700,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z6805 u64 64),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z970,Z4716,Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z5710 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),(R Z6828 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3954,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1265 121),(R Z5302 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2065,Z5821,Z2065,Z2065⟩,⟨(R u121 Z2943 121),(R Z7361 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4346,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1424 124),Z5430,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2304 46),Z6134,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3208 u110 110),(R Z7672 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4569 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5555,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u116 Z2600 116),Z6463,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R Z5212 u87 87) u106 106),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u46 Z1942 46),Z5743,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2833 117),Z6972,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,(R Z4224 u87 87),Z281,Z281⟩,⟨Z1310,Z5338,Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z5846,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3010 57),Z7447,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4396,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,Z5474,Z1481,Z1481⟩,⟨(R u111 Z2430 111),Z6214,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3298,Z7743,Z3298,Z3298⟩⟩,⟨⟨(R u79 Z743 79),Z4606,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1735,Z5577,Z1735,Z1735⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z6532 u64 64),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3806,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1098 22),(R Z5249 u87 87),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1990,(R Z5766 u106 106),Z1990,Z1990⟩,⟨(R u116 Z2896 116),Z7076,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u4 Z353 4),Z4266,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1339,(R Z5374 u106 106),Z1339,Z1339⟩,⟨(R Z2215 u47 47),Z5970,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R u116 Z3083 116) 124),Z7526,(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4483,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u22 Z1518 22),Z5502,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6322,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3351⟩,⟨⟨(R u78 Z799 78),Z4652,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1808,(R Z5667 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z6598 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3868,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1190 32),(R Z5280 u87 87),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2033,Z5789,Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z7132,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,Z5399,Z1378,Z1378⟩,⟨Z2243,Z6054,Z2243,Z2243⟩,⟨(R u124 Z3101 124),Z7637,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4524,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1571,Z5535,Z1571,Z1571⟩,⟨Z2499,Z6410,Z2499,Z2499⟩,Z3412⟩,⟨⟨(R Z916 u86 86),Z4686,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5686,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u117 Z2748 117),Z6716,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5721,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R Z6855 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4194 u87 87),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u121 Z1274 121),(R Z5309 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2072,Z5826,Z2072,Z2072⟩,⟨(R u57 Z2951 57),Z7423,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4356,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u124 Z1436 124),Z5447,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2346 u110 110),(R Z6166 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3233 u64 64),Z7688,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4581 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u1 Z1663 1),Z5561,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6471,Z2613,Z2613⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R Z5220 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z5749,Z1966,Z1966⟩,⟨(R u117 Z2844 117),(R Z7000 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4233 u87 87),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1320,Z5355,Z1320,Z1320⟩,⟨(R u121 Z2126 121),Z5853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3014 57),(R Z7460 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4408,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,Z5484,Z1498,Z1498⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6250,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u124 Z3307 124),(R Z7758 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4624,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1760 u106 106),Z5583,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2704 116),Z6538,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3828,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R Z5256 u87 87),Z1134,Z1134⟩,⟨(R u111 Z2005 111),(R Z5770 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u116 Z2902 116),Z7096,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4275 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,(R Z5378 u106 106),Z1346,Z1346⟩,⟨(R u111 Z2221 111),Z5989,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u124 (R u116 Z3087 116) 124),Z7568,(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨Z595,Z4492,Z595,Z595⟩,⟨(R u78 Z1545 78),Z5521,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2467 46),(R Z6348 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3357⟩,⟨⟨(R u65 Z843 65),Z4660,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z5672,Z1816,Z1816⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3876,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5285 u87 87),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2044,Z5800,Z2044,Z2044⟩,⟨(R u121 Z2931 121),Z7227,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4311,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,Z5406,Z1388,Z1388⟩,⟨(R Z2265 u60 60),Z6074,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7644,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4536,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u79 Z1598 79),(R Z5542 u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6422,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3418⟩,⟨⟨Z928,Z4691,Z928,Z928⟩,⟨(R u68 Z1862 68),Z5691,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z6733,Z2753,Z2753⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z5199 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1925,Z5728,Z1925,Z1925⟩,⟨(R u53 Z2809 53),(R Z6900 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4206 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z5321,Z1288,Z1288⟩,⟨Z2078,Z5833,Z2078,Z2078⟩,⟨(R u57 Z2955 57),Z7429,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4368,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1464,Z5453,Z1464,Z1464⟩,⟨(R u46 Z2353 46),Z6182,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u111 Z3245 111),Z7699,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4585 u106 106),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2645 116),(R Z6491 u64 64),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1079 22),(R (R Z5225 u87 87) u106 106),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1973,(R Z5755 u106 106),Z1973,Z1973⟩,⟨(R Z2883 u64 64),(R Z7021 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4240 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,Z5362,Z1328,Z1328⟩,⟨(R u46 Z2148 46),Z5859,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7478 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4420,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5489,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u111 Z2438 111),Z6294,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3321,(R Z7786 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z752 79),Z4632,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z5655,Z1765,Z1765⟩,⟨(R u124 (R u116 Z2709 116) 124),Z6546,(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3833,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1146,(R Z5264 u87 87),Z1146,Z1146⟩,⟨(R u111 Z2011 111),(R Z5777 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2909,Z7110,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z377 68),Z4286,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,Z5389,Z1358,Z1358⟩,⟨Z2225,Z6010,Z2225,Z2225⟩,⟨(R u124 Z3091 124),(R Z7587 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4500,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),Z5525,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2485 111),Z6361,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3375⟩,⟨⟨Z864,Z4668,Z864,Z864⟩,⟨(R u4 Z1825 4),Z5676,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z6634,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5291 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2053,Z5809,Z2053,Z2053⟩,⟨(R u121 Z2935 121),(R Z7237 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z5411,Z1392,Z1392⟩,⟨(R u124 Z2274 124),(R Z6100 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4548,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1609 32),(R Z5546 u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6448 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3425⟩,⟨⟨Z942,Z4696,Z942,Z942⟩,⟨(R u53 Z1874 53),Z5696,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6785,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z5206 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1935 46),Z5736,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2819 53),Z6940,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4216 u87 87) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1302,Z5332,Z1302,Z1302⟩,⟨Z2082,Z5841,Z2082,Z2082⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7438,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z535,(R Z4382 u106 106),Z535,Z535⟩,⟨Z1472,(R Z5467 u106 106),Z1472,Z1472⟩,⟨(R u46 Z2360 46),Z6194,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3292,Z7718,Z3292,Z3292⟩⟩,⟨⟨(R u79 Z739 79),Z4592,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1724,Z5571,Z1724,Z1724⟩,⟨Z2659,Z6498,Z2659,Z2659⟩,Z3503⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3789,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1090 22),(R Z5231 u87 87),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1977,(R Z5761 u106 106),Z1977,Z1977⟩,⟨(R u116 Z2891 116),Z7042,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4252 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1335,Z5369,Z1335,Z1335⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R u121 Z3038 121),Z7503,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u22 Z1509 22),Z5495,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6309,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3335,(R Z7836 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4642,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1787,(R Z5663 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R Z6566 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3841,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,(R (R Z5270 u87 87) u106 106),Z1182,Z1182⟩,⟨Z2026,(R Z5782 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2918 57),Z7119,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z387,Z4294,Z387,Z387⟩,⟨Z1372,Z5393,Z1372,Z1372⟩,⟨(R u111 Z2234 111),Z6034,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7617 u64 64),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4512,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1562 32),Z5530,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2489 111),(R Z6398 u64 64),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3384⟩,⟨⟨(R Z911 u86 86),Z4674,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),Z5681,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z6670 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1242 57),(R Z5296 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,Z5816,Z2059,Z2059⟩,⟨(R u121 Z2939 121),(R Z7282 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4332 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1396,Z5419,Z1396,Z1396⟩,⟨(R u124 Z2287 124),Z6122,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3199,Z7661,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z689 78),(R Z4558 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1617 32),Z5551,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2581 u52 52),Z6456,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3441⟩,⟨⟨(R Z966 u87 87),Z4705,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1883 53),Z5701,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2761 53),Z6812,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z5713 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),Z6833,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3970,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R Z5305 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2066,Z5822,Z2066,Z2066⟩,⟨(R u121 Z2944 121),(R Z7369 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4350,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1429 124),(R Z5444 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2321 u47 47),Z6138,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3209 u110 110),Z7673,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4572 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5558,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u116 Z2601 116),Z6466,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5214 u87 87),Z1023,Z1023⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,⟨(R u117 Z2834 117),Z6976,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z291,(R Z4228 u87 87),Z291,Z291⟩,⟨Z1312,Z5339,Z1312,Z1312⟩,⟨(R u121 Z2121 121),Z5848,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),Z7448,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4398,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1495,Z5479,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6232 u64 64),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u124 Z3301 124),(R Z7747 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4608,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u124 (R u116 Z2700 116) 124),Z6533,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3823,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1100 22),(R Z5250 u87 87),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z1998 u47 47),(R Z5767 u106 106),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u116 Z2897 116),Z7083,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u68 Z361 68),Z4268,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1340,(R Z5375 u106 106),Z1340,Z1340⟩,⟨(R u111 Z2216 111),Z5978,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u124 Z3084 124),(R Z7530 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4484,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1532 78),Z5504,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u111 Z2448 111),Z6326,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3352⟩,⟨⟨Z811,Z4653,Z811,Z811⟩,⟨Z1813,(R Z5668 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2728 53),(R Z6600 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3873,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1191 32),(R Z5281 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2035,Z5792,Z2035,Z2035⟩,⟨(R u57 Z2928 57),(R Z7136 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4308,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨Z2247,Z6061,Z2247,Z2247⟩,⟨Z3105,Z7638,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z637 79),Z4526,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u79 Z1591 79),Z5537,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2506 u110 110),Z6414,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3413⟩,⟨⟨Z917,Z4688,Z917,Z917⟩,⟨(R u68 Z1857 68),Z5687,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z6719,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z5193 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5723,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z6862 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),(R Z4196 u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1277 121),(R Z5312 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2073,Z5827,Z2073,Z2073⟩,⟨(R u57 Z2952 57),Z7424,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4362,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1441 u96 96),Z5448,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2349 46),(R Z6168 u64 64),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7691,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4582 u106 106),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1689 65),Z5562,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z6474,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z5221 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,Z5752,Z1969,Z1969⟩,⟨Z2859,(R Z7008 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z330 u87 87),(R Z4234 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1322,Z5356,Z1322,Z1322⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3015 57),Z7462,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z5486,Z1499,Z1499⟩,⟨(R u111 Z2435 111),Z6253,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3314 u96 96),(R Z7762 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4626,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1761,Z5586,Z1761,Z1761⟩,⟨(R u116 Z2705 116),Z6541,(R u116 Z2705 116),(R u116 Z2705 116)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3829,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,(R Z5257 u87 87),Z1135,Z1135⟩,⟨(R u111 Z2008 111),(R Z5772 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u116 Z2903 116),Z7107,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4276 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,(R Z5380 u106 106),Z1347,Z1347⟩,⟨(R u111 Z2222 111),Z5990,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u124 Z3088 124),Z7572,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z599,Z4493,Z599,Z599⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5522 u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u46 Z2469 46),Z6350,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3359⟩,⟨⟨(R u65 Z845 65),Z4665,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5673,Z1817,Z1817⟩,⟨(R u53 Z2736 53),(R Z6626 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3877,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),(R Z5287 u87 87),(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2045,Z5801,Z2045,Z2045⟩,⟨(R u121 Z2932 121),Z7228,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4312,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,Z5407,Z1389,Z1389⟩,⟨(R Z2266 u60 60),Z6078,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7645,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4538,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5543 u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6426,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3420⟩,⟨⟨Z935,Z4692,Z935,Z935⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5692,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2754 53),Z6740,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z5202 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,Z5730,Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R Z6916 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4210 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1296,Z5326,Z1296,Z1296⟩,⟨Z2079,Z5834,Z2079,Z2079⟩,⟨(R u57 Z2956 57),(R Z7433 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4374,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1469,Z5462,Z1469,Z1469⟩,⟨(R u46 Z2354 46),Z6186,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u111 Z3247 111),Z7700,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4586 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1700 65),Z5567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),(R Z6492 u64 64),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3783,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1084 22),(R Z5226 u87 87),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1974 u110 110),(R Z5757 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7026 u64 64),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4246 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,(R Z5363 u106 106),Z1330,Z1330⟩,⟨(R u46 Z2149 46),Z5862,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7482 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4472,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),Z5490,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2439 111),Z6298,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3323,(R Z7790 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z758,Z4634,Z758,Z758⟩,⟨Z1770,Z5656,Z1770,Z1770⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6549,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z3572⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3835,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1151,(R Z5266 u87 87),Z1151,Z1151⟩,⟨(R u111 Z2012 111),(R Z5778 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2914 57),Z7112,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4288,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,Z5390,Z1363,Z1363⟩,⟨(R u111 Z2228 111),(R Z6026 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 (R u116 Z3092 116) 124),(R Z7596 u64 64),(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4506,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),Z5526,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2486 111),Z6362,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3376⟩,⟨⟨(R u22 Z882 22),Z4670,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1827 4),Z5678,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z6650 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5292 u87 87),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2055,Z5810,Z2055,Z2055⟩,⟨(R u121 Z2936 121),(R Z7256 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z436,Z4324,Z436,Z436⟩,⟨Z1393,Z5413,Z1393,Z1393⟩,⟨(R u124 Z2276 124),Z6110,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7654,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4552,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1611 32),(R Z5547 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6450,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3427⟩,⟨⟨Z943,Z4701,Z943,Z943⟩,⟨(R u53 Z1877 53),Z5697,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2758 53),Z6787,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),(R Z5207 u87 87),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1936,Z5737,Z1936,Z1936⟩,⟨(R u53 Z2820 53),(R Z6945 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4218 u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1305,Z5333,Z1305,Z1305⟩,⟨Z2083,Z5842,Z2083,Z2083⟩,⟨(R u121 Z2977 121),Z7439,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4384 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1473,(R Z5469 u106 106),Z1473,Z1473⟩,⟨(R u46 Z2362 46),Z6202,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3293,(R Z7722 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4596,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1726,Z5573,Z1726,Z1726⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3792,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1093 22),(R Z5233 u87 87),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1981,(R Z5762 u106 106),Z1981,Z1981⟩,⟨(R u116 Z2892 116),Z7056,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u4 Z347 4),Z4254,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1336,Z5371,Z1336,Z1336⟩,⟨Z2198,Z5871,Z2198,Z2198⟩,⟨(R u121 Z3039 121),Z7504,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4480,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z5497,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u111 Z2444 111),Z6310,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3337⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4643,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1788,(R Z5664 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2723 53),(R Z6568 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3854,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R (R Z5273 u87 87) u106 106),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2030,(R Z5784 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z7120,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4296,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,Z5395,Z1373,Z1373⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨(R u124 (R u116 Z3096 116) 124),(R Z7622 u64 64),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4514 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1564,Z5531,Z1564,Z1564⟩,⟨(R u111 Z2490 111),Z6402,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3385⟩,⟨⟨(R Z913 u86 86),Z4676,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),Z5682,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z6672 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1248 57),(R Z5297 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2060,Z5817,Z2060,Z2060⟩,⟨(R u121 Z2940 121),Z7333,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z464,Z4336,Z464,Z464⟩,⟨(R u32 Z1399 32),(R Z5421 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2290 u106 106),Z6126,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3205 u110 110),Z7662,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4560 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1618 32),Z5552,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2582 u52 52),Z6457,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3443⟩,⟨⟨Z967,Z4706,Z967,Z967⟩,⟨(R u53 Z1885 53),Z5704,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z6819,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33686 ok33686)
