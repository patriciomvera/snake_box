import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s17809 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1080983769819512922) (lf 1138821) (lf 1138821)) (node (lf 15906349197) (lf 14899609648) (lf 15906349197) (lf 15906349197)) (lf 12765696388745191309338) (lf 3350935)) (node (node (lf 1155211) (lf 16845553686) (lf 1155211) (lf 1155211)) (lf 100617260679318) (lf 1013431976714764496) (lf 17046757381)) (node (node (lf 3825410071) (lf 120955675049996) (lf 3825410071) (lf 3825410071)) (lf 1646665) (lf 7584194637) (lf 119852807864325)) (node (node (lf 794657) (lf 999887088273063958) (lf 794657) (lf 794657)) (lf 101553901350691461298454544) (lf 16980549813) (lf 131953073193038))) (node (node (node (lf 303109) (lf 8412697194487219961932) (lf 303109) (lf 303109)) (node (lf 1071952929991475342) (lf 8560262131081817030716) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 68725987057755) (lf 3490133)) (node (node (lf 5435957263) (lf 16845684774) (lf 5435957263) (lf 5435957263)) (lf 8389107765) (lf 130307766132933) (lf 131953073381488)) (node (node (lf 12416458905) (lf 999887087736193038) (lf 12416458905) (lf 12416458905)) (lf 15638012101) (lf 7584211023) (lf 139652607565914)) (node (node (lf 15369412773) (lf 127553416003606) (lf 15369412773) (lf 15369412773)) (lf 712787) (lf 2056411) (lf 102266661617716))) (node (node (node (lf 1253511) (lf 139654083772494) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 118761215164496) (lf 12148170899) (lf 12148170899)) (lf 16980353229) (lf 3514795)) (node (node (lf 14027202705) (lf 15235334214) (lf 14027202705) (lf 14027202705)) (lf 4094107681) (lf 1908841) (lf 1135006071204577332)) (node (node (lf 14832328853) (lf 14899331086) (lf 14832328853) (lf 14832328853)) (lf 44535388872717) (lf 132507057856689) (lf 1135033558995271782)) (node (node (lf 3825606697) (lf 7674674284960909033504) (lf 3825606697) (lf 3825606697)) (lf 12544308438262308438036) (lf 3416479) (lf 1144034164199866420))) (node (node (node (lf 1812045835) (lf 1144046262049177700) (lf 1812045835) (lf 1812045835)) (lf 103915996995733) (lf 53332287299617) (lf 3187075)) (node (node (lf 10182836929063844724740) (lf 7231790286609372577804) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 125907571876035) (lf 1941731) (lf 138550948454524)) (node (node (lf 990895282853200020) (lf 999902481301864468) (lf 990895282853200020) (lf 990895282853200020)) (lf 8707800064226900869260) (lf 2056419) (lf 17047142574)) (node (node (lf 1400971) (lf 8117360116132747804708) (lf 1400971) (lf 1400971)) (lf 999917878962176150) (lf 3178773) (lf 139654889652348)))) (node (node (node (node (lf 1204359) (lf 139653010636896) (lf 1204359) (lf 1204359)) (node (lf 1062952877965000844) (lf 120958627840056) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 122610379350219) (lf 3342663)) (node (node (lf 13758505101) (lf 1022413883174158368) (lf 13758505101) (lf 13758505101)) (lf 12416639157) (lf 1013431976446263456) (lf 12483674247)) (node (node (lf 5972893717) (lf 5682272792713718054926) (lf 5972893717) (lf 5972893717)) (lf 7047028807) (lf 16175177957) (lf 126450682937349)) (node (node (lf 123156108083344) (lf 96767089967126) (lf 123156108083344) (lf 123156108083344)) (lf 132506252353741) (lf 16443580601) (lf 1135024765519495254))) (node (node (node (lf 1351813) (lf 8412724216084984234060) (lf 1351813) (lf 1351813)) (node (lf 11879702697) (lf 127555966140476) (lf 11879702697) (lf 11879702697)) (lf 6510321741) (lf 3227993)) (node (node (lf 3288604689) (lf 15235153968) (lf 3288604689) (lf 3288604689)) (lf 16980091067) (lf 9003074085041039229092) (lf 17047076997)) (node (node (lf 12550627475) (lf 8117360104038119899150) (lf 12550627475) (lf 12550627475)) (lf 8560262142083443769540) (lf 16175194287) (lf 139653009899525)) (node (node (lf 6715398561535624495238) (lf 87971265249306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 14430134467) (lf 14020088513050675347516) (lf 1026922981702271028))) (node (node (node (lf 1253509) (lf 8412724223781565628506) (lf 1253509) (lf 1253509)) (node (lf 12550824099) (lf 999920078051573848) (lf 12550824099) (lf 12550824099)) (lf 140202833862871) (lf 3408231)) (node (node (lf 10134659219) (lf 15235481688) (lf 10134659219) (lf 10134659219)) (lf 4765294659) (lf 132506789404901) (lf 123157517230176)) (node (node (lf 10805747853) (lf 7969669061156398088212) (lf 10805747853) (lf 10805747853)) (lf 100344827939109294114947084) (lf 1085498367919587504) (lf 139654083960944)) (node (node (lf 11879653543) (lf 107762877497376) (lf 11879653543) (lf 11879653543)) (lf 12618104419557713788998) (lf 3211529) (lf 1144046258827952180))) (node (node (node (lf 11476770955) (lf 16845471756) (lf 11476770955) (lf 11476770955)) (lf 134702591025317) (lf 1585320401323032608) (lf 3416479)) (node (node (lf 1237015) (lf 87970325725196) (lf 1237015) (lf 1237015)) (lf 8412634141899923931268) (lf 1958115) (lf 112155421147141)) (node (node (lf 2214813719) (lf 107762072190996) (lf 2214813719) (lf 2214813719)) (lf 44535523106831) (lf 1859763) (lf 119859251101786)) (node (node (lf 12550758563) (lf 8117360117232259432486) (lf 12550758563) (lf 12550758563)) (lf 1777753) (lf 3162391) (lf 1008918479200059468)))) (node (node (node (node (lf 1335435) (lf 1135039059975962736) (lf 1335435) (lf 1335435)) (node (lf 97318524477583) (lf 999906882032795708) (lf 97318524477583) (lf 97318524477583)) (lf 122610245001371) (lf 3440975)) (node (node (lf 783705509597364358) (lf 1022438072430329888) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416622745) (lf 1876195) (lf 117659422220374)) (node (node (lf 84628054252200188107210772) (lf 999881590177972238) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 7047094345) (lf 16980484325) (lf 1026938371845161046)) (node (node (lf 12013838499) (lf 8117459187627968741398) (lf 12013838499) (lf 12013838499)) (lf 132506252353681) (lf 16376463544) (lf 1135030263077634144))) (node (node (node (lf 319495) (lf 1144039663368699980) (lf 319495) (lf 319495)) (node (lf 132503030849681) (lf 999920076709396548) (lf 132503030849681) (lf 132503030849681)) (lf 123709890977997) (lf 3440987)) (node (node (lf 10805715087) (lf 1044959920468590648) (lf 10805715087) (lf 10805715087)) (lf 2072765) (lf 108203214782563847118798918) (lf 918833285130780677)) (node (node (lf 14698373275) (lf 103363622961166) (lf 14698373275) (lf 14698373275)) (lf 13758980291) (lf 1974385) (lf 1035953265466703877)) (node (node (lf 1384489) (lf 114359544709146) (lf 1384489) (lf 1384489)) (lf 981902380672499858) (lf 1139548161054703836) (lf 8043699249423435006004))) (node (node (node (lf 1384593) (lf 1144040763819868250) (lf 1384593) (lf 1384593)) (node (lf 33538930286629) (lf 127558113624156) (lf 33538930286629) (lf 33538930286629)) (lf 1144037465621479638) (lf 3309929)) (node (node (lf 10403111059) (lf 16846127196) (lf 10403111059) (lf 10403111059)) (lf 13624729795) (lf 132506789388489) (lf 112162669387852)) (node (node (lf 14832377997) (lf 6936714443421567451156) (lf 14832377997) (lf 14832377997)) (lf 130306155323589) (lf 1085497268139327664) (lf 102266662404148)) (node (node (lf 12416524453) (lf 114359947362336) (lf 12416524453) (lf 12416524453)) (lf 122610110881991) (lf 3326217) (lf 963882482657837132))) (node (node (node (lf 13624270987) (lf 15234875406) (lf 13624270987) (lf 13624270987)) (lf 9002839869819446395028) (lf 123710025212065) (lf 3383707)) (node (node (lf 118207768879251) (lf 96766418878476) (lf 118207768879251) (lf 118207768879251)) (lf 1630279) (lf 1859787) (lf 1026932874152804428)) (node (node (lf 270359) (lf 999920073488171028) (lf 270359) (lf 270359)) (lf 1712209) (lf 1024117) (lf 131953879007344)) (node (node (lf 12684976269) (lf 7674674293757002055728) (lf 12684976269) (lf 12684976269)) (lf 15101272279) (lf 3178789) (lf 139651668459596)))) (node (node (node (node (lf 1597603) (lf 1026932871938031692) (lf 1597603) (lf 1597603)) (node (lf 1071953480082866342) (lf 7969930291925018607676) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 9224362949183415074970) (lf 3244369)) (node (node (lf 1187857) (lf 1044959919126413348) (lf 1187857) (lf 1187857)) (lf 1126003273486385306) (lf 1876069) (lf 125356003614820)) (node (node (lf 14563877015) (lf 999883789201260558) (lf 14563877015) (lf 14563877015)) (lf 14564270279) (lf 2072813) (lf 1026940570868416602)) (node (node (lf 12148056227) (lf 114359276273686) (lf 12148056227) (lf 12148056227)) (lf 1080987069898653840) (lf 1024123) (lf 1135039059170656368))) (node (node (node (lf 1368199) (lf 139652607197262) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 8117540278809540624454) (lf 1466419) (lf 1466419)) (lf 16980353243) (lf 3375457)) (node (node (lf 11879456909) (lf 15235252284) (lf 11879456909) (lf 11879456909)) (lf 466993) (lf 1071984270166999206) (lf 1026919677798285319)) (node (node (lf 12684894363) (lf 114358739402766) (lf 12684894363) (lf 12684894363)) (lf 14698504331) (lf 13577312605488510795824) (lf 139653278638180)) (node (node (lf 7046766631) (lf 127553684439066) (lf 7046766631) (lf 7046766631)) (lf 6241689621) (lf 140204511707358) (lf 1008905279020580916))) (node (node (node (lf 1646761) (lf 1144040764222521440) (lf 1646761) (lf 1646761)) (lf 93091568025196665124454420) (lf 1843297) (lf 3482023)) (node (node (lf 14161240211) (lf 16846225512) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 8855486620552901755048) (lf 125356808904804)) (node (node (lf 14832607381) (lf 7305757411287486660628) (lf 14832607381) (lf 14832607381)) (lf 130306960629957) (lf 2056437) (lf 12215238734)) (node (node (lf 15637881001) (lf 120957017227296) (lf 15637881001) (lf 15637881001)) (lf 122609976631447) (lf 3260685) (lf 139652607950938))) (node (node (node (lf 1206973497100812292) (lf 16845537300) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 100617327796375) (lf 123709890961617) (lf 112159246352389)) (node (node (lf 963870386017198214) (lf 107761535320076) (lf 963870386017198214) (lf 963870386017198214)) (lf 1035937878814244998) (lf 1663147) (lf 139651667558405)) (node (node (lf 221199) (lf 84672461881366) (lf 221199) (lf 221199)) (lf 53331750412305) (lf 2072821) (lf 1008918478394753100)) (node (node (lf 12685025421) (lf 108863462883376) (lf 12685025421) (lf 12685025421)) (lf 15101272217) (lf 3309861) (lf 17047175246))))) (node (node (node (node (node (lf 1204357) (lf 139652607983706) (lf 1204357) (lf 1204357)) (node (lf 846773498378748044) (lf 127555160834096) (lf 846773498378748044) (lf 846773498378748044)) (lf 104576584816600607743361050) (lf 3408193)) (node (node (lf 13758472331) (lf 1022431474957811738) (lf 13758472331) (lf 13758472331)) (lf 1515577) (lf 8302034753247350751392) (lf 98967724531764)) (node (node (lf 5972893719) (lf 14899314700) (lf 5972893719) (lf 5972893719)) (lf 4899528773) (lf 8389501029) (lf 119855827861582)) (node (node (lf 6509830169) (lf 87970996813846) (lf 6509830169) (lf 6509830169)) (lf 101553901350691461164236816) (lf 16443547829) (lf 138550143057998))) (node (node (node (lf 565253) (lf 8855419052257054507084) (lf 565253) (lf 565253)) (node (lf 1450033) (lf 118759872987196) (lf 1450033) (lf 1450033)) (lf 6241869901) (lf 3424599)) (node (node (lf 2214731789) (lf 1022418282294476848) (lf 2214731789) (lf 2214731789)) (lf 12685107381) (lf 134705812644005) (lf 138550143057925)) (node (node (lf 14563942553) (lf 87970459942926) (lf 14563942553) (lf 14563942553)) (lf 14564335817) (lf 7449927759) (lf 1026943869403299936)) (node (node (lf 8412526037914533249156) (lf 6493974574551758274586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 745555) (lf 2056379) (lf 963872586918969396))) (node (node (node (lf 1384583) (lf 139654889177166) (lf 1384583) (lf 1384583)) (node (lf 12550856883) (lf 999920077514702928) (lf 12550856883) (lf 12550856883)) (lf 1135030266232520908) (lf 3424613)) (node (node (lf 1543675923) (lf 16845946950) (lf 1543675923) (lf 1543675923)) (lf 4094042145) (lf 62129454243941) (lf 139650057412660)) (node (node (lf 12684845197) (lf 127552879132686) (lf 12684845197) (lf 12684845197)) (lf 51132727140365) (lf 132507057660081) (lf 139653412855910)) (node (node (lf 7046832169) (lf 101165807632416) (lf 7046832169) (lf 7046832169)) (lf 12544308438262711091220) (lf 3514795) (lf 8855446060660679245876))) (node (node (node (lf 1812062219) (lf 1144052859119042660) (lf 1812062219) (lf 1812062219)) (lf 103916265447589) (lf 1585320401323098192) (lf 3219847)) (node (node (lf 12147925139) (lf 7674512144379207122956) (lf 12147925139) (lf 12147925139)) (lf 125907840311491) (lf 2056429) (lf 17047175173)) (node (node (lf 990895282853200012) (lf 8560136008302017871892) (lf 990895282853200012) (lf 990895282853200012)) (lf 8707854109071898132620) (lf 2056403) (lf 112162669707340)) (node (node (lf 11745452195) (lf 96768029491236) (lf 11745452195) (lf 11745452195)) (lf 972895731106496662) (lf 3195157) (lf 112162668920908)))) (node (node (node (node (lf 1335431) (lf 1135032462906196068) (lf 1335431) (lf 1335431)) (node (lf 1062952877562298508) (lf 14899675192) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 122610379350171) (lf 3375437)) (node (node (lf 1679501) (lf 1022418281220735008) (lf 1679501) (lf 1679501)) (lf 12416639145) (lf 1013430876934635680) (lf 112161864065100)) (node (node (lf 3825475609) (lf 5903633721598635327502) (lf 3825475609) (lf 3825475609)) (lf 5436416069) (lf 16980517101) (lf 131948912164869)) (node (node (lf 2617548835) (lf 101165136543766) (lf 2617548835) (lf 2617548835)) (lf 123709085556881) (lf 16443449529) (lf 1080983769014206554))) (node (node (node (lf 1613957) (lf 8486511192379956658252) (lf 1613957) (lf 1613957)) (node (lf 11879702673) (lf 108864805060676) (lf 11879702673) (lf 11879702673)) (lf 8389402717) (lf 3277145)) (node (node (lf 5436088337) (lf 16845766704) (lf 5436088337) (lf 5436088337)) (lf 1548469) (lf 8707908163813707907236) (lf 17047076999)) (node (node (lf 14698111123) (lf 96766553096206) (lf 14698111123) (lf 14698111123)) (lf 5302231115) (lf 17114718439) (lf 139653010202720)) (node (node (lf 8486285992611741450374) (lf 8117360110635189665818) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430134419) (lf 14020088513050675216444) (lf 1080966177230815284))) (node (node (node (lf 1384581) (lf 9298167939321234718810) (lf 1384581) (lf 1384581)) (node (lf 12550824083) (lf 120960775323736) (lf 12550824083) (lf 12550824083)) (lf 140202699612375) (lf 3424615)) (node (node (lf 10403094675) (lf 16846094424) (lf 10403094675) (lf 10403094675)) (lf 13356277955) (lf 15638257893) (lf 17047142533)) (node (node (lf 12684894357) (lf 7969714097152671875092) (lf 12684894357) (lf 12684894357)) (lf 100344827939107644646129676) (lf 8892402629997261095088) (lf 139654889177093)) (node (node (lf 12416524455) (lf 8117459193125526880288) (lf 12416524455) (lf 12416524455)) (lf 12618104419007622332438) (lf 3227913) (lf 1144052855897817140))) (node (node (node (lf 13624254603) (lf 1022399588314824718) (lf 13624254603) (lf 13624254603)) (lf 134702591025301) (lf 1585320401054597152) (lf 3441021)) (node (node (lf 5838675991) (lf 7674584201973245181964) (lf 5838675991) (lf 5838675991)) (lf 1026930679425286276) (lf 2056431) (lf 963882476215304197)) (node (node (lf 2214813711) (lf 999913476418306068) (lf 2214813711) (lf 2214813711)) (lf 12322920481182758551622) (lf 1728691) (lf 123157785985120)) (node (node (lf 12550758539) (lf 96768163708966) (lf 12550758539) (lf 12550758539)) (lf 6510288983) (lf 3211543) (lf 1026932877709574220)))) (node (node (node (node (lf 1597579) (lf 139654084378736) (lf 1597579) (lf 1597579)) (node (lf 131403519221927) (lf 107764756545596) (lf 131403519221927) (lf 131403519221927)) (lf 9224371956933029675210) (lf 3457359)) (node (node (lf 79174434898054) (lf 15235022880) (lf 79174434898054) (lf 79174434898054)) (lf 833265998702641304) (lf 1892579) (lf 119858445475930)) (node (node (lf 10268893333) (lf 82472901722126) (lf 10268893333) (lf 10268893333)) (lf 7047159881) (lf 15906676941) (lf 139652339130454)) (node (node (lf 12013854883) (lf 8560181045397803286550) (lf 12013854883) (lf 12013854883)) (lf 1080987069898653896) (lf 16376332472) (lf 1080989266572345444))) (node (node (node (lf 581639) (lf 9298239989218691383372) (lf 581639) (lf 581639)) (node (lf 16174686377) (lf 120959433146436) (lf 16174686377) (lf 16174686377)) (lf 15101305051) (lf 3473755)) (node (node (lf 11879456911) (lf 15235219512) (lf 11879456911) (lf 11879456911)) (lf 499769) (lf 131407277777063) (lf 918833289090400308)) (node (node (lf 981886983751221386) (lf 107761669537806) (lf 981886983751221386) (lf 981886983751221386)) (lf 14698520779) (lf 62129454063665) (lf 1035953267681312868)) (node (node (lf 2751782949) (lf 118757591285786) (lf 2751782949) (lf 2751782949)) (lf 6241853509) (lf 1139548161054703804) (lf 8265060178308352278580))) (node (node (node (lf 1646737) (lf 1144046261378089050) (lf 1646737) (lf 1646737)) (node (lf 33538930286613) (lf 15571075176) (lf 33538930286613) (lf 33538930286613)) (lf 139653010940122) (lf 3285391)) (node (node (lf 12013723795) (lf 1859806) (lf 12013723795) (lf 12013723795)) (lf 14161600707) (lf 15638241481) (lf 12482887685)) (node (node (lf 14832607393) (lf 96766955749396) (lf 14832607393) (lf 14832607393)) (lf 114912724033677) (lf 958547) (lf 98967724081204)) (node (node (lf 15637749925) (lf 8117540257918819696672) (lf 15637749925) (lf 15637749925)) (lf 122610110881943) (lf 3178765) (lf 1135019268498227276))) (node (node (node (lf 11476885643) (lf 16845488142) (lf 11476885643) (lf 11476885643)) (lf 9002857884217955877012) (lf 123710025179345) (lf 98965106622469)) (node (node (lf 819738705199775878) (lf 8117414146134136815628) (lf 819738705199775878) (lf 819738705199775878)) (lf 56630687948871) (lf 1859755) (lf 1035940071326973957)) (node (node (lf 270351) (lf 120956211920916) (lf 270351) (lf 270351)) (lf 53331750412365) (lf 8389566517) (lf 138550948774012)) (node (node (lf 12685025445) (lf 101166881374256) (lf 12685025445) (lf 12685025445)) (lf 14564384969) (lf 3195173) (lf 123157785346126)))) (node (node (node (node (lf 7158066364012550996100) (lf 139651667574860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 114361826410556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9224371956382669815962) (lf 3375445)) (node (node (lf 1140973581) (lf 15235055652) (lf 1140973581) (lf 1140973581)) (lf 9224218816401005428890) (lf 57731139018789) (lf 126455515226214)) (node (node (lf 10805780629) (lf 84671925010446) (lf 10805780629) (lf 10805780629)) (lf 15638012103) (lf 1941709) (lf 1035947767908483077)) (node (node (lf 15369281699) (lf 8560280124589605617686) (lf 15369281699) (lf 15369281699)) (lf 1080987069898621072) (lf 1007707) (lf 139654084280432))) (node (node (node (lf 1630343) (lf 1026943867054456910) (lf 1630343) (lf 1630343)) (node (lf 12282405043) (lf 999920076843614278) (lf 12282405043) (lf 12282405043)) (lf 139103322218701) (lf 3408225)) (node (node (lf 14026940557) (lf 16845865020) (lf 14026940557) (lf 14026940557)) (lf 466977) (lf 8781695141208057757862) (lf 1035926877187244037)) (node (node (lf 14832378011) (lf 118756785979406) (lf 14832378011) (lf 14832378011)) (lf 981896882577490058) (lf 132507192074449) (lf 139653278367751)) (node (node (lf 3288670245) (lf 7674638256163890004000) (lf 3288670245) (lf 3288670245)) (lf 12544308438262711205956) (lf 17114808558) (lf 1080962874132250676))) (node (node (node (lf 7379454317793767374980) (lf 1144046261780742240) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 103916265447603) (lf 53332555800657) (lf 3424627)) (node (node (lf 7748434236364146507923) (lf 78074720927756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5167980613) (lf 893003) (lf 125356808921188)) (node (node (lf 14832607373) (lf 7674692292762348781588) (lf 14832607373) (lf 14832607373)) (lf 121509793800333) (lf 2007267) (lf 119858982666330)) (node (node (lf 1433771) (lf 14899478560) (lf 1433771) (lf 1433771)) (lf 118211661586583) (lf 3293453) (lf 1080987068085960800))) (node (node (node (lf 9887797105876965343236) (lf 1022405086409916438) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 101167352135846) (lf 123709890961569) (lf 119855827861509)) (node (node (lf 963870385950048390) (lf 108861046964236) (lf 963870385950048390) (lf 963870385950048390)) (lf 8486466154191170060422) (lf 9224444023323630321834) (lf 139651668025420)) (node (node (lf 188431) (lf 6493974572352735019030) (lf 188431) (lf 188431)) (lf 62127843418185) (lf 2007269) (lf 139651668361292)) (node (node (lf 15906349233) (lf 114361021104176) (lf 15906349233) (lf 15906349233)) (lf 1008925627905540248) (lf 3162407) (lf 1080981570796257366))))) (node (node (node (node (node (lf 1335429) (lf 1080987068354396256) (lf 1335429) (lf 1335429)) (node (lf 1062952877965000868) (lf 103366441533496) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 12765696388194831515674) (lf 3195205)) (node (node (lf 13758472331) (lf 15234973722) (lf 13758472331) (lf 13758472331)) (lf 3825639449) (lf 1013431976714764448) (lf 12215238791)) (node (node (lf 2214797333) (lf 7674512145478718750734) (lf 2214797333) (lf 2214797333)) (lf 5436416071) (lf 7315693645) (lf 123154362794062)) (node (node (lf 15100813465) (lf 7305703369191469744150) (lf 15100813465) (lf 15100813465)) (lf 123709085556937) (lf 7986798679) (lf 1008923975952891990))) (node (node (node (lf 1155205) (lf 9298140910026889052236) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 120958896275516) (lf 7583703081) (lf 7583703081)) (lf 8389369947) (lf 3490135)) (node (node (lf 3288473613) (lf 1022420481317765168) (lf 3288473613) (lf 3288473613)) (lf 12685107381) (lf 128108474179749) (lf 138550143131772)) (node (node (lf 14564139161) (lf 90169483231246) (lf 14564139161) (lf 14564139161)) (lf 15638077641) (lf 16175194343) (lf 1035951066443415557)) (node (node (lf 1324080283297005574) (lf 8117288053041151606810) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 6107619411) (lf 2072701) (lf 981886985428484148))) (node (node (node (lf 1646727) (lf 1144034166481567830) (lf 1646727) (lf 1646727)) (node (lf 12282388643) (lf 120960238452816) (lf 12282388643) (lf 12282388643)) (lf 123710025195735) (lf 3457381)) (node (node (lf 1812111379) (lf 15235416144) (lf 1812111379) (lf 1812111379)) (lf 3825606689) (lf 62129454243913) (lf 139650057429044)) (node (node (lf 14832328845) (lf 5903633724897170210836) (lf 14832328845) (lf 14832328845)) (lf 51132458639373) (lf 132506789224625) (lf 139653412872294)) (node (node (lf 7046897705) (lf 103364830920736) (lf 7046897705) (lf 7046897705)) (lf 1761367) (lf 3383707) (lf 1144037462734798900))) (node (node (node (lf 9597722763) (lf 1144052859924349040) (lf 9597722763) (lf 9597722763)) (lf 103916265447573) (lf 12986944727638820388896) (lf 3375485)) (node (node (lf 12147957909) (lf 81373255860236) (lf 12147957909) (lf 12147957909)) (lf 125907840344261) (lf 1941707) (lf 17047175301)) (node (node (lf 990895282450497676) (lf 103364025614356) (lf 990895282450497676) (lf 990895282450497676)) (lf 8707854107422429315212) (lf 2056371) (lf 12483674190)) (node (node (lf 12550791339) (lf 7969840206738331500580) (lf 12550791339) (lf 12550791339)) (lf 999917878962077846) (lf 3277077) (lf 963882482926272588)))) (node (node (node (node (lf 1597575) (lf 139653279072356) (lf 1597575) (lf 1597575)) (node (lf 1062952877964951692) (lf 7969876248729490063420) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 122610245066955) (lf 3457357)) (node (node (lf 1171471) (lf 1022420480244023328) (lf 1171471) (lf 1171471)) (lf 12416639129) (lf 827491) (lf 11678031950)) (node (node (lf 5972959257) (lf 6493929531958414721038) (lf 5972959257) (lf 5972959257)) (lf 7047028805) (lf 16175177933) (lf 138547525812302)) (node (node (lf 11208532131) (lf 7969840199041750106134) (lf 11208532131) (lf 11208532131)) (lf 132505178579089) (lf 15638143161) (lf 139652607885402))) (node (node (node (lf 122887) (lf 9298167931624653324364) (lf 122887) (lf 122887)) (node (lf 16174686383) (lf 114362363281476) (lf 16174686383) (lf 16174686383)) (lf 68725987057741) (lf 3359067)) (node (node (lf 5436219409) (lf 1022420481854636088) (lf 5436219409) (lf 5436219409)) (lf 16980091061) (lf 9003074083391570215076) (lf 102266661404677)) (node (node (lf 12550627467) (lf 101164599672846) (lf 12550627467) (lf 12550627467)) (lf 6107537483) (lf 16040911023) (lf 139653009899527)) (node (node (lf 8486322021408760414342) (lf 96767358402586) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14698569923) (lf 114852565098911132447113276) (lf 139650460450868))) (node (node (node (lf 1646725) (lf 1144037465284935770) (lf 1646725) (lf 1646725)) (node (lf 1482805) (lf 14899937368) (lf 1482805) (lf 1482805)) (lf 1144037465621479638) (lf 3457383)) (node (node (lf 12013707411) (lf 1044959922884509788) (lf 12013707411) (lf 12013707411)) (lf 13624713411) (lf 16175145191) (lf 17047142535)) (node (node (lf 14832378005) (lf 8117288049742616723476) (lf 14832378005) (lf 14832378005)) (lf 121509793849541) (lf 1085498367919390896) (lf 139654889250940)) (node (node (lf 15637749927) (lf 108862389141536) (lf 15637749927) (lf 15637749927)) (lf 122610110882003) (lf 3260681) (lf 138550948839548))) (node (node (node (lf 10403045515) (lf 1022405085873045518) (lf 10403045515) (lf 10403045515)) (lf 9002857885867424759972) (lf 123710025212121) (lf 3473789)) (node (node (lf 10256777027746147745798) (lf 90169349013516) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1026932878448541828) (lf 1958091) (lf 981896874993221637)) (node (node (lf 270363) (lf 114359142055956) (lf 270363) (lf 270363)) (lf 12322920481182758551566) (lf 1126034062429536434) (lf 125356809240676)) (node (node (lf 11879669925) (lf 101166210285606) (lf 11879669925) (lf 11879669925)) (lf 5973401625) (lf 3277079) (lf 1080976073238118476)))) (node (node (node (node (lf 1335443) (lf 139654889685116) (lf 1335443) (lf 1335443)) (node (lf 131403519221903) (lf 7969885255928744820796) (lf 131403519221903) (lf 131403519221903)) (lf 9224371956933029675162) (lf 3490127)) (node (node (lf 95667176464518) (lf 16845635616) (lf 95667176464518) (lf 95667176464518)) (lf 103916399648923) (lf 1859779) (lf 123156980359264)) (node (node (lf 10805780631) (lf 6493947546356924235790) (lf 10805780631) (lf 10805780631)) (lf 13490512069) (lf 1941733) (lf 1008926172358901850)) (node (node (lf 10773132748219717271556) (lf 108861718052886) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1008921229187940496) (lf 15571026104) (lf 139653278974052))) (node (node (node (lf 1171591) (lf 1144046260438564940) (lf 1171591) (lf 1171591)) (node (lf 16174686353) (lf 14899773508) (lf 16174686353) (lf 16174686353)) (lf 139103053766861) (lf 3490139)) (node (node (lf 14026940559) (lf 16845832248) (lf 14026940559) (lf 14026940559)) (lf 499761) (lf 128108608413863) (lf 963869282075574277)) (node (node (lf 10805797013) (lf 108861181181966) (lf 10805797013) (lf 10805797013)) (lf 13758980235) (lf 13577312605488510992464) (lf 1080989262411497477)) (node (node (lf 3288670247) (lf 120956614574106) (lf 3288670247) (lf 3288670247)) (lf 6241853461) (lf 1139548160517701820) (lf 8855355988668131672116))) (node (node (node (lf 1384601) (lf 1144052858447954010) (lf 1384601) (lf 1384601)) (lf 31339638464533) (lf 139653010940118) (lf 3408241)) (node (node (lf 14161207443) (lf 2056414) (lf 14161207443) (lf 14161207443)) (lf 14161633475) (lf 16175145161) (lf 117660227125253)) (node (node (lf 12684796045) (lf 101165002326036) (lf 12684796045) (lf 12684796045)) (lf 130306960662733) (lf 679987) (lf 981883686490947636)) (node (node (lf 12416589993) (lf 118757993938976) (lf 12416589993) (lf 12416589993)) (lf 119311441649815) (lf 3195149) (lf 139651668426828))) (node (node (node (lf 13624369291) (lf 1044959918052671508) (lf 13624369291) (lf 13624369291)) (lf 101717107957911) (lf 123710025179297) (lf 12214919173)) (node (node (lf 963853893275631750) (lf 103363488743436) (lf 963853893275631750) (lf 963853893275631750)) (lf 98531217821732469624815622) (lf 2056395) (lf 1080976068271767557)) (node (node (lf 1812127759) (lf 6493947550754970746902) (lf 1812127759) (lf 1812127759)) (lf 62127843434573) (lf 958565) (lf 17047175342)) (node (node (lf 11879620749) (lf 103365904662576) (lf 11879620749) (lf 11879620749)) (lf 14564384921) (lf 3227941) (lf 131953878499406)))) (node (node (node (node (lf 106501) (lf 8265105227498765598796) (lf 106501) (lf 106501)) (node (lf 1071953480082866318) (lf 8117540273311982485564) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1810525) (lf 3424597)) (node (node (lf 2214731791) (lf 16845668388) (lf 2214731791) (lf 2214731791)) (lf 1126002723126591642) (lf 107598678076773038304280644) (lf 126455515242598)) (node (node (lf 12416393365) (lf 6493974567954688507918) (lf 12416393365) (lf 12416393365)) (lf 14027399365) (lf 1957999) (lf 1135026961925505114)) (node (node (lf 12148088997) (lf 120956346138646) (lf 12148088997) (lf 12148088997)) (lf 8855446076609772716176) (lf 2072827) (lf 139654889586812))) (node (node (node (lf 79791760605869320014184452) (lf 139653009899598) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 120959567364166) (lf 12550840499) (lf 12550840499)) (lf 15101305037) (lf 3473761)) (node (node (lf 11879587985) (lf 15235317828) (lf 11879587985) (lf 11879587985)) (lf 401441) (lf 1044962122311188646) (lf 1035926879402246196)) (node (node (lf 10403094669) (lf 999920073085517838) (lf 10403094669) (lf 10403094669)) (lf 1679437) (lf 132507191877809) (lf 139653278654564)) (node (node (lf 3825541157) (lf 8117360113933724549152) (lf 3825541157) (lf 3825541157)) (lf 12544200349672228290580) (lf 17114808542) (lf 8265123228703135580212))) (node (node (node (lf 1138699) (lf 1144052858850607200) (lf 1138699) (lf 1138699)) (lf 101716973740197) (lf 53332555800609) (lf 3252619)) (node (node (lf 1220629) (lf 5903624713299868942348) (lf 1220629) (lf 1220629)) (lf 6778626117) (lf 909387) (lf 126456320548966)) (node (node (lf 846764701211852940) (lf 7969840197942238478356) (lf 846764701211852940) (lf 846764701211852940)) (lf 8707854109071898132676) (lf 2007251) (lf 131953610571888)) (node (node (lf 1400995) (lf 127554087092256) (lf 1400995) (lf 1400995)) (lf 122609976533143) (lf 3162383) (lf 1135039059707527280))) (node (node (node (lf 1207006482449645572) (lf 138003608682518) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 101167352135830) (lf 123709890896033) (lf 126452897726469)) (node (node (lf 1677910037) (lf 114358605185036) (lf 1677910037) (lf 1677910037)) (lf 1035945575462789254) (lf 7584194661) (lf 139651668041804)) (node (node (lf 1318945) (lf 7969714098252183502870) (lf 1318945) (lf 1318945)) (lf 62128917192781) (lf 2007221) (lf 117659421818958)) (node (node (lf 12684927117) (lf 118759067680816) (lf 12684927117) (lf 12684927117)) (lf 12765696388745191374922) (lf 3424565) (lf 1135024766324801622))))) (node (node (node (node (node (lf 1138823) (lf 1135030263882940512) (lf 1138823) (lf 1138823)) (node (lf 1062946280492531852) (lf 114361557975096) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 122610379350227) (lf 3162439)) (node (node (lf 1187981) (lf 16845586458) (lf 1187981) (lf 1187981)) (lf 1405154423310975000) (lf 1013431976714698912) (lf 12483674117)) (node (node (lf 3825410069) (lf 81373390077966) (lf 3825410069) (lf 3825410069)) (lf 5973286983) (lf 8389501005) (lf 125353386082382)) (node (node (lf 15100813457) (lf 8117360108436166410262) (lf 15100813457) (lf 15100813457)) (lf 132505178579145) (lf 16443580633) (lf 1080981569990950998))) (node (node (node (lf 1220741) (lf 1144034165810479180) (lf 1220741) (lf 1220741)) (node (lf 7583703057) (lf 14899707964) (lf 7583703057) (lf 7583703057)) (lf 68725718605901) (lf 3211609)) (node (node (lf 5435957261) (lf 1022438073504071728) (lf 5435957261) (lf 5435957261)) (lf 1548475) (lf 9003074085041039229124) (lf 138550143148156)) (node (node (lf 1269787) (lf 91268994875406) (lf 1269787) (lf 1269787)) (lf 15638143177) (lf 17114734831) (lf 1135030260460388448)) (node (node (lf 127005875364007) (lf 999887088541499418) (lf 127005875364007) (lf 127005875364007)) (lf 14698602707) (lf 14020088513050675347548) (lf 1008908583192756276))) (node (node (node (lf 1187973) (lf 1144039664039788630) (lf 1187973) (lf 1187973)) (node (lf 12282388627) (lf 14899871824) (lf 12282388627) (lf 12282388627)) (lf 140202833862875) (lf 3506533)) (node (node (lf 1812127763) (lf 16846028880) (lf 1812127763) (lf 1812127763)) (lf 1441184869865881632) (lf 13282160193960214593576) (lf 12214919246)) (node (node (lf 14832607387) (lf 6936651393026784149524) (lf 14832607387) (lf 14832607387)) (lf 100344827939109294114947140) (lf 1085498367919587536) (lf 139654083944560)) (node (node (lf 11342766245) (lf 8117450185926272122912) (lf 11342766245) (lf 11342766245)) (lf 48934106488855) (lf 3178761) (lf 1144039661758087220))) (node (node (node (lf 10403029131) (lf 15234859020) (lf 10403029131) (lf 10403029131)) (lf 101716973625493) (lf 1585320401323098144) (lf 3391869)) (node (node (lf 810731505810817156) (lf 8117288045344570212364) (lf 810731505810817156) (lf 810731505810817156)) (lf 918844288368394372) (lf 1941675) (lf 17047175175)) (node (node (lf 990895282853150860) (lf 8117450179329202356244) (lf 990895282853150860) (lf 990895282853150860)) (lf 8707854109071898083468) (lf 1859795) (lf 117660227846230)) (node (node (lf 11745452171) (lf 103365099356196) (lf 11745452171) (lf 11745452171)) (lf 999917328870719638) (lf 3293461) (lf 981896881435787340)))) (node (node (node (node (lf 1204363) (lf 139653413290086) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 8117450201319434911804) (lf 97318524510351) (lf 97318524510351)) (lf 122610245066907) (lf 3490125)) (node (node (lf 9961593089371192508422) (lf 1022431475360464928) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12416622761) (lf 843875) (lf 11678048334)) (node (node (lf 5973155865) (lf 8117243010447808053262) (lf 5973155865) (lf 5973155865)) (lf 5973352521) (lf 1974509) (lf 17046757454)) (node (node (lf 11476967587) (lf 103364159832086) (lf 11476967587) (lf 11476967587)) (lf 132506252353737) (lf 16376463576) (lf 1080987067549089888))) (node (node (node (lf 188423) (lf 1144037464345411660) (lf 188423) (lf 188423)) (node (lf 132503030849705) (lf 118760409858116) (lf 132503030849705) (lf 132503030849705)) (lf 8389369933) (lf 3391835)) (node (node (lf 9731956877) (lf 1022438074040942648) (lf 9731956877) (lf 9731956877)) (lf 16980091061) (lf 57731273252903) (lf 102266662084660)) (node (node (lf 14698111115) (lf 7969840194643703595022) (lf 14698111115) (lf 14698111115)) (lf 6107553867) (lf 17114718383) (lf 139653010219104)) (node (node (lf 8486322024707362447494) (lf 103364428267546) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14698569875) (lf 14020088509751603462204) (lf 918833285265195060))) (node (node (node (lf 1253521) (lf 1144039664308224090) (lf 1253521) (lf 1253521)) (node (lf 29140480991253) (lf 14899970140) (lf 29140480991253) (lf 29140480991253)) (lf 123160269373654) (lf 3506535)) (node (node (lf 14161191059) (lf 15235514460) (lf 14161191059) (lf 14161191059)) (lf 14161584323) (lf 16175145189) (lf 112162668904453)) (node (node (lf 12684894349) (lf 87970862596116) (lf 12684894349) (lf 12684894349)) (lf 121510062301381) (lf 1085498367650955440) (lf 139654889267324)) (node (node (lf 11879653541) (lf 8117504229121800667168) (lf 11879653541) (lf 11879653541)) (lf 119311441748119) (lf 3293449) (lf 17047175350))) (node (node (node (lf 11476787339) (lf 1022431474152505358) (lf 11476787339) (lf 11476787339)) (lf 9002857885867424759956) (lf 123710025212113) (lf 3506557)) (node (node (lf 100615582834835) (lf 8117360102938608271372) (lf 100615582834835) (lf 100615582834835)) (lf 1026932878649892996) (lf 1958059) (lf 1026932871938015237)) (node (node (lf 2214780943) (lf 118757188632596) (lf 2214780943) (lf 2214780943)) (lf 12322920480632667160590) (lf 8389566565) (lf 126456320868454)) (node (node (lf 12684976293) (lf 103365233573926) (lf 12684976293) (lf 12684976293)) (lf 12691792317210438467608) (lf 3408153) (lf 1135019268766662732)))) (node (node (node (node (lf 1597587) (lf 1008918473160114252) (lf 1597587) (lf 1597587)) (node (lf 792729753094504590) (lf 108864268189756) (lf 792729753094504590) (lf 792729753094504590)) (lf 9224371956933029609626) (lf 3211601)) (node (node (lf 95667109314694) (lf 1022413883442593828) (lf 95667109314694) (lf 95667109314694)) (lf 1126003273486450858) (lf 1859747) (lf 125356003598436)) (node (node (lf 12416393367) (lf 8117261024846317568014) (lf 12416393367) (lf 12416393367)) (lf 14027399367) (lf 16980484301) (lf 1026940570734198874)) (node (node (lf 88255274414891845003001860) (lf 8117504223624242528278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1080978823225868432) (lf 2056315) (lf 1080990366083973222))) (node (node (node (lf 1237127) (lf 1144052857508429900) (lf 1237127) (lf 1237127)) (node (lf 1080961229026295952) (lf 114362497499206) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832853197) (lf 3318163)) (node (node (lf 10805715085) (lf 1044959920737026108) (lf 10805715085) (lf 10805715085)) (lf 499745) (lf 1071984270166999238) (lf 981883680853491717)) (node (node (lf 10805797005) (lf 8117504219226196017166) (lf 10805797005) (lf 10805797005)) (lf 14698504387) (lf 13577312605488510992432) (lf 1135032459483644004)) (node (node (lf 3825541159) (lf 14899429402) (lf 3825541159) (lf 3825541159)) (lf 5973254165) (lf 9335178535360133824700) (lf 1144026467618357300))) (node (node (node (lf 1646745) (lf 1144039664710877280) (lf 1646745) (lf 1646745)) (lf 33538661720085) (lf 139652943790294) (lf 3457393)) (node (node (lf 12013756563) (lf 15571116136) (lf 12013756563) (lf 12013756563)) (lf 8338874188302428700867) (lf 16175145129) (lf 119859250413573)) (node (node (lf 14832279693) (lf 7231970434992514236436) (lf 14832279693) (lf 14832279693)) (lf 121510062301325) (lf 111830139851395718072385586) (lf 1135006073821823028)) (node (node (lf 15637815465) (lf 8560280130087163756576) (lf 15637815465) (lf 15637815465)) (lf 122609976631495) (lf 3244301) (lf 1135026965079621722))) (node (node (node (lf 1155085) (lf 15234924564) (lf 1155085) (lf 1155085)) (lf 101717107859607) (lf 123710025113761) (lf 12483354629)) (node (node (lf 7896026202252887867526) (lf 8117450174931155845132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 963880284776317062) (lf 2056363) (lf 1135019265344110668)) (node (node (lf 221207) (lf 8117261029244364079126) (lf 221207) (lf 221207)) (lf 62128917192783) (lf 958517) (lf 112161863614540)) (node (node (lf 15906250917) (lf 107763951239216) (lf 15906250917) (lf 15906250917)) (lf 15101272265) (lf 3260709) (lf 138550948364366)))) (node (node (node (node (lf 172037) (lf 8265123241897275113548) (lf 172037) (lf 172037)) (node (lf 1071953480082833550) (lf 999917877149237308) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 6510321755) (lf 3473749)) (node (node (lf 3288473615) (lf 15235072038) (lf 3288473615) (lf 3288473615)) (lf 1548349) (lf 107598678076771388835266596) (lf 131953073365104)) (node (node (lf 14563877013) (lf 8117288046444081840142) (lf 14563877013) (lf 14563877013)) (lf 14564270277) (lf 7584211047) (lf 139652607549530)) (node (node (lf 15369314469) (lf 14899396630) (lf 15369314469) (lf 15369314469)) (lf 1728595) (lf 2089211) (lf 918836590645182516))) (node (node (node (lf 1187975) (lf 139653278367822) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 14899789894) (lf 12148170915) (lf 12148170915)) (lf 16980386013) (lf 3490145)) (node (node (lf 14027071633) (lf 16845930564) (lf 14027071633) (lf 14027071633)) (lf 4094107697) (lf 1071983720075411622) (lf 1080962874132037637)) (node (node (lf 12684845205) (lf 120955809267726) (lf 12684845205) (lf 12684845205)) (lf 51132727140421) (lf 132507057856721) (lf 1135033558256893957)) (node (node (lf 7046766629) (lf 96767761055776) (lf 7046766629) (lf 7046766629)) (lf 12544308438262711205908) (lf 140204511707358) (lf 8855419039062914973748))) (node (node (node (lf 1006739467) (lf 1144040764490956900) (lf 1006739467) (lf 1006739467)) (lf 101716973740181) (lf 53332555735073) (lf 3449251)) (node (node (lf 3556974613) (lf 6936642381429482881036) (lf 3556974613) (lf 3556974613)) (lf 97926681079912863791333380) (lf 1958125) (lf 131953878499333)) (node (node (lf 990879889287708812) (lf 8117414150532183326740) (lf 990879889287708812) (lf 990879889287708812)) (lf 8117504253868195217548) (lf 2007219) (lf 138550680338556)) (node (node (lf 1532075) (lf 7674593222366639472676) (lf 1532075) (lf 1532075)) (lf 999917878962176198) (lf 3211535) (lf 139654084345968))) (node (node (node (lf 1207006482650996740) (lf 15234940950) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 828762948696850582) (lf 123709622460577) (lf 131950455947269)) (node (node (lf 2214797335) (lf 118756651761676) (lf 2214797335) (lf 2214797335)) (lf 1035945575395639430) (lf 8389533805) (lf 117656804573262)) (node (node (lf 270361) (lf 8117288050842128351254) (lf 270361) (lf 270361)) (lf 101553310987325458780586000) (lf 16980549861) (lf 123156980039758)) (node (node (lf 15906349221) (lf 120958090969136) (lf 15906349221) (lf 15906349221)) (lf 12765696388745191374874) (lf 3277113) (lf 139652339548246))))))
set_option maxRecDepth 524288 in
private def p17809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115c0b8887c8d0b0fe402d45f3824217ca2b2c035007615942c686850dfe208646388c306d221ca37fc563006e00ec1f186ff11960f1c4614685806e22022b2c039006e167c2b2827f0d9906be2cb8719035e156434285930a8a135c455882100b6048415e88949043232c2b184f709d600dc01a80390076220410d88c307c60f1c34845e38cc6178a0d7c719035e165c3428391071a2082424c427105d208624c8821119520b601e8079104b17542e448218b420bbc22188bf07662342342c5450b1a1a1405f88b5104222aa342c58d0a8a135c45a88ab0d0a016c0918821858a225240fc42f103d1a16275803509ee00e410d80370aca09fc34246dd8dba107c211882c8dbb212c21488248cb70e4402d45578cbe196c2ab46d98cba18a22eec6610bb9185e30b85d58cc61752334c1230be702f402d4597835e1c6427585490a8e165c014802b11b2227424d88be8b2f03042ac859103aa165c02d8a8b09d6158425c803b0b461b7446c88a1095e230a0d7c7190ac213ac2ac81af0cd217cc26785490a8e129c2c884a903aa0304015805b0db2168c45d82a103421aba36cc5a30dc117ce38c84eb0be61b64399c1d509ae152238cc4eb0ab213542a387118646163a36cc669035e13ac388854d0b4622ec45582c30db61b6444a8717817e016a388c6690b461b6c36c8af48be719a40d785590b22135c26a88bb116a0b0415f8895115615142f946f1810e0822334c1af0b4615642cb88bb0cd2164c45a812305822252334c4cf10160a44267860385421ea22cbc5590b1e0b1e0928590835f15640d785930b2e0b1c0918894858f165c2ac81af0b22135426b8aed15d622542f982c702a623422f9c4eb0a9a231c37880bd00b62a1401a88c310e60da438345978ab206bc2c884cd09aa135c2c98aed15d6168427588b50be6165c2a688c70e220fc430186688e231bc41fd871700b62a14399871111860bcc383471781721c5c23688d48e2f21a446385a109ea23441b18343084a2082334c8d111aa0fec0a383d3110e05a444045978a8a0b1445542c78b4210942158597058d17ce2ac81af0b260fe41fa85a10b3e17ca301c45f084a21222f9c44d11a90b1e38c871700b506ee2f985c8835f2bc426684d515da0b1c0dd88ab0a8a1bc4116823503e622740d988a115160a340d741bb836a06ec450889d04c62a6a2cbc59f0722215a163caf10b1a232c26a8aed15d613ac163854d0c0622542cb88d1076a052c43c460389d6153446585a10b2e234422e8425085e21241c488208b2f056443c83b7117e00ac1a782ee858f2bc42c688cb058e056c0aa88d1076a21e2163caed15e21514378858d1196231c187822309aa0a0c575829f0b2e13d42988869003a029c57982ef067a0d8c20e857105d616ac1658667118619a40198603058e0434230803d07062bde2e5865d0c312bd611a805a95e721a446384f50b460d8445f83410fd51bc646384f5005600941b088bf10d20d043784af195da167c27585590a92151c2c781d501820c8c0928aee8beb19742fa4aef8e721cf402d4aed8ac213ac2ac84cf0a9207cc2544aeb8b3e218a574c0b500b52b9e092805a95cb08b4294821c89b729842b884db0b4d2b8e1d382d305ed2b86566841909f60ebc1d681e115bf077400d4add817e062402b839a94c70a9c5314adb849609245584ad98b3e14bc2dd4ad78b3e14ac2dd4ad5817a0622311c65f0c451856320861495a704940ea80c100b5193632c864c8c5b0bcc46045c58c5a06042e2863908d12b46334863a8b83199c2e0863b0c7d2b3e0598092959b13c42b3841895970bcc2584ab58642016a52ec5a314b60a6c52e824904962ad22e6c5cd0079296e2d184f903d207ac52d4ac98a1a151a2dcc5270b712b1e1798a3e9567168c2b5824904962acc20d4ac58b4610542b5829c958717043334ac186ea14e255fc1e509f52aee28d8aba957b077c1538abb81160822338c6710c5918fe0c084688b87170c31f4ab98a0e16be2b885ae956f124c24b81aa8c6b170c31a462f8cd218ba55ac33915670cdc00d4ab1866a0cc400d4aaf892a125c00d460d8cb21832556c5370cab199c334865495570e8c21183fc9553124428a8a8c954f02e411b4aa58116082a551c11901e5182e31686710c152a8631686710cc92a7e06480e68b9b194c2e64a9d848e15b406a827c89670b2c17c4213807212cc10981aa953700a40e3818d03452a661d38414819b033c066856c952f08f414b4a95847609f2549c317072d2a46013811d00b52a1e25a831b150d2a3e2be826e951b168c0ef84fa950f00e45434a8b8072072c02d4a8983b6146c19984fa950f06b400c82fa950b00ec18d805a93bb277429989d0950715f41394a8184c60a4a53fc149029e09ca2f9c6630be529ee0e38a7a94fb04840c44a7b807206340d641af807207240d746078cc2181a1c2c38500b529e60ef820b028a0a6a53bc59d0a2215fc2d94a75864a016a1ccc04f07f50e4e1c980530731296652c841a94e70dcc2344a71847a09ca537c59d0a320ac42bc85b294db0fac2314a6b8922129a534c5a106661062533c31f0b1d29962d181df0535298e0ef829894c3166c1d1842507f9297e16583150af60baa52ec4190ad60a6a52dc41914b30eb41d7801a94af124c29681a7097d295619582f306d5) (ReplayFast.packedGroup 6 0x14141f58575074210a416e83bb068e145e306861e887710ec28b4b358a560c6419384b69667061c2454b3193a227341b48922965f163c2be82928aff15c458b45118a2215fc2d844d393aa27341e38982894f134c25342e58a260b945354aab85ba2aaa596c0d11657045c079464f8a3216c2324c1d909b118be11e8a648c4715e4310c5190b6518560c083eb13a91016152829a87970754149436f865e0e94324864f0c5e1854310840506de05d41e543c98792188c3184b2983ca0a5a593c06d012d299e5338a0094b3141452c4aab88462aac2cd4b25834209b2591caa10b592c8621e848a89b718bc56184da963f03b42f485c68a2f145c2d84b1d80da2b3a58dc06d01252c6629785be8fbf10e42d8475d8eba1f7a58bc42d162b141c2d344358a2e10d42d8475d95b21d7231bc3730c6d0ff6283842707fa2a842d34b13816a0252588c16b08d1118e2e1846294db10ac5364b0f888216c21fec3a5084e0cb41fe4b0d8862104a585c43308252c264db8169133d2bde491817112252b860eb84d895a30e8c565c32f07f92aae1dd86050c612a9600b80f29503034407943ab87ca0f7c1d580f294f311141d3841294b30b742464a558a0616b2331c16f13b5198605980948b370cb42cd438180660e02321c01d0c85197e2d08ae08cb3168c53c4071806a01c232bc22b15ed194e2488ad089b7166426d46518b422962253c491094d19062c28aca8c6f148c52a45f383aa17ca312c51b1549166e2cd8aaa893b0744540448d891a1272070c01f01c112c624784b0832f00840cb41958042065216fc02305bd01f600e807c80f3007403c407b803a01ea03fc01d00fd03b601780ec811f00b404741a58062069217ac03305e917de32985f68bb3194c2ec46218c82189230ec6410c41183e320860e8c13196432b45fd8cbe17f2302c65f0c39180630086088bf718dc32845f98c6e17e22f7c6630c09174633085fa822317bc088403d8ba200f22e7c5cf007917262e4803c8b8f171c01e45a78b32169a2d6c5990b5910062cd8400880b166c20243fd8b360ff21ffc59b07fd100e2cd8402893f123424f42d180760b42579c03515e52a8e01b8aa28c53167c3144acf806a2b3a55ec51b157906be2ce81ae95c700ec5714a638b46298a572c1db15c916e62cf85b8842707241094a9f804e2a7a54cc5a115312a5e2d18a96950f073454341a9807206a20d5c039035506b601c81ac85f700ec17d42ff80760bfa17cc03b05f10bde01d82f685fb00ec17e45bd8b3e16f22ddc59f0b7516fe2cf85be882f168420b44158b42105214ec5a30539106e2d0841a8827168420944198b42106216bc49505ad025e01a8096897f124c25f40f5806e03d207bc03701ed03ee01b80fa81f300dc07c4095806a0252048c0350121024e01a809281cf009c07340f3806e03ca254c491095112f624984bc8977124c25d44b9892612e225bc493096d068e01481a285d300ac17442e780560b9a176c02b05d90bae01582ea85df00ac17742978b460a5a14cc5a305310a6e2d1829a8957124425544ad892212b22dbc59d0b6d16d62ce85b48b6716742d945b18b3a16c257cc03515f122fe01488be89d71424275465d8a1e1972566c5a115992ade01c8ab694bf00ac52f4b0788ea0fea1c0c30507012c160b5892a80e30244037807109f52c0e4a1816b13710b4e17d849505a615b2580c3a90756006a57fc9c5143611845114afd938a281416289f495f7005c007833a95f302d45794af783b602d405d821b14f6081a168c2d105f12bd62ad858e95e701c404946118926069c3084af18af61244254859103a2232a576c57b099e163a4d2c9a515d700ec1f24ad1892e13cc0d1820694cf282c16289da918f0a3446344a78af6299c2534a718aba164a4d2c3e507c20b4c17c48d585a20cdc46a84568d0b0fdc34248d98232045c2c948d587ea0f8a465c58f0b22049414948c78516016a461c4d70516164245fc0430016068a45ac03700720a02450c9a512fe05d448f466795a2199a44ec56f0a0616a62cc85a8912b124c30846ff8cba1bfa443c9e712ca095450248818302224a425c32f14c120960128029041520861518027005215f453845ab8b3216aa308c4cd0c211c6626685250a911bfe0d786fe8c27196430946ff8c521aa232ec025005208b40ed82068c9713bc2a64645904a00f2321c03d104a01fa314c5270b751866294822d0a91184629284b88b9710a4536459787e2163a275c49109d51596325865f0c2113ae2bd84cf094d12ce0c089da835f06bc2cf85a30dc9113632c8644870719742e5803c87030e0457b803c835f0e0c2ac87190b2e135c27581af0a9a15944258531112a11342c684b2837700f40dd81948ac7190c32f866a89670aec45a444d918e156442588950156232c187810d08c20e0430c865d0c520fbc1e285a10b3e115c46a43838ab21c642cb84d709d606bc2a685651096133429888c7112a02ac226859311960434230838305fa2084059805b022e1bfa1c1c8c711960c3c2b183c507de18a432e8619070612cc41083e3016621a608b805a896712cc45f8341067e21a44688157076e21e2226c44d07ea016c059882107a22352226c5a10b3e0bf441080b300b623541fc844c90fb0a3402d484b8cd217cc2c945e98cc217a237fc5a10b3e)) (q (ReplayFast.packedGroup 6 0x68a60ac89311660b144544bdb83b20a4a5b2c4910926015c02a84d8950f014405e80b70ca521ce192854510e303041cd46b9825e04ac00d43db8b062d920c9c02f0326244a13cc51514d5064e0c9857d0062249c1ed8277125a064c0198935153e241c35c893b14be15ec2c38933153609e44a146b9953e241c1db8933032600cc52f8934896b0b2c17543db806624d41ed83dd12810f6e1ed893b01f6064c0648907006624d452f83b712650f6e01989350062249c54389430326046407b80c90afa297c2c5857b120e24cc4968a9b04f3249412a849b0d71064e0188927006624d44398871032604641ea831917b600dc13c82770b2212d416941938326248c08a887310e20f6c54ecbd901e50f6e0c98923022a00c44938033126a21cc438827904ee2a741ed80f4832700c4493819304ee0aec4964193806624d4438819310e62f6407d83db87b615b20c9c031124e3064019893504f2064c60a81ac983307240e58c1792560b144964c15896a163a2fcc5f901e52a7e0898a9e982709240f4829698230df41bb8776895b144c17184ac981f146c1054ab3817203041b04431866610c420b46518ad62aca0f5c4f903d207ac328448d85ba1232606c3330825302e00a81a28aa30e94602454f8aa2137c2a74c098a1a0e242a34641891e1902603c11501e9101e2b58407081e296c14e4c058842300e2d38aa1159510061bb832f0a4213fc21085a70cda199433786130ce2170c1b68b110801270622585be886b15e421a49bb93760ae44e04c01822e03e25ffc66d0c1214d2559c41b06722aca5fec3a707bd2fee28a820897f3111454c4bf7888a2c325fac243052d2fce1a383710a8d183e2268632891b12341a3860f0c8d2fc622385be97df0c841774bed8b3e2fae11d856c97d306340d44be782462f9605f8188952b0a2454a4b658a2a2d925f1c42b16e52f8626b86ff00b52f7e06980d517bb161c2b6419584aa06525edc0f717b30354069856c97af137c276836086cf12fc26c435f86ce13941af4bd5847e09141494bd3803a029c2e34bd189ce13e41b14bcf8a7e14ec27d4bcd84ce039a5e5c46114992cbe192832300b2015c597435786ae0e725e4c0bb07352f1e02c805507f52e5602a8b94977f048c0c44bb588b22ed25abc43716ad2eee26f84ed06c52ed602b818895bb14c422c84b315ba12cc5df82230b7e13b427784df16322eec0be8bb5178e082404581510eee29142da842d0f052f1e15881530f06291459e842d0eed2eee2598bbf044616fc27684ef09be2c641bb837d0eee022c5dd8b3c978b053c1034bc38a66294a5e0c05900a20e6a16fc4c305bd2efe2988a010302276c58c8459017a08dc02a8188977b05640ab820a9777054c1044aad89fe2ab25dcc30907052ede02c8236976b14c422c837713b62b745234bb389fe15cc15085a88b6f08ec13d44b98a5a069c25c45818a3216042db4bb18a360d925d7c0d70ad92eb60c881a2975711e41fd44a98af612a25d4c2750ad917e613c856c8bb717e42ed4ba7894a0baa2f3c5f90bcd177e2ea85de974b017c047406580ca02bc0494ba38ad209fa5d0c1cf03452ab655685a68b5715c421585aa973f02f453e4ab580562ad25ccc4a505dd2dee21e8b3c90cb0e9c1f048418b9e17ec26340db81b6006a048c065012118e60c581948aff2dec5cc843310b62e6421b843916f618e420e8865106a06042bf85c308d20dcc420429983be0a625c9c24317252e7608a80f8973702c404a4b998c722dec42945eb81c2178c2f541e583ca2a5a5cbc1bf0b9915fe3378853086610dc42d857f10691f2612187c90b752e2e5c5829888cf0fac23346398c722e5c3114b778a0a2dda5cbc2b10c712e5602782369727079414e4b91865a0d2a5bec5790b1d0aa6154862296f315e42d946398c72204431c8b7b10c92dbe1218b6e8c7318e45bc8b7d0c6a19bc20e843d0fda141c5b94b798c7210745bd8b78971f034407a43ff97220ffa31ccb8f0c722df25c7c6390eba090c5c78b91824e2d825c7c41d16d92dbe0f28b6f16512a3e1448a8e971b090c5c4c1df054e0a5a5c0c7f506e61fb23e4c4ef053918e633886390c6a19bc20e8b8910ca216c2b881810b4e16ac233850305420fa443087c90af62e043ae4b8996f62e225c5c4ef0b752e2656c8770970f15ac5b04b3b87d22cea5c2c57d17012df620e8b7c951f08ec5474b838ae216aa5c0c2890b2509b611d828904d92dfe051807e96fb2b443fa4b7b8eba2da61218b690b752de621e88350ae22d625bbc2dd093d2dd60d0827296e715c42d34a97854a2a5a3ddc7b506e61eea317c2a50c5d2dc60e7823696df051c14e4b6d87460ffa14ac2950ad92c962c18b2496d7144c2c18a6a96d313bc14e8147052d2d9e08980f296cb06842544b638abe16ec277829684df08f41374b61854e29920ffc1ff09f52d7e08a80f296bb14542564b5b8a260baa5acc5070b4e1994338859a94bb04c452e4b5786662cf25aac13116a10eee1d083ba96a7077c14b4b51866610dc20c4b4f847a15b25a6c57107d616ac5a5c66708cd2d26281856f0b4d2d1e0378096968b077c54b4b438242016a586c33316192d0616782e6967f14ac2df4b3d8a36022c1b14b3b8982163a59cc61d0cdd2c5e16582f688c710b458b837308c619ba59bc3730656) (ReplayFast.packedGroup 6 0xcb628282dd065a149c285859b0c6611343068a5909822fca66dc7a70542201a66cc97314960edc51941e3959a078c20c4cd78b4214a45444abf8a522afa66aca2314260edc4b24c7d8642307a1f2c52918f90c6e18d83e499a7276450482c513fd33462cf852f157d333e22585bc976f014c5db4ccd8b3e14bc54443af889e16f20f1c3ad075e078c27d4ccb845a076c55d4cc9855608f40ef8c710c4a06642da4cc7863a0bba662c0d900e604ca661c41f15a1330629584b6997f0c7c1774aab87462aaa65dc389197532f6199836299770ccc5bd4cb995422d225acc42f084a209a1a3c571084a2d6216dc2db068d2c961558b2486f708fc2b6434786f60d1a65bc5710b320e840f3486587e221925b6c42516d9101611e8404996b0b7463744bf807200ec25f469789f2081a255c4ab0d2d185e098862e86ff185c1bf4cb3854e31e2658c2a518f112ae28a84aa8aaf10cc0988bf8891f007c01183c083cf123c2ab41e383ce078c00d426d8afa09b228bc517078119361038331174d19063268640995f0edc4e94cad874e15b25fec44517f92e462118b90848f091c00d45578b0a155a654c43d011603946544cab8196039a5a2c31f05cd100e211840286df0bcc1b7864081cb0aac0c280e5168932a628d84ef1776303c412819d0709329e01480250405329609980cb02cd2dd600b81328b07160c5ba434b86560d2a651c13d04152d1621e808b02cd2b7e1518b449583148456041eb83d6194414d440387460cb420145df8bbe2b7a650c2cd05d9327e18f82ea993b0b341734c9b82d226f264cc11f01cd072e0e581aa958b046407a4417958a13e420b4c978026024a64ac1eb0ca20a72649c50f0a9932462198c8f99161ae420a8417075e323619c801a99170eb419b841299130ccc0458bb0870b0e2c1c24c878a1e32160ef8204990716ec2778bf49903077c5fa4c7d83b6143c27d4c79886629725fbc3a717ed2e8628d8c0f174208225f0c59508fe153a32dc38f0cb5235626a8be085ab0b5446a424189ea090203ec1b300f901ae08e806a969b10ac5a642d380760b4a071c2ab01c50eee2b883ba83532adc0d44aab8aea2aaa622c10318f90d4e18e83528e2f00dc38b40c5820e0312057c1b3015d1cce2878732832b06f40ca44db884a136a61fc1d318f10d46192835084bf074412f4be9822631125e6c473187d18e60d98638950f1384543465389c2194a5d2c11d179916de14485b68c83148c3204adf81362e920e3c1c717d1064e0168192896b0c5425a4adb863e307a32fc31705a106be27181ae8483036403a8132847f090411f45b595622b6c094829a89a3022c24883330cbe0d9427d812b025e0b8c56f44ad856216d2139c4d105c9038e2c181a10c4a12b40f081dd00360904071827295cf07545734c7f862e0bf263ec3c7018e03b21c1c02f02060e0a63dc0b516352e661908b9898f312940d1410f821e0e0a63bc50f0a9531d600682e68943137c277820486a700ac05d835300b60034174435186a2128417748ad83ae22b2039c07500e613ea11fc23f003531ce28684fa8e2f045438b4b4f8b462d3a638cb61151a2abe0968129155d01c610780b300e10eee21783ba98df0cac1a346558caa14e221dc5790875087e18b82f8842f087c277821694af1f3c3ba8a57101d31b620b8419074e11525adcb5b06c531ae5578a5f059615b4124801a98d319b4226849e98cf090c5944c6581622c6a631cc33171e1062630c3a70896104a627c55f04f92ebe1ee80f48bab175462740d981b22eba62fc34318bb017c62e405580aa01440c44c5d813601ea62dc31900b531662e6862b07dd2c1e05a809287a30c6409183d1160d30f62eb807b0dbb0cf4173464580c2029c3228c3c841b0c9c36e42038406139c10646dd82461b720d4c0150352091c2b64c5786420baa13cc2790345128e2be84a298ab0b2c18a82e698a70d4c1ca4c51863e0fea61ec0a71879313e030807a989b076402d4c4b824602c40c44c49899e14242a44c4797b203d2622c0c901e92a160e98a84977300cc5dc40038006002402d40018002001c02d426984d209742b64c4397b230e2135c2cd05d1097e12e81a280d7039c12f826b0ad901a6034806b09f531061e9881e987f0c8c08c83d307f52e9e1908ba6987b0d0403d4c218a1e308240fc119171d1b7601280b700b50ab615685808bb70b3c1764215842a1b74215881e842b109436e420f841e085427d407d80fa176c31c40c5818a09540704c3b809e015c1cd850d0729128e2518a9a987304641e980f4986f014c02882eb186b00640d14c3387b2035407a4b1781a22a8a1ccc0530731065e0d9818b032d29d618a8b16915b030453a48a59866229416288ac98670b0416188a298630a2460c4ba3806e00e45d14c2f856214642ad85b2985b0d04053807e9857094c08380e0815f095c31c4091815e0242614c06100f106ee0c581ba984f15143244a87808e2a1a60cc491092e3062612c491092e074c0d14c23917a0edc4644c21846a153260fc491092a0baa329c04700a202ec0608652983b1244249864915c2305260dc0bb0a9922c646488c508c2224a44cc4c311ad21d644c887504aa22c2457c31d05d5229e2488493008a010c26c4891912222bc16288a686af02ec1ab47118ab60c943884c1983a2))) (q (q (ReplayFast.packedGroup 6 0x3bc51d488d84fa09ec440c4f309c2081a423c88909e613840aa820681b7159c279856909c2125c24a820702aa02040a180da84f7211c0c141c98306124c24b8881039215a413d48819102138413e84f30409220613e84f309c22f1243ec1230b25212605f88d484fb21240c1855b0b2200a45d184e90ab6135426b8c2100b6236413e48499ada2124433c47f17cd21260c1855b0b22151460a47c58ab613043e285908393072442442fb892612541ea82fa909b13c4270841d06ba0efc10a4849845a06aa423c569045a08cc55b827a907f2b5444044fd883a0efc27e47c5898213840c184e90f8a1522406c4910e7a1ce427484f10ad21384638880c8f8b060c27087c70dfe1f123e3c56911691f160c184c10e211cee557829a8e2313a427085470e2203044634653830613a4270855b0e9e1d342a385491186164438880c110f909f62b4827c89fb13f4210884889fb2134216882686cf074c542832706cd0efe24b84951119060e248849311a6060c324858d18620c8446488bd09e613841d983b7119e2ef443b418391a6060c2ad83bf0b1e359c46b43bf8ad2158424884930ab6217c57a83f707e20b4c42388c105e620fa0c1c8d30922124c0c18b650c92163426c8325077e062445843bf91a6124c248818318620a242608d7109e6138442b88590f8a13f428f8c2f10ba0a845d988b90cda182429b8223040e0af40a78892830735c424884930306215c44c88588307234c46b8af51ae2124c2488d6710be131414487c70e7a1ce4618889b037e0fa46178863176615cc33586050306231c1f98847074232dc215824f077d060e248873b01322a1c3298893118a060c1be8643010e219a6b3cc311136126c56d88bc91a7156c6b78b65114a13642c9832711a6062460e48d38ab6164c60a847511a51366248849300a6014426c48a5892612446b7855b1acd223635c8acc911714cc4544889914a223444582bf111135c63a388130e9213a4278856909c231c26b7c55b0b2135b62ad85929ad72b6c57a4d69851213cc2708c190409359e2c9832715c1359619384d89ac70c8c1cd4d6187e22df2574c32315d12a8655085aa9abf27645258461148935764ff82bd13b1356e22f845d1481091e123856c9477135426b805a927b290c49e8369147535662138d57927e26740b789d89aab291c51f8369128130361d38c0c961f011402083fa8a570e541cd850d0af22c3a25fc52b097d273e0b789cb06d2273a25bc4cd096d2a160148a849aa70f1c4cf4b6781922d9a62dc03b18b533de27c84e719ed35460988a62943b045c5c7495f941e257c1db8a1c9a9f111c648437b8afa1684278833906f5353652c85631629352e27f85a883d309240f4829c9a93263c0b78930995b16846564a0d92ba0ee4506498b925a262c0b789c2806300c40dd4ac98a4e2b226a2cd4506b9351e2818c029a8b056c1b04d3f9a7e097a6a1c5470a9203041ca4d419a8211a253cc43314f135063338b489a7f158c52c4cdd948e11fc4ed4405886604c466e84049a7b140c5f14d3b883611c420c4d39909610945914b2187122c8269bc3a305ba108c1e045eb818603f42f54c0597c6119e333846698070e8c2128c0294db0ddc5f1866714d90dbe2c2836e96db2db45f1464187463012319c6410c6532a628d8ca89a6b13fc5f1440388062a8452c4ca999523322699c43d0116345628d8d149a63149c5f84d2f830234b65a585aa9a5315ec6944d2b899e153a694c52715a5312621f8d16901f166c3078b148edf1dbc4074a73830229ca200c57308012b4e28484cf18922bb4253854715a61642378c50f0de1349e00780f49a4b01b40994d2386d22662690c38906bd1dbe56c876e989b0c9462647df8a1615e43ef45cb86e6172a0ddc1b30375347e2c583cf0ad934764fe8953076e27da689c24b05392b2e1d28aca96ef1434689473384661cca55fc5a3157d2c562ba8b7694b315c458a4865888a219212fc57514b106460c8825e98d700ec6354d1b89da2fc268cc4df17e1208e212842f1045345e28c84ac9a2b0e241b1835f17760cc462b8c089a270e242a64d11889216f2683c0571a0d1606157843f0b01343e1d183a1108934364e084ed08663182675cca70b4210dc6754d0b8cda18346374969876625a2684c04f072931be1b98c6e9a0f013c1cb4cdf8a420ddc29a4c778a3e14d2560c4490b712a262808ac08c3308b463b42cb85960ba229cc50f0c3114b61bb853883331684249852d1511019e10282090332006c66f806708313416276836490330ddc1be88188f5f0df43d741f789ca13b42a441ed83da07dc27d4d0381963262680c3890a9d12ee29284ba99ff020c19a836297f7077c5fd40f7822603da3e1c7c3138133e60048cf899fb034c07d4ceb99d6134267dc4ff0b4d33e602080e699ef00ac01283648e6707442508732843b13e410e4cf589de0822679c437181933c6287820699df0b8c16b4c8d99163234209412f825e0ce420d4ced8a1e0822675c4ef1575322621b8c8896db2a845b6432985da0ca2674c16102ce019c0994ce78162024a3dcc7b90f6533960988b60962b10bc58a4247848a091a671cc6109da270266fc4f9066e0ce4412801a8f8713b466f47b98f860dd43dc4ce18826051c20d4cdf874e112c20d4cdd89f210625f9c52f1381) (ReplayFast.packedGroup 6 0x2a72037caf9012a024c1cd839500de14a4639449b800a31321e1c1d104ce302c5d2436b896215941b541d9800a163c53881d916850ef600f801d11b90e1615e82b91385021628d81e1010a081a178c021172d06ae1be83750fe5063e1e18553077901361018209031e068a025c005070a2cf2024c00500b62b9c0eb8590808f001406088ad15ce1642015c509099e12a2014c005006e21a2013c013066a33fc4578364804b137c277820a800b1b0c0248047009608dc00282ab194d0016002802500921a2a012c049008e012c3618237004a00a4015804d0a36081c27c8cf706c210f41cd4005800a0124346400580921b0c34f83750a42142c35285070656011c026833d072e1aa434180050052012c25580270cda184c304836b0a6a0bc4260849b198206ac34d84af13bd12ae0158a2c804f141c2b985a90b4e0d14013449b809200a401584c1093612aa013c027004a00a4471825711d51aa602486a88d07012434146c38d86142e024804700960ac4653850b046d0cb6211832c8a17142c5bc46cd9586296225bc525096d1b2e2b88d388d87143c37f465d884a15c42838b230b35195e28584ac8ca713342c7424f849e0f022f3c02f163d17160ba898080932b6402445c18b8a330a29bc5c11a6913762b884ff180512e627f8a6c862b271c657894c80930c542f386c30e9a012402380290056012c02684b915de15ec5ae44b98cba1d1c5d986650ce219b430481db004a00a436584b909ba34fc11186fb0a33146c10344dd8e8e13fc01584b91a7e14dc37d84dd1912298438f44b9898212e428c45e790421b9228cc74709861d0a1bfc57d047632b218ac2b103b614644124221807200d427c84ed04410b2e62e836906fd065618a82ca818b06542f380c48c5b06045a6448d8a0a12322d9c123013206220e4c1c3038a06fc0e488a28ad30c142e644f3861217320e4c4f309c2225c0e48c188acf07645484561917a2b6c45e8c7d15e9152e08a8188821f0c1c08743a187420f0227ec8d71116231224ec115171d0bee18c82fa892b00dc01d83e286a7032461c42d38272082213dc1c31771086602f8078835b11cc1fd41a5836e0692077c1ad02d205ac43540db806a00e4110400181de000413d8760800303bc3b0800101de13a4279855b0432036c2c8427d89d21384424854c84f708b400088a484e3048c56a41ad90f605d443640db8926125c0e681ac8003036c6b5800084c7015c02c82928437140c2b78c691691055e1e38c588003000406d84e102ae13a42a481f30a8e03040ea80ef165e124457a812503062bba000c0db0ab6163c092821b02ae036c07784e909c2124c24b84950ab6151c2a485b3165e075406081ad0006000437f801b18b61d1444f84af1181086e06d88d682af036c46b81571832098c014849304362034261874503761dba10dc1570052306413187490376204a0c1c8d7117a126c44d415782ae060c06d849111ae22f444d849b15ea215c092883e8307055c24980ef092e07540d680db0ad21584248855b15ea0fdc1f882d311ae22f444d889f118212bc24d885e82af036c07784e909221384249849511ae22f444d88a909361ce4430885f0a662bd44628795024a2cbc32b8a8b113e12bc17c88c081b703bc248849303b2163406d818316ca19241928293043609c4133827b0ad2156c0ab8a7f091509ee27984e1041509c60ec818316ca229c26c8ab50f95086e0ec80ef03062d9414988a709b22ad42c6826504f906ee27985690e75060e2c681830ace124c01b803b0e8a0f8c387862d0e25060e0c181bb04f613540ec84e918422a420ddc491092a135406d84e916ee0ba40ec84e10a9a0e442c681bb152209f20ddc0ef0d99036e24980ef092e07640d684f309c2156c13883530e561cbc0dd821b14760a4446c8c25045a036c102421b89d213cc2708231043602d42a641bb83b203bc5b28293049a0d4c249885910b6147c2488649064a0c0439784d9156a215c396872b0e52163424b81ad098230bc42e88c9113e231427e80ad14fa224c08682c3037622e424e889a89fb15bc4268aac84f71244249827a86a709c42c6849301de125c0ec81ad09d213cc2488219044202cc53e88b104f70c94613427181de1d820c1c58d092a124462b827c81df30bc1a9874f04f603bc0c184e909c213f413880b9183513f6329835384f603bc3e2818309e615a41a98289027a1c442a584fd110207e445b829b0f8f0a843d644fd808a00941c7838709fa055c466454b85120a2c08e818309d213843e3854b0176000c07347c7804a02e43e388c68e2303bc0c1827b06a61354144828b023a039c0aa800301721c421a9c84704f603bc0c18491092a0a2c1468353110207e462b8874910313a4270854c908f09ec0c184e909c2211c43a81f90a9121d613d802501de1f1445b82a1051213a4278856909c21eb43628c70908f03bc3e5c58d04f91c466b480ee84fb308c43b427b830603bc618827b09e61384103822d04fa03bc0c184e10d5609c213ec0ef09c213cc6188183040e1f1c27086ff0e2109ee11a888084e30a3446a41c984c60822077c1c904f609f44448ba30ad2156c4238271111a00940ad83bf112203bc3e587c10116109c3db40ef8f8a09f40e4827b1112060c5d18847111a009424b849510ea036c04380810036)) (q (ReplayFast.packedGroup 6 0x3142185c30b0c8919ee4f681b513e519e60bc816d02ee242a2e2c6790b8a05a44884679934e1714490467794fa21f40c4464f8c9e19dc480833f11f119de1a083431465199e49589ad02ea2622327ca2d11fa0d14522464792560da44fc461f8af2187c3274621837a07044f1461f8af2054c31043c9863a0e721d2c3a507922b2a24dc57b10490c962428481024202fc24d4005806a001217bc3c7020600cc00e80a718b109ae0588c9705ed084e05d831d18a507b60608545064a0e5a0c6c18d042600e419084a503da1cac135461d82460fea2e2c16b0b89186e48a89a302de25d2074c0e9114205a40b789168b6313842d8446188c226c20e6c039039a016a30bca13198e286a2d7cbcb148d158e3c783750efd145e5088961076e287a24fc1ab170220120d5c1ab0fd20ddc3f1448f935a26c429989b886370c6c2c740db89ce137c06d44838afa0a242c8437b866e0dea218c4690cce16ba202c13b137d0a4e0278292880723a44e4834113a10f6e16782ea874307540e88202873f030c615434b803a02942e642e582060c1c1e383ee855304c442442a5892215ec2b642a384be2cec55542738a2a12a211ec11f18a1086e0ca85db197e0f7a0c7c3250739049e151862f03be08f42c185150342328a044c0c110e60b941cd40218ac6022401040e387e22bb2044c127043602240c784c101c6187c69986f915821ba41b786ea81c7086c04480e2831f086c044818f01c7038c39a418f843602240c78259871230242768b7a831f187c37780e38a0615bc24f86470c3a100a044c61f01120a84071802b099e063c1ed86b0831f10f41c48d01181207d45dd40e38cfe1bd407186be8113187c2bd8259087a02240c782a904e6133c15242a9803a109404588f3054e1b7a152cb211a0217cc2ca418f95da19fa044c3e9031e0e2401584cf01122b24340418f8046007c212818f0c3619c4425870a81130fdc1fc843d0712340460481cf1776022402d42598dea19e401584cf15da17f40cf8684843715c4212821b167233ea0ddcd07090506760e8829281cb0e4459940218ac6039401081bb053e09640ce86170dc6111c58c868684b315c433d86d70d6e203437685070046158400f87010dca0d2c1cf8516837715c4011801f03762e0c335860507420aa20ddc5710046007c0dd83a10c0a10c20ddc571170619ac302848f073e096433d86b7054a06ea12cc557080a1ad2010c571054210c4010801f04b10aa636b86d508660fc45fe8bf718aa0aa2218c66b170503960728431085e1bb436b801d054e022c47a4431824e19dc20e842f0d9e2fdc36a86e3088e1b4c2188ac68cef04c43e5842f0cf22e1c5aa40e5883a0a7c150842f01ca1bb433d86b7101a1b5a072c0e5033b19cc3a386ac81cb007401086170d9e19dc19980e50116012c0ce88ec8553008c1548a0e8ac731242b145fd872208d42a745ab8afa163a2d4c57b0b1d158e3a58ad90d4515560668c988807109410d4127824e1dba154c01d0046007c47b815512cd049e09382a90e7d086e1d1848e824f19f40108023003e049c39284030de615c4215821b0e62038c35d82a10b5619ac12cc6050bfa123c2aa82588807049c39287090a0e10b41a5860d0cda2f8a093c67d0ede158c14f82a10d7618bc3e5880d024e1c6c20186f28ac7158c379876f0cfa00743e582a7011610f438d842511e5158e33e876f0ac61cc442e86bb0ae61c2428385a90cda18341a5842710b5217601082a30342279a2b1c503113a158c24f485b8f961c6a1a5c01d00460d2a30fc571084a0e8c247861f0c1a007401185071721127e01080230ade127a3cfc2a10f3d02be05782570bee17940704005800a2ba21dfc005077d21660028a3a90af00146a7437b800a0dea426c00518b5091e00282469093001464a4847800a297241fc0051a5120960028ad290430014658480d800a32a2033c00500cd07ae00281ea8fe7001464641e3800a078a3e5c00519651f160028c908f2b0014664474d800a323a3a3c00518f1196e002865a8e2f001438b45b5800a16d2071c00501c508fe002823e89a300142684743800a31aa35cc0050d71101e00284068ca30014328473b800a2c0239cc005118d1a1600286848cd3001433445f3800a17ca396c00514b51cae0028ab08e530014545401b800a006a02dc00500b501d603a833a837700140dd86e48e3f15bc52a471d87e212022bac3ad074e0bfa285caf702f605cc4c1432d8aea0cb2055c0330155071e28581c6821f00cc0874031804200c2282c50519691c462ba8d468dff15c460146418ae2190237dc5751a6d0dbe291836e81c303f4070426f8afa09ba372c57d169d1b0e2be8bec8ab315642ad855d00d51aa62898cea848313c412046a5800a0c9c0eb866881c3030c0704569986617e213bc277165502ae05585688d3f276c0b989408d3726740ba893e8d1b05ac487468b883e10ac38e460f8c1e1bf4387868b0e5d183e5ab860e8d170dcc2148035006e265c49b8041007e00ec0c489ce8d0700ec01b83a707c5198e020803f0311183e229872f0e421c3c20f803b006a24f22d3c035006e15964a08663133d10c6586843117ee29d4571831706320d7c09b848284bf166c307825e8aa7083c330450b94f6133429c40c583160312258c0b114f912ae08b8c331752) (q (ReplayFast.packedGroup 6 0x9061e9850a810b14c45e083f517ca057c042857d0af60a9c37986f50346327c15c40858a6219541fa8be502be0d44120808486a30ea40af8295079e142a042c3f517ca057c1d48bb10dea16445d38351010a081c09984f701b11b7e60683928da7234413046bf806620622d8c55b0b6109862c3826087cf0aac54f426197ba09842aa43a995b61eba166cc9f096a0ea41f3419f967a067c166468b8d161c9c2128714859b0b3464f46b7842a334a35ac3850d7d195605a8d62852b168c14a4365883e215215cc51b0d2e0d92139cd170116085210eca0b057228020f1c21d03c508ae04e80a9125108a6115822900b5067e0cf82728b8b2c244ed44a184ca12a464c801705d5113e5238bc31401103e05280a713f50e6627f86551a95000e00185bc861b0c341848a2a85a713bc26f82d2858f0414085895483ff25b452283b91459019e2e289b68007000c0338ad9164d019e0338003026a07fa13ccd49138908fe11f8a82847b05c44c441ff9882142a033c0031882019c23a85bb0a5e2c9c285412b813a028c46d40678a62019c1cc8d6280cf000c033832718820e6430e8b1b0a15019e033808b0479019e11e873f058e000c3408143028a2f1c587859f0a622b5c1d785bb081e104409584df09de14bc0ff8aa705ae20a4250806704f2162c35a423d8e7e000c11e86df0d6e059c205844e8d6f051c38d43b18da6274211ec73f0006167c2988ad7075e16ec207841109d214bc0ff8b0f178e0e64163823705ae1ae411e858b0ac60aea11ec5910ada04945ea4003800608f4223847508e611b435b859f07ee203440e8065102e161c1d88554902f20342548816903b2fa433c481786be058c1758265002e32621d8c0cd06be058c130856d059e0ec2254c57b0a2612a40668ba50b211ade11e800308da11d435b823d08ea217c11e846d08ea057a3bfc64311f508f629883991ac608f236fc333089d08f6001808b07322efc001823d086e113a11ec35f047a057a35bcbe9023d082628d82088d6b2bf435b86de8c4705541af411f8116057a08cc4df1a09000e0018475023211b40b08be910be058a001c39900062f1c298885a800704643118531073221745df8003023e2fa41fd8327091d000e08c86b50a620e6442e8bbf178e1dfc03288170b0e000c33c481787322efc08c86b50efe0194298885d102e162c41486b710d5205e1cc8bbf0a6221745e38003091d0b1e18f82ef07f615ec16346b58a620e6442e8bbf0886085435a472b88862122374c2c114111ad62bc858d144a1ad44ff469b8d3626d2299c6b70dd1012605c8048891f20a424781690d761a3429989a08d631ac44d4817713051ac60b6817112f10466155872b02b204643588be908ea047c073800f159e19e2358c72b02b2046408f853107f62b645db41198e56047c08c832303590466395811908ea0aac5f4811f01ce003c33c8ad9012d04663958be9023e167c11e8bc707320fec4268b35064e123c0a581551052205c08c82658afa09942c8411993f604642aa858b0d61205e2bc864f08be205c40e882b02d20bcc4c285331325212610a857990922912157c579055e1552424c9ff0a662942395c72b08da11d4385872b08da11cc23a859f02be01944308c3910d221245ef886f111e05ac441486987ee11cc23a859f0a6221a4439853310da2c0a439c8690a6221ac436cc1d17bd21ae582848e90d320a44498bde90c3057c42fc0650cf12176191839c8e570e645e385310e56216e56c82368e57216c0a9853107260e64395885d178e04642cf86bb18722f7c424c8291092123a42ecad90129096e2b6859104b6232a395cad90ac5046629884930922359427e4003987204643958003064e13f242dc73f0e16113c39f8acd10b616342c3872b02be019430dc61b0daa0b144c5485b8e7e14c41c9882902da123a424c16b127120ee2b18a448c37186c41d816b02d2243241dc91d02ea25ea3a5c0b300911bb64c38c9b13551a3637689ac81d31d2c074868d114103be0778884905327744df480d95b6203219ac35f00260cd45ad48258816110a40cc02f1321203627084f106b91ebe27084f106c903de06480f68eff1dfc2058bbf02b91dfe5df81668ef30c7c64e474b81d225da39fc399177d1cd66b1835e8e5704643954731903220ec40c837510511cae2cf8c468633137c67a41ff86320bf20f7c1ef03fd1c960ed8b468e37146c1b1469789ca1a5a15dc9bb057a0aea385c15f03f20582384c4ff17fe15cc6a546f380221bca24bc01f00460074470427984f22eb424b47018a621ee41bb87ae8df3112c09946f580262dd233cc6790da91bce00a813280e701cc00d4497892e15b2377c12d003500b6017802c8a9702c42a546ed937e05a44c4402d805a242a375c0a7013624e210cc8fd043224e203ccc2d00f2017c49946798cf205cc0b889088daf029c36b46e9937e27d436fc2c113e51b5e04d890485770aec4f846d59352248c0ba89828da724e40b789988d9f06140c3805a8d7f27cc15d89be89c7138c27a83628d6f088c35b46bb936227440b489988d6f2bf435ac2c3057e270a358ca07058a2742351c1050d45158e2988c110ac61de2356c0c301d91a8e08480fd12f91a1e07f810d129113ce01984f2817702ec1ce46818a2a19fe2bd8a6a8cfb04641fd46458246) (ReplayFast.packedGroup 6 0xf1c51e430d86660e4a044c08907250bee2be8bea85bf25fc4e583c713a507360e68d5e81df03bc52742cd885e1fa20fdc29103f50b2e2ae858e857721642c7427d871a0e1c02d423180ae34220f7c1c30b9907366ad89d508b627420c1cb95079503be4ed845d149902162288a4e81071fdc1b987ee80df02d403740738a4e324a023c6f30dea0344039403d807a26f405288e6807b02a405188ee800b00146178084800b00f41f9808509e20fd402382b103920f4c60f8005159a0efc0a1803f0c1e1ebc1ca400589d213842ad8153086e051c6a184d701de0734002854c808f02140238183008e00f404283f5046213a42708082808f00f40f785b907a602140a98147008e00d407742318462233a0f7c0010109060e34588ce810715242c6827d1829011e01e83f3010a307c27484f109c2156c1fa844301060e340238182807b0a9c01e81ef10090ac622585b884630fd41f9868b045108be117823100b508a6119823500b5021615380850c5208a401e880484530a9c15880850c5207be01e829f07d220442158d2e810b08a404287df054e202415382290b42021414f83e903020aec0f7842b1a590b1e27284ed0a9907be1f48837108610a41b984650c7a183428288630f3a00ac27585290ef207ba15dc0850452335c3ba4229854e0ac414f880904520fa4697881484e3133c578422988560d920fdc28f00b507e65508cc2830721642a4411f830210c2042c2a7102600f601e811f03e6021427884e10ac20b646a288c50ac20b6424884930a620fcc57081830e61047e158811e816702cc579820e818b05cc06241cd806a1d2a08fc1f9039a00f4138808503f60f4c225811f163a142a08fc11f0d7507ee0fc83a7007a04bc567803d04e21a7a0fcc03d03f20f4c229827115b2198428541f9839a110c10a8a4e839b02145ab81cd03f200f40fd8ad908a507ee13889db0d3e2c740b689b683f3021401e8531172a2b540fd8b3d03f20aac15384f509da0cc41af8c9f0af633142aa870a839b08a456c8229007a0aec01a81cc857710dc22981530d3d08a621b8147007a054c33081ab0b7a0f4c33c411f8576047c1bb881a839b0fd41f9822883930e9c6704159949e291c22f89da818b05b448c40858a6200f41918870808f0fd402340839a8a110a01ec0850106054c01e8147110a224c0b4887e807b020c06284fd010a054c298832306ae15840118adb078a0bec0ac8393067a22a446b889310ee230405481c9061a041401e40c5810a051c298808501062d9419384d9039a124427483670b1a0564459889f113622140628876810702140a9808285770df408f41ff83fe05dc0bc891283ff246c0bd8978810702140a3808303fe0f4c2c68a6683ff020c2c683850d19020e042815305760f4c04189da807b00cc2e4803d0bde180416540838a62020c1c9853107e60214041835705760f541e98159078a0cf41a78a3f03fe294c500830d059907fe08282c710f207fa166c1c3015200cc24b8bb90b8e17242eb86070bde0b2c5bf88f885970b2416f82f4810702140a38082857702140a38531057620a432a86d4857714c404182bb02d205bc32a891a857714c44bc816b0caa244a15cc3a714d10abe4ce817b127d020e24783d3089d009e041802684030c14100429581fa1ab2139c1050d0d09961988cee84c30fc45fe425b822a2b52023c323008d091e28a84d08483148c1b54201814e0b2a0f1c5a30e85067e28d8794829f13e42da411f907a0dd441740bb8ede130c4054085810a163405d84fd0b160fd408f85a119c607fc307814f074e16840c4813900a2106412d8339066e091a0a7c58d10520af411e411f810a163405d857904e602ec042858d1a2e1cac5dd85bb010a163405d84fd1a2e1cac27181ff06be0fcc19a85790d16162c229871b0d2e067c1668331029e066c39d40bb87ea0fcc2988be503c602ec0aa8143023d078e1fa8be50a62078c36f86550481078e68b81e30752085446741e387ea2f9429881e30caa02142cf850b03ff162c1fa8d1f04ea2a720f1c3f517ca14c432a81ab88a61a7a0a7c24704b502162988085027e052c0a785a1074e2a645668a6907a609841c9848e829f02140aa80850296305404281e3029604fc0d585c5029e0fcc1e681ff042a1b4c39541ff8c46138c13084a083c7021429881e30ab62b6c2c884d910ba055439a41e3810a0554042814b027e14c40d581e317820e4c2e280850b3e0fcc1e6826104ca12842548c99002a068c15c41e3835602140a5813f08a617120d5c3e70109053e2ce85b1055d02160428143035602140a78a9903c61adc04282010959078e0458084835702140a783d300ca050c30d4085810a0a541a883a703c6105409c81ab0829078e1a883a70b420a54042844b0c1e0aec625813908321394276877903fe078c2b142bb82be06ae09881ab05750d4604282951a2e085427b821511a21cac2c383f50a620d440af83cf0312312c26c8bd90bf2085c41d44f78272334a1a8c15f18961a6a14ac085052a146c65e429587ea0a540c4808506be2f441a8857d0af630dc28c4351810a16441af8bd10e36146c3264295810a2eec14a85870b76114c2274295810a20341f9833509c6057c06c8133052a0f3c1c2823d137d02161f98531179214c41c983f517ca14c432a80850dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c0648be904ea15641e782f48223024457c83e480f31bac10c86eb00f1037622d8a4c80970a9c609804b0113092c0948b608097298c04582a703be2e84025814f1552189455e81cf0a3604b406e801b19960b8c59483610abe0222025c2a7029e2aa40ef8625157a073c045804b087a061408c816305c6044206ec129025a037400d853d091d03760a78b95046e039c05e8ab302ba0b8c377406981ba01a412c862902fd06561c88c2082ff0d1c3db4161808a31d2078c509099e13ac2bd825915da09c45a288c3001a17f434240dd8c520372071c59b0c62181440782570df50376034825901ba1fc407184cf0a721dea071c2a107461094418871f0cca1f54338824307fd037603482a10cb901a631485710b32000412c81af108a2d6468788270f82141c15085ad0cda19ac2268605100601a442881e704720b3c42782dd049e2c52034c57116b2209c28385ad0cd618143908525096e225424d81951536213c16e83bb07821f641f480dd0a1e0a9c121865906a1000612c83f11582038c0008d610b2e16542af857d00d203c40bf84150436058454f84810276054c53288150f8e145a0bfcac1088a11dc2a7817f102a1f1c32e880282ff04841e581df00e905861f880010b2a03c409085970aba12541c783910e721ca444a817e81e3120c222806907e200042cb857d0abe35840718ac10416122c1b880f110aa218c42184230af103c621780f11072213c3e085050c1a19b41508ab881e3197414f8b530f8d01d614e813917e901a656082590fe200046b08ac104b220dc2cb857d0f6e0a8407188310a06155c41386cb1035000626b825f09aa1b3c23684d704be135436785b115820fc412c81af0b6a0394245805b08c201d400083d5153e03c420b8b8919d1000629d853f0a8a135c26a805b035e00040ef84e719da0b54034400189aa133400081e103ba1c9439d82f8800314fc2a284cd035e0004102865f15f605845d2849280eb14ec29f84d508c2135c02d84cd035e0a9c0f880010cbe0f8c16a807500d301a419d43e38a8a06bc1ea86b483e307840ee872503e21cec17c8a9f008e057a17cc3e305f21bd433c407589260b542b3807502bd16d61f884d509ae133438e84850e2e26922d8c4d5099a09841688a7889070fc424145af885e215212fc4c101c62b041f882590d061bf4390825f0e7909660458259099e10f468a45a382420f2a278c4f1154516761f880028907082c242416199d210440b0427d806e2baa136cb85090609f4136457995a2182c28242cf89d60a9457682cf168915b63f28b8d0fa10dae1b589b688f303ac236c20b07f20fdc114820b08f2153c2c6846d14cd0e9617983a48a8f143c273420b81d618a410543ed8a1e151a1d5c2a10f61082e07581af04161dd4116821f87ca2be4572420b81d62bb428781df054e2e2414c84170322051410540eb843e03ac1d58ad916d210cc3b443ab81d6087c2198ad90eb5087e075821f07562b645b4843f0ee50eae21f8ad90ebd087e075821f087a1d745b483470fd90a1615087aa843f10f41a38ad909fe1bfc3bb417f87560c5c10f8aa51349044609486ee81d703ac08884331005044621980eb02222dbc3c6411181d610cc3ec40eb81d610f421f8815068e1fc2075c43d0ada2dbc3bd843f068e15b45b7879c81bf037c142817f01d60fb4088456d887e10f420e856d106e20d42b88cfb0cca19c4425881a8adb10fc1a387e08ad331ec2b2400180022f3a1b2c00106c901c6000807085f7000417d40478002011a2b0c001188d0636000818c8aab00042aa455b800215a2255c0010955154e000855280df0004037454d80022ea21bfc00106fd150e0008cac8a47000454e451980022afa27ec00119ad13ee0008cd089f3000466643e580020f9227bc0010dc901a60008068841f000410744f58002310a06cc00101b109a6000826880d7000403544f180022f62274c0010d85033600080cc89cf000454644e3800213ea17ac0010ad90b2616482f489c3139c277854689b314a430c44d18c662b2a265c6610167000405940c5818a269c0bc8920882f157c2c943d58002162425543cd879a105a123c5a1048d01de03b83d487e70404265431b87e60c6a17bc30505ed0c2e00f830a83b315740ec404b887a012a123c437048d132e0db82868637105418d44ad822a2f9219fc33f104620ca002c3f10009000627485bb000109f60e98d6484e709f413943e787ce19ea1afc35f02e605b448d42b988a60ae422a438d871a26ca254ca251446116c50d44a1837213ca24bc12b07aa23a2249ca7107c509ce273864a820709cc08144158aba0f82081c6a3082a040c4a24491899619fa247c2e317ad11963dc84590e021eea149c0510525013628d804c88c315f40fd859288bf1a142c7424185e60902116c529045a324a228c4e509da151a1c0c3690701105613986a312950f9e0db81c113d50f56095809b12450f362038418877f007c00e88de8753015c027839a871b11844d443858b5e276a1b5c16d13b5018e030806311b503e601b81170e7203e2038caf90a8614f40384367817e29f20c7c0c10a8a063a1b2c5890ad90d7e4d4817912450d461a8895e86af16542c9857b17dd0d4650683b3076a255a02cc2ef05da016461a4335877225ba198c313061228e2193ca4b133a) (ReplayFast.packedGroup 6 0x1e8403d8507085a0dcc0c084691a8218f4301860d0c261454637863705b212443b7407785421abc14f808b16ae013465d837100ee336c0c082470c0610ac6a0407b97e2336a026c04d00f6077442b407b89f201ea03ec52106560dd41b6407b81162d5c1c58abb16e2303a03cc7c7102901de29e8318809b2d5c644831d01162f0443886a90099018e13a83e0806303445af400b801600dc285400b80ee24b401f8a7d001624c40a5890702a624fc4a08475076a24ea005c07900c600c4491800b0292241c09b8039124e00dc48980af124a0684317808b0db6353436840798062248c0058149120e00dc489806302a20ab401c8927001a011405789250342022c39b82e90dee0b7449940638062248c005813702a20a7c68b806305321b82031c0311246002c0a8893f1a2e022c15086c1085e1aca005c00b19f2236c01889230016053449f807912660d1409a891b00c601dc4968039124e0934133807d124901e60188923001604d448d806311b601dc4968039124e00340228079049a099c49282e7067a01f203cccf900170a7c01d89350072249c01b89130016241c057892500f201ec45f8c3f14ee250c25784bd0d7a0a843a0407b801a01141758907006e244c01c8927015e249403b892d04ba0a7c2c140798062248c03d824d00f101ee01b89130072249c0578925018e22fa03cc933006e244c46d80e10bc2179430385d900f201ec1db893a80f711fc01d8935060601dc4968039124e02645878943078a12bc1644031806e244c07f803100f6249445f807f11b604ac67c89070156031e4998077125a026434040ab807624d401c8927032612944a181b90612190c19e816080ff01ec49281f50586018203dc07b120e00c467c407b8072249c01b80af122500c601c8927006e244c018890700f604ac054806103ea02bc492407b849a00dc4898031120e03842f285d90bc6007c07f803b126a00e4493800d032612844a1807f124a02ac2e48ba70072249c0da806100ee24b40fa88db00f2035403d40ab807624d40068303021501fe1268037122600c448380e10bca17dc01c8639124d00c61268037122603fc03b892d007624d401c8927001a01141338925018e02ac46d8639006217d418185d712661b7403f40ab806e05f405540c782fa00dc09580ab827a19e203bc037122602ac0b5807701ea241a03bc15511b60074055803b126a0034076892300ee031c1848303128624cc5d38c57124a126408240c7815600e401b89271226040406980c70582246c09f893081db236c0558039006e249c0db8913020201040c9814b026a24c448d80c7128203b42f482bf00c22b5423b8475127224ec1878bd282ab05240aa818b124505ae0b58925032e07f40fa8931057e01820cbc24d001605ac49280ab007200dc49381b71226040401d89350326236c00e8197120e0a5412985ed126207cc03080a5069613cc1818943187e24ca0cbc24d19f1062e160893082d700dc12a8251120e24c40a5813f0cf102ae055824d006e244c01d893512820f1c49d83c50506010402283fb19f211d4483892304aa094c60b892503e624c2085cba7126502ae085816b006e244c01c8927021602ac2ff83f2815700ec49a8939060a00e401b8675122625041e3893b124e06dc08081930156173449184750d920de4363416b927200ec49a803700720a0c4898941078e24ec49381b702020fcc13f85ff047619cc055892308ea198a085c03b126a00dc48983c71276011402083c5035a2502082c039124e062c01b8913020a241c67c824d032e17c42e881a4820b095407ac5eb052903560d98925076e0ed4499893f069e2e62069c1b70bcd02661db807b8b1a24ea030c09900c2034c4df80d500f6199c058811b031103564a980d3137e01ec04c86670162018407a8153177e03544ff40f592a6018406989bf00f602643338989096227cc4fa839f0bc217a414a83c501a626fc03d8989013226b433380b100c2312c0c489fd00ae311413589f8813302644ff80d3137e018409a895301ea24ac62580d481eb034c4df807b02f6262206ac3b513f902660698404811f02dc5df408d879e0bea03dc0610a9624ac08a806103122f9404c80b713f623c403d8179135901ee02f808d022a034409d89ff18be174c2ee808f14022ebc323406181aa0784030898900f6254c0828be880f703d40698205137d018606a82050216079c4a98061081e0862030c459021607c44ff816b13fa079c4a989fb135a086c4fc8239029223c4030807b0bae1b6417242398686086210dc9ff02d627f40f38953076627dc0828a7484330524478420588e228020f8c13b026a254c0f3c9ff076a07864fe816b88ea2802085c47714010416455810513122d9c54f82fb07b22802082c0d3137e04d40bb89ac81ab26fc069c23d1402060408589fd01aa0f141ec83dd13f205ac4a9801f03c20c1c019810501a631620f0c0a3013a23c4032892a81a7042c06989f307ce07143108a030946164a069c0d507b2034c4558b2b04ee09d44f581b906ca280a0b5c8ab029f2d9c08cc2fb153d03d61da89fe81ab034c07a804f02da05cc4d68b1b1255034e06889ad02d624ac06480d501a6003c00b810b1156024c0298d1d054a0baa085c16d135a310450041059156043408580ff020a27f44f9898912a6)) (q (ReplayFast.packedGroup 6 0xf7450b83070066271408683c5013a0ed45128cd506b615f41f7862b0b1215ec514805905e2279a068c0c907a6271457f80d1057a0182068c1e719a9028e4e280c902ce057459680d1014605cc49840a388163204692409d8146027447a80651261032608980c907b222ec08c80f283e7044c06488bb036e07140de89ef1452279c251855a831b281445d81b7038207144f789f5031a28a20f8c06f1261073e0b889c4835314a41078548819f04ec4d740cb83e2128c0e788bb0192032c06781a9042207fa0f8c12b05b2335201cc1cf007107ae191847f0c3906365d380170319079e0ea831d018200a20abc323175502ce07e801f005e0c1c0ab407180e20e4c5898355016507862ef8c5c83bb0a9c643416394de20da075c26305262f6c1cb81210915038e0d68057033102ae3ba876501561da40b1876b01d603d412c876d0ec6166c151832d084618d42be87730cde1d440718ab881d7058c3b580ab0ed203ac332867103ba1dcc21d859b0ec50776055884b0ed103ae05587690ee203ac3a881dd0ee613fc2128b7283bb058c2c0876a81d7058c3b587710b3a02ac3b4832f0aee2ecc3b9843b16fa1d8c07584c108460dd4288848d0ed9058e0558769198618d433786290ee234d45378772815702ac3b381dd088e1d943b581630ee203d43b6818107d62cdc3b184350ee610ac5a58d3c82c70774223876b0eca02ac3b381630156000c0ee84470ed618543b341638c3e058a0eec5b90ee2077456e876a83bb02ac3b3876517e22cfc276876f05e62c2c2ba8a3e83b334d4215846681571d940558d0d0ed502ae158877108b20e9c2258cf30ec60e4c3e1842906ee290c21c81410ee625ac2b88463076e02aa0b1c4b90ee503666528162819b033406c815c836b08c45f2404b88e206ca003c007009506ce0038478835b001c23041a5800e09ca0d0c00708bd067e00383cc8333001c15d4197800e07ea023c007008d064e003822e8317001c1144049800e01220b7c007047d05ae00386ce82c3001c1924155800e0aa2099c00703b104ae00386a48217001c42c4105800e0dea080c007108d03fe003882081eb001c41f40ed800e07aa070c0070fe5036e00387ca81ab001c3e240d3800e067a063c0070e9902ee0038746815f001c32d4083800e091a02dc0070419011600386b88087001c2034041800e194201fc0070e7100ee00386848073001c3344037800e17ca01ac0070e59006e003801a801b001c02d400b86ee10c2004c0d31499001e01c800b000e03d401f804301b608dc0578045157a0e5a003cd31006a02bc1c48009000e003419d81330a4e151a01ac0af006a00dc2dc84770cf1002e01c8c49015e00e406a847308de1d3c063800b0dfa10bc02080830e25002e01a800b015e00e406a8473018e00ec01b83890e1e02ec222871309a61aac0b7899505e606643a240d58b4e031e01c80af08fe11dc13e8713007600dc06380d39aa628fa063c039015e11dc23f8a4c808300d401b84451ab21c8201cc0af007e011401c8041083a0e5421b8441069e031c56c8692818f00fc022839b09d6031c1b8803500160354383870d01a6140c31d8b1116d903561b885c0818f1c9c38287150e221c8a020c041018e2b6435340c7815e00fc0228657073501060208ad90d2901062158040810700ec01b832680731cbc063872101aa1d3c210804101da020c36280d50e9e1cbc0578371007e01141ce8749069e13fc5f1866d01c218245b58039098231dc3a240838e5e031c39080d50e9e10840578371007e01142b980e100721d14076839d0e920d3c67d84ff0a3e19b430485350982020a076c0d501c2031c05780ed08860d3c04140ed899e038201cc03b007203b426484ba81db02bc01f8045073a0d3c1aa849081c31cbc063872101aa1d3c210873d169219943388cc30e1d0356057803f008a14aa020c035015e010401b8be51aad031e057803f008a0e6c1ca84fd0d5502be020803f018e02bc07f870e815f03b406380af02021d2437e8105007600d43878d5501c20dd42228a3701aa1c4a082c6fd068e1c82080c101087e1d3a057c0c7087a02bc080cd170e9d02be07680c70e9216943878b57015d035606a83c708ea290207fc18901a9031e07680f501b616f4350868f01fe1a44224869506ee031a07fc0f501b61a8434784bf0d3a00d401b83c5000603fc1b78693026207fa07fc4c10986163c2bd869881b7088406d84fa81eb1a242cf822101b614bc0ed84e281db03b4314870e81c300d4005803b006e0382076c03b006a00dc005817b01c3348c4ca40d5806a00ec598800b006e0ec40b783691329034e38184db0e19031e020803f006a00dc0c483b081771d24057c74f09ba1c82055c5071a162f8a04cc5210a59020e289867e80f7058c6818166809b01e403b804d17e61dca026c0ab00ee1ff404187ef009a336c03d87f7013220440018a4107d61ff2055c0770ffa020c3f7804d19b61fdc1c980998b9618f430986370ede1dcc30887cc810701dc27c877280f70dc45ab8082809b01dc03d86e11a620a7c02687f70fde0cac4088375088e10cc6718d19167e000c3fe876f090a12042c2818704820e5c25380ba80f7205403bc7c705421e8403b879f00f602646868cda813310b4539807f8d9a18ea03dc2a100ee1e7c3a8852f0f46) (ReplayFast.packedGroup 6 0x1bb40e180a9005a28ca010c00f014e0e441c7803f0416007c01b8024803f002412c801f004600844b38c55096d00de0538391071e00fc0008c00804b082c0048a510416002401281c3037e06e44f081c713d10096004820b0206096422c8025045600b41058cd8805b14c462a809b0d7e12641988840804b040c4e9802d137a247c189809f18b20b7c62a8314801f0024000811d004a029c1c8838f032e00fc10580f701ce32ac007803701d100960a4811d029a03940a5810b15da0f0c3998025015e0fb201bc0e50125002600483f7006e00e423f816b09ae153a01cc0370012019c2a7858d0d6900de00483f907ee062a004c037000218a422b8009015a0a2c14680af083a039408584e10332157c05382590cae00dc03a845105962e1401c800108b214c40518c631a7601341408c65026e04e454d83bf06a2315405080bf12c6256c4a3895912a2237c4ae81bf05ed02fe1da898d125e279450a8a21143203f40df8380814302841da86d711bd028649780a1143102b620e82590b2a033424581ed0d6901a61da8968806f002420e8481090a0e441c7803f006d0026004841d018601a413181af0a72135c0b5821f091501a62be828f052202bc05f4009815a0e3c1c880c3032e107400484850ec2107432b8259088e01a43e984230fad030e2ca80ad04b207b435a8009815a0e3c004803781861652004c0ad08ee16e41c8838f0266107432b8259000205840908729006e22540fb82fd082603242b68c01001102b605380ad019616542d1854e8197032c05340ad814e02b4066c59501971354061c4d702d502fe053812101ca0662056c41d014e04842d580e5021500e6576803907f20fdc23980ac80730964275802b099e107405f82e1018600e403384868193108c2d74039805611fc01c8d2a818712142ca81d102d502fe5a282e7063a1202033c00108e607ac033881f0ad1019e00083f7016611cc1c881eb035e030c0af8111017e03e403340c387220fdc0d780bf032e162c2aa40bf88e60fe400083f7031607ac533407387f20fdc0c5807308e616e2059c47b036502b60c58d2a814f122c02584888147122c22881351a7502760eb8b2102d6022c1908d2081372fbc663854e811f0eb416b40778abe1642038c57d01c501b62d2807680d7034c003405d82ba20940b3401d8a1a0d72009c4170abe04ac2c8400d801a004c04e89c48027003400e898f002624c404d8175011e23d2009cc65144e019400680a3117623d40b280a7014a11c450d807113e90036035806d002612a457f800d126200744c78175019d004e0368459144e0dc40358a230146259466a83b5076e0c741098a25069e0e5430b80bf14ee20940ae400d80da11640358a2311760034180830f00de286a006c06d00d602b457f80b100d6288c00e898f0146259467380650026017447a8cd50166030c0d880c902420032061c01f070630f2059c0b1176a01b2056c06b08b2028c45d806f063a3352036c01d131e073c0358a23014625941da8a25019e01b450b806b1446028c4b283b5144a335400e898f144e11c40598175019212c4498406d815a00744c780a312ca01ac511806d19aa0ed45128c55069e286c187835b11ea0cf407e83ef0276189c2ea89ae80db028c0358cd5144625941da8a2518aa0d6c00e88bb087a10dc0ae8a7514be09e451380cd08a601b41eb81e30df102b60358a23003a263c1e38a17078a028c087406b80d6032c017c01d131e073c51385b3014625940568a250772284c18f861d078a03cc50d801d131e030c07e801f07a2285c18282950bce17b401780c8815b00744c7813b01a100be00e898f0146259407e801f005e00dc2c68061145202b418881ee81e70c8c07989af003a263c45d817503e103ce433801d18f609e2068c177135d032e23a8a26814701ac09a89af003a05dc4c7408f826e26ba035c9c5003a05c44c740598b1615342784033864619f200eca2700b201ac502810d135e007423a83d306a630e44b2810707a2285c0198bcd1436032c051808f11e9032e50281b7038207140de80c913de27d451489e70196284a051c30b0c8a284a00ec059003a034447a80a70146286a068c05902a2052406840a388ee12b200eca2300b2007447a814900b20544051401d803a285c1ee80f2821f29d466a401d821a26bc00e806b140a288c089810f0bae30a2089c06b140a07cc0648cd480d701ac498810d02f226ba086c059188204d409d80d19446028e4b283b5144901ae02c854b00b2319445d8115186611c40328ce702ca003c03540598146285c02c80d101e729d45f48cd48147028c068cc41135e05b44e240a380b22fa45118307138a00cc02c809d014628740b689ae814725944e28a23021a0ed466a8a250192028c19e835b0c8623d2064ca05037a044a051ca2312ca3354502801f138a04342e685ff050e221c5cc859480b3271404e83d307ba288c50b80c912ca016450280a311ea034416283b513ea2894079835719a9044e0c689e681e722ec19e8cd5069e0d641a68a1b0402154c49840d194460c1c01989c5021a116457f845d144a14cc068834f19a903465028965003e063c0608a29038a173c2fd8cd5198e0f2424c8531098d028e02c80c907a6259451183b5144a33541ad835680b3034445d84ab014603244b283d31446))) (q (q (ReplayFast.packedGroup 6 0x1c0018ad90186006c27f80e10f0a0604215843080072b64055800701c20ebc2de804300262b64070803500062d542b14003802616f400380030b7613b42778ad90c522b5c070806108161f2414e8cfd007d018652283a918fe318c1934035883a00d201fc0d7173600fa009cad90c522b5c070878f0f2e1e0400980ab0afe00d2009c0a30f160334210879300c613442bd8b3a800f2b6405585bb01c20a9c5b18b8b000e19dc05e80e2800f16ec27782a7052e2a5c3148b8d199e2b640708061000e004a030c5bb15b213bc31480dd0d6900fe5898b270d7500be4db8177133d00864a0817b133d007e017818700c2007c03d8775005e048c01f83f7030e05ac39480210741007e01f802f08ea01cc00f403f854e00bc1fb807b030e00fc3e7407b805e11d42de4073817a01860ea803a805f1cfc002812315aa018415a802e80db02cc105406b803618b2024c0091412018416289d9030a061c0858be0807b006c0064035826200d200dc09d0035004e2af8183172a004c5db84170092026c03d40398196021200dc01b013d00a611a86f0803718a414f8039003600a401e807f03ca13dc0ef862f024e05140a0809b041209bc035851b176e065c27683db156500f60148039003601fc003809a80530a8401c801b013a001c014807f0f7a0e4c3d9842708ca2912014c09d0072001c00d807f054200a41d587bf06fa00f2014c2a100520d1c3da402980fe032c15084650a6d006e01c80d300360024014852700e6065400780250216061403640d380722b7c04fc07f00720a84003817f013d027656f803880ff354401c406d8dd2276201cc03900da0a7c15b82b30eea1f3c11d8a8f05122a542db8b2517d2069c03f800104d901fe1448a8f03b6270c03f826c80db027415082850f4213fc37f806c813b01e4150806d009a0a7c07587a715821e8c069809d07fa026204ec5270a1e10f4045838915922ddc67f80d902560272075c2a10f4203ac28180f50c0503ae150864100d9034e07a80d281d304c404d40e78a020b6a072cd270125013e02b804f07ea06b2015c57b04b206bc275802b099e2bb418f859101e22d0413440e195b218a407040e3826e0b4a070c01b0155037600d8b8d152e0a4c04a8a7d0a1601de5968d131655006e5c68ad90b7634442de875d09de012c001807700360a7467e81fe803734445c68ad70eba000c2de804b0b7613bc54b812d025203740538c7f1712157c2b58249082e163c00d82630c92099407540dd8b7613bc54b85bd009613b426f8477027204dc1b1829716c6105c075858e81af0d7c5ce81fe80db01b43d240d38ae615bc3d440b786fe13a422a40998fe2026406b87e8813302dc2b680990fc6034c3f68d3101ea00243f387eb19722b2a06bc0b70ada02640c080d703b21fb206bc181016e15b404c80f50fd6140c2158c04816f026405b87e701a61fb407a87e30e221faa05bc09905621fb427f80b714f21fa46308be30cde170c20e849f0c7d034e3f1809901a613743f340d381a61fa42238b190155034e3f18add089612e42b640b79a3614c41868333093e13b44e080030b7e10242068105009a291400680d3059a02da069ca45148207340a583b512d90346401809f813e2b7c3e0409f9006027c15080cf854e0032066c0a30f1615bc281855080bb29bc02e407994de01e2026ca6f0099032e5378214819329bc3ab40c394de1e2205fca6f0fc102de5378806816329bc3c840af94de1e0a056ca6f0f3902a65378814814b29bc3ee40a394de1e62050ca6f1021027e5378854813729bc221409994de1fba048c0a5105900d601a81e9033e0a7419b83390496006a03fc11b02922b54676407796262e6c245403d885a060403f8468806316841d3803117ee11142198a99007a322c1f882a510ca0bb40a7801680eb293c06e8a4680e3107c1bb85c080830404672813108120102034c58709e9005e00b8cd9066a28ba033c0b103fd018e2c283a480b70aac006403d8ad6091406b80e0806321940008433088a2fdc5fc8031162e06ec540403995b202aa01bc09904f6337a016caf9016a146404a4029809616e2012c00f0b29008e2b580628043019410b401f83be009414d855f004218bc12180ed016e29bc55e8151004632140ee8515003e048453e8bdb0b1e219c65f817d089e3374527833f1469008e0ef80250536090c3178021004604840ce4023882e008c03b4025826e0082011c1d300b500860ef8bfb0406008400fc00d003e0182010c191052d007e15f8a0a803314341b0401780d23362007c023003e04840c3810b001e0a2c05780170a4a0fb200bc01f0242061c0858023001e0a2c0578aed007e096400080250032005c11681ca802f008c007828b15da000412c801f0242061c085803f015e009400b8c07003e04840c3810b0041009617f8328801f007c09081870216003c0048259079606742a7802b08fa11dc6638a3112e20edc5244023803e061c03840218b1e157c140401f814e082c00f85450012357200fc0a707220e3c007801f03aa00a410580210012355a010c0a7041631ec385401f814e0e441c7803f0416003c000802118f6300400481f7003e06bc12c810312e6008c4e989bd13ae070c1db89c7013600b4284803d03520242011c0091496002412c89b5076e008c0b4899a8047) (ReplayFast.packedGroup 6 0x7c00e8021074e2d440da8023017a0364013800280570074010801f074e16842be80b7009e19dc2918066804f054c01e401f803e0072011c0691aa2005a001c00318d900860018454803f000c229401d803a007c09d802f003e006401084b3001601540a9825b02a2045407680ea8043008c00f800b004204ec12d811501b2026c013841a8043007c04d80190046007c00580a302aa0dac1c28147004201345134023805600b40058023063600c2011c033046200b400f800b0146008c2ae83df062e0e5406080348047164c29180230a86026a01ac00b0aba15f41ef803509ca02941684035803e026c0e4841b01d2016a019c02d003e002c051843700c601bc01884ad000606aa018c41501ba2692016c01f005a00c409d802e806300b400580a30062018c0378564806300b400f809b006215740978b070ac900c60018231005a00ac00580f9016a035a016c4ad0062014c02b80e5005900c6256802b003e002c051806f0062045c61d82310b2a10dc0478017008e0312018c4ad0016028c037802d971e0312015c8670039007e00580a30032007c0ac80ef064601bc01580330ac900ae00580a30032007c0ac80ef064601bc01580050aca0f3c02c8532803f00ac00f83670439007e00c8075003e0872015c02b003206044ed80bd04b62e7c62786768057000c00c8a4f085602fa013c5a10aba0e9c2b0401d89660066001800b0032009c042801d1011009e00c8d510155007602080f28033000c00b88088013007c092800b0012162c05185610d610026005812500320c8c0ab83fb08e6002452740198056002c00f858d01c602bc00e8141028a051c059801900ba009c032402b8016049418f83fb019200ac65f401d8016163403081d501c6162c092801d00ca193c05c808103ea050c09e81a1109a00b40068039006a05bc026402d8202005a014c18701e1009e51a89030682291a00bc00b171a009c0008009002e01b40ef800b054e00a404480fb005a355a013c00b015e2e340ef800b054e00a45c4855f08a6009c5318b1b082e19dc03b8564804f002c0ef82a7005202245518bbf03be002c1538029005a1592009c07b07ee0092005c003004e00fc001802700261eb400580790ff22ecc33686090c26183456185730dc61b9c27f85210dfe034401887ff01be00dc0328b571912022c1b88a750e12010c52b8227044a0bcc262877e806f13fc1ba832b085e01f4544834901ce017c1128090804f004c054400b802602a400980491012004c03c85711a9619bc2e1866d0c120194045851b09fe00340c0800b16ae322421b8371063a01141ed8027096a29a4583813f0272125c491894f077a23a44e6846b0212078462e80370bad002e0c0801300f2034400587f8808b022c28d8b57191210dc041837105c613bc28e80430446081c0cd80c7008a0ae2024c01300f210bc27f880903020df4218401380260124153806b18ce02b2035c049017d01a600180a880cb0194001816280cb004c04c403b8186025a010c08d103d005e0c2818701e200ec067847f00d6018200ac0e1002a036c0658774802b008400b8433002a1684032809d099600240348d5680cb00842c68433000d008600b84330916027c219800f000d005e00b8131002a111423b847508e2005c09b8135093a319422382af0fe200844cc817b127100861a188e5076a23fa00bc01508ea11c40108093002e008400a844508e2024c23b844717d2052c05d80648043005423884750042033407b80bb00b5033600a8475088e03fc5c287ce80cb07fc032864f0fe1008600a847108ea008419085a881272d0464e8d3a804332842ed8418802b024c06a80150866061c0108c0717ee00041f88261019a1202010c09301aa004467380208127024c21983f10909024e06a8011086603f404980b5090d03f62b2843301aa0054562848481ef052c00b407f89ca132c03f409581ee0252078c185019e009203fcaf901b100b603f8095005a03c207cc4550ac902362be808d09e1016e026800c809314c402d40078092001a00ec01d000d00a60148006805700ac00340f789b2001a004c009000d006600c8006801f003c0034025804a001a016c02d000d03d6678800681e7151c00340018002001a078c22d000d03b60d2800681d733b400340e388a2001a06ec653000d0366163800681af066400340d38326001a067c10b000d03362988a92819714e400340c984b2001a061c3e5000d02c65768006815f18a400340a58e32001a051c1af000d02862668006813f1514003409d8a82001a047c53b000d0216294800680ff143c003407b89aa001a039c235000d01c61c8800680d708cc0034063870e001a030c54f000d002e27f800a80b70a9c56f8c831aa216ec003852f00c2060402d80c90eaa1d4c27f801b0017108400540618a5e038401e80b080b714bc3ad852f000e016c03880ae80b710043ac404380360e62020c2a7008100d619b808e800f001c021875d006a016c40980610262214a02dcb8d10022fcc0554035971a1fea003c007006a006c0fc805b0eb901864098b930f35016e5c687f4808700d40358006807f006c02d4035806a001c00d80cf102500d60708805171a1f6a009c01b019d001e0528b8d0141000e001800715b21df40018629000e2b643c38003000e2b64070878506ee)) (q (ReplayFast.packedGroup 3 0x36001800b0192029c007802503da001a002c0c90029000e005801d003e168400181310822030c0554003803a008400f83a70b42000c002857d016e013c29186b0800b002c001801f0046007401085a100360034002801901620144039808706be1c9403f80f50346004401d4019804e000c011801f003a00841d38b5100ca141c00c842b053e00ac1b8811e8057002c067809506bd009e00580030032007c011801d00420e9c5a8806500ae08c41fa838d039a02c4177801b001a056c0b684028007002c00f801d004200ac013818914fa19dc5df8057022a16542af849301420b440018153001a339402640278016) (q (ReplayFast.packedGroup 1 0x5c00480b3000e034c055400f8016000c012800f00e2033a007c003001600a4053400d80060fe40058003030a0324053800f004a00340f6804b14cd) (ReplayFast.packedGroup 0 0x58003000a002c00180010006002c0068013001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17809 : (runProg 6 (evenMask 217) (s17809,get4 s17809 0) p17809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h96 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s17809 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5562 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u86 Z1122 86),(R u86 Z1122 86)⟩,(R Z2319 u47 47),Z3613⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z6232 u64 64) u128 128),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,(R (R Z1393 u95 95) u123 123),(R Z2501 u128 128),(R Z3970 u63 63)⟩,⟨⟨(R u4 Z554 4),(R (R Z6880 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1818,(R u53 Z2756 53),(R Z4521 u103 103)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z7199 u47 47),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z2055,(R u121 Z2979 121),(R (R Z5264 u23 23) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5681,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1181 u95 95),Z7761,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2351,Z3713⟩,⟨⟨(R u4 Z341 4),(R (R Z6448 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1513 32),Z2598,(R Z4240 u23 23)⟩,⟨⟨(R u68 Z589 68),(R Z6943 u47 47),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u68 Z1860 68),(R u53 Z2809 53),(R Z4648 u63 63)⟩,⟨⟨(R u86 Z908 86),(R (R Z7292 u64 64) u128 128),(R u86 Z908 86),(R u86 Z908 86)⟩,(R u57 (R u42 Z2086 42) 57),(R u121 (R u117 Z3148 117) 121),(R (R Z5329 u29 29) u103 103)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5749 u63 63) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),(R (R Z7836 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u78 Z2394 78),Z3763⟩,⟨⟨(R u68 Z379 68),(R (R Z6650 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1618 32),Z2666,Z4308⟩,⟨⟨(R u78 Z685 78),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u78 Z685 78),(R u78 Z685 78)⟩,Z1937,Z2898,Z4704⟩,⟨⟨(R u4 Z987 4),Z7438,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u42 Z2161 42),Z3331,(R Z5396 u63 63)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5859 u63 63),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1320,Z2472,Z3866⟩,⟨⟨(R Z461 u14 14),Z6740,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1741,(R u117 Z2738 117),(R Z4416 u29 29)⟩,⟨⟨(R u78 Z701 78),(R Z7134 u47 47),(R u78 Z701 78),(R u78 Z701 78)⟩,Z1973,(R u121 Z2939 121),(R (R (R Z5221 u23 23) u27 27) u63 63)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z7508,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,(R Z2238 u123 123),Z3412,(R (R Z5508 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5571 u29 29) u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1126 86),(R (R Z7729 u64 64) u128 128),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2323,Z3651⟩,⟨⟨(R u78 Z269 78),Z6302,(R u78 Z269 78),(R u78 Z269 78)⟩,(R u124 Z1424 124),(R Z2505 u128 128),(R (R Z4200 u23 23) u29 29)⟩,⟨⟨(R u4 Z561 4),Z6901,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u4 Z1828 4),(R u117 Z2780 117),(R Z4533 u103 103)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z7237 u64 64) u128 128),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z2070,(R u124 Z3093 124),(R Z5283 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5687,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1209 86),(R (R Z7768 u64 64) u128 128),(R u86 Z1209 86),(R u86 Z1209 86)⟩,(R u42 Z2359 42),Z3727⟩,⟨⟨(R u4 Z351 4),(R (R Z6490 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u78 Z1536 78),Z2608,(R (R Z4250 u23 23) u63 63)⟩,⟨⟨(R u78 Z631 78),Z6978,(R u78 Z631 78),(R u78 Z631 78)⟩,Z1865,(R u117 Z2836 117),(R Z4669 u63 63)⟩,⟨⟨Z964,(R (R Z7306 u64 64) u128 128),Z964,Z964⟩,(R u121 Z2123 121),(R Z3180 u64 64),(R Z5334 u29 29)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5817,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1279 121),(R Z7843 u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2433,Z3786⟩,⟨⟨(R u65 Z415 65),(R (R Z6686 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u1 Z1663 1),Z2693,(R Z4344 u27 27)⟩,⟨⟨(R u78 Z689 78),Z7048,(R u78 Z689 78),(R u78 Z689 78)⟩,Z1948,(R Z2907 u128 128),(R Z4720 u63 63)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7467 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2210 u47 47),Z3352,(R Z5414 u63 63)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z6028 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1329,(R (R Z2478 u47 47) u64 64),Z3875⟩,⟨⟨Z493,(R (R Z6792 u64 64) u128 128),Z493,Z493⟩,Z1761,(R u117 Z2742 117),(R Z4469 u103 103)⟩,⟨⟨(R u15 Z706 15),(R (R Z7151 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,Z1984,(R u121 Z2943 121),(R (R Z5227 u23 23) u29 29)⟩,⟨⟨(R u117 Z1067 117),Z7574,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2242,Z3422,(R Z5525 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5582 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z7745 u47 47),Z1161,Z1161⟩,Z2336,Z3683⟩,⟨⟨(R Z328 u79 79),Z6334,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u124 Z1436 124),(R u121 (R u117 Z2538 117) 121),(R Z4220 u23 23)⟩,⟨⟨Z569,(R Z6914 u47 47),Z569,Z569⟩,(R u4 Z1837 4),(R u117 Z2784 117),Z4600⟩,⟨⟨(R u65 Z845 65),Z7274,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2076,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R Z5296 u23 23)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5697 u63 63),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1218,(R Z7812 u47 47),Z1218,Z1218⟩,Z2376,Z3737⟩,⟨⟨(R u68 Z365 68),Z6526,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u86 (R u78 Z1546 78) 86),Z2634,Z4265⟩,⟨⟨(R u78 Z635 78),(R (R Z7000 u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1903 117),Z2859,Z4673⟩,⟨⟨Z970,(R (R Z7387 u64 64) u128 128),Z970,Z970⟩,(R Z2131 u106 106),(R Z3205 u128 128),Z5355⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5831 u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1299,(R (R Z7851 u64 64) u128 128),Z1299,Z1299⟩,(R Z2450 u79 79),Z3799⟩,⟨⟨(R u65 Z424 65),(R (R Z6700 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1698 65),Z2704,(R Z4376 u29 29)⟩,⟨⟨(R u78 Z693 78),Z7085,(R u78 Z693 78),(R u78 Z693 78)⟩,Z1962,(R Z2911 u128 128),(R (R Z5194 u23 23) u29 29)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7478 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2220,Z3359,(R Z5445 u27 27)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z6098 u64 64) u128 128),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1338,Z2484,Z3881⟩,⟨⟨Z523,(R (R Z6828 u64 64) u128 128),Z523,Z523⟩,Z1765,(R u117 Z2747 117),Z4490⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z7167 u47 47),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,Z2030,(R u57 (R u42 Z2952 42) 57),(R (R Z5231 u23 23) u29 29)⟩,⟨⟨(R u86 Z1110 86),Z7637,(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u124 Z2274 124),Z3488,(R (R Z5531 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5657 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1177 u95 95),Z7754,(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2346,Z3691⟩,⟨⟨Z334,Z6394,Z334,Z334⟩,(R Z1497 u95 95),Z2560,(R Z4232 u23 23)⟩,⟨⟨(R u68 Z581 68),(R Z6929 u47 47),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u68 Z1853 68),(R u117 (R u86 Z2788 86) 117),Z4628⟩,⟨⟨(R u86 Z895 86),(R (R Z7282 u64 64) u128 128),(R u86 Z895 86),(R u86 Z895 86)⟩,(R Z2080 u103 103),(R u57 (R u53 Z3110 53) 57),(R Z5308 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5731 u63 63) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1235,Z7823,Z1235,Z1235⟩,(R u78 Z2384 78),Z3758⟩,⟨⟨(R u68 Z372 68),(R (R Z6566 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 (R u31 Z1611 31) 32),(R Z2661 u123 123),Z4291⟩,⟨⟨(R u78 Z681 78),(R (R Z7026 u64 64) u128 128),(R u78 Z681 78),(R u78 Z681 78)⟩,(R u117 Z1917 117),(R Z2883 u64 64),(R Z4690 u63 63)⟩,⟨⟨(R u4 Z980 4),(R (R Z7397 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u42 Z2154 42),(R (R Z3258 u123 123) u128 128),(R Z5366 u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5846 u63 63),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1313,Z2454,Z3830⟩,⟨⟨(R u65 Z431 65),(R (R Z6712 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1712,Z2715,(R Z4398 u29 29)⟩,⟨⟨(R u78 Z697 78),Z7130,(R u78 Z697 78),(R u78 Z697 78)⟩,Z1967,(R u121 Z2931 121),(R (R (R Z5211 u23 23) u27 27) u103 103)⟩,⟨⟨(R u68 Z1016 68),(R (R Z7485 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2228,Z3376,(R (R Z5487 u27 27) u63 63)⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z6168 u64 64) u128 128),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,Z1381,Z2491,Z3926⟩,⟨⟨(R Z544 u79 79),(R (R Z6862 u64 64) u128 128),(R Z544 u79 79),(R Z544 u79 79)⟩,(R Z1814 u103 103),(R u117 Z2751 117),(R Z4509 u63 63)⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R (R Z7187 u64 64) u128 128),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,Z2039,(R u124 (R u121 Z2973 121) 124),(R Z5251 u23 23)⟩,⟨⟨(R u86 Z1116 86),(R (R Z7672 u64 64) u128 128),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u124 Z2287 124),Z3495,(R (R (R Z5541 u29 29) u63 63) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5565 u29 29) u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1123 86),(R (R Z7687 u64 64) u128 128),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z2320,Z3615⟩,⟨⟨(R u78 Z263 78),Z6270,(R u78 Z263 78),(R u78 Z263 78)⟩,Z1394,Z2502,(R Z4190 u23 23)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u4 Z1822 4),(R u53 Z2758 53),(R Z4524 u103 103)⟩,⟨⟨(R u32 Z777 32),(R (R Z7201 u64 64) u128 128),(R u32 Z777 32),(R u32 Z777 32)⟩,Z2056,(R u121 Z2981 121),(R (R Z5266 u23 23) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5683,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1182,(R (R Z7762 u64 64) u128 128),Z1182,Z1182⟩,(R u42 Z2353 42),Z3719⟩,⟨⟨(R u4 Z345 4),Z6450,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u86 Z1531 86),Z2601,(R Z4245 u23 23)⟩,⟨⟨(R u68 Z590 68),(R (R Z6945 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1862 68),(R u53 Z2818 53),Z4652⟩,⟨⟨Z914,Z7295,Z914,Z914⟩,(R u57 (R u42 Z2089 42) 57),(R u121 (R u117 Z3149 117) 121),(R Z5331 u29 29)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5752 u63 63) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1274 121),(R Z7837 u47 47),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2395 u106 106),Z3778⟩,⟨⟨(R u1 Z389 1),(R (R Z6652 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1620 32),Z2667,(R Z4310 u63 63)⟩,⟨⟨(R u78 Z686 78),(R (R Z7036 u64 64) u128 128),(R u78 Z686 78),(R u78 Z686 78)⟩,Z1939,Z2901,(R Z4706 u63 63)⟩,⟨⟨(R u4 Z989 4),(R (R Z7443 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u42 Z2162 42),Z3337,Z5399⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5862 u63 63),(R u1 Z186 1),(R u1 Z186 1)⟩,Z1325,(R (R Z2475 u47 47) u64 64),Z3868⟩,⟨⟨(R u78 Z472 78),Z6742,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1744,(R u117 Z2739 117),(R (R Z4417 u29 29) u63 63)⟩,⟨⟨(R u78 Z702 78),Z7135,(R u78 Z702 78),(R u78 Z702 78)⟩,Z1974,(R u121 Z2940 121),(R (R Z5223 u23 23) u29 29)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7511 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2239 u123 123),Z3413,(R (R Z5521 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5575 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1127 86),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2325,Z3671⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z6306,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R u124 Z1429 124),(R Z2506 u128 128),(R Z4206 u23 23)⟩,⟨⟨(R u4 Z563 4),Z6902,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u4 Z1831 4),(R u117 Z2781 117),(R Z4537 u103 103)⟩,⟨⟨(R u1 Z814 1),(R (R Z7247 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2071,(R u124 Z3094 124),(R Z5288 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5688,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1211 86),(R (R Z7802 u64 64) u128 128),(R u86 Z1211 86),(R u86 Z1211 86)⟩,(R u42 Z2360 42),Z3729⟩,⟨⟨(R u4 Z352 4),(R (R Z6492 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u86 (R u78 Z1543 78) 86),Z2609,(R (R Z4252 u23 23) u63 63)⟩,⟨⟨(R u78 Z632 78),(R (R Z6981 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u53 Z1874 53),(R u117 Z2843 117),(R Z4670 u63 63)⟩,⟨⟨Z966,Z7339,Z966,Z966⟩,(R u121 Z2125 121),(R Z3181 u64 64),(R Z5336 u29 29)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5821,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1280 121),(R (R Z7845 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2439,Z3787⟩,⟨⟨(R u65 Z418 65),(R (R Z6688 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1689 65),(R u124 Z2694 124),(R (R Z4366 u27 27) u63 63)⟩,⟨⟨(R u78 Z690 78),Z7077,(R u78 Z690 78),(R u78 Z690 78)⟩,Z1949,Z2908,(R Z4729 u63 63)⟩,⟨⟨(R u68 Z1004 68),Z7470,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2215 u47 47),Z3353,(R Z5417 u63 63)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6034,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1330,(R (R Z2479 u47 47) u64 64),Z3876⟩,⟨⟨(R u15 Z500 15),Z6800,(R u15 Z500 15),(R u15 Z500 15)⟩,(R Z1762 u106 106),(R u117 Z2743 117),Z4477⟩,⟨⟨(R u15 Z707 15),(R Z7160 u47 47),(R u15 Z707 15),(R u15 Z707 15)⟩,(R Z1998 u47 47),(R u121 Z2944 121),(R (R Z5228 u23 23) u29 29)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7577 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u42 Z2243 42),Z3424,(R Z5526 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5583 u29 29) u63 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1162,(R (R Z7747 u64 64) u128 128),Z1162,Z1162⟩,Z2342,Z3684⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z6346 u64 64) u128 128),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R Z1441 u96 96),(R u121 (R u117 Z2544 117) 121),(R Z4224 u23 23)⟩,⟨⟨(R u68 Z574 68),(R (R Z6916 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u4 Z1838 4),(R u117 Z2785 117),(R Z4620 u63 63)⟩,⟨⟨(R u65 Z851 65),Z7276,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2077 u103 103),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z5299 u23 23)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5703,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1221 86),(R (R Z7814 u64 64) u128 128),(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R u78 Z2378 78),Z3738⟩,⟨⟨(R u68 Z366 68),(R (R Z6530 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 (R u31 Z1607 31) 32),Z2646,Z4268⟩,⟨⟨(R Z651 u79 79),(R (R Z7015 u64 64) u128 128),(R Z651 u79 79),(R Z651 u79 79)⟩,(R u117 Z1905 117),Z2878,Z4676⟩,⟨⟨(R u4 Z973 4),(R (R Z7391 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,(R u42 Z2147 42),(R Z3206 u128 128),Z5356⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5834 u63 63),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1300,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1300,Z1300⟩,(R (R Z2451 u79 79) u103 103),Z3823⟩,⟨⟨(R u65 Z427 65),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1700 65),(R u124 Z2706 124),(R (R Z4377 u29 29) u103 103)⟩,⟨⟨(R u78 Z694 78),(R (R Z7117 u64 64) u128 128),(R u78 Z694 78),(R u78 Z694 78)⟩,Z1963,(R u57 Z2917 57),(R (R Z5197 u23 23) u103 103)⟩,⟨⟨(R u68 Z1012 68),Z7479,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2222,Z3372,(R Z5452 u27 27)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6100 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1339,Z2485,Z3910⟩,⟨⟨(R Z540 u79 79),Z6844,(R Z540 u79 79),(R Z540 u79 79)⟩,Z1782,(R u117 Z2748 117),Z4493⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R (R Z7169 u64 64) u128 128),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,Z2032,(R u57 Z2953 57),(R (R Z5233 u23 23) u29 29)⟩,⟨⟨(R u86 Z1113 86),(R (R Z7642 u64 64) u128 128),(R u86 Z1113 86),(R u86 Z1113 86)⟩,(R u124 Z2276 124),Z3489,(R (R Z5535 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5662 u63 63) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1178,(R (R Z7758 u64 64) u128 128),Z1178,Z1178⟩,Z2347,Z3707⟩,⟨⟨(R u4 Z335 4),(R (R Z6398 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1498,Z2576,(R Z4234 u23 23)⟩,⟨⟨(R u68 Z583 68),(R (R Z6931 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u68 Z1854 68),(R u117 (R u86 Z2789 86) 117),Z4629⟩,⟨⟨(R u86 Z897 86),Z7288,(R u86 Z897 86),(R u86 Z897 86)⟩,(R Z2081 u103 103),(R u57 (R u53 Z3122 53) 57),(R (R Z5309 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5732 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1265 121),(R Z7827 u47 47),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2388,Z3759⟩,⟨⟨(R u68 Z373 68),(R (R Z6568 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 (R u31 Z1612 31) 32),Z2662,Z4293⟩,⟨⟨(R u78 Z682 78),(R (R Z7030 u64 64) u128 128),(R u78 Z682 78),(R u78 Z682 78)⟩,(R Z1919 u103 103),Z2891,(R Z4691 u63 63)⟩,⟨⟨(R u4 Z982 4),Z7428,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u42 Z2157 42),(R (R (R Z3259 u95 95) u123 123) u128 128),(R Z5369 u103 103)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5849 u63 63),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1315,Z2465,Z3837⟩,⟨⟨Z436,(R (R Z6730 u64 64) u128 128),Z436,Z436⟩,(R u42 Z1723 42),(R u53 Z2724 53),(R Z4400 u29 29)⟩,⟨⟨(R u78 Z698 78),Z7131,(R u78 Z698 78),(R u78 Z698 78)⟩,Z1968,(R u121 Z2932 121),(R (R Z5214 u23 23) u27 27)⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,Z2230,Z3378,(R Z5490 u27 27)⟩⟩,⟨⟨⟨(R Z250 u14 14),Z6174,(R Z250 u14 14),(R Z250 u14 14)⟩,(R (R Z1389 u95 95) u123 123),Z2493,Z3942⟩,⟨⟨(R Z545 u79 79),(R (R Z6868 u64 64) u128 128),(R Z545 u79 79),(R Z545 u79 79)⟩,Z1815,(R u117 Z2752 117),(R Z4510 u63 63)⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z7190,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,Z2042,(R u124 (R u121 Z2974 121) 124),(R (R Z5257 u23 23) u63 63)⟩,⟨⟨(R u86 Z1117 86),(R (R Z7677 u64 64) u128 128),(R u86 Z1117 86),(R u86 Z1117 86)⟩,(R Z2290 u106 106),Z3498,(R Z5555 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5568 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1124 86),(R (R Z7696 u64 64) u128 128),(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R Z2321 u47 47),Z3633⟩,⟨⟨(R u86 Z264 86),(R (R Z6290 u64 64) u128 128),(R u86 Z264 86),(R u86 Z264 86)⟩,(R u32 Z1406 32),(R Z2503 u128 128),(R (R Z4196 u23 23) u27 27)⟩,⟨⟨(R u4 Z557 4),Z6895,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u4 Z1825 4),(R u53 Z2759 53),(R Z4528 u103 103)⟩,⟨⟨(R u78 Z797 78),Z7231,(R u78 Z797 78),(R u78 Z797 78)⟩,Z2067,(R u57 Z3013 57),(R Z5278 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5685,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1200 32),(R (R Z7765 u64 64) u128 128),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u42 Z2354 42),Z3722⟩,⟨⟨(R u4 Z346 4),Z6454,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u78 Z1532 78),Z2602,(R Z4246 u23 23)⟩,⟨⟨(R u68 Z592 68),(R (R Z6958 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1863 68),(R u117 Z2833 117),Z4653⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z7303,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,(R u57 Z2095 57),Z3158,(R Z5332 u29 29)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5795 u63 63),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1276 121),(R (R Z7839 u64 64) u128 128),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2428,Z3780⟩,⟨⟨(R u1 Z392 1),(R (R Z6670 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1623 32),Z2672,(R Z4312 u63 63)⟩,⟨⟨(R u78 Z687 78),Z7038,(R u78 Z687 78),(R u78 Z687 78)⟩,Z1942,Z2904,(R Z4708 u63 63)⟩,⟨⟨(R u4 Z990 4),(R (R Z7452 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2189,Z3341,(R Z5402 u63 63)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5871 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1326,(R Z2476 u47 47),Z3873⟩,⟨⟨(R u78 Z478 78),(R (R Z6747 u64 64) u128 128),(R u78 Z478 78),(R u78 Z478 78)⟩,Z1750,(R u117 Z2740 117),(R (R Z4418 u29 29) u63 63)⟩,⟨⟨(R u78 Z703 78),(R (R Z7136 u64 64) u128 128),(R u78 Z703 78),(R u78 Z703 78)⟩,Z1975,(R u121 Z2941 121),(R (R (R Z5224 u23 23) u29 29) u103 103)⟩,⟨⟨(R u117 Z1064 117),Z7526,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2240 u123 123),Z3417,(R Z5523 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5576 u29 29) u63 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1128 86),Z7743,(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2332,Z3675⟩,⟨⟨Z281,Z6310,Z281,Z281⟩,(R u124 Z1430 124),(R u57 (R u53 Z2512 53) 57),(R (R Z4210 u23 23) u103 103)⟩,⟨⟨(R u4 Z564 4),Z6905,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u4 Z1834 4),(R u117 Z2782 117),(R Z4548 u103 103)⟩,⟨⟨(R u65 Z840 65),Z7252,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2072,(R u124 Z3098 124),(R (R Z5291 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5691,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1212 86),(R (R Z7807 u64 64) u128 128),(R u86 Z1212 86),(R u86 Z1212 86)⟩,Z2362,Z3733⟩,⟨⟨(R u4 Z353 4),Z6494,(R u4 Z353 4),(R u4 Z353 4)⟩,(R u86 Z1544 86),Z2611,(R Z4257 u29 29)⟩,⟨⟨(R u78 Z633 78),(R (R Z6991 u64 64) u128 128),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u53 Z1879 53),(R u117 Z2845 117),(R Z4671 u63 63)⟩,⟨⟨Z967,(R (R Z7342 u64 64) u128 128),Z967,Z967⟩,(R u121 Z2126 121),Z3183,(R (R Z5339 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5822 u63 63),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1288,(R (R (R Z7847 u47 47) u64 64) u128 128),Z1288,Z1288⟩,(R Z2448 u103 103),Z3789⟩,⟨⟨(R u65 Z421 65),Z6694,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1692 65),(R u124 Z2697 124),(R (R Z4368 u27 27) u63 63)⟩,⟨⟨(R u78 Z691 78),Z7078,(R u78 Z691 78),(R u78 Z691 78)⟩,Z1955,(R Z2909 u128 128),(R Z4730 u63 63)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7473 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2216,Z3355,(R (R Z5429 u27 27) u29 29)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6042,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1336,Z2481,Z3877⟩,⟨⟨(R Z517 u27 27),(R (R Z6805 u64 64) u128 128),(R Z517 u27 27),(R Z517 u27 27)⟩,(R Z1763 u106 106),(R u117 Z2744 117),Z4481⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R (R Z7162 u64 64) u128 128),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,(R Z2001 u47 47),(R (R u121 Z2945 121) u123 123),(R (R Z5229 u23 23) u29 29)⟩,⟨⟨(R u86 Z1103 86),(R (R Z7587 u64 64) u128 128),(R u86 Z1103 86),(R u86 Z1103 86)⟩,(R u42 Z2246 42),Z3427,(R Z5528 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5586 u29 29) u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,Z7749,Z1165,Z1165⟩,Z2344,Z3686⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R Z6348 u64 64) u128 128),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,Z1479,(R u121 (R u117 Z2550 117) 121),(R Z4228 u23 23)⟩,⟨⟨(R u68 Z577 68),Z6920,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u68 Z1848 68),(R u117 (R u86 Z2786 86) 117),Z4624⟩,⟨⟨(R Z885 u22 22),(R (R Z7277 u64 64) u128 128),(R Z885 u22 22),(R Z885 u22 22)⟩,(R Z2078 u103 103),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R Z5302 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5704 u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1224 86),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2382,Z3739⟩,⟨⟨(R u68 Z367 68),(R (R Z6532 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 (R u31 Z1608 31) 32),Z2649,Z4277⟩,⟨⟨(R u78 Z679 78),(R (R Z7021 u64 64) u128 128),(R u78 Z679 78),(R u78 Z679 78)⟩,(R u117 Z1907 117),(R Z2880 u64 64),Z4677⟩,⟨⟨(R u4 Z976 4),(R (R Z7394 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u42 Z2149 42),(R Z3208 u128 128),Z5359⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5837 u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1302,(R (R Z2452 u79 79) u103 103),Z3827⟩,⟨⟨(R u65 Z428 65),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1703 65),(R u124 Z2709 124),(R Z4385 u29 29)⟩,⟨⟨(R u78 Z695 78),(R (R Z7127 u64 64) u128 128),(R u78 Z695 78),(R u78 Z695 78)⟩,Z1964,(R u57 Z2928 57),(R Z5200 u23 23)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7482 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2224,Z3373,(R (R Z5453 u27 27) u63 63)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6162,(R u65 Z219 65),(R u65 Z219 65)⟩,Z1370,Z2487,(R Z3914 u27 27)⟩,⟨⟨(R Z541 u79 79),(R (R Z6847 u64 64) u128 128),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1789,(R u117 Z2749 117),Z4497⟩,⟨⟨(R u15 Z716 15),Z7176,(R u15 Z716 15),(R u15 Z716 15)⟩,Z2033,(R u57 (R u42 Z2954 42) 57),(R (R (R Z5234 u23 23) u29 29) u63 63)⟩,⟨⟨(R u86 Z1114 86),(R (R Z7651 u64 64) u128 128),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u124 Z2278 124),Z3491,(R (R Z5538 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5673,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1179 u95 95),Z7759,(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2348,Z3710⟩,⟨⟨(R u4 Z339 4),(R (R Z6400 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1499 u95 95),Z2581,(R Z4236 u23 23)⟩,⟨⟨(R u68 Z586 68),Z6934,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u68 Z1857 68),Z2806,Z4644⟩,⟨⟨(R u86 Z901 86),(R (R Z7289 u64 64) u128 128),(R u86 Z901 86),(R u86 Z901 86)⟩,Z2082,(R u121 (R u117 Z3136 117) 121),(R (R Z5312 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5737 u63 63) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),(R (R Z7829 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u78 Z2389 78),Z3761⟩,⟨⟨(R u68 Z377 68),(R (R Z6626 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 (R u31 Z1614 31) 32),(R Z2663 u123 123),Z4296⟩,⟨⟨(R u78 Z683 78),(R Z7031 u47 47),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1924,Z2895,(R Z4692 u63 63)⟩,⟨⟨(R u4 Z984 4),Z7430,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u42 Z2158 42),(R (R (R Z3260 u95 95) u123 123) u128 128),Z5390⟩⟩,⟨⟨⟨Z175,(R Z5852 u63 63),Z175,Z175⟩,Z1316,Z2467,Z3854⟩,⟨⟨Z440,Z6733,Z440,Z440⟩,(R u42 Z1729 42),(R u53 Z2728 53),(R Z4404 u29 29)⟩,⟨⟨(R u78 Z699 78),Z7132,(R u78 Z699 78),(R u78 Z699 78)⟩,Z1971,(R u121 Z2933 121),(R (R Z5218 u23 23) u27 27)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z7488 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,Z2233,Z3382,(R Z5504 u27 27)⟩⟩,⟨⟨⟨(R (R Z253 u14 14) u22 22),(R Z6224 u47 47),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,(R (R Z1390 u95 95) u123 123),Z2495,Z3954⟩,⟨⟨(R u4 Z548 4),(R (R Z6873 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R Z1816 u103 103),(R u53 Z2754 53),(R Z4512 u63 63)⟩,⟨⟨Z758,Z7197,Z758,Z758⟩,Z2044,(R u124 (R u121 Z2976 121) 124),(R (R Z5259 u23 23) u103 103)⟩,⟨⟨(R u86 Z1119 86),(R (R Z7681 u64 64) u128 128),(R u86 Z1119 86),(R u86 Z1119 86)⟩,(R Z2316 u47 47),Z3566,(R Z5557 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5570 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1125 86),(R (R Z7722 u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2322,Z3642⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z6292 u64 64) u128 128),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,(R (R Z1418 u27 27) u60 60),(R Z2504 u128 128),(R (R Z4197 u23 23) u29 29)⟩,⟨⟨(R u4 Z560 4),(R (R Z6900 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u4 Z1827 4),(R u53 Z2761 53),(R Z4532 u103 103)⟩,⟨⟨(R u78 Z799 78),Z7234,(R u78 Z799 78),(R u78 Z799 78)⟩,Z2068,(R u124 Z3092 124),(R Z5281 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5686 u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2356,Z3726⟩,⟨⟨(R u4 Z347 4),Z6478,(R u4 Z347 4),(R u4 Z347 4)⟩,(R u86 (R u78 Z1534 78) 86),Z2607,(R Z4248 u23 23)⟩,⟨⟨Z599,(R (R Z6970 u64 64) u128 128),Z599,Z599⟩,(R u68 Z1864 68),(R u117 Z2834 117),Z4668⟩,⟨⟨Z961,(R Z7304 u47 47),Z961,Z961⟩,(R u121 Z2121 121),(R Z3179 u64 64),(R Z5333 u29 29)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5806 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2430,Z3782⟩,⟨⟨(R u1 Z398 1),(R (R Z6672 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u32 Z1632 32) u64 64),(R Z2692 u60 60),(R (R Z4328 u27 27) u103 103)⟩,⟨⟨(R u78 Z688 78),Z7043,(R u78 Z688 78),(R u78 Z688 78)⟩,Z1945,(R Z2906 u128 128),(R Z4718 u63 63)⟩,⟨⟨(R u68 Z999 68),Z7464,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2198,Z3351,(R Z5407 u63 63)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z6026 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1328,(R (R Z2477 u47 47) u64 64),Z3874⟩,⟨⟨(R Z490 u106 106),Z6789,(R Z490 u106 106),(R Z490 u106 106)⟩,(R Z1760 u106 106),(R u117 Z2741 117),(R (R Z4419 u29 29) u63 63)⟩,⟨⟨(R u78 Z704 78),Z7148,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1976,(R u121 Z2942 121),(R (R Z5226 u23 23) u29 29)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7530 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z2241 u123 123),Z3418,(R Z5524 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5580 u29 29) u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,Z7744,Z1158,Z1158⟩,Z2334,Z3677⟩,⟨⟨(R Z304 u23 23),Z6326,(R Z304 u23 23),(R Z304 u23 23)⟩,(R u124 Z1435 124),(R u57 (R u53 Z2518 53) 57),(R (R Z4212 u23 23) u103 103)⟩,⟨⟨(R u4 Z566 4),Z6913,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u4 Z1836 4),(R u117 (R u86 Z2783 86) 117),(R (R Z4552 u63 63) u103 103)⟩,⟨⟨(R u65 Z843 65),(R (R Z7256 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2073,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z5294 u23 23)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5692 u63 63),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1215,(R (R Z7811 u64 64) u128 128),Z1215,Z1215⟩,(R u42 Z2365 42),Z3735⟩,⟨⟨(R u68 Z361 68),Z6518,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u78 Z1545 78),Z2623,(R Z4260 u29 29)⟩,⟨⟨(R u78 Z634 78),Z6996,(R u78 Z634 78),(R u78 Z634 78)⟩,(R u53 Z1885 53),(R u117 Z2847 117),(R Z4672 u63 63)⟩,⟨⟨Z968,(R (R Z7361 u64 64) u128 128),Z968,Z968⟩,(R u121 Z2128 121),(R Z3184 u64 64),(R Z5352 u103 103)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5827 u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1296,(R (R (R Z7850 u47 47) u64 64) u128 128),Z1296,Z1296⟩,(R (R Z2449 u79 79) u103 103),Z3791⟩,⟨⟨(R u65 Z422 65),(R (R Z6698 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1694 65),(R u124 Z2703 124),(R Z4373 u29 29)⟩,⟨⟨(R u78 Z692 78),(R (R Z7081 u64 64) u128 128),(R u78 Z692 78),(R u78 Z692 78)⟩,Z1961,(R Z2910 u128 128),(R Z4732 u63 63)⟩,⟨⟨(R u68 Z1008 68),Z7475,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2219,Z3357,(R (R (R Z5430 u27 27) u29 29) u63 63)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6078,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1337,Z2482,Z3878⟩,⟨⟨Z522,Z6825,Z522,Z522⟩,(R Z1764 u106 106),(R u117 Z2745 117),Z4489⟩,⟨⟨(R u15 Z710 15),(R (R Z7166 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R Z2003 u47 47),(R u57 Z2951 57),(R (R Z5230 u23 23) u29 29)⟩,⟨⟨(R u86 Z1107 86),(R (R Z7596 u64 64) u128 128),(R u86 Z1107 86),(R u86 Z1107 86)⟩,(R Z2267 u60 60),Z3433,(R Z5530 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5656 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1176 u95 95),(R (R Z7753 u64 64) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2345,Z3690⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z6354,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,(R Z1495 u95 95),(R u121 (R u117 Z2551 117) 121),(R Z4230 u23 23)⟩,⟨⟨(R u68 Z580 68),Z6928,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u68 Z1851 68),(R u117 Z2787 117),Z4626⟩,⟨⟨Z888,Z7279,Z888,Z888⟩,(R Z2079 u103 103),Z3105,(R Z5303 u23 23)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5707 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1233 u96 96),(R (R Z7822 u64 64) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u78 Z2383 78),Z3756⟩,⟨⟨(R u68 Z371 68),Z6562,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 (R u31 Z1609 31) 32),(R Z2660 u123 123),Z4281⟩,⟨⟨(R u78 Z680 78),Z7023,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u117 Z1914 117),(R Z2881 u64 64),Z4688⟩,⟨⟨(R u4 Z978 4),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u42 Z2151 42),Z3209,(R Z5362 u63 63)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5842 u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1305,(R (R Z2453 u79 79) u103 103),Z3829⟩,⟨⟨(R u65 Z430 65),(R (R Z6710 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1706,(R u124 Z2710 124),(R Z4389 u29 29)⟩,⟨⟨(R u78 Z696 78),Z7129,(R u78 Z696 78),(R u78 Z696 78)⟩,Z1965,(R u57 Z2929 57),(R Z5206 u23 23)⟩,⟨⟨(R u68 Z1015 68),Z7484,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2226,Z3375,(R Z5486 u27 27)⟩⟩,⟨⟨⟨Z228,(R (R Z6166 u64 64) u128 128),Z228,Z228⟩,Z1375,Z2489,(R Z3918 u29 29)⟩,⟨⟨Z543,Z6859,Z543,Z543⟩,(R Z1813 u103 103),(R u117 Z2750 117),Z4508⟩,⟨⟨(R u31 (R u15 Z717 15) 31),Z7184,(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,Z2038,(R u57 (R u42 Z2956 42) 57),(R (R Z5247 u23 23) u103 103)⟩,⟨⟨(R u86 Z1115 86),(R (R Z7666 u64 64) u128 128),(R u86 Z1115 86),(R u86 Z1115 86)⟩,(R u124 Z2285 124),Z3493,(R (R Z5540 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5680,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1180 u95 95),(R Z7760 u47 47),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R u42 Z2349 42),Z3712⟩,⟨⟨(R u4 Z340 4),(R (R Z6446 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1500,Z2585,(R Z4238 u23 23)⟩,⟨⟨(R u68 Z587 68),Z6942,(R u68 Z587 68),(R u68 Z587 68)⟩,(R u68 Z1859 68),(R u53 Z2807 53),(R Z4646 u63 63)⟩,⟨⟨(R u86 Z903 86),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u86 Z903 86),(R u86 Z903 86)⟩,Z2083,(R u121 (R u117 Z3142 117) 121),(R Z5328 u29 29)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5742 u63 63) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u78 Z2390 78),Z3762⟩,⟨⟨(R u68 Z378 68),(R (R Z6628 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 Z1617 32),(R Z2665 u123 123),Z4297⟩,⟨⟨(R u78 Z684 78),(R (R Z7033 u64 64) u128 128),(R u78 Z684 78),(R u78 Z684 78)⟩,Z1935,Z2897,Z4701⟩,⟨⟨(R u4 Z986 4),(R (R Z7433 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u42 Z2159 42),(R (R Z3263 u95 95) u123 123),Z5393⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5856 u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1317,Z2469,Z3861⟩,⟨⟨(R u42 Z456 42),Z6738,(R u42 Z456 42),(R u42 Z456 42)⟩,Z1735,(R u117 Z2737 117),(R Z4405 u29 29)⟩,⟨⟨(R u78 Z700 78),Z7133,(R u78 Z700 78),(R u78 Z700 78)⟩,Z1972,(R u121 Z2934 121),(R (R Z5220 u23 23) u27 27)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),Z7495,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,(R Z2236 u123 123),Z3384,(R (R Z5505 u27 27) u63 63)⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z6230 u64 64) u128 128),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,(R Z1391 u123 123),Z2498,Z3958⟩,⟨⟨(R u4 Z551 4),(R (R Z6877 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R Z1817 u103 103),(R u53 Z2755 53),(R Z4520 u103 103)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z7198,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z2052,(R u121 Z2977 121),(R (R Z5261 u23 23) u103 103)⟩,⟨⟨(R u86 Z1120 86),(R (R Z7684 u64 64) u128 128),(R u86 Z1120 86),(R u86 Z1120 86)⟩,(R Z2318 u47 47),Z3585,(R (R Z5558 u29 29) u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17809 ok17809)
