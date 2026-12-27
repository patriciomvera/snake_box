import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s23733 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 17046274053) (lf 90119) (lf 90119)) (node (lf 122606218076303) (lf 8412697199984778100822) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023060679) (lf 8191246159524894654478) (lf 127008023060679) (lf 127008023060679)) (lf 614443)) (node (node (lf 10403029131) (lf 927828389892030494) (lf 10403029131) (lf 10403029131)) (node (lf 12416589993) (lf 1022420479572934678) (lf 12416589993) (lf 12416589993)) (node (lf 999913480378695822) (lf 8117450180428713984022) (lf 999913480378695822) (lf 999913480378695822)) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 98961147215924) (lf 1220629) (lf 1220629)) (node (lf 3691405347) (lf 1130522265537675312) (lf 3691405347) (lf 3691405347)) (node (lf 999917878962077846) (lf 7674701306558673305632) (lf 999917878962077846) (lf 999917878962077846)) (lf 3440955)) (node (node (lf 8043618172539877081226) (lf 963872580610654266) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 7231916387398939181068) (lf 12685107373) (lf 12685107373)) (node (lf 1144036915530023070) (lf 8117414170323392626744) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3383707))) (node (node (node (lf 1597587) (lf 139652204912724) (lf 1597587) (lf 1597587)) (node (lf 10805829777) (lf 1022395190134030348) (lf 10805829777) (lf 10805829777)) (node (lf 5973352521) (lf 6789122476433113088020) (lf 5973352521) (lf 5973352521)) (lf 2072813)) (node (node (lf 9961376916589078724614) (lf 1135024764445442078) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941055082509) (lf 1022438072027676698) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 7969714100451206758426) (lf 14698602707) (lf 14698602707)) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 139650056945716) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 1022435875286089788) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584816600607743361050) (lf 8191327234213792120864) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3457357)) (node (node (lf 14832607393) (lf 1144030866067587130) (lf 14832607393) (lf 14832607393)) (node (lf 139650796044446) (lf 8191327223218675843084) (lf 139650796044446) (lf 139650796044446)) (node (lf 761937) (lf 7969930291925018607676) (lf 761937) (lf 761937)) (lf 138549069389854))) (node (node (node (lf 581639) (lf 138553901244518) (lf 581639) (lf 581639)) (node (lf 125905424130211) (lf 1022439170599796748) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107553867) (lf 7231817313704694988822) (lf 6107553867) (lf 6107553867)) (lf 958547)) (node (node (lf 3288473615) (lf 837764093791649836) (lf 3288473615) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 1022439171941974048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762974726246480931749908) (lf 8191345245313766752282) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3277079)) (node (node (lf 3825410069) (lf 8486529193584326639668) (lf 3825410069) (lf 3825410069)) (node (lf 34638307581975) (lf 1022438074980466758) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869901) (lf 7969876235535350530084) (lf 6241869901) (lf 6241869901)) (lf 3391835)) (node (node (lf 18144022421519) (lf 963886874261880908) (lf 18144022421519) (lf 18144022421519)) (node (lf 466977) (lf 7674521152677973508110) (lf 466977) (lf 466977)) (node (lf 59930430971973) (lf 8191291225207982391364) (lf 59930430971973) (lf 59930430971973)) (lf 98965106819124))) (node (node (node (lf 1187973) (lf 1135006072747491358) (lf 1187973) (lf 1187973)) (node (lf 2751782949) (lf 1022405086275698708) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114897932) (lf 8191093041535610290198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15638143161)) (node (node (lf 14027071633) (lf 8043735273822407524396) (lf 14027071633) (lf 14027071633)) (node (lf 96768433111182) (lf 1130506871703568422) (lf 96768433111182) (lf 96768433111182)) (node (lf 48934106488855) (lf 7231916398394055458848) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 50031738707987) (lf 1035944469373550646) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 7674521151578461880332) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938719) (lf 7969840213335401267248) (lf 52232909938719) (lf 52232909938719)) (lf 3211625)) (node (node (lf 86441664369572614550798358) (lf 1144031966921408590) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 97926090784102505085681668) (lf 7674566188674247294990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 127008761233574) (lf 954865384510095418)))) (node (node (node (node (lf 1138821) (lf 1026933973798649934) (lf 1138821) (lf 1138821)) (node (lf 122608365592727) (lf 1144040763551432790) (lf 122608365592727) (lf 122608365592727)) (node (lf 8486430125394151096454) (lf 5682272796012252938260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941707)) (node (node (lf 13624270987) (lf 1026907583170576414) (lf 13624270987) (lf 13624270987)) (node (lf 3959791659) (lf 972859989528608790) (lf 3959791659) (lf 3959791659)) (node (lf 5436448785) (lf 8117504223624242528278) (lf 5436448785) (lf 5436448785)) (lf 3162371)) (node (node (lf 10182981044251920580612) (lf 837768491838160948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 1022420481854636088) (lf 12148170899) (lf 12148170899)) (node (lf 12691760790363645214744) (lf 7305793446681575456800) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3350935)) (node (node (lf 14832378011) (lf 138550947971130) (lf 14832378011) (lf 14832378011)) (node (lf 16980091061) (lf 8191147079233580695564) (lf 16980091061) (lf 16980091061)) (node (lf 6376104017) (lf 8117450199120411656248) (lf 6376104017) (lf 6376104017)) (lf 810734803271188510))) (node (node (node (lf 106501) (lf 139652339114070) (lf 106501) (lf 106501)) (node (lf 11208532131) (lf 1022405085738827788) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 7674692292762348781588) (lf 14027399367) (lf 14027399367)) (lf 16980484269)) (node (node (lf 9731956875) (lf 1144034162723471390) (lf 9731956875) (lf 9731956875)) (node (lf 90673421238057828838834188) (lf 1022413883174158368) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 8191147086930162090010) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 118208171532435) (lf 7896161325630509187124) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447573) (lf 1022424880303865918) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610379350171) (lf 6789149506826970382372) (lf 122610379350171) (lf 122610379350171)) (lf 3375445)) (node (node (lf 14832607373) (lf 1135024766324490298) (lf 14832607373) (lf 14832607373)) (node (lf 516153) (lf 5903624714399380570126) (lf 516153) (lf 516153)) (node (lf 5973352481) (lf 8191327249606954909756) (lf 5973352481) (lf 5973352481)) (lf 837764097616855084))) (node (node (node (lf 1630343) (lf 7600833264370896437278) (lf 1630343) (lf 1630343)) (node (lf 125906229469349) (lf 1022401787338113038) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 6051252714582900473878) (lf 13893197963) (lf 13893197963)) (lf 2056403)) (node (node (lf 5435957261) (lf 8486340038001930223660) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1022413883442593828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330785989) (lf 7010501426313609642016) (lf 121510330785989) (lf 121510330785989)) (lf 3244315)) (node (node (lf 10268893333) (lf 927843783054671926) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 1022439175163199568) (lf 3825655861) (lf 3825655861)) (node (lf 14832853205) (lf 8191147093527231856678) (lf 14832853205) (lf 14832853205)) (lf 3539291)) (node (node (lf 52229017165839) (lf 981902372551442508) (lf 52229017165839) (lf 52229017165839)) (node (lf 4765294659) (lf 6493947546356924235790) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 8191345275000580702288) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 138550545801268))) (node (node (node (lf 1253521) (lf 1026907583170396190) (lf 1253521) (lf 1253521)) (node (lf 3825541157) (lf 1022420479438716948) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465414) (lf 6789194535126662774806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15571026104)) (node (node (lf 1812111379) (lf 1144030865128063020) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 1022431475763118118) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8191147090228696973344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457325)) (node (node (lf 10671579283) (lf 138552827101238) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 6493974566855176880140) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612375) (lf 7305793455477668479024) (lf 140202699612375) (lf 140202699612375)) (lf 3285391)) (node (node (lf 88521357615247) (lf 1144039663502917710) (lf 88521357615247) (lf 88521357615247)) (node (lf 954873085387358340) (lf 6936714440123032567822) (lf 954873085387358340) (lf 954873085387358340)) (lf 1621353597059530792) (lf 1026922978548154426)))) (node (node (node (node (lf 1138823) (lf 963886877550231636) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104918) (lf 1144039664308224090) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 7674521155976508391444) (lf 1646665) (lf 1646665)) (lf 2056395)) (node (node (lf 1155085) (lf 8412643126002923978782) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 1130525562327777302) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 8560289131788860375062) (lf 1728595) (lf 1728595)) (lf 3514795)) (node (node (lf 14295408787) (lf 1135009372758818868) (lf 14295408787) (lf 14295408787)) (node (lf 1482805) (lf 1022431476971077688) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 7674737335355692335136) (lf 14564368585) (lf 14564368585)) (lf 3260741)) (node (node (lf 12684845197) (lf 8486430117691059191866) (lf 12684845197) (lf 12684845197)) (node (lf 4228341815) (lf 8191183108030599725068) (lf 4228341815) (lf 4228341815)) (node (lf 778329) (lf 8191327247407931654200) (lf 778329) (lf 778329)) (lf 86870478913566))) (node (node (node (lf 1155205) (lf 139652607549530) (lf 1155205) (lf 1155205)) (node (lf 12013887651) (lf 1022418279878557708) (lf 12013887651) (lf 12013887651)) (node (lf 14564270277) (lf 8191291198819703324692) (lf 14564270277) (lf 14564270277)) (lf 15906513073)) (node (node (lf 10671480971) (lf 139654889455646) (lf 10671480971) (lf 10671480971)) (node (lf 103915460059301) (lf 1130507970812559392) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132995625029) (lf 8191201130125690634266) (lf 51132995625029) (lf 51132995625029)) (lf 3195157)) (node (node (lf 963857191877664902) (lf 1144030865664933940) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 846777897163571348) (lf 1022425980218163268) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122610245001371) (lf 8191147092427720228900) (lf 122610245001371) (lf 122610245001371)) (lf 3490133)) (node (node (lf 990895282853200012) (lf 1144034164602519610) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4094107697) (lf 8117234003248553295886) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 8191246185913173721150) (lf 827491) (lf 827491)) (lf 981879285692973100))) (node (node (node (lf 335889) (lf 8486276979910565527582) (lf 335889) (lf 335889)) (node (lf 8412526037914533249156) (lf 1022420479036063758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 7010483406417541988374) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 9731956877) (lf 954857684640301100) (lf 9731956877) (lf 9731956877)) (node (lf 12819243175) (lf 1022424878559035428) (lf 12819243175) (lf 12819243175)) (node (lf 119311307415701) (lf 7969732118148251156512) (lf 119311307415701) (lf 119311307415701)) (lf 3522847)) (node (node (lf 10805780629) (lf 138550947823670) (lf 10805780629) (lf 10805780629)) (node (lf 1531963) (lf 1044959922616074328) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8191201136722760400934) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 52228882915351) (lf 138553095569484) (lf 52228882915351) (lf 52228882915351)) (node (lf 13624729795) (lf 7674539167076483022862) (lf 13624729795) (lf 13624729795)) (lf 1062977070778040484) (lf 113258757996598))) (node (node (node (lf 1646745) (lf 7600896314765679738910) (lf 1646745) (lf 1646745)) (node (lf 7046897705) (lf 1022438071625023508) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 8191183113528157863958) (lf 114912858267791) (lf 114912858267791)) (lf 2072827)) (node (node (lf 12013707411) (lf 8412697176895033917484) (lf 12013707411) (lf 12013707411)) (node (lf 1450153) (lf 1022418282294476848) (lf 1450153) (lf 1450153)) (node (lf 119311441748119) (lf 7674674284960909033504) (lf 119311441748119) (lf 119311441748119)) (lf 3424565)) (node (node (lf 12550627475) (lf 138553095569462) (lf 12550627475) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8117288045344570212364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612319) (lf 8117459201921619902512) (lf 140202699612319) (lf 140202699612319)) (lf 3424627)) (node (node (lf 105014166282391) (lf 1135024768069320788) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026937276696404100) (lf 8191147080333092323342) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1908967) (lf 138550948438074)))) (node (node (node (node (lf 1204363) (lf 138552693268564) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 1135033565236215908) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 7231817312605183361044) (lf 7047028807) (lf 7047028807)) (lf 7315693645)) (node (node (lf 11610988683) (lf 8043735266125826129950) (lf 11610988683) (lf 11610988683)) (node (lf 12550758563) (lf 1130500273828397082) (lf 12550758563) (lf 12550758563)) (node (lf 14430150867) (lf 6936696432321592819738) (lf 14430150867) (lf 14430150867)) (lf 3293449)) (node (node (lf 7822230218758660702340) (lf 963869282075770932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538661720085) (lf 1022424880169648188) (lf 33538661720085) (lf 33538661720085)) (node (lf 52233044189211) (lf 7969930276531855818784) (lf 52233044189211) (lf 52233044189211)) (lf 3227975)) (node (node (lf 12684894357) (lf 8043735281518988918842) (lf 12684894357) (lf 12684894357)) (node (lf 12819325087) (lf 8191201122429109239820) (lf 12819325087) (lf 12819325087)) (node (lf 778273) (lf 7674728343549600366652) (lf 778273) (lf 778273)) (lf 981871589111578654))) (node (node (node (lf 1105927) (lf 138553767026788) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 1022425976460066828) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 6493947550754970746902) (lf 15638143177) (lf 15638143177)) (lf 129757943038128)) (node (node (lf 7600770206283894702214) (lf 8412526040109193527340) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511117) (lf 1022435873407041568) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 7969930273233320935450) (lf 48933972254741) (lf 48933972254741)) (lf 3326229)) (node (node (lf 2214797335) (lf 8412697181293080428596) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930791) (lf 1022439174357893188) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224362949183415074970) (lf 8117414159328276348964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473751)) (node (node (lf 18144022454295) (lf 1135033562417643578) (lf 18144022454295) (lf 18144022454295)) (node (lf 499761) (lf 6789077437138304417806) (lf 499761) (lf 499761)) (node (lf 1892579) (lf 8117540274411494113342) (lf 1892579) (lf 1892579)) (lf 139649520541740))) (node (node (node (lf 1187975) (lf 810734799445983262) (lf 1187975) (lf 1187975)) (node (lf 10847144904496058220550) (lf 1022435872199081998) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 51132458639373) (lf 8117288050842128351254) (lf 51132458639373) (lf 51132458639373)) (lf 7852433461)) (node (node (lf 10805715085) (lf 138550008447020) (lf 10805715085) (lf 10805715085)) (node (lf 11476983951) (lf 1022438072698765348) (lf 11476983951) (lf 11476983951)) (node (lf 990909030104334484) (lf 8117315077937450762272) (lf 990909030104334484) (lf 990909030104334484)) (lf 3227941)) (node (node (lf 14563942553) (lf 16912056374) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 8191020978444014092300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376054863) (lf 6936804530807277813808) (lf 6376054863) (lf 6376054863)) (lf 3506533)) (node (node (lf 34636696838159) (lf 139653278367820) (lf 34636696838159) (lf 34636696838159)) (node (lf 55530505150531) (lf 6789122473134578204686) (lf 55530505150531) (lf 55530505150531)) (lf 108203214782563847118798918) (lf 17046741046))) (node (node (node (lf 1006739467) (lf 8412553054010376405022) (lf 1006739467) (lf 1006739467)) (node (lf 15637749927) (lf 1022405086409916438) (lf 15637749927) (lf 15637749927)) (node (lf 122609439662223) (lf 8191201127926667378710) (lf 122609439662223) (lf 122609439662223)) (lf 139105000063196)) (node (node (lf 14161207443) (lf 1135032461966475308) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1022424879364341808) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 7674692299359418548256) (lf 122609976631495) (lf 122609976631495)) (lf 3408183)) (node (node (lf 14698373275) (lf 138553900974134) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 7969732107153134878732) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699514015) (lf 8191327243009885143088) (lf 140202699514015) (lf 140202699514015)) (lf 3449251)) (node (node (lf 87421577519247) (lf 1135032464650829908) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630687948871) (lf 8191201123528620867598) (lf 56630687948871) (lf 56630687948871)) (lf 15638241449) (lf 117656670355532))))) (node (node (node (node (node (lf 548875) (lf 17046741068) (lf 548875) (lf 548875)) (node (lf 122608365592731) (lf 1135026967226826838) (lf 122608365592731) (lf 122608365592731)) (node (lf 118211393151171) (lf 8117540248023215046670) (lf 118211393151171) (lf 118211393151171)) (lf 109412288176133264657432618)) (node (node (lf 11476770955) (lf 954849988058906654) (lf 11476770955) (lf 11476770955)) (node (lf 15637815465) (lf 1022421579084578838) (lf 15637815465) (lf 15637815465)) (node (lf 999912930287337614) (lf 8191237156723686408214) (lf 999912930287337614) (lf 999912930287337614)) (lf 17114808542)) (node (node (lf 46732801122323) (lf 954862082686631988) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 1022438073504071728) (lf 3691405331) (lf 3691405331)) (node (lf 999917328870719638) (lf 7969849211738563002400) (lf 999917328870719638) (lf 999917328870719638)) (lf 3473723)) (node (node (lf 10805797013) (lf 981886979388571706) (lf 10805797013) (lf 10805797013)) (node (lf 16980091067) (lf 7674638245168773726220) (lf 16980091067) (lf 16980091067)) (node (lf 1144036915261587614) (lf 8191201146618365050936) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 16912523271))) (node (node (node (lf 1597603) (lf 1026938371845161046) (lf 1597603) (lf 1597603)) (node (lf 88521290481808) (lf 1022398488668962828) (lf 88521290481808) (lf 88521290481808)) (node (lf 7047094345) (lf 6936714443421567451156) (lf 7047094345) (lf 7047094345)) (lf 1941677)) (node (node (lf 81605370651179753903570950) (lf 1144031963700183070) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538393350157) (lf 1022439171539320858) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134467) (lf 8117288053041151606810) (lf 14430134467) (lf 14430134467)) (lf 3326221)) (node (node (lf 84023517438318590189256710) (lf 8412643138097551884340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 1022438074309378108) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825607806998102042) (lf 8560262115688654241824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3490125)) (node (node (lf 12684796045) (lf 8043744288718243676218) (lf 12684796045) (lf 12684796045)) (node (lf 516157) (lf 8191345237617185357836) (lf 516157) (lf 516157)) (node (lf 6241787937) (lf 8117504244514963456060) (lf 6241787937) (lf 6241787937)) (lf 138549069406238))) (node (node (node (lf 1171591) (lf 17047715973) (lf 1171591) (lf 1171591)) (node (lf 99517413499043) (lf 1044959917515800588) (lf 99517413499043) (lf 99517413499043)) (node (lf 6107521035) (lf 7674539171474529533974) (lf 6107521035) (lf 6107521035)) (lf 958515)) (node (node (lf 5435957263) (lf 7822257251347178405932) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 1130525562998865952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510599237843) (lf 6125057710773940551712) (lf 121510599237843) (lf 121510599237843)) (lf 3326231)) (node (node (lf 5972893717) (lf 1144039661758087220) (lf 5972893717) (lf 5972893717)) (node (lf 65425170161703) (lf 1044959921408114758) (lf 65425170161703) (lf 65425170161703)) (node (lf 51133398294605) (lf 8191291207615796346916) (lf 51133398294605) (lf 51133398294605)) (lf 3440987)) (node (node (lf 34636831121431) (lf 1026937269984591948) (lf 34636831121431) (lf 34636831121431)) (node (lf 401441) (lf 8117243010447808053262) (lf 401441) (lf 401441)) (node (lf 57731139018789) (lf 8191345268403510935620) (lf 57731139018789) (lf 57731139018789)) (lf 927840488345157684))) (node (node (node (lf 1253509) (lf 1144013272002232350) (lf 1253509) (lf 1253509)) (node (lf 3288670247) (lf 1022407285298987028) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 6936723451720333836310) (lf 1695823) (lf 1695823)) (lf 1900760)) (node (node (lf 14027202705) (lf 8412670155297269645356) (lf 14027202705) (lf 14027202705)) (node (lf 104465417191566) (lf 1022421580158320678) (lf 104465417191566) (lf 104465417191566)) (node (lf 47834326425623) (lf 7305703374689027883040) (lf 47834326425623) (lf 47834326425623)) (lf 3309863)) (node (node (lf 50031738707979) (lf 138552692867126) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559963) (lf 8117243009348296425484) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909873183) (lf 8117414165925346115632) (lf 52232909873183) (lf 52232909873183)) (lf 3309929)) (node (node (lf 86441664369572614550798350) (lf 8412697195586731589710) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 97926681115941660810297348) (lf 7969714093854136991758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 954865384644313146)))) (node (node (node (node (lf 1204357) (lf 138552290615374) (lf 1204357) (lf 1204357)) (node (lf 122608365592719) (lf 139654889914454) (lf 122608365592719) (lf 122608365592719)) (node (lf 8486466154191170060422) (lf 5903633724897170210836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941675)) (node (node (lf 11476885643) (lf 138549068922910) (lf 11476885643) (lf 11476885643)) (node (lf 1417387) (lf 1022435872735952918) (lf 1417387) (lf 1417387)) (node (lf 14027448521) (lf 8117540252421261557782) (lf 14027448521) (lf 14027448521)) (lf 3195139)) (node (node (lf 10182981059645083369476) (lf 7822257255745224917044) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 1022421581366280248) (lf 12550824099) (lf 12550824099)) (node (lf 14564384981) (lf 7674728328156437577760) (lf 14564384981) (lf 14564384981)) (lf 3375425)) (node (node (lf 10403094669) (lf 139650459598906) (lf 10403094669) (lf 10403094669)) (node (lf 16980091053) (lf 7231952416195958210572) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 8191246182614638837816) (lf 778333) (lf 778333)) (lf 86870344515614))) (node (node (node (lf 172037) (lf 1026940570734198874) (lf 172037) (lf 172037)) (node (lf 11476967587) (lf 1022407284762116108) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 7969840197942238478356) (lf 14564270279) (lf 14564270279)) (lf 7449927759)) (node (node (lf 10671497359) (lf 1135032461026951198) (lf 10671497359) (lf 10671497359)) (node (lf 97318390292645) (lf 1022418281220735008) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 8191183115727181119514) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 711652314142883974) (lf 8043735278220454035508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 1022431477373730878) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439131) (lf 6936768495413189017636) (lf 121510733439131) (lf 121510733439131)) (lf 3391829)) (node (node (lf 846764701211852940) (lf 8412697184591615311930) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228259873) (lf 6789068429939049660430) (lf 4228259873) (lf 4228259873)) (node (lf 729121) (lf 8191345264005464424508) (lf 729121) (lf 729121)) (lf 927836090298646572))) (node (node (node (lf 139271) (lf 7822194193255813709854) (lf 139271) (lf 139271)) (node (lf 125906229502117) (lf 1022405085873045518) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698504387) (lf 6493974572352735019030) (lf 14698504387) (lf 14698504387)) (lf 2056371)) (node (node (lf 3288604689) (lf 1135009372221947948) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 1022418281489170468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117112149942421) (lf 7231862355198526914592) (lf 117112149942421) (lf 117112149942421)) (lf 3277083)) (node (node (lf 10805780631) (lf 954865381221548086) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 1044959922079203408) (lf 12416622761) (lf 12416622761)) (node (lf 16980353243) (lf 6936804525309719674918) (lf 16980353243) (lf 16980353243)) (lf 3318163)) (node (node (lf 52231030448159) (lf 138552827101260) (lf 52231030448159) (lf 52231030448159)) (node (lf 13356277955) (lf 6936669404126758780942) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 8191345279398627213400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 139650057412660))) (node (node (node (lf 1384593) (lf 138549068742686) (lf 1384593) (lf 1384593)) (node (lf 7046766629) (lf 1022424877485293588) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945547) (lf 8117360108436166410262) (lf 122609573945547) (lf 122609573945547)) (lf 15571026104)) (node (node (lf 1812127763) (lf 8043744281021662281772) (lf 1812127763) (lf 1812127763)) (node (lf 1369121227708629008) (lf 1022435873809694758) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038389123694614) (lf 6936804522011184791584) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211569)) (node (node (lf 10671579275) (lf 139652338729014) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 6789122472035066576908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245099679) (lf 7674728336952530599984) (lf 122610245099679) (lf 122610245099679)) (lf 3482023)) (node (node (lf 105014166282395) (lf 139654889848910) (lf 105014166282395) (lf 105014166282395)) (node (lf 1026930679425286276) (lf 6789194530728616263694) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1621353596925313064) (lf 1026922978682372154)))) (node (node (node (node (lf 1204359) (lf 981901275925528660) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843104910) (lf 1135033564565127258) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528773) (lf 7969669061156398088212) (lf 4899528773) (lf 4899528773)) (lf 2056363)) (node (node (lf 42334217707533) (lf 8486430102297896402974) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400995) (lf 1044959918186889238) (lf 1400995) (lf 1400995)) (node (lf 5839167571) (lf 6051252716781923729434) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 12147957909) (lf 1144016572013559860) (lf 12147957909) (lf 12147957909)) (node (lf 33538930286629) (lf 1130524465097834552) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564368537) (lf 7969885240535582031904) (lf 14564368537) (lf 14564368537)) (lf 3342661)) (node (node (lf 14832328845) (lf 1135020368277913658) (lf 14832328845) (lf 14832328845)) (node (lf 4228341791) (lf 7231970430594467725324) (lf 4228341791) (lf 4228341791)) (node (lf 6376071201) (lf 8191345261806441168952) (lf 6376071201) (lf 6376071201)) (lf 954849991347306526))) (node (node (node (lf 1220741) (lf 139652607565914) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 1022420478901846028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 8191327227616722354196) (lf 15638012101) (lf 15638012101)) (lf 15638077617)) (node (node (lf 113810124955787) (lf 810742496027377708) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511141) (lf 1022424878290599968) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 8191210137324945391642) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 963857191810515078) (lf 8043744285419708792884) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 828761849185206420) (lf 1022431477776384068) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675210) (lf 8117396144929766834212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359063)) (node (node (lf 990895282450497676) (lf 8486529196882861523002) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4094107681) (lf 5682272792713718054926) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 7969930293024530235454) (lf 843875) (lf 843875)) (lf 1026915279751708679))) (node (node (node (lf 598033) (lf 1135001674700914718) (lf 598033) (lf 598033)) (node (lf 8412526040113556504708) (lf 1022424877082640398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132727140421) (lf 7231844335302459260950) (lf 51132727140421) (lf 51132727140421)) (lf 137454121795762)) (node (node (lf 10805715087) (lf 981879282807177260) (lf 10805715087) (lf 10805715087)) (node (lf 11879637135) (lf 1022425978070679588) (lf 11879637135) (lf 11879637135)) (node (lf 990910679573217476) (lf 8117306070738196004896) (lf 990910679573217476) (lf 990910679573217476)) (lf 3359011)) (node (node (lf 12416393365) (lf 139650459451446) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 5903597691702104670220) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087639) (lf 8191246172719034187814) (lf 6376087639) (lf 6376087639)) (lf 3375461)) (node (node (lf 34636696870927) (lf 139652607197260) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161600707) (lf 8117261024846317568014) (lf 14161600707) (lf 14161600707)) (lf 1062975421309026468) (lf 116557158711350))) (node (node (node (lf 1646761) (lf 7822257243650597011486) (lf 1646761) (lf 1646761)) (node (lf 11342766245) (lf 1022439171136667668) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945487) (lf 7010609507207108591638) (lf 122609573945487) (lf 122609573945487)) (lf 2089211)) (node (node (lf 14161191059) (lf 8486484153190006341676) (lf 14161191059) (lf 14161191059)) (node (lf 1450129) (lf 1022420481317765168) (lf 1450129) (lf 1450129)) (node (lf 122610110881991) (lf 8117396142730743578656) (lf 122610110881991) (lf 122610110881991)) (lf 3473717)) (node (node (lf 14698111123) (lf 1035953265466703926) (lf 14698111123) (lf 14698111123)) (node (lf 1548349) (lf 8191075021639542636556) (lf 1548349) (lf 1548349)) (node (lf 140202699579599) (lf 8560181059691454447664) (lf 140202699579599) (lf 140202699579599)) (lf 3506547)) (node (node (lf 105014166282383) (lf 8412697198885266473044) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 8191183109130111352846) (lf 1630279) (lf 1630279)) (lf 15638257865) (lf 138550948454458)))) (node (node (node (node (lf 1335435) (lf 138552692867079) (lf 1335435) (lf 1335435)) (node (lf 270367) (lf 1144040764490956900) (lf 270367) (lf 270367)) (node (lf 5436416069) (lf 7674539170375017906196) (lf 5436416069) (lf 5436416069)) (lf 7315693613)) (node (node (lf 11611021453) (lf 8412670147600688250910) (lf 11611021453) (lf 11611021453)) (node (lf 12550758539) (lf 1130504671874973722) (lf 12550758539) (lf 12550758539)) (node (lf 14698586323) (lf 7010483408616565243930) (lf 14698586323) (lf 14698586323)) (lf 3178765)) (node (node (lf 1237015) (lf 981883680853688372) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 1022425979681292348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825608357357961290) (lf 8117504229121800667168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260743)) (node (node (lf 14832378005) (lf 8412670162993851039802) (lf 14832378005) (lf 14832378005)) (node (lf 17114325179) (lf 8117423153333391573004) (lf 17114325179) (lf 17114325179)) (node (lf 6241853521) (lf 8191237177614407335996) (lf 6241853521) (lf 6241853521)) (lf 981871589245796382))) (node (node (node (lf 122887) (lf 139653278638180) (lf 122887) (lf 122887)) (node (lf 88253503491431971867082756) (lf 1022431474018287628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 6789095455934860443670) (lf 1663051) (lf 1663051)) (lf 15839396016)) (node (node (lf 1187857) (lf 1135006073687015468) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 1130522264463933472) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132995510293) (lf 8191291202118238208026) (lf 51132995510293) (lf 51132995510293)) (lf 3162391)) (node (node (lf 3825410071) (lf 8486484157588052852788) (lf 3825410071) (lf 3825410071)) (node (lf 34638441930775) (lf 1044959921273897028) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 8191201135623248773156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490135)) (node (node (lf 18144022454287) (lf 1144040761672384570) (lf 18144022454287) (lf 18144022454287)) (node (lf 499745) (lf 6936651389728249266190) (lf 499745) (lf 499745)) (node (lf 1859779) (lf 8191327250706466537534) (lf 1859779) (lf 1859779)) (lf 139649520558124))) (node (node (node (lf 1253511) (lf 7822230222052832739358) (lf 1253511) (lf 1253511)) (node (lf 10847144912192706764806) (lf 1022438071222370318) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100344827939109294114947140) (lf 8191075027137100775446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986798679)) (node (node (lf 11879456909) (lf 139649520074796) (lf 11879456909) (lf 11879456909)) (node (lf 12819193999) (lf 1044959919126413348) (lf 12819193999) (lf 12819193999)) (node (lf 990910679573102740) (lf 8191102054232423186464) (lf 990910679573102740) (lf 990910679573102740)) (lf 3309861)) (node (node (lf 14564139161) (lf 17046274102) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 5903633720499123699724) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376054815) (lf 7010591507102250238000) (lf 6376054815) (lf 6376054815)) (lf 3424615)) (node (node (lf 52228882882575) (lf 139653412601932) (lf 52228882882575) (lf 52228882882575)) (node (lf 55531042021443) (lf 6936696425724523053070) (lf 55531042021443) (lf 55531042021443)) (lf 128108608413863) (lf 17046757430))) (node (node (node (lf 1812045835) (lf 8486340030305348829214) (lf 1812045835) (lf 1812045835)) (node (lf 11879653541) (lf 1022407285433204758) (lf 11879653541) (lf 11879653541)) (node (lf 999913480378728646) (lf 8191210135125922136086) (lf 999913480378728646) (lf 999913480378728646)) (lf 139105000063164)) (node (node (lf 12013756563) (lf 1144039661221216300) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1022425978875985968) (lf 3691421747) (lf 3691421747)) (node (lf 999917878962176198) (lf 7969840204539308245024) (lf 999917878962176198) (lf 999917878962176198)) (lf 3424567)) (node (node (lf 102815008776339) (lf 139653412601910) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094074925) (lf 8191093036038052151308) (lf 4094074925) (lf 4094074925)) (node (lf 1144036915530088654) (lf 8191345257408394657840) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3187075)) (node (node (lf 105014032031895) (lf 1144039663905570900) (lf 105014032031895) (lf 105014032031895)) (node (lf 98530627489893313900199942) (lf 8191210130727875624974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1908937) (lf 117656804573260))))) (node (node (node (node (node (lf 548899) (lf 17046274055) (lf 548899) (lf 548899)) (node (lf 105014031999119) (lf 1144034166481567830) (lf 105014031999119) (lf 105014031999119)) (node (lf 127008023109831) (lf 8191327224318187470862) (lf 127008023109831) (lf 127008023109831)) (lf 1941731)) (node (node (lf 13624254603) (lf 963857187447865374) (lf 13624254603) (lf 13624254603)) (node (lf 15637881001) (lf 1022424877619511318) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 8191246163922941165590) (lf 1712209) (lf 1712209)) (lf 17114808510)) (node (node (lf 46732801155093) (lf 981883680853508148) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 1130525564072607792) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 8117423164328507850784) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 10805797005) (lf 1026922976333365306) (lf 10805797005) (lf 10805797005)) (node (lf 12685058221) (lf 7969786150348663422988) (lf 12685058221) (lf 12685058221)) (node (lf 9371950412022486253726) (lf 8191210153817619808312) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 774706006252159006))) (node (node (node (lf 7158066364012550996100) (lf 138552827486294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1022399588180606988) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 7969732111551181389844) (lf 7047159881) (lf 7047159881)) (lf 16980484325)) (node (node (lf 9961593089371192508422) (lf 8412697169198452523038) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538124849165) (lf 1022407286104293408) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134419) (lf 8191075029336124031002) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 84023517546404981246148614) (lf 1135020367875260468) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 1044959920737026108) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610379350227) (lf 8191345248612301635616) (lf 122610379350227) (lf 122610379350227)) (lf 3440975)) (node (node (lf 14832279693) (lf 8412679170193105797178) (lf 14832279693) (lf 14832279693)) (node (lf 4228325425) (lf 5534689832924518449166) (lf 4228325425) (lf 4228325425)) (node (lf 761889) (lf 8191291220809935880252) (lf 761889) (lf 761889)) (lf 139648581017630))) (node (node (node (lf 1237127) (lf 17047715975) (lf 1237127) (lf 1237127)) (node (lf 99517413531813) (lf 1022398488803180558) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893198019) (lf 8117261029244364079126) (lf 13893198019) (lf 13893198019)) (lf 111830139851395718072385586)) (node (node (lf 2214731789) (lf 8043618180232095678508) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1044959918857977888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530437) (lf 6493992592248802672672) (lf 119311307530437) (lf 119311307530437)) (lf 3162395)) (node (node (lf 3825475609) (lf 139654889635892) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 1022435876628267088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 8117540260117842952228) (lf 6241820749) (lf 6241820749)) (lf 3473755)) (node (node (lf 52229017165847) (lf 138552692867148) (lf 52229017165847) (lf 52229017165847)) (node (lf 11806195463340117327904) (lf 8191029986742780477454) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 64328208785445) (lf 8117540284307098763344) (lf 64328208785445) (lf 64328208785445)) (lf 981883683739484212))) (node (node (node (lf 1384581) (lf 837756396002263070) (lf 1384581) (lf 1384581)) (node (lf 7046766631) (lf 1022413882368851988) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 7305658333195195957270) (lf 44535523106831) (lf 44535523106831)) (lf 1900728)) (node (node (lf 1204243) (lf 8486457131592242069548) (lf 1204243) (lf 1204243)) (node (lf 104465417158798) (lf 1022424878693253158) (lf 104465417158798) (lf 104465417158798)) (node (lf 52232641372183) (lf 7674638256163890004000) (lf 52232641372183) (lf 52232641372183)) (lf 3375405)) (node (node (lf 10404224882845061103626) (lf 139652204494902) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916399648939) (lf 8191029985643268849676) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232641437727) (lf 8191201142220318539824) (lf 52232641437727) (lf 52232641437727)) (lf 3457387)) (node (node (lf 86441664369572614550765582) (lf 1135026966689955918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117111478853827) (lf 8117288046444081840142) (lf 117111478853827) (lf 117111478853827)) (lf 57731273498697) (lf 963872583899070522)))) (node (node (node (node (lf 1335429) (lf 138552290631758) (lf 1335429) (lf 1335429)) (node (lf 7010483411371519295630) (lf 8486529214475047567450) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8486466157489772093574) (lf 6789077440436839301140) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1859787)) (node (node (lf 13624369291) (lf 139648580550686) (lf 13624369291) (lf 13624369291)) (node (lf 11611234467) (lf 1022438071759241238) (lf 11611234467) (lf 11611234467)) (node (lf 14027448465) (lf 8191327228716233981974) (lf 14027448465) (lf 14027448465)) (lf 3227907)) (node (node (lf 10182981059645284720644) (lf 8043618184630142189620) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12550824083) (lf 1130507972423172152) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 7969876233336327274528) (lf 14564384969) (lf 14564384969)) (lf 3408193)) (node (node (lf 12684845205) (lf 8043708259921224646714) (lf 12684845205) (lf 12684845205)) (node (lf 1135011022429913260) (lf 7674674273965792755724) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376103969) (lf 8117504242315940200504) (lf 6376103969) (lf 6376103969)) (lf 837756401035460638))) (node (node (node (lf 303109) (lf 138553095921754) (lf 303109) (lf 303109)) (node (lf 12013838499) (lf 1022408384273760268) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 8191201126827155750932) (lf 15638012103) (lf 15638012103)) (lf 15906709713)) (node (node (lf 113810124972175) (lf 1144039660281692190) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511147) (lf 1022420480244023328) (lf 103915728511147) (lf 103915728511147)) (node (lf 1744981) (lf 7674692296060883664922) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 7895918115861830975622) (lf 8412670159695316156468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 1130525565012131902) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066955) (lf 7231916400593078714404) (lf 122610245066955) (lf 122610245066955)) (lf 3424597)) (node (node (lf 990879889287708812) (lf 8486484160886587736122) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 516145) (lf 7231790287708884205582) (lf 516145) (lf 516145)) (node (lf 663585) (lf 8560289152679581302844) (lf 663585) (lf 663585)) (lf 954857687928700972))) (node (node (node (lf 335879) (lf 8043555122140730982430) (lf 335879) (lf 335879)) (node (lf 6641602578041397330052) (lf 1022407284896333838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698504331) (lf 6789122477532624715798) (lf 14698504331) (lf 14698504331)) (lf 1859795)) (node (node (lf 5436088337) (lf 1144016571476688940) (lf 5436088337) (lf 5436088337)) (node (lf 12819243179) (lf 1022420480512458788) (lf 12819243179) (lf 12819243179)) (node (lf 121510599237829) (lf 7305649331493499338784) (lf 121510599237829) (lf 121510599237829)) (lf 3408159)) (node (node (lf 12416393367) (lf 981886979388424246) (lf 12416393367) (lf 12416393367)) (node (lf 12416622745) (lf 1022438076188426328) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 8191183122324250886182) (lf 16980353237) (lf 16980353237)) (lf 3375457)) (node (node (lf 17044242358287) (lf 139652338729036) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624713411) (lf 7010456380421731205134) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 8560289170271767347292) (lf 130307766132901) (lf 130307766132901)) (lf 139650057429044))) (node (node (node (lf 1646737) (lf 139648580370462) (lf 1646737) (lf 1646737)) (node (lf 3825606697) (lf 1022425976996937748) (lf 3825606697) (lf 3825606697)) (node (lf 114912858300559) (lf 8191147084731138834454) (lf 114912858300559) (lf 114912858300559)) (lf 1007707)) (node (node (lf 10134659219) (lf 1135024765384966188) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 1022438072832983078) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 7231952427191074488352) (lf 122610110882003) (lf 122610110882003)) (lf 3260721)) (node (node (lf 12550660251) (lf 1026940568519524406) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150619963546) (lf 7231844329804901122060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202699612367) (lf 8117450194722365145136) (lf 140202699612367) (lf 140202699612367)) (lf 3359091)) (node (node (lf 122606352326811) (lf 8043744303011894837332) (lf 122606352326811) (lf 122606352326811)) (node (lf 8412670170696942895236) (lf 6936768483318561112078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257893) (lf 1035930177802911802)))) (node (node (node (node (lf 1335431) (lf 1026937272199315540) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843072142) (lf 1144040763819868250) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416071) (lf 8117243013746342936596) (lf 5436416071) (lf 5436416071)) (lf 1663147)) (node (node (lf 9887652990688889487364) (lf 1135020366398865438) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1532075) (lf 1022405086678351898) (lf 1532075) (lf 1532075)) (node (lf 6107603027) (lf 6493974574551758274586) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 14295441557) (lf 927840484519936052) (lf 14295441557) (lf 14295441557)) (node (lf 33538930286613) (lf 1044959920468590648) (lf 33538930286613) (lf 33538930286613)) (node (lf 977398781112287384) (lf 8117459193125526880288) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162439)) (node (node (lf 14832607387) (lf 1144027567532654650) (lf 14832607387) (lf 14832607387)) (node (lf 4228309023) (lf 7674692288364302270476) (lf 4228309023) (lf 4228309023)) (node (lf 778321) (lf 7231979464182001549372) (lf 778321) (lf 778321)) (lf 954849991481524254))) (node (node (node (lf 1351813) (lf 1035953267547095140) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 1022421578413490188) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 8191345242015231868948) (lf 14564335817) (lf 14564335817)) (lf 15839592656)) (node (node (lf 13892706443) (lf 7822230229749414133804) (lf 13892706443) (lf 13892706443)) (node (lf 97318390243469) (lf 1022425977802244128) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076869) (lf 7969876230037792391194) (lf 51133264076869) (lf 51133264076869)) (lf 3277077)) (node (node (lf 1253401) (lf 8412679166894570913844) (lf 1253401) (lf 1253401)) (node (lf 846776247694688404) (lf 1022435875822960708) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956933029675162) (lf 7010609514903689986084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408215)) (node (node (lf 990895282853150860) (lf 1135032462905999418) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 499769) (lf 5903633721598635327502) (lf 499769) (lf 499769)) (node (lf 811043) (lf 8117504245614475083838) (lf 811043) (lf 811043)) (lf 138550008913964))) (node (node (node (lf 79791760605869320014184452) (lf 1144008873955655710) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8412526040113757855876) (lf 1022425976594284558) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 7674566193072293806102) (lf 44535388872717) (lf 44535388872717)) (lf 7852564565)) (node (node (lf 11879456911) (lf 1026915279751970860) (lf 11879456911) (lf 11879456911)) (node (lf 12819243151) (lf 1022431475628900388) (lf 12819243151) (lf 12819243151)) (node (lf 990910679573217428) (lf 6494001599448057430048) (lf 990910679573217428) (lf 990910679573217428)) (lf 3424547)) (node (node (lf 14563877013) (lf 125351037075510) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 6493893502061884063756) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6376087631) (lf 8191291208715307974694) (lf 6376087631) (lf 6376087631)) (lf 3424613)) (node (node (lf 52228882915343) (lf 1035953265466703948) (lf 52228882915343) (lf 52228882915343)) (node (lf 8338874188302428700867) (lf 8191048001141289992206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 65427989127207) (lf 16912523318))) (node (node (node (lf 7379454317793767374980) (lf 7896044219945569435678) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 1044959918052671508) (lf 11879653543) (lf 11879653543)) (node (lf 113813078204559) (lf 7674692293861860409366) (lf 113813078204559) (lf 113813078204559)) (lf 2056411)) (node (node (lf 10403111059) (lf 1135026964408254508) (lf 10403111059) (lf 10403111059)) (node (lf 11879686313) (lf 1022421580829409328) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 8191183119025716002848) (lf 122610110881943) (lf 122610110881943)) (lf 3522869)) (node (node (lf 12550627467) (lf 138553766740022) (lf 12550627467) (lf 12550627467)) (node (lf 4094124085) (lf 8560009903114404757516) (lf 4094124085) (lf 4094124085)) (node (lf 122609976598687) (lf 8117504237917893689392) (lf 122609976598687) (lf 122609976598687)) (lf 3539315)) (node (node (lf 122606352326799) (lf 1135026967092609108) (lf 122606352326799) (lf 122606352326799)) (node (lf 47834058006599) (lf 7674692289463813898254) (lf 47834058006599) (lf 47834058006599)) (lf 1908965) (lf 139650460065850)))) (node (node (node (node (lf 1597579) (lf 138552693284948) (lf 1597579) (lf 1597579)) (node (lf 270353) (lf 139654890029156) (lf 270353) (lf 270353)) (node (lf 5973286981) (lf 8117261028144852451348) (lf 5973286981) (lf 5973286981)) (lf 7315497005)) (node (node (lf 774698310208405636) (lf 1135023664933797918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 1022420479841370138) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 7231844337501482516506) (lf 14295916739) (lf 14295916739)) (lf 3195149)) (node (node (lf 30238650327059) (lf 1026919677798481972) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025196665124454420) (lf 1130512370738184252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961242) (lf 8191291205416773091360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3342663)) (node (node (lf 12684894349) (lf 8486457139288823463994) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866527) (lf 8191237151226128269324) (lf 140200551866527) (lf 140200551866527)) (node (lf 761945) (lf 7674737350748855124028) (lf 761945) (lf 761945)) (lf 1026907585385365534))) (node (node (node (lf 188423) (lf 139653278654564) (lf 188423) (lf 188423)) (node (lf 88255274414891845003001860) (lf 1022435872064864268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 6936669408524805292054) (lf 5302231115) (lf 5302231115)) (lf 15570960560)) (node (node (lf 1140973581) (lf 1144013272941756460) (lf 1140973581) (lf 1140973581)) (node (lf 130304007577741) (lf 1022438072430329888) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 8117540254620284813338) (lf 64327135043605) (lf 64327135043605)) (lf 3211543)) (node (node (lf 5972893719) (lf 1135026964945125428) (lf 5972893719) (lf 5972893719)) (node (lf 65425170178103) (lf 1022431477910601798) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810525) (lf 7231979450987862016036) (lf 1810525) (lf 1810525)) (lf 3211609)) (node (node (lf 34636831121435) (lf 139654889685050) (lf 34636831121435) (lf 34636831121435)) (node (lf 3825606689) (lf 7010438366023221690382) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 8191345265104976052286) (lf 1859747) (lf 1859747)) (lf 98964972421172))) (node (node (node (lf 1384583) (lf 8043591150937750011934) (lf 1384583) (lf 1384583)) (node (lf 11342766243) (lf 1044959917650018318) (lf 11342766243) (lf 11342766243)) (node (lf 100344827939109294114947084) (lf 8560009908611962896406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986798647)) (node (node (lf 14026940557) (lf 1144027566593130540) (lf 14026940557) (lf 14026940557)) (node (lf 12819161231) (lf 1022418281623388198) (lf 12819161231) (lf 12819161231)) (node (lf 1761367) (lf 6789194540624220913696) (lf 1761367) (lf 1761367)) (lf 3162407)) (node (node (lf 1269787) (lf 138552290164790) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 6493929530858903093260) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6375989279) (lf 7674674293757002055728) (lf 6375989279) (lf 6375989279)) (lf 3457383)) (node (node (lf 52231030431767) (lf 17047715916) (lf 52231030431767) (lf 52231030431767)) (node (lf 55530505183301) (lf 7010483402019495477262) (lf 55530505183301) (lf 55530505183301)) (lf 127558852821190) (lf 102263641702458))) (node (node (node (lf 1812062219) (lf 1135009371282423838) (lf 1812062219) (lf 1812062219)) (node (lf 12416524453) (lf 1022413882503069718) (lf 12416524453) (lf 12416524453)) (node (lf 936862535504150670) (lf 7674728322658879438870) (lf 936862535504150670) (lf 936862535504150670)) (lf 139104999932092)) (node (node (lf 14161240211) (lf 1135033561478119468) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 1022431476434206768) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176150) (lf 8117414157129253093408) (lf 999917878962176150) (lf 999917878962176150)) (lf 3359035)) (node (node (lf 102815008776331) (lf 17047715894) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107381) (lf 6789194529629104635916) (lf 12685107381) (lf 12685107381)) (node (lf 1004422578034032798) (lf 7010609525898806263864) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3219847)) (node (node (lf 122606218076311) (lf 1135033564162474068) (lf 122606218076311) (lf 122606218076311)) (node (lf 98531217785703672605851654) (lf 7969876223440722624526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1908905) (lf 16912523340))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17046757452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 1144039664039788630) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 8191345238716696985614) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056429)) (node (node (lf 10403045515) (lf 981871586225782814) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 1022431474689376278) (lf 1400875) (lf 1400875)) (node (lf 5436465229) (lf 7969930271034297679894) (lf 5436465229) (lf 5436465229)) (lf 140204511576254)) (node (node (lf 10182836929063844724740) (lf 1026919677798301748) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 1044959919931719728) (lf 12148170915) (lf 12148170915)) (node (lf 5973401685) (lf 8191210140623480274976) (lf 5973401685) (lf 5973401685)) (lf 3522875)) (node (node (lf 12684894363) (lf 1035930175722324026) (lf 12684894363) (lf 12684894363)) (node (lf 139100905971885) (lf 8117360102938608271372) (lf 139100905971885) (lf 139100905971885)) (node (lf 6376104025) (lf 7674728341350577111096) (lf 6376104025) (lf 6376104025)) (lf 774706006386376734))) (node (node (node (lf 1089541) (lf 138552827502678) (lf 1089541) (lf 1089541)) (node (lf 87650737709102135901454371) (lf 1022401787203895308) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13490512069) (lf 8117360107336654782484) (lf 13490512069) (lf 13490512069)) (lf 15906676909)) (node (node (lf 9961593097067773902854) (lf 1135026963468730398) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 90673421238059478307651620) (lf 1022408385615937568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569923) (lf 6936714446720102334490) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 118208171548823) (lf 1144027567130001460) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 1130531062436134972) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610379350219) (lf 8560280130087163756576) (lf 122610379350219) (lf 122610379350219)) (lf 3457359)) (node (node (lf 14832607381) (lf 8486466146488078221370) (lf 14832607381) (lf 14832607381)) (node (lf 4228325409) (lf 5682263785514463297550) (lf 4228325409) (lf 4228325409)) (node (lf 729169) (lf 8117540273311982485564) (lf 729169) (lf 729169)) (lf 139648581034014))) (node (node (node (lf 1368199) (lf 774706002426953758) (lf 1368199) (lf 1368199)) (node (lf 125905692598437) (lf 1022399588314824718) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698537163) (lf 8191048005539336503318) (lf 14698537163) (lf 14698537163)) (lf 2056419)) (node (node (lf 3288473613) (lf 8412553061706957799468) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 1022408385884373028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530389) (lf 6789140497428692369440) (lf 119311307530389) (lf 119311307530389)) (lf 3195163)) (node (node (lf 5972959257) (lf 102259682132022) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1022438075651555408) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 8191345250811324891172) (lf 139103053766869) (lf 139103053766869)) (lf 3490139)) (node (node (lf 34636831121423) (lf 139652204494924) (lf 34636831121423) (lf 34636831121423)) (node (lf 1597507) (lf 5903651735997144842254) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 8191327260602071187536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 138550545784884))) (node (node (node (lf 1646725) (lf 954849988058726430) (lf 1646725) (lf 1646725)) (node (lf 3288670245) (lf 1022418280415428628) (lf 3288670245) (lf 3288670245)) (node (lf 52232104501263) (lf 8191102048734865047574) (lf 52232104501263) (lf 52232104501263)) (lf 1769656)) (node (node (lf 1543675923) (lf 1135023665873322028) (lf 1543675923) (lf 1543675923)) (node (lf 104465014505614) (lf 1022425978204897318) (lf 104465014505614) (lf 104465014505614)) (node (lf 103367511432038939215151174) (lf 8117360113933724549152) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440941)) (node (node (lf 10404368998033136959498) (lf 1026938369496236086) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911276699) (lf 6051252709085342334988) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099727) (lf 8191210149419573297200) (lf 122610245099727) (lf 122610245099727)) (lf 3506539)) (node (node (lf 88521357615255) (lf 1144034165944696910) (lf 88521357615255) (lf 88521357615255)) (node (lf 125908377182403) (lf 8191075022739054264334) (lf 125908377182403) (lf 125908377182403)) (lf 57731273498665) (lf 981886982408585274)))) (node (node (node (node (lf 1597573) (lf 139651802259534) (lf 1597573) (lf 1597573)) (node (lf 8191075032088930599054) (lf 1135032465053483098) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466157489704943750) (lf 7231799298206673846292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1859755)) (node (node (lf 7453250302387237781643) (lf 8043708244528061857822) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 1022439171270885398) (lf 12550774955) (lf 12550774955)) (node (lf 114912791167120) (lf 8191345243114743496726) (lf 114912791167120) (lf 114912791167120)) (lf 3293443)) (node (node (lf 12147925139) (lf 8412553066105004310580) (lf 12147925139) (lf 12147925139)) (node (lf 837768498751226002) (lf 1022424879901212728) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564384921) (lf 8117450185926272122912) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 14832328853) (lf 8412643141396086767674) (lf 14832328853) (lf 14832328853)) (node (lf 1564735) (lf 8117396131735627300876) (lf 1564735) (lf 1564735)) (node (lf 6376071249) (lf 8191291218610912624696) (lf 6376071249) (lf 6376071249)) (lf 86870344695838))) (node (node (node (lf 565253) (lf 138553095938138) (lf 565253) (lf 565253)) (node (lf 12013854883) (lf 1022413881831981068) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 8191237155624174780436) (lf 14027399365) (lf 14027399365)) (lf 15906709681)) (node (node (lf 13892722831) (lf 1135033560538595358) (lf 13892722831) (lf 13892722831)) (node (lf 97318390292621) (lf 1022421579755667488) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972369477) (lf 8117414153830718210074) (lf 48933972369477) (lf 48933972369477)) (lf 3178773)) (node (node (lf 963853893275631750) (lf 1135023666410192948) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 846777897163571364) (lf 1044959920871243838) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245066907) (lf 7969786163542802956324) (lf 122610245066907) (lf 122610245066907)) (lf 3473749)) (node (node (lf 990895282853200020) (lf 1135026965347778618) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 516129) (lf 7674512145478718750734) (lf 516129) (lf 516129)) (node (lf 12986931216839938277408) (lf 8117450202418946539582) (lf 12986931216839938277408) (lf 12986931216839938277408)) (lf 954857684640038919))) (node (node (node (lf 204817) (lf 8412490003615593103390) (lf 204817) (lf 204817)) (node (lf 8412490009117514285188) (lf 1022413881966198798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 981897982089117834) (lf 6936696430122569564182) (lf 981897982089117834) (lf 981897982089117834)) (lf 1859763)) (node (node (lf 5436219409) (lf 927836086473424940) (lf 5436219409) (lf 5436219409)) (node (lf 11879669903) (lf 1130506871569350692) (lf 11879669903) (lf 11879669903)) (node (lf 121510599237781) (lf 7674584212968361459744) (lf 121510599237781) (lf 121510599237781)) (lf 3490079)) (node (node (lf 14563877015) (lf 1026922976333217846) (lf 14563877015) (lf 14563877015)) (node (lf 101716906541208) (lf 1022439175700070488) (lf 101716906541208) (lf 101716906541208)) (node (lf 138553297944788) (lf 7010609516003201613862) (lf 138553297944788) (lf 138553297944788)) (lf 3473761)) (node (node (lf 34636696870935) (lf 1026940568519524428) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161584323) (lf 7231817309306648477710) (lf 14161584323) (lf 14161584323)) (lf 1062977070778040516) (lf 102263507337270))) (node (node (node (lf 1384601) (lf 837756397210255390) (lf 1384601) (lf 1384601)) (node (lf 7046832169) (lf 1022435872601735188) (lf 7046832169) (lf 7046832169)) (node (lf 122609573945543) (lf 6936804516513626652694) (lf 122609573945543) (lf 122609573945543)) (lf 1007675)) (node (node (lf 10403094675) (lf 1144031964639707180) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 1044959919260631078) (lf 1450157) (lf 1450157)) (node (lf 119311441748167) (lf 7305739403486046912544) (lf 119311441748167) (lf 119311441748167)) (lf 3375413)) (node (node (lf 14698143899) (lf 1035947767908483126) (lf 14698143899) (lf 14698143899)) (node (lf 9224218816401005428890) (lf 7674566187574735667212) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245034143) (lf 8560172052492199690288) (lf 122610245034143) (lf 122610245034143)) (lf 3391859)) (node (node (lf 88521357582479) (lf 8412679184486756958292) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026937276495052932) (lf 8117360104038119899150) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15638257893) (lf 1035930177937129530)))) (node (node (node (node (lf 1597575) (lf 1026937272333533268) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 139654889947226) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5973286983) (lf 5903651739295679725588) (lf 5973286983) (lf 5973286983)) (lf 1126029664382959786)) (node (node (lf 9887797105876965343236) (lf 1144027565653606430) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400971) (lf 1022413882771505178) (lf 1400971) (lf 1400971)) (node (lf 6107619411) (lf 6789122479731647971354) (lf 6107619411) (lf 6107619411)) (lf 3227913)) (node (node (lf 14295670933) (lf 954862082686812212) (lf 14295670933) (lf 14295670933)) (node (lf 31339638464533) (lf 1022421581634715708) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 8191246169420499304480) (lf 1794139) (lf 1794139)) (lf 3211591)) (node (node (lf 10805747853) (lf 7896161328929044070458) (lf 10805747853) (lf 10805747853)) (node (lf 34638576148511) (lf 7969840193544191967244) (lf 34638576148511) (lf 34638576148511)) (node (lf 6376005665) (lf 8191210156016643063868) (lf 6376005665) (lf 6376005665)) (lf 963857190602063902))) (node (node (node (lf 1613957) (lf 138553767010404) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 1022424876948422668) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638077641) (lf 5903651740395191353366) (lf 15638077641) (lf 15638077641)) (lf 15839592624)) (node (node (lf 13892837519) (lf 8043591158634331406380) (lf 13892837519) (lf 13892837519)) (node (lf 130304007577765) (lf 1022431475360464928) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076821) (lf 8117450182627737239578) (lf 51133264076821) (lf 51133264076821)) (lf 3293461)) (node (node (lf 1677910037) (lf 1144031965176578100) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163456660) (lf 1022438074846249028) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224371956933029609626) (lf 7969840206738331500580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424599)) (node (node (lf 1302559) (lf 1144039662160740410) (lf 1302559) (lf 1302559)) (node (lf 4094042145) (lf 6493929531958414721038) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 8191291221909447508030) (lf 1876195) (lf 1876195)) (lf 138550008930348))) (node (node (node (lf 1106053) (lf 6862999530218191224862) (lf 1106053) (lf 1106053)) (node (lf 10846928731713944436742) (lf 1022431474152505358) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 51132727140365) (lf 7969714098252183502870) (lf 51132727140365) (lf 51132727140365)) (lf 7852564533)) (node (node (lf 14026940559) (lf 1035922479140929580) (lf 14026940559) (lf 14026940559)) (node (lf 12819194023) (lf 1022435873675477028) (lf 12819194023) (lf 12819194023)) (node (lf 972894631594852500) (lf 7969741125347505913888) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195173)) (node (node (lf 12416458905) (lf 126450682921014) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 6936615359831718608908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376087583) (lf 8191327237512327004198) (lf 6376087583) (lf 6376087583)) (lf 3457381)) (node (node (lf 52231030431771) (lf 138553766740044) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 6493974567954688507918) (lf 1613893) (lf 1613893)) (lf 57731273252903) (lf 16912539702))) (node (node (node (lf 1138699) (lf 8043618172535514284062) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 1022401787874983958) (lf 12416524455) (lf 12416524455)) (node (lf 122609439694991) (lf 8117414151631694954518) (lf 122609439694991) (lf 122609439694991)) (lf 2056379)) (node (node (lf 12013723795) (lf 1144034163662995500) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 1130507971886301232) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 7010609512704666730528) (lf 119311441649815) (lf 119311441649815)) (lf 3359031)) (node (node (lf 14698111115) (lf 139653278367798) (lf 14698111115) (lf 14698111115)) (node (lf 4094124077) (lf 7010501415318493364236) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579551) (lf 8191291214212866113584) (lf 140202699579551) (lf 140202699579551)) (lf 3252619)) (node (node (lf 122608365609119) (lf 1144034166347350100) (lf 122608365609119) (lf 122608365609119)) (node (lf 56630687899719) (lf 8117414147233648443406) (lf 56630687899719) (lf 56630687899719)) (lf 15638241481) (lf 139650460082234)))) (node (node (node (node (lf 1335443) (lf 139652204896340) (lf 1335443) (lf 1335443)) (node (lf 10805829785) (lf 139654890045542) (lf 10805829785) (lf 10805829785)) (node (lf 7047028805) (lf 6493974571253223391252) (lf 7047028805) (lf 7047028805)) (lf 1941733)) (node (node (lf 43432789811215) (lf 8043744273325080887326) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538393350181) (lf 1022424877887946778) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 7674566195271317061658) (lf 14295916691) (lf 14295916691)) (lf 3244301)) (node (node (lf 47832447049751) (lf 138550545317940) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447603) (lf 1022431477239513148) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357895706) (lf 8117540257918819696672) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375437)) (node (node (lf 14832377997) (lf 1135023666812846138) (lf 14832377997) (lf 14832377997)) (node (lf 17114325151) (lf 8191291194421656813580) (lf 17114325151) (lf 17114325151)) (node (lf 6241853473) (lf 8117459208518689669180) (lf 6241853473) (lf 6241853473)) (lf 1026907585519583262))) (node (node (node (lf 319495) (lf 138553901228134) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 1022438071088152588) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107537483) (lf 7010456384819777716246) (lf 6107537483) (lf 6107537483)) (lf 974965)) (node (node (lf 2214731791) (lf 138550008266796) (lf 2214731791) (lf 2214731791)) (node (lf 130304812884133) (lf 1130524463487221792) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632900) (lf 8191327230915257237530) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227927)) (node (node (lf 2214797333) (lf 1144034164199866420) (lf 2214797333) (lf 2214797333)) (node (lf 31339772698647) (lf 1022435875957178438) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869909) (lf 8117423166527531106340) (lf 6241869909) (lf 6241869909)) (lf 3359067)) (node (node (lf 52229017165851) (lf 139651801792588) (lf 52229017165851) (lf 52229017165851)) (node (lf 466993) (lf 7231799294908138962958) (lf 466993) (lf 466993)) (node (lf 1876069) (lf 7969930296323065118788) (lf 1876069) (lf 1876069)) (lf 837768495663366196))) (node (node (node (lf 1646727) (lf 8412526032412612132894) (lf 1646727) (lf 1646727)) (node (lf 1035920284480454790) (lf 1022399588717477908) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939107644646129676) (lf 6936714444521079078934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7986667575)) (node (node (lf 11879587985) (lf 7896161321232462676012) (lf 11879587985) (lf 11879587985)) (node (lf 104465417191590) (lf 1022420480646676518) (lf 104465417191590) (lf 104465417191590)) (node (lf 52232775720983) (lf 6936768493214165762080) (lf 52232775720983) (lf 52232775720983)) (lf 3211559)) (node (node (lf 50031738740763) (lf 1026937269984591926) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559987) (lf 7231799293808627335180) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909938767) (lf 8191183127821809025072) (lf 52232909938767) (lf 52232909938767)) (lf 3178857)) (node (node (lf 52231030431759) (lf 1135023668155023438) (lf 52231030431759) (lf 52231030431759)) (node (lf 55531042086981) (lf 7231844330904412749838) (lf 55531042086981) (lf 55531042086981)) (lf 127558852821158) (lf 927843786880041018))) (node (node (node (lf 9597722763) (lf 1144016570537164830) (lf 9597722763) (lf 9597722763)) (node (lf 15637749925) (lf 1022418280549646358) (lf 15637749925) (lf 15637749925)) (node (lf 999913480378728590) (lf 7969876227838769135638) (lf 999913480378728590) (lf 999913480378728590)) (lf 1139548160517701820)) (node (node (lf 7748434236364146507923) (lf 139654889570348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1022435874480783408) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 8191201133424225517600) (lf 972895731106496662) (lf 972895731106496662)) (lf 3391803)) (node (node (lf 120409073901723) (lf 954865381221695546) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100906021045) (lf 6936768482219049484300) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915530088606) (lf 7969840217733447778360) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3416479)) (node (node (lf 105014032031887) (lf 139654889898068) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217821732469624815622) (lf 8117450176030667472910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811051) (lf 16912539724))))))
set_option maxRecDepth 524288 in
private def p23733 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152746c2cf05aa0dc2745c5af108615443414b75806200dc05f80bd16da170c5ba46858d0a210a740c5770d05317601b875b106e018c030800b00ae019430888430d06198c33285510c6e1a141c7839f0f42088c10d87d5069e04ac62e811f104a15a42858e19105a206418284950a7e1fc473682ef05121ed273acdf50e15317601a803718ba314c2e18c48963b126c2a484d88eb716dc58e47258eb61de43924b1d8bea173a308cb1d0c21383628584fa9c131dac3ab46978eee1a5c02a4b27829a01d2589ce7f15ee199a35dc77b0d752bde0ab8e748edf1dfc3b786448fa311943e84acf816e123a561c77d0d612afe34e86949563039c0914a9b8aa615544f04613940a15644f34611964e17c42fe8e8b0c262b3c31d8ab10cce2c343088a9b00ea05642898e8c9537199c33a867301c21234746850b0af62b0a54cce0d0a7e15044e246118cce2a6c03a80d70aa2199c57b86490c2618441708abf04be008c7048e810812140c0f881fb0a1619d42a78b1315321464706c9d10a8a27d2704c48d090601d42878e0c957f382457b4a9b82b2144c55f4a9995320efc54d4e87829e04aa55fc6750a9e16642c58abe9c07102c2414b0d8086011c1704af79c062c341df8af695632ac4701c6730cee26f4582c39112f92b8632e897c95771de437d4ab1964e198456785f10bfa2b847458abb15623a1c02d834d02ae054c0a68e8f04be008c00d8677071a16fc33a8649013a0fac26b854f03692ac6567863b091a035c0708059164e19842f885fd1d162ac433986490c2619dc1d082e104be008c2048e0309f62c12701c6750ce6192410484ff0af52aee5938661159e18ec2f885fd1d16184c55d8e8701ba0b1c70182c49d0f184c03a8e0f1d0d3a4632b8b018ef21dc43224abb8c26016c0ab814d1d1e097c11482c3058a06a45808abb0b3a2afa580c3c316012ac657b83c315613a3e33986490c2619dc17082df0742082c05b84fd160b3a04561cb0515853a0633a8673142e27ac2af8a0a960b0f0c5824acf964e17f45708e8b1d02199c33988450cee26f42df82f305de01d447f834d06ee0e3412a894504722b3a740cb270bfa3a2c33988451d1e144c7404e8f964e17f47458673108a39fc3308e8c8e73196c27387390bb13a363398675142e27fc29f854f16251a763be869c96272c4c1e08abe9d030bcc03a4e7f82b239d606f80749ce302dc2bf4b279d1619cc31b86350cca39fc14080e3163a211403a4b1d8ce6210a570ce8b0c8e39c47408e750bea18dc31a85cf0cca174414080e3006e01d470786470bbe012433b88410fe62b841bb83750f6e092c3e44ae1964e2b842eb8b1c9d1717ec31a8e89886a198a743c04305c13a1607080749d07026c1634e819cfe17d473a4e7f8cc6056c3324e719ce239d2580c5ab160139f617b80749cf7010c17346d98eee1b6273cc83b107a01d2738c6470cee17d473886370ba20acc1c64e098ce6382273bc0d700e939d63398a1c9ce7056c03a4e718c8e17d433283270ba11a06338854d0d0139be1ac8e6b0a4538e63398e389cdb19b417f815f1bca1474735c7070e1e1d22734c6730d09389633a8e249ccf19c42a686789ccb037c11147378ef21cda731c15b0502038c03a4e618e1e1c1a6cac3df1b29397e33782ff072e0d5272ec4050bb9389e33783911c4d396e24b85530a353966337815f0aae147a72bc3931bb1395606a80b89ca7183432685389ca30fe42ec4e378c4219ea6ebc6771ba60dbc6eb830b061a38da362c77b0d89374e33b861505320a6c6e94e4f892e13a2726c7650c05392e31184470c2d38d633b865106160c3471a853a9c9319dc29a865106e1391e14a86169c8b02dc23f473f8f021cfa33ec54d0cf9390e07a81329c83141c2744e3f893a127c0124e3d8cee0e743434e3b889211140124e3987361a123a3c27904e61742348c6910e8d1d063bf87409c6f113471ac44b004938ce2dd85bd004938c6250856b0a751c863b587209c5f12542a1851a9c5b16dc31285d09c5719dc0b683709c5302dc14a839905c51d760af8ca48e731d743b587389c4f0bfc1aa4e258a8e19e2711c51b08ba1c7e39f87810e3d1d7e38a875e9c430f2c2044e1f806a09cc114825081e7128429a40f181e603c43294e1d860a0daa70dc65109f5386627686529c2f00cc0a980749c2b176c2168e0c9c2708a41274e1188d6123a688c5b70b760faa684cd09082a104c6854d099a22106c6844cc384c6099c6614e0d808e3832707c04704ee01d2706c25f0046102a705c049085a01d2704c6770741381e19a834e9c0b060c0c383349c070c9c1a74e01832e067419a46d78efa1b5a006c047001937f61398dfc9bff055c1114dfd808e08a412f400d84be003403a47158ef61c526fdc43700e937e63b887790e0137de03485148ecf1c8c30186910ecd376e25086751bb614ec22584089beb1e0437e4dd19ba214ea6eec5b10cae186c6ee4df3860a0cd26f8c21105aa083a6f7c6710c520e2c33d4ded8b6e173a6f5c117035d37a6338867c9bcf10c43314de582be0d726f1c11f03c1378633a84a10ace111c2994ddf8cea12842b384470a751bfe3bf86fe9bbb08e42e54ddb888e128429d4dd98cda057c1ac4dd78a7219441b74dd58a8a12fa6e9c5391ba3129c25480249b9f156421e83f908d1) (q (ReplayFast.packedGroup 6 0xfb21f8c03707e10dae33b836a86db19dc1b6436f8cee0dba2e9c5b70ba519fe338867e8cf719c433d46798ce219e272ec0431cb91f1e01a87c68eb7187c3ad46b18c461ac2729c6751ca5344601b8d108d131a240034e9580aa041c56186949d27102c2dd83d30ca53a2e32980ff19d53686307829b0532194c252c4a3094a00926accd5919f2169c67d4d598b5a16ac6d04ceb8c1e18340478e3299bf356467583bf19bd35661e083c31ab139d60108019089d397e0da81af0102027272ec0d708da356a701c28b01ae03741708dfd058937e61e884089ab7022405c4d3f8cda19bc4d74d3d8b6e1744332827d101534d62fa86629a5b186c11c82a69a1f19b450b4cd18b7217c472e4b2f965e01242804ccd8b6216cc50c4cc98a26199a62ec2f70ead314e1df83c319e930ae6e68d470b86370a2e7cde70b9d2f7e285866696ef343c2e18cd296eb00742248e02965f140427e83d3081102ce22480b3011d20fe0a7814d0ccd20de28784fe9017198c332815b069d1ff624d86528f8f017400a82508f072f7c62981cd19391dc66518c59039a2f923b2c5110cc51d5e246863a8e4f17ec24586348e0f2f5c1df8bd88dfb16c43a986ef0b920c6c2f186fb868e1992258c5b909611ba637986858ed61ba2301c033006a29a456683171611179e11c87b8896317c42ef42ad855a185a257c5f10c6d114629e81ac88771dac39343dd806600c40058009036a06ac2948180804f13bc329400d801a193432780270be220fc2f180370eb620dc01980350d621ed43ea865d001e1f1c19a83330cc2135c40c87830caa186c2d8866f14ba0bfc37e87010f021de43a987710b8e191425984af14dd003e11c8756801b00dc3ad88370d621ed40068027006200d4308843b08a21f1c1ee87d5001e1fc41c883771a7a2ddc69a81a11a7e11643fe44518f6a178c3ab87d488771ac43da80370eb620dc30882390f8e0f74342400f852a0c140078e1c87bb009c2f8883f0faa197401b875b106e1ac43da861b001a08642f185b1006600d43088b2f0fe219bc17f8a5d0dfa1c043c087790ea61d343b883dd066e0ccc32881a10cce10ec26c863b1032195425843dd8d621ed43ea800d165e1fc452e87010ef21dc437e87810ea60ddc17f866f004e17c441f865d006e1d6c41b861b0bc600cc01a86110cc2202c40c84d709b619440d0833480af0c3c329400f830e0dc2006c0370eb620dc35887b50c36009c2f180350c220f743ea87570f8e00345ba87f105120ddc1c88a5d19921bf43c083c30dca0a9a006c0370eb620dc01385e30d621ed41ee87d50eae1f1c030806500c617c4033800d0c3616c401980350c2230ac2f3863b0c061fc4337828906ee297437e87070f021c3c3a986e50e92172415486410caa206400783330ca2136429e8549105a1ff422884d70a36142c2a98824801f1ed43f88a5d0e021de437d82ff071e20fc32e803300ae003c01a803700ce0d1c330834509ae1d9424c8cd1104a102c2708ccc985700dc3ad8837004e178c35887b507ba1f543ab87c70c3617c441f85b10c2210ec597c033006a0c141be83348eaf186c2d8865706f60bec1a485c90e170c6c2e2c7570ed61bca1eec6b10f6a009c2f8883f0bc600dc3ad883700c60184019803500ca019c30882390f8e1f5400683dd0c761c2c19982f90ca20c143338c5d0fe219bc52e86fd0e021e043bc87530e9a1dc42e2876507820f0c6ad45c58faa197430d8031006e12c42e28ce105422db2258c505090a16c401980370b8e1914745853d0962136440c470b8faa178c3308c5d0d0a0d1c32e87b504721f1c30d85b1006600c401b86030fe219bc1bb82ff14ba1bf438087810ef21d4c38587711016206426b876509220f1432282a10b8a2db2405c5b10caa171c3228491096612bc329831f18551d9610d8b2f0f41180e030800900ae0a541cc82e10c2e11b405c43dd804e17c441f80370eb620dc35887b504721f1c30d85b1006600d4308863307ba0ccc182868508771ac43da87d50fe22974383870f0e921c0c3b58765051219bc1668b2f0c2e0e8421d86830c0618ac40584470ae61ff441688250a82396a1eec3470cc20f7462ec38f0d090f7662e83dd05d21f5459787a11a5a1fc414483771cbe39d41e24d2d9c72210a62ec21b0f422cbc3424b75852a0df470e4b2f873e210a52ec28906ee389a3c1c37d0fe11ac6018803505de0a2c16246a58eaa1de437345e7806a00dc66583c31a590f7668085a71a0508de6fc8644804f00dc3ad8837006600c401a861118ba193c3078027046e0cd416487c70f6a0dec11c8acc846f193401980370342061c26c8e5310321ff454c83df166d009e62e86650b7220fc01b875b106e1e0c03180330062009c01a8065046e2b6c5528a2b14c6179c2f280c5027e015434a877d0d622cbc0868311069d08de62e86370b7220fc01b875b106e1e0c03180610066009c032806705de1ed411c8237001a29745ba86a50b862b1453a813f165e0434358877d0ffa1a541ee8054965f198c03180670c2212b428a884304363a043d046a58b7200cc018802700ae003c01b8067146e2acc5358b3b15ca01e409f85e50bae0154598869308121dec23186a50149297674985c3158a29741d782d5165d3a4e5598a53075e3a3e16a8b2895df09845774abf957e) (ReplayFast.packedGroup 6 0x3a227abc49b0a9205bc29a4f55885a10327a9c39f0d0d3d4638486b89e9f182430a82c29e9b050c07384e102493d2e26286529e4f04dc07381db02121acc05140d181a23c9a359c6b30d513d2607d86529e8f039c0844f45845a09427a1c0e902113d063b58f3f8d7a3cf656181088db7146435f46b78db61ada364c0790d913cee34e86a69e33041c78c81229e730c2401240a580f20292364c0a31e721a9a35fc0eb02ce048c35f86c89e731a7404b4f3780f602540b386c50d353cd603f80d1017115be223856f0a753cce13d82509e63045c19883351e5f09f41274f2d85f60d2418d4f2b83ee244606f8dfe917724441bb88ba9e530dec1ba88ca9e4f01fc04e46e3816e0e822f5c07d0145015602a86e30bd53c9625284fc9e4703fc0124af7884e2bda11dc22504753c8615a824e9e3f0ddc4764f1d84be0b8278dc14b02613c6656186bc9e2f07345ee4f0f872a3c3a785cf0b0b5d3c5617d8edc9de30a547784f138c323bda350c6a10d693c4617e837506ad117e21f845e9e1f047c32f8f089e1b03d40964f0b8e361d32784c34905f60d12783c11f06893c162d3845a8b9308e432b85c89e0718041ae4f0185160b1a77fc28b05c53bf60af835a9df708e418d4ef9892a147277bc3df0b953bd612583349de70df41828ec29de30df470e4eef860a368470e4eed823e086c0f04eeb887e3962774ce3b0c2d3b9e6d0836e9dcb0dc40ca836a9dc701fc0124ee1829204aa76fc24b0ba13b762d9865d16013a860338ea09db7045c26b4ed98b661974752473b8e7613a2720c11f0cbe124c7204e4f823e197c7274ed785fe0d5a37ac14f0261191637a86449dab045c26a4ed389321352768c30506613a6e1c08e9a857f0afc30b4ecf829604aa766c24b0c4e174a765c629071619fa1acc37705120d62764c36307413b1e147836a9d8b0c143294ec3852a0dba760c2991d7f0a6c71f4ebd84860b0a75dc15700e91016202847a9d73194c1e783e89d6f19645804eb58bc6198a759c5ef0bb93ac60bc8dd69d5f08b41264ead8796101a755c6190a0e195424985451d530f7c397c4bf08b61c84397473b8e761b4a2fbc6250cf1173e2fb85ce9d431434039807100da12643b28e0b08663a82753c54b1bd13a9634886d28e5b0f7c3964ea38cca10e43334ea189ae13fc076812a9d3f03d474ec14d02553a6e147836e9d330df41b74e9785020d3a172c2e305ca0a4c12f4e8d852a0daa740c389069d348e11c86fc99af335c2eb8d2296eb18645ba472d8a861cb43994dd587be141c24986551ba939be3128dec8d171a2c3534e6d810e395272dc087017139462a0843f0ea9393624d85329c5f15046f24e238b8e380e25f87310eb11dd62438774887710ec3a24de5887e146a6edc4951ba3110428d472d897e1cb43a14dcf894214ca5bac3df0b8d2bde1e5840a8e6710fc39946fd8cae1bf2558c66f1cdd1ff63368e2285db0bb4701478180222dd239cc5b30e711dfe1cb8e6c8efb19d46e845cf8b6e173a3bdc65b1ca11de60248dda8eef19bc6f247758c56373a3b9c6750ff91db633b8e8c8ed700f455847698ce63a023b1c28115ed1d563368e5a8ea305341a747338cda38ba1acc66f06b1171e2d885c6820f00ac08345d98b66176211ec02d047908ee016823a87c300bc1f043e3805e0f8a04ac0290129025e0148096824b00f40924123807a048a090c03d0241028601d80a0814b00ec05240a38076028a053c03b014d096601f825884af00fc12b410d8056043212dc03f04b5042e015810a821300ac08443fd80820ff21ffc04107fd0fee02083fa8e571dfc39546998f021a6234ac7810d291c6e3c087328def1e0437b47118ed21c42350c7690d411bb63b486ec8d571da435547198ed21c6a346c7770d191b863bb86e08d7f1ddc35f46b38eee1aca387c7770e311bd638786f48da31c3c368473b8ea21cea398c7510e611c8e3a887228d9f1d44367474b8ed63932113c779044d1bc63bc86f08e5b1de439647138ef21d52384c7090e251c76384871c8dc71d2c3b146dd8e961b8a36dc74b0db51a2e3be868a8d8f1df436346898ef61a2236ac77b0db919163ba86448da71dcc32246998eda1912113c6d5044d1a56369822680ab1a6402a46938d2a0152347c69300a9001e34780068d1b1a34003468b8d16001a1aac66f06a90d76337835c86af19bc1ab435b8cde0d6a28fc66d0a3d148e33685228a3719b428d451d8cda1472290c66d0a4117262d885c88b9716c42e54df9809237e26adc0431ab531763118c5c9d0f01147434e5580863952308c6710c2138de3388e368cfb19c433e47478b6e1d1a710c0491c41390e0228e429c6319d471840f38cea03ca70ec6771c39384e1398e129c2b09e470a425f808e097a205c0490815103e024840e8813012420444078092101a206c04908191a0e33986828d0f19cc343424f806a093a29bc6750a6d14d633a853486e319dc1b8453b8cea14ea299c6750a6514e633a8538846716f411943d58b760f522f0c5b90bc104b6022812c825f01140974133808a04ca098c045026102e602180b8813b00c404e411980660462095c045025517462db85d08bbf16e42ef45dd8b721772126c0350499095601a825484a300d41284253806a094a1f5c03707d50fa601b83e887df00dc1f743ed806e))) (q (ReplayFast.packedGroup 6 0x188c30b501f925610fc48b4f7d85fa0de47be4f6b8bf63daa773c6771dcd14260a18508a033054c80f4643898a190a6d0c6771b413a4e0248e928ffb10fc3fe46c9817a1b2280bc6772055404e03e90189baf14946eb472d8caa1cb2742c0451d09401e061901687fb107c1fe4ff9827a404a7e2c2611ff13d863118fc48b6b09947b042278b6a089a34ac5b50d293ffe13c90548477098411d4fcd8c0a3ffa100c201200d1dee315877a814b02f40524f2184f63c823b5c1370ed53ab62188fcc8c23109c75646078c0e1842710c4271c41384e01a8e12a12b02dc1734bf3838207145f95077861241da849c7050d221482780c2ef1e014246110821f00e9414e82985dc9ce70a04739508f87d6007404e508d84f60932845c07300da0ad4790801b013942266f6824ea10f10a42ee508581ae11cc1008e5aa10718e4840c60908fd1b2622c86c8a0f3397483c507f81ba02726fdc2831bf541f61f585ed1c4141ee046808b0c2d41e616d8616a0ef0c1c012507581ba06d2839c0e3091d3a160a58e849d8b19dc7625071873e39a2837c17502e238ca836c43d08b5159621484088abf159445188970abe22a22b2c56513c2158c50245658aca15844f3506b8a6e14e42508582a0d338cc1e58653061600921f6c5bb0b6e0fb2833c0d31cb5419625085690a6534ae11c8d2a8243039c090506383d607dc29b4f47826e3d1a830c61f0ba1417e2e189eea0bb1a5c35480a0a0b301e482c4b7f817a2dfa82dc2790cc9416605e8096a0af089412b501b885601d280bc07d20350b2e21c901685830b0430582ca9e9303f47a4501782b2405a82ac5db04bd3cf621983ec8e7b056c82645098a123cf439e50538796109c1f4505182b2034c827c1f5044541362188514a097032422a8096a09301ec04b50478ae61a1a822c28500e9410e2a49041893614e281fc15901a6088a79fc1590445048609b8f3f024140f613b834ea077182424141ed83da088a81cc1b7044540de2fa861f0c6d40d6239903381ae123a818c42b080d382e13f8e0aa05f03b4097502d893614d23d3c7a70f4a01d2815c3051c3140a6005801300e9409e116830ea03b0024008807483fb07f480e5025886a03842475023879a0faa810c4cd07d1407e08c83210ca53d0e09f8f42810b020c0428616a03b13d47864fa9886a053c27a851484e709cc7d4501b88ca028a80cc1cd014117ae0e685ea9eb700ac7ad43fd8792175c1fe4fd18c463f42786c14f1e19405e01880d900e90fbe2b98682879f0f3c1f7501588ea185a167c2cf0c2d404e2708122a0230374042809ca01f01a4038848ea01b10b42ed8df8a01703d47434df780da37da11ec261044a08f2804c28504fa1742803c4791cb5401624c850b09ad37ee0718dfaa007400c57983bd1611400e1d983b715e140060438e329fff183c7ff4a678162023a189c31315962c2418c8a669fff0b2479982c69ffb29840a18ab8862b0c540a081069ff704dc090c0e702413f9e07f8e3295df108c59d841b16952b6e7f38aef15b53fe618c823a9fef051c09f8a6e9feb00d401882c89fe703147f8c07b01293cce2db85bd1e653fbe06780c114ad3fb60fa82e69fd70c644964fe9867e240a189cfe914d20c4c5314fe9862a0c5c5664fe784d6099456344238846107c5994fe58d262b0c0864fe386563ef27e4c42b1f913f86360812294db29b42708a5e9fbf10543494fbd8b6e16f47de4fdd9bea1bba7edc5c315653f6632685b90b7613fc27e846f08113f2e25d892c815b02b423f4b45968a3f2a128c5b70b7a09fc1284fd78b5a2c42711c61907be388a7e7cfcf15653f5655984b915713f4e53085ab14dd3f4617b863a9f9f16b45994fcd8b6e16ec26683ec9f972adc2d38ab89f9316e42dd84f308152d162d585ad16893f1e21783ea9f8b0bd414286369f870cfc53c4fc181ba123a7dfc5fb0c693ef613e82509f77195c2e1831a9f733ee455583bf15513ee61e083c315e13ede17786369f6b0a141a74fb38e9239841ab4fb182ee05cc0124faf845e0c3a7d6cac3020d3eae13b825e9f5308a4126436b86160a641b54fa78ba609fc6f64fa5973234ec1508d649f4718c430b4fa19f3e0dba71ac6511c693e7e30a829905361df27c3c3df1f0d3e7613e82549f37007c1284f998be218d2365c6ab0d953e5e2f1800e86ff18841bf867a8c8b08e4322477b8b661dea7cac6510a4a14bc6e983709f27156c10d8f91823e316a7c7c14d026138d629d844d1c693ce625084fa9baf14bc6eb4291851a0a4479c4f8d812a0bac34e86ea9f17116c24286348c8b3cb417d86449f1338243a24f878b8e116c7c2c7230eb1379e1f884331bcd3e0e13f82549f0310cc1f84643893a198c31fc43307d513a6321863f0c822aec39b834509d23dfe1a385050ccd1ce61fc87389efb0a241aa4ebf8ca23d4475f836e9ef7112c1f54f7982b23dde07082229eeb0c2408783309ee70b2c1638243052200927b8c49b0a923b5276fc6271dbd3bbe33b8eee9edf3d947434f6d91ce14fc47a4f6b8bfa003403a4f69829a3d9e0978f6581f203dc32946ad8e3a1ab27b1c14f09ee04b27a8c30b05320dba1f0c413079204247a883e09ec3175c12c4f5f8c4e17427aec6d504ad3d6e79e86929eb318b430b4c85808200f464246a387c21c243514e89886e) (q (ReplayFast.packedGroup 6 0x3c063118f00a0e718d48398636a0cf07a483350ab8aba279a782c2a9018e0a9a755c40308f5398e7c291428ecf0f7c30c85450ecd26e629f8ef88ecf121c3b349b386fa42aa4d6c4930a0e1cee33782ff023e197c39d49a7888e14ea4cec62f0c2d261e4da872d13111fb63f689b890f717d431e47eda206152c3f647ef890e10f475547ed930e14f443d8e63133a1fb43f789ad1322173c4d949918e661d14390843f07be1864782872c91931ccc7c48f1290f7232443d855d0ab626448a489a6a2ab10ac2055153888e15b4299514d89a6066c26b4e639372188473389b88b9f187c2fa90371a6a173c31a8e630cc93a0e3118e82a187142c2be507ba0f6430a096c0190259411607a8087030126ee21b9044919323244d69105137523268aa89b9229a269c8ab88c90a0e454a8abc53d0cf1455631089b89193261c8a689a71ca21d14390843f137219ec8aa9157136617d43ad90371c5a0f5c159845b0c3a23228abc43f229a269c4dc8eab22a545568a689a71372154c24286350bea26cc39691539cce26722bcc5790d0545466fb9144a29f05bc2b7514d8ed226ea8a5c15900ea10ac21a8480a2930fbc4dd4e818932142c27e4e7188f639c423e40a180f2028210cc51101e2046210ac219229208541d783c31ace0f046c283bb1b2e0a042d585ad1b7636dc0ad843501c601d47a98e81108545261d783c31ace0f046c28281043616ac2d691491b7636dc21a80e30d061e9a278c4f10ca545261d783c11b0a056c868c5ab1b753bd61c08ecc88bf2dd41ef845e8c8b0dec3224ea58cda394424b8ea49d9b0a540b690d08cfb045c19a43e786fa045c7684291871219f2125c385022e3b341258ef507ce0a42834c0e71eb5391e33b8e469def195477b50138182404a789c6551e252dd632a8b748b93186c2e44627809241a2125c627070a045c766824b05923bd41f3809920ed1c2e30d85c904721c2a8a3c6192285022604483cca28b10d424745d38c4a174a8a1c3df22851d9e21e8766a287121c83651418a8a27727b2cf65025544fe0b7820e9e33039c78c513d8a963e0237fc3cb07d5148e37f87410a453fb60fb8fec9f6f188c7db513b91b215144734f038a9240b2291cf030a4544e61f584d8a26f10c426c444981a24304224847ea26b0f5c26c51339c4213fa898c28b05de0b7a35fc4dd0d7d44be05b82e0a25b1884733512ba17a1c0a894c28b05c1449e3048636856f0aac15b8616a24b0cac0da45f381de3a1a200c5f30802177225fc5b107be12fa891c5b917190d7617f835ca23b004c88e40f781ee04ca890c6230c6d447e21b8fc0a23b016c08c511b8502385a88ccf650265445e21b848ea17b19bc144843d217944563528d2c9fbb0bf4144823906b63f7418e4ea787063a9a889c3890cfd146e3a1851aa2231884886510f9bea1d4a886c3890cf5442e6f081891bbd37b630f8deca213188c162510782ee113429d510181a602e27c0c16f22010e1e31483870cf50fc67c083f1085e18e2882c5711ea5440e3108678a20315ac07950ff8646194a87ec533032a14ea87dc03500660cd287ccdf51ef942860a490a0a0a717b48298deca1670e4c85950f7875e3df27c5c61907be10fc31086830aa21ccc3a28e090e423e2c5ba50f59f020fc421786349f17178c7c550f3885a1402878c56d0d0543be2b486829c7b15c471e50ed9cd63be2875c30506fa3a32558c44102be0e4c2b18ab0a1d307045f54e8d87363a32872c53f21c9439e21883f08ecf1d9c836509385120ddc1c990928ba700dc01a85d29c3b0e6c70e50e58aaa376a396c4950e59438e1ef89aaa1c310f48664eff80b2009272ac28b1dfe395479a82290589437e0bc8ef2a1bb05e41be81b08e9716cc31584410e95436e3068652a1b30c146d08e98a1af41dc32946dd89261b7286ac031006606b274cc3051d31434e1ef906c9e0f197c78350d187320db2867c1cd180d432e02380490bc1118630a82c4805300bc01484608dbb16cc86540078dba001a859c15f21661cc67358f1080af00840118056846f19bc17f8a5d0cbe08da22fcf8508bd12fe25f86d38e621b4a866c5b30c561d2a5c6c4a10ca5117e2a1845e97172e342298b8aa197196c580509b860e426a864c43107d142ce2a190b2a18f057c558509b851a426a862cf35036112ae2558180a12712540af8543087e424c6ec50c39e9206026c6c87d06ee214a5c7cd8d08aa2e3a860c0db013942fe6748c9503a2312a85ec61d0e9542ee5ed8c4f03b633fa1e6c3cd089d2fce5f28c5903b634925eccbd918f207245dd4bd9838a07045fc4bb9977233d462681db17b12ee65f98c7103922ee285ccc9719ea074462650b7892a158c2208522a16b07245db4f9f9f3e38d41b750b3892a10fc29050b19d3a04ac0898330a15f06d406d8e5ea1533e9c85483e8a15b0f341f450ab87323872743c155023134ae1bd8d2a842b011402182149c93392430a85369cab0b7c72a82e68e8f1d1c12f4e1b9c363a1c28150a99f4e01cc219824d0ba112ae00e84aaa14f3e7c71a83709f4f174c7d3824ca14b0a541cc8370a147188c31d4ebd851a3af270ec2951c393e860bf8fa0a14303b4096509fa13a3ec429a853709521134012509d894e112c299509b848608ca84cc623051e0b0a84bcf511d36093a82ac28b2057) (ReplayFast.packedGroup 6 0x22f40be838d15c60d244894ae38bc6299e30286369227183c5868b4f0c0a2c2c58a83a104a21a0416282e1006208148c946fd9bea1bf245ec17d071205f45a788bd1226299c302867903423ee2533cdef05e22a0c5a7863316221ee43dd85fb1626299a489c5b71bde2d3c2de8253117a244c585817d159619942db883d107616f46f78253169e1934307864f0b761a04571918905c201fc1c181a3032200941d0820501fd2b8e5a786050c6619e458881a114cf16b45554913917a1f2c3e68b4f1d46199433386810bfa3cf403a81591f722aac3198fd6917b181445e8678919b199c7dc8aa705e61f9c19f814f14f122f60be8b4f0b6e0d244a18ea30cca15340d08d110bc624844988fb907be4692340c5b90b7a180e13c825e82fb1a0458b8b4f161222f4466817d0c0642520becb4f02fa2c2445e87cb212905f6327860f06de2c2445e85b922ae0cbc198817d1bfa46ea466c8cd15022d3c58483a103e20f0455648cd969e2c242dc85bd067e2b7c82d825e917b011402391b88d032d3c2db860514ce22f4009805b0f8e1f3418981190d02211245eca6715c637bc46687cb117a0ddc84a8912919b0dec1ba87b9212a2332571c843128a0dd484a89bc95072d3c3324a678b722d3c327832f1bfa183c2db85bd14ce0174021824f05de0b82533c64f0c1e41bc1b785b9169e0cbc6fe8a67137a37bc8d1900305c20b7c0f983a094cf41bc5a7864f06620cbc302837714ce37bc33f91a30336400a533cb4f0c9e455c7ba8e330b720cbc6fe83310c1a183c30288ff013233ac1638a6705aa3b845858ae3067e2a0a7e1cfc3154d41be5a7864f22ae0cc40778e330b720cbc6fe80870c1e41bc0b583a105cd46ee77091b895970d2411c8acaa3732a0419f8adea36f01c4039834ea36b46d459e4ac5958a2ad28dacb4b0bae2ba2562caa70bae2b12212c41f084a2cd28d9c5b90b7a3eaa2b3c5b90b76102c2b38408a363102459851ad9662170c56951ab946e28f425c8a22a32b05f48524b4f969e181431b8281101644348d58845232946ae5a78662a32b2d3c30286370c6a3a24071800d1ce53f567ea8a60a31b19ec8bdc1a10cf13f6e7ed8ac482fb05ec0be8e32a28745ec57f50958c1e193c8c64f3d8c1e1814179919505c12d3e33085b90b7a0a1412f860f169e0b7c17380d51e7a37fc3198b449e7b183c17382df0c9a193c84a91430c662d147f681e921b613ec8d64b4f8cc216e42de828504be1934307864f0bf646ac31982e101ae46bc79e912f041608140ff8b2f169d3cf62fd866123560a1430785b90b7a097c31982e101ae40a47ec83a1161a181479e83630cf600348375029829a40a474e4f3d8bf60a1430791ab0c662c342dc85bd04be0b8406b8e170cc246bc7e991970bc6193432785b70b763e3c07f91b1016a0fac71984d7006a00c435883c31e7946c6326864f0b062d3e86d8613158216ac5a751af83e637fa8d5c661050a18145a2918502ae037c8d5834ea35b184c5a485a7169d465e8cb8aa8a35744348d4c8451ed52bae57585ab154d443e2e4910f1ef946668cc8efea34f1ee43dd87e69e7b3cf477f88e8a34b2cec3198fcea34716dc2de90faa3432b54515845515a1467e51b845716654676554829f15592c7e5198b1908aa2c7a8cdc2390f9946661e191978b562bfa8cac0d70c753bfe5148aa905422a9253bc5bd0b76018477f4a4994ee29240e08a94a3271934307864f0c0a16f42dd82c5034602640c88f22a323193c1c681990665463e47f837713794636837836ea31701ac0378222a043052c810518995e22b2c1508a30a30f0f5c26b51858c0a18ea8c1c5ad163d158e22085629cfb16dc2de803504f639f412751818b7216ec27b840a87db13441f64fdb9fb62a928bfc197030633aa8bec65b1d4945de2de85bb22ed45ee53284b915f145e6302819d033e19fa8a1c5b90b76450a8bbcfb11ca545d60c4836e87db10c41f651738aa62842801d003155a2aac1d88aa8856716dc2de82b321f709ec127502183e2088a800c0f520012bd65858af5077a2aba79ec5b70b762b143308f3d1fa93bbe77785ad0b563712777cd1f0b4e346a73bc60b0c6d334e87d8eee96e310d473b47f799a6339c1508b708fd7142c331477b8eea1c943bd47e78bf617f403a47e58fee1ce434147e3894245b23eec44709051ce63f987e50fd618843ee8e670e721f7c2a8805b00be141428a87e30ace1cb43f347e5802e017c3ad90210bed1ce639c85f50e721fcc2fb801700be4084737473988c6017c02c848f0fe61fac86587ed0aa2188488186350bc61ce43f18e630fb91ce631585050a16151c3f287e7092e1ce28b8c60908d618d28b7c42b086a11ea2eec5f10bb9382e01a8e0aa2db01140248502a247012425086750ca6448c2dd8e3300ce1022680c58f1a013b860768ee0a037012480d476785121d9a8a3c545228d45ae32a8545097d45a60fd900aa2cf312c1df8c4ca2cb06ec5fd5153893615248a9516385da123a8b0c4290815435e33a860d089a435a86dc67521b614ea8afc52f0d053ade24a8eb68ac7158c28f515d84fe093a8adc30b05320dc28accf511e612e3633a8b8ca2af00d40198332a29305b474c4df39eea043c7978df28c272a6c3094db38b2e36ca3b3c5b10ecd450e21684089cc718645ba85451cc5)))) (q (q (ReplayFast.packedGroup 6 0x6ec5428e9f153d0fd61008a53000a1b5c8d98ae500fe00fc12b802b0b6e16f47908ad104c20fd40c88a9f00fa0674559813f037641721fac5bd0b6e3c84568828123662b9400286d7158604043278b19066a0c647e2829d2182020454f80e9020e04dc3a88a8484b30c64083420185aa39ea0f8c1f116320a947e241f1946e001436b91b315ca01fc34e818703422a7c59b919f209101fe59985b70b7a033c06180c9019a2be45298a371566067479080d116322b4414e8fc4800b46cc57281f1150a04dc212802b007e1af412c8693017604041008a3700fe0014599407f8c9e16dc2de80cf019a2be455982811e4206740ab8e06800b080451b86bd03e209645428ae50dbe1c5c03f8435085210dc59a8b31167613842da85d7000a0ffa03fc03115ca07c45428137084a00ac01f86bd04b21a4c07381010c9a193c32385b907ea2cd47ec8e9316623d347fc83411652344457c80cb01822acc529804300fe06147f343f595ca07c45428137084a00ac01f86bd04b21a4c3b0864f0c8e16e43308b3b07ea13747498b310bae17a21fac15b01ce04dc3b58125036e0d045948d111d5a2be212cca850b7216ec208825704b2198459d841916621024205846f08e2137459c8a5303b61daa12cc4110c9e191c2dc83f51669080657281f1150a04dc212803f0056193c32385b904b20804038815b02ae2cd455980c50d26095c1fac4171fb21f6a12cc6a701761a4c12b80d701c2294c55981c10141095e2108b3284032b940f88a85026e1094073803f0056183c12b8af905be096452980c70d26104435e864f0c8e16e4100812309ba382c7498b391662082c20a83f707ea2ccc23988928403080459c81d1038a2a7c559818707722c6212cc0c70d4e02840ed82011671095e0f88a850d4e095c52980bd169e028212bce8f15ca07c45428137084a00fc36f86bd00560d0412b8ffb044a073c0ee8ad1153e2ce401a8423210a2bc434941f19d2a2ca43758af903e228dc5658aaa83e31a9c74a8b290dd62be40f8841100ce2bbc140814d069e0114572803f0dbe00ac2db85bd1e422b44112826104b21f9c59d85d7166210ac2148b351666050c56e869295971a9c74a8b290dd62be40f88411029a2b9401f802b017a02840db81310a1a2cd40a18e2a83e32bbc140814d008a40a403a81b703e208140188ab314a628dc56580a095df16e42dd806d01aa038c06d8a53166628dc052846308ca46c2375ce9516520534572803f0056183c2dc85bb05d2098c17082051e461bac03680af01a6035c2048ab316662cc409f8fde8dd7053474a8b290c1e0ba417082051e462b94131803f0dd600ac79e8ab3027e2bbc3494f3d829a3a54594860f05d20b8410282229e4702ec756c0cb04462aca577c2e9029a01142088a8316760a14330902900ea07c401a803123320baa210c42115de198459a4ea383de088a74ac38f1cf739a40064e2b884a1a4a56ec64f0b6e16f406680c9156628dc7908e00884b098c1328af9167618cc2124201836e08041118a5303822aca100c1b704462acc06581b90d262a7c8428b3304022b72705c4dd0b7216ec26f84e5166a45545984d1195562d3e0db81c112222aca58bc2810b7216f412f4425966619845a744238b7a16dc13e824f08462cec3198fd11666382c56e4423884a108c20c80e320362cc23e8c0df0fa20cfc19c8a8520422ca23e8c3470fa21992589c1590cd11f4614187d100e2018c02d8b128fa3183458b8633008601245998a5308fa1f445984b4f8b4e2cd258bc0df0c0a46347b54af181922cca56ec41516612b2e05f8aab85aa294a541c411084a10648c08b3094ff193c15983311e65256e0738e949227067458c48cda3460a7404a48bda3662c2c58783bd15f11f6e7498b308f4b05ac71946878d0e00323b6c03322fd1a068d9868083ff2b2c0dc81bb148d0036489800d071e183c3ed82e710fe1db40ff8b4f0c9e0e541c887a510c60dc41a4900114fe0d0456e487f8c1e010c02382e68fb700340ff87db001a0e3c307864f1c551db6006838f0c1e16e43b68dfd05be0bbc8d1476d92262d3c327833322ae07fc006838f0c1e0b7c173804315c61db40878e3301620e461ca839110fd1f6e1c8800d075207fc006838f169e183c1ca83af075a21fc5558af116160b9c56e81ef068229fa0ffc97d03fe00341c78b4f0c1e1a0416f400d969e181445e87db1f7223348bd800d12f9233658483bf15e522f6006860506e619ec4be47db801a25f400681ff8c0a19e4541863305061f643ed85b712ee2d3c33385fb1d5a39fc7e7895b07be44b44b2417d8c0a18ec0708f6a801b07fc585817d056622f45a7864f0c0a00343328f3d05de0e341998113235100360ff88bd169e19942fd82830c0a00345858af5108a22c4589821b119a2aaa585c5b90b7a09d412f4af595ea011c5854b159f862aaa585c60f073239ec57ac64f23291a063408664959729e40e68a4a92271a0454141ff917a244c4a288430c1e2c340be864d0c9e16e42de85bb06fa2b2c6fe832d05c20b7c1d080b1040a07fc7914acb82fa22f4489894506fa0e14421860f161a2d3c32783332322068c0c6810f15ea33ac71980b10741244e45e817d169e16dc2de8311122628744de838104a62b2c47f4ae3806616f42dd808701de0092489c3510622) (q (ReplayFast.packedGroup 6 0x66c2d08a3e84d70874514800507922894027805304d628840608a2f0c66290c0c18a2701d607a409186c10e320ffc2eb8b0b145909ae10e8a29000a0f241f98a2501761934327826b144e03ac43f876108c6224c520850321b6066c00283d70c9a28fc8128519147a134c25a89ec9127010c019864d03ea066c2479177086a13fc2be487f82a240e23edc6330cc51d8602780530ec11f4623885648f4b0c6478c45658b7216ec2b247879ea600323b0c76102451db61e483fa8ec31b0438c83fa8e7303147a186a120911bae8d986ea8e2f051c09c8a8a8dd7010401f8ae6829305245a04259955e2a941698aa7044a0394530864d0c9e29e407f834103223d7455686af04b1108e55e859d15710cb61428e1682cb0cb412840b3816638ca002c005084600140b286628dbf39cc33246d9826e3c6236bc42504451a7651c846714811a6e0fb8e688983142c26a442582d21e92211c5b70b7610c41f541e7829603d40f3812a87ef04dc83441e981c2074c0e68a35204228920b2c5b70b7618fa0a4cb4d09c22a320a1c4930981025679d809481db27444c4815f111500160028a6b03d22cd4076819b0b562aca076c00514d605940768149028607a434080330c9a2cdc26991770845059654281e9166a059459b800514d6050c34084250c9a134c2da83f68d03193414ec045009213fa0f4c6811566050c14e84f5150a05940f4468182860a7427a8a8502ca2cdc0028a6b0c1a19340c185390a1616d630285b48847181408c9113153108ee4fe853f1425050e11d800514d605540a1423b800a29ac11d90a1150a059459b8b350846394c0c183f78b3e2aca0a1c00514d608ec8508a8502ca00cc34091771ca6017c0c6818b0306145458c8a371566045c0a183f71f9a1e1a340c29d1f922cc43408ae5000a29ac11d90a1150a059459b860d0c1e18142dc857d0d3a1a6c021847d0cf221042eb8b3b0d7b18cc586469d8c0a19e454c469b800a29ac088800514d608ec8508a8502ca2cdc14e85a5156641443b64423800a29ac11d90a1150a059459b864d0c0a134c2118ab30b6b066433f8a9888470014535823b21422a140b28423166905960028a6b031e0592212c00514d600cc2de85bb22ee3ec40b2c19b153e2acc1fb816484770014535823b082f0524817423b950a105c11d8a9e8847167c59b4417853a0014535803301de05ac101887f1c6508ee20b829d000a29ac019864d0c1e193c302815d0476066c0cb819903ea07dc59b8b1906de19fc5948a9906a604448a6873919d510860218ee284772acc0db81e902cb03ac0028a6b034e069458c8a3700f6050c7f9869f0d361b64362816506ea0ecc45e8b0f15ca3f8c11d8ad0882f06dc0028a6b0a2e05bc54f8e5301d6069c0cd81a516322acc51b80c502863cda1fbc00514d606e40e08a9f04d6294a103c20709fd0fd63028678853b2ce414e8b37000a29ac30283f707ea19fa1fbc60d053a105c51b8b39166e0fdc54f85190c9a14cc0028a6b0b6e16f454c81170842094c568858d1566066458c82a511e9108614e800514d6045c59b841716723f341fac19907e9105e59c829d166e0014535819707e90fde0028a6b053a2cdc59c818307eb1634559429d96720014535819b0b322aca135c04315c5095e2dc85bb22c1050e14e82a505462b448d18af8800b00140a18ab2800b001458782570fa22c2c572425795f200141df8b0e83e301ec0638094828700141e08b0e800b050c57c800504ad07a62d28b368217118c1fd407f858a0e32002c14315f2042c03f80050d3a0404306864d0c0a061c0c28189163228dc59b84d90cfe0a8c063809500f2294c84285331531050e0858005158616dc2de8143146e00c40408f2103222b4458c8319030a2acc09f810701ca039c71980451509050e08580050d3a105c0f48a5300f2025414e91a315a20a9458c81f1082e001434e81e914a601e404a829d00fe468c5688633167609ac0a183f5158600ac307813f020e039c5428a830d2e1aa40508b1707ee0b9a0f4c143021600145618043010e07a4559813f020e03940738e33150a018c0fc812a882f042c06280bd1566294c0f4c15703d239920f8c1871565050e188841700fd042e21284211566001434e8a9f084628dc0f88af902ae03a403f8ac30c1a041c0858143026e12b459a8a851f5210d48129181090602dc7324425800a1a7454f8423146e07c42128af883e3031c0f88ff0884b1084559831102ae3a5a210ca9f084628dc074807f000a2b0c34e813f1fe6041c0f883110841108e54f842508450fd601f83f4884b109457c85b5122603a40028ac3020e0c4418c8fbd15a116d60ab807f01ba00c400286d7028604dc59a8a85086a383c7428ae504fa2b440ce8b19053e3f12212c07f006203a40028ac3050210940838143026e2cd454284351d0910962de85b71e422b4418c8912884701fc54f80e9000a2b0c559813f020e0c4412b842195f2105e140863310150fd68d98ae484af0f0c559407f80fe46120f8c5b70b7a0a741508f2f15a101fe00286d723662b9403f869d0402294c1fa8a3700f2095c5598095053a468c0f88ad084af080452983f5146e01e400286d723662b9403f803f04ae2ccc34e802b027e2334568905904c21a5c3548417038e0fdc5944417890e028a1fbc1b71a22) (ReplayFast.packedGroup 6 0x3f6c553812103522ab418c81070d6e08f2090c0bb00ee00c4585821d14c200141eb864d0b6e2af426c84bb102e04847398b14814f193432780ff012601dc027800507ae18342db85bd02b2067c0ce917909b214e405380c3018209ac21a851509ba05cc790825914e22a845918ad9039a1e9212cc00507ae193426c8a9882e7001454b8b0314ca03ac0e684bb1e81029e326860d033e14e400283d709b245e40928a9914b5024e03b800507ae193432785b70b7a135c0498f2100a205cc12c819d22f238040538a59148a294452684b9063224ba053c64f00ee024c028817304b20674326819f0b7a16dc7908e0122f200141eb84d7018609ac31980a716a229bc56b8b21169a170c18c8fca84d71934306853915322d1a053c5bd00ee16dc790864d000a0f5c26b80b304ae18cc0538a7114c629b453a84b520bd029e00283d70b6e12e40538b4316362b4c8d68fea814f039c0534259843a013c0028ab914c2292c54a84b901ce030c0ff8109156e1abc05982570d763fe455a41738b7a16dc790864d000a0f5c26b821d0c9e06140c88ab914c22a945258aad066a12e4091c319018624b455b86331fb501462de80770b6e3c8410e804f00a21934327812501fe061416a8258812708740498aa91572298406080cf01ce292c55b87d1156a029e27080a6812701dc326864f030a45e407f8125012605cc52c84e1024505ce26e80c301822bf457f825709c22bea049c1730246030c0608afd0166024a091ca4f14aa048c7f741738c9a0fcc27f80930182291407380a714b1049601885bd0b761082053c053000a12e428440938c9a00141eb84d7228627c203bc21d009e00141eb864d0c1e181403b80c7024a05cc059825704d62bec5548a7d15fe13848a680a7033606845329143058e039c1f0809311bd029e00280a7160509ae0b981250fb502ce32680b309fd05ce0928077017a032410e80bb156e295c3338157235e088c0fa8686824b01dc064821d017618340928ab702b205cc1358fc91c8a088a135c17300ee02f4064812514ae087455b8159018e2bf4306847b03ea39920b9c12500ee03240638afd017a295c1698ae90086087455b8159150e02ec326864f0b7205cc033843908562d2c8da826b235e088c36b8b2b03ea436c1a08b490a061a0c54d896e84d701dc06480c715fa02f452b82d315d22a1c00283d70b6e16e4588833f12e6255c2e183df23422584799811714fd05ce1698ae90086056454380050b6e16e42dd840902e639cc03a8b1104f60a0c19f8ad5169646d42e1897282e7183c00480b91fda1e1a092c125017605ca0f4c6330cc905ce0ac8223001a1a6c3414125886a01dc06380bd043a02ec00283d70b6e16e45258aa900861f4431982d3158a199473980351fb620d2053c459096a270203bc125147208745148077014e3f240fa8a21018628ec091c257016710a47ec40a780ee06dc0928a39144a0874514864d0b7216ec09184dd09fa02cc2158a2308121dac23186c10d5605cc510868703d6289c03e80a682e708741598a288247290432786470b72095c7498a3b0856163c51e40b3843a28a4326864f0166060c86d819b0b6a28fa059c5b9024a28e42dd864d09fa10ac204821d145201dc02480330c1e060c08880b280ef049451c8049144a0874514804f000a0f5c306864d0b7216ec09180330336060c51f8539144e16d426981111f9210ac7198a41081601dc28c81d10d7d048e0928a390b7216ec0f48a410246095c0b9840e8247193400283d7024a28e40f48a411f92135c8d58a23024628920b9c4791476030c510412389ba039c10e8a29009e193c3028f470d5e1aec091826b144e06240c38a3f0cfe2a640b981771bc2448a135c1cf039a28d451087d11476033c16a8a2e83d3049451c8a25043a28a402980bb0c9a15440f48f3f09f907a651180e7000a0f5c32786470b723a4c21591ab147a137c2844125944a001432683f3079209ac51180e703d21544272850307c60ff40928a2103b6119c3b0412589ca00141e4821d1452013c02980bb1cb6118c3b083fb03ba1c7451a86c305ba0494516833f1bfe28c21fec3e309ca154400283c90c9a193c51390db03a21d842aa889e87c713942a8800507920fcc10e8a29036e1d8434e8a21056707cc34341e984d608745148a4103d228840fa82b31476033c51782d3145a0f8c5118a25000a0f5c326864f02ae056453f8a312356135c5158333062e3fa21f1c21d145202ec11142b39482087451481e9144209ac0298473144a288c073800507ae40948d58a3d09c214220f4c26b144600141e48a25043a28a402980bb07ae193406180c1147628bc3198a4307fa0ffc0f484d9147e0f8c2e18a2b23460acc6f78223153205bc0d943e3800a12ec1f187090d723d1a1ffc63302ae2c4a0f4c21d1452030c51d80c1145e288c02781890342289c51981e91e320c4418c8f3314550ff60618a3b018228bc3198a43043a28a451180e7000a0f24027805307ae193426e84e109c628f40ac84350a2a12b426c853d0312289c0f4807d1e8e0f8435786b50d8a1c440b383e30b821ff2135ca2500a6014405d800504d613942708a41147a0ffc51080c3018228ec51784350c662c2c5218a2d0bae123c23183fd0ebe17a21ffc21d1452054405d904e84d709ac51d821d1452))) (q (q (ReplayFast.packedGroup 6 0x39fa041d0c12022020c7d1400383b604dc07384e500063f8228dc6010bfe19b424a8eb70a35174665e8c03039a322a2e0c1bb178516d6417853f1039130624c84c08b37182423e4565a206211228ec60b05c114265af845718f913f60e381c31789138e2cd8d1c89bf16942d08d1c896b1ccc7c48b748877394421d877488f300246fe85f11f6e173c709446989ea1bd2228c2a303e10fee2aa88a8814700244dd40038d561c64051800307f510a6268815508621454078901909460fa2213c4991c1910962ec872508d1108600486630cce0a1475d42a793f60bf40838379051227ec11c861b0bc627fc21086f30d0a0a9c17482b2884327ec32b8f2d12c9041e32b83790512041c38583a5221d103e0a68f6487ff07ec74f43fd801201d473982830cc90fde00480e31bf61b7a1f1c61f0bea17421f0c009008a2c9a1eecdb5173611546d743879efa08e437e43538cae3bea16cd1470e3e4392159c6210c6d09ee2a18f8a84d7115c6b5407785f60962033c5f11015019601e83f680c717c43314037851200d61bb835480673eec6ee400980ce00cc01b8b1d00ce00244018067001220c4033800904d61f2c2a087d900c600d4032834f0692210c2e9854d00ee20ec2f38d3284d7019c0048291108509662d88e90847b0a8c6984009a0e208f40048799006e00cc80287970f42174c3ce8e390b621e2c3c6878f05fe197c7288ea50e92195c730878914ba0e1c3c2423d801200cc01b849b220a13642a387a0824b07540e68c5a80c32f9c0e88bb480631c1c8b381cd192e0efc64a40099c720022005cc9b1e2e3142004c03700661a0c734838f163a018c03081b70446002c0048181024a00c413583dc824b018c03081b7044643542a6882c806300dc0199005036e002c00481810aa208f4018854d04b100c60af800b001206dc0c0855100c6018411187b5006204943a48e611e220f741c283731dae1ef212cc06300c206dc11190d4847b057c0058009036e0604031806104460d643828691047900c6019803108a108f601b8033200a00c422881258a3a147c24b843f0ff1019e03180610016002401a8037047a41c4092879300ce204c71c86830fa606043f0815f0d621d6c3d6881514ba1c14348822307ba435410d853d1926206472c82390712407a095c55b1f21019e033806300c2049483882230d0643bc13d851504b22062092d07100c601840928223025638e4341826b04f700cc01883dd02f206aa0b9c1951bbd04ae1a8806300c241c4092822300ce1a0c87783dd0a2a0964031800b025605cc3d0425980c601941c4834f0ccd05ce3ea8173104904968388e390d06018c030822307ba0dcc734838f001600240c0806504d6049441685d300ee0e2441587b10f8a202c2f1910e824b435429e8673024a0962135c0650fe21f3c2e9807707121fa43d4880b1f2e1efa092c4950aa2018c019803700ce086c0af8c9d152a095c09282f91c32145212cc53d006e1e843ad879d0f1e19547c542579f66147211ec8430ba620ec11e87cb103e095c41880770f7208e42e9883b006a00dc31086790cf6068440183df1192166466542579086174c41d823d0f96207c01980310a963b2c3dc8ea70fea09640d6815d06ee0a2417e82390c360d6c12b870284b3174c41d854b1d961ee411c881f00c601840198035006e019c111913d105214542838c251a8212ec6a242579c123bdc401423da222210a0bdcb771a4d05ce08f8033006e156c2838a89182631fc25e89ac824b328425c8c16824714fc3bf41218ada02e204ac079017a0254050410b82de38c2084c6551c45041e2e483792229029e1ef8ddc80ef0e2c14586291fe9013602380430c2a0b9a025cf9b0231000601f8c67014e37f4630803b178a0b4c63680770c120004025804d15222a3c82a80d116ca0a847c640a7807e319c01d8bc505a631b403b8609190a2a4454785db1922415430f8e1301a231845b282a10f66170c6418093884e1bfa03bc03b178a00fc6338c8515222a3c16c82d3202a185c806863680a705ec18690a480a318647c3404f843a00141eb864d0c9e16dc2de8077009e29e40cf8197030a06745468a5f09b203fc54084bb024a291c060805114fa2a4c7908a7b1c02170c7f54051809e030c0608a870c6629f2027c077043a0014307864f0c0a01440cb818b034a068c54a8abd0cfe2ab41b78053009e2adc0618453149626241a982d5155d013e10e807700a2065c2de85b700a63c840c58a95034618140d2867f157a00141eb86331fb6024c52581ff00fa013c54a81ff0b6e16e44558a19041a0b44562404f843a013c12b856508de137436d8ac0812716f42db8f21000a0f5c0cb86331fb6068c30281a50cfe16e416987d1158a2862029c07700a2062c10e81970346193430681a50a722aa40608a4b024a044408780531fc6094433240538c0a19fc55e860f05862a948ce8f6c80a301dc018821d009e014c00283d70c9a024c0c281910326298455e84d901ce12ec08486af0e2a014455480c1019e292c55b80430fa242142128ab515823cd41e484e50215014610e8aad14c201dc00283d70c9e16dc2de8f2100a22a9419a81231495024e0498077043a013c00283d70c9a193c2db85bd01fe04940538a6114962a5407380c3018207fc55b8aa9086a3c843198b0b154a) (ReplayFast.packedGroup 6 0x32467240bd817e2f5c05e8b68948b0d2c3324a43838207145f84145828a04e4606443397ae312c0ed8ce8817f031405f8b54879710cc1e5907c947b0ee466f4a3b981a30840e08baa94732e9c60b81c1181128de0e08c42944b011c5124a35869601d2518c2a10b8528b606080c716a528ae308840707a70f4c26c4a2785460252512c787004a08a419a4a2380fa3c9a3b5c1fb1c851aee0a580d31d45019601e802b00ca1a3c25686bb0a2a13743b548978aae42aa1fdc3fb112d1ab623290070d5a18a2510c5a10b2a30d215ac2b521811a8e03c86a29427185c298907a94130c3434d4a05887e431a4fecbdb1932073462749fb877e325a4f6cc3f193607045e649e193c2074c0de81cf1769278600581bb03722ef2092c061024a06e40df8bc48007119c001406193c2049403049e1978e30dc0ed8ca48d7f37fc35f82229377410486149ad82823d6a4d0d103034238da4b5c46712d526461ea87868da714fc369497b8a823baa4b7c15701c2028a004c043001125ae05e800292cb08ac12649618ca2134a4abc60d08f924de5b682a1199524b60ac85148e630e4c72c815f0e6114ce2a48532824b06ec0924913979232540e08c388d4b08e469686a51e2523ee117825e91f3046c3b881b903822f4a478c57b0c2636da477c8f70aa623ba2a3c5471c4a182482048e3841a084405b857a91ab32e42d68ca0919b233446a88e3062e30c422b8c3491c7364c22b8d8e91ab350c22b8d46919b2d645c8831716f51b4e2ab815f21da3bf20a1c4930da6050a464c22d04a5231e17e838786f20e1a3ded14707be1ef21aec28906b922f630484838086012424148b9a00a024c21348a9927e154c49b48a38caa19644a1423d9f4a08f414f82a5171108f611e8b7a80670de4019489f8b5a16ac6e345c586a617146ee4893854a170e2e187fc90ff0a845cb484f84721322153c93111d20a9c4d048439086156c2ab8a04908722a42a988a29077143441ad0f30cc520c64188da50b3233e2418c5950b5a33fa416c61b1a4520ae2cc85911a0500ce17e910f1efa178c38187010cd638243788347006520a62ae855b13c1209644b85591145207e26690e69033311c0e08bd480df01cc0378514902f112c2268024902b0c1c12746ab8d561d0a3fec8fb1c72231c3fe88f890270bf41ba83548ffb200c3fe907111f5200e2a591028ffb213c71b862111e2399c1c488e311aa42cc45c47ad88961eb23b7c069069d1d661ca82fb0cda125c08f876f0df23c22083c2fd020d1c8e5ae81c116a9132624a843f07be3c4c46484c30eb2163c391845a89870f7c7018f1287e7123417980af04b3166c31d421789861324248854d0a92343c10b87fd04b2200c4ee89bd1ca21d2473087430e6e154c33186670eb60fcc50e8a1f087627ac4098845069a25f43d88a5d18ba23fa409c7f91289200e2a4854d142d1d8641f812e84b31ff410b84c90932127c32884910a9a152442289dd0ec61d8450b8e510e8625f46878259128a0df48a490b1116215fc7c9425985f609644014761834206243b048038eb628723fec4990a9a282a10bc4c309321ff44b5865d00c62822109c213042e087c09747fd8986198c32d865f0be225ea3fcc2fd04b11fd689b84d48fe30c9c12647e984123b823f3c6210c691f861b78f510c9e0c343cb46a3a096115435140eb81d607340b347a182f21e823eec5b70ca51f660aa84d120991f560fb8e648fa70844371820e8fa317c42578f992196199433184e7886a056c1fb43f38bba17c41f986630a0a139a13ac5f1095e09d440546018706153a056c48d01590216042809c84eb0a0c13a85de800f00fc00386008f9f14f488147cb8bea18d23e2c27d069d1efe0788e868f7b3e146ee46e9863a1ba415441f1818e098c55f81f0801300245b847b980122bd23dac00921291ece00491768f6300243f347ad8012435a3d4c00921211e96004901a8f430024853479d80123ac22e7c0090b9d1e66004914a84970024125479780123ba23c9c0091f3d1e3e00490d88f1b0024857478b8012427a3c4c0091f411e1e00490768f0b002473946278012189a3bec0091f611dd60048f948edb00247b9476380123b023b0c0091d7d1d7e0048e348e4b00246eb471f80123b9a38ec0091e49129600484a48e3300246d047118012397a385c0091d151c260048cea8dff00243b146fd8012374a36fc0091c751b6e0048e3e8daf002471946c580121df2361c0091c1d0096004802480eb002403a426b8d8609ac6ba84551ad909ae22c826a8d872e1c5c1845317011b0622a8b628d731ae406f80e101a60164035863d0c7617c430586c11c0a0c1c78e46c18c76182c23c82e08d7307ac35c8dff0cc91ae600486b90fce0d3435fc1590ccd1ae60f5805b04450236046844e8d6f193489a80048d630024325830d06160a3c77446498c9a192488c46af8ab626b213dc65504f51aae3368eb68d3b0c14669469b8ca2386a343c61921a51a1600f8df2885314fc4c843ed87da10a233fc0d3235d117e30c845e8c87158472745d986f217621e7c643079d0c5607483148c53104c3b6460184c2415a2ffc56d0fb9028605e80a0800300f400045e98ad21f8a2f3c15302aa19aa25fc655097d176e00d8e548bb3195c7ee45d78c3e414a2e9c437210d139600484390506)) (q (ReplayFast.packedGroup 6 0x27fa046c00307060a34001850b0a1a0e0454f841913d6285c2ba850f015a023431e84850a0a091a146c00307060a32277c5f51a790a36001850b0a1a0e0454f828c8007000c89e80030a16143427784f187120e2c54f82a689df000c285850d0a0a0c8c881853d0c42142c2868389071606540d08a9f158626fc45189e913ce249c46e84678c3a213a191c621095e440c29e838907162a7c19184670cde285447b89d3142218ac3b3446788c6155487287490e7e39843a684670c7618dc24285e30b5e43dc573446792420b644a143239362262c16c89b68007000c092c50b13fd000e0928002851b285c87287450e4228748a389dc84931d5c3d84247892a28744ee8655087e0f7c30c872e82d7091c12440038006143c28689eb0aea02b404686370c4622f41c68a4500e902b605686090ead023642287b08007118c303850b0a1a153c54c808d0c7a451403580030c3e1d6c1918edf1509000e035808d0c7a035c06e8463204a02f4303850b21ce3edc1c68a530cca29bc51684f109da13bc23383c30005023623186070a1e142c28685e30bfa17d442287b10f522bc4311838501361efc0d6816b02d20a3432984a3011a4152146c8450ca23d14162828d00ae0092578c373137a118c573828915e2389c4be4af18e0a1a448728a1695df1d5c3d8863695d3178c7db4ac38a1e15d43ab86370c7617f43d88009008a083a092c50b0a1a19d4250856b1f0205bc3f190fd035229443d6875b071a118456184b10ef2140c0928652920b0bfc17e8904953f181c30f832320122a7a573c8dd11b6398c3fe4ae5a1c6260a463c61b118d261e4c389ae82e705cc6f0432387c61d6c1918eb895c7178c2fe85f50f62469c73c87cd221e1f9256ecd5b059d23e647c81ac95af416479d80a092af010c4ab4ad58a92205a569c1591cc92b46287850d07f92b2e6ef854e9593165468d4a65859a185a51cc50f07ed20665f98a65191e0704603412983aa2f72092c12921fe409a030c12500c220640e28a389587384c1c28e1e9487057c521417382e6153a55fc7b31531298e5b78a6319c92ace3398f6e8d63193c3584aaf97b242ea092c15d02491d2e336874a8fa318843e84479808e11e226fc58b09bd1a161be8684952f07e4822440d881a2a5a3f8c42f07d117e613e87f0848f17e412343f7886a0fda10cc0710431109631584248c4f19dc3134aaba1d231a2553ccc705422daa532c1c503922f0a44bca6511390fee44b83fa864b194c19287be953f17e4332424984920e3254dcb7d012a2faa54bc60d08fd106629f8a1681d72d6c1508c4880072fbc6138c6b1af635c420c800280fb01f40754a918afe160c2239040949b2a446e48ba308aa370a134ca4d198a09a466e49ed99ea0ec467f43ab93da357c6c283ab19e9281e8b98a0695272e2c22b84591b0d2a465488b9d08a62e7a548c45708b23702547c16d02f215fa545c29f05462d9a544c3670741205e40b9040848f091c7af4a87902a0952535ca8714d606fc0e28c44950f328c62c81d11a4928f63b885a10b811e0606887810139119e2338d24876b28f41da4a43892a095a219c15b0a29032e5218432817b032c05e4a43948642d463644679a2a119c5f243b5876a337a542cd3d21cd0aee15d90be9493194c1b3907a946f1e1c19a44c589b21fd426244ab8a5e12aa516c31f07190896327864d0e1507fe0ff8a488197032c5164007844a001a3b8c771150a06ec51b4a8597a206e45e040f18cca03c480c4a83975e30440e68c1a876b0eec1da8cdc95031ffc2a0882e94fb23642a088f4861f3ebc187823105c129ee63a8bf5039a32b223bc477059d29d679a81ac85630ac47574a53865219923c1c78314a606ec0dc8bbe94df194c332831f101529b66fb8f3e9227244c53681bb03722eda536cbd7039a312a4abc0d507f923e606d80848ee331545f081cd193d17064ab88f90b821dc2535ccc10372323a191c3231d5d299629f88a694c70a846674a6191f60b8252fc081013926463d98531132129666fe88fb066520561988815066d1b5e327864d0dad295e02f805b0a29090e1218024932305dc29789910ca529560d981ed82b207b2528c4312159255e47c8c44857729440e281b919510ab615d82ac881b3f244ab42bd8c0a183c16442af8936427489c413f855e0af430b413b827e04ea15fc42b08190ac615882be945f3dec26c49ed93da0e941de8d0693db359c1d38ce890db0e4443648cb86ea26d469588ca868331bc6be83411a9511863048460898b131402b83ea9127009436d83d4857306b415c81ae819f09dc47d40bf817e033a09dc9ed181604ec61040bf819602fa067c0bf019e031c5b740c9800a0b045178af3160e224c564400b8192002a204c05708111b5e07f86d680af16ec02b4a53979e07046204a3983922eca222c47f08171204222840a93c300f451c400b801627845e381d9186d294661c81bf18d9293e0dc81c3038a32ca0a2cc71037e30ea09fc13f02892936133826d198d106620c8d6f082635ca20cc41f083235a2464c8c904a616f43294a39808200fc632489f8b32227a066c0cd1471291e0158fe493db050409f813718991c8e3918b68819b03340dd81b91749033660581cd175103264f089ed038e070c5d940c5869619a205fc0bf018a03345c140bf96d2) (ReplayFast.packedGroup 6 0x1e7404043a3869a28d204ec09d1dde02741b0809d01020e8c23383a102de06c40d780dd090913b627884ed0b26165c6e244f19a3e34942c78d1a88df1ec433140c58bfa03121ddc9ed19d10276040879d0775021604e808487770fd424e83bb010211bc0b781b1035e037423384858cc617ec196446f86ca12742c18d8d0916123423787110436127423385dd065a054c3618484883310642c885991a3d0eee04082ef05163c047db90a30406447a1d1c3bb07463412276cdc90b52372a271c49b152214d224ec5a10b4a167468c44858b3a344c66b8a1e88cf0ed4319866a87eb162c1fa4085810a138c69042038cea392a04ec5870b1a162468c40858b3e168c6e34081870e020433b84671dde10642bf857b0406122c2468a8f0e2206c4042809d0c16187c316801922920dbc84785e712c20462233c5511086184c0b681b1035e105c10780d10c461ac474d408581ba0212101c677051e188c35887e104063b1a20ccdcb0b5634921fac59d0b4a34821c3ca170a822772040c08106c20eec1dc918f05de339a121c6550ff902064de836506ea463c20c894513fe3b5408b8deb0ca2127c24e81b5066a020412143658b3a169467d43619b4e16ac67e435597ce076462d432381ae451218bc59915910ace18b82a111650ac664790cf1981097621c84350c71091e21c84350c7905ce12e82e080cb001420f8413168500560028a41158229cc5518b4908aa1ce2001c003002a019412385e90a9605ca123c01500060fd4001864d00ca45b42a88043008a16dc2858505034206540ff82b10f221e6c3ca872d0f3d019600a800307ea000c326864f0c8e18140d381950352091c287850d07de1a0c83984f50bfa0194385401580060054877800c82e715943d9406592ae002431d40158646000c32682b3070216dc323837d11920014287850b0a1a05cc00a80450086011c02480590b6a44740278f3f15b22bb452d8abd151a2d0453882610272070420980648647000c3dc82b38562000c123868309ea00540218011002601640c08f3f056500560b982b10006143c1918ad314720054192cb470b5a2af2191c6050c6e19840be8fb8856707fc3d142b18ed2091e006800282e7142c2a7416b842a341a092c0430092120200ac50b1531000e00183830029000e00a8125094219dc001850b070205e40b982b115a6091c2b4816b20d6182419288f882d70494285801502e6091c2938179056215a44ff84f50702000c159816b00860354568416b95a619dc282800b06c23e8c3b885ad02d50ace00a812502f20ac412385691161091e00a8179094219dc12342b1894219dc2b58246824b005433b81251cd21a0c1af8e1884af0c341b28796824b0054001850b0c02143c28682f105e6159403a40158006005409286730c4243bc1f78e690a1e143417882f314ca01d480e8017089d049600a8e690006143c34185510ed20e3c87786730a1614341b98e1905f20bc417980750fca16d440e87a3148620ba00ac2570716095c285850d09e2000c12b81250c420ba4287850b0a1a0bc417980750f760a2403a87bb002a005c1b983890f9a42a440386a51cf10496287850d0fca0492146c2f105e601d212bc0030a1e1434422812585e60ff2046c2f505ee01d2001c08d1c72000a046c0030ce6143c285808d1342049473486830ed218841599103071e13d470c81950c7619842fe82f90012095c01890370c42226c441910d0c320e2c42d83871095095e0188872824b000c8778003011a26841f786730a1e142c2828e690d061da431082b3206e2acc2a884ed1c3218ec52485e30cc217f417c8009024a095c0188323114a398c44342578c4218ec24291030a7a1a0c2a88e69071e0dcc52182570e921cfc730874d06aa16bc14483c3078206a454d4257892a43947178880824b0acc2fe86210c760024330903713421414873812510ee2b943c14125851a00c610d8030815b314c6af83c119d1023600186730a1e142c0468257015a39a4341812509da13d431b863b0cc217f47bc8009149222744fa899f0436057c4fd891284af43bc00140ad811a000c33983731cd21a0c1f7838f0aa213b405681258d0613cc2ee84ed206e19cc287850b0c12182c31190e7071a0f5470c831f06120c1c58686650c0600943d880a905c102b605690370c6e178c32982f9024a27945078e6313a1049624a853f1486095c44a88ab05b203b2056d0370a0a261a046c769000702344018125011a200c04680030a1602b44588173043614141c0816b93ba27ac47f85450aba121c30e85af0e9e1c848a3906d08ce2872056c08d094219d428580ad043605cc0b542498c1218ea0b5c50513ba27ac2a2855d090e16bc3a787210d0e28741f1875b0fba05ac87f8a51056102b600188b0811b000c2858249015a0e0c046446787ae1d6a191c6210f362bbc447428d90de1cb443c42498a16143412484f113fd0926001850f0a1614341468621064609244198aef13cd092631083232206065429e8505221a0e2c0d08a9f08ce155410d85750eae18dc1248ae307261f922bac5810eba26522aac88d0e5a22b2233c8a30aae2234431885508ce22b2191c50506450a36001808d942e1414458855713ba1cb481b8a1c8007000c33b808d094215ac0bf82478fc61d7c329408d8006142c04680ad8706))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc3d98a9903d107c600686b700fe000c52b86050cf2005431981658f662a6419240158c0a18dc0f88165001a181433c80150c1e068c162820114fa169477f4201801a063472941f180fe000c00686b714ae181433c8abf002b003400a41e9801a0c9209ec00d021f0c942d285a1156d005655e83c3160500360d3800d002a07a40068fb8802b0034332800d021e065400a410f8c0a29fc31d401580fe10e48c28003035200548968201021d00560d4807f230a000c21c80150d0639a409e85130a92255c2068147a0e215f209ec2d5021d00560d4807f000646140068439027a12b4289854912ae10342bd8613002904f632783330c1e043c177838d05aa0dc2087c6470a2a295c0a78224801b065403f866102b603fc21a80030866153453383f712ae01140ff87a320e2003207fc07f01d31984059c6050c6901fe33380b300fe063c059807f168a06947f181a7057a183c327836f02a61814331867b0c6646cc8cb80e915d604f407f810f0fb904f601f8005005e0114024813d0a020edc54a8a29151607c207fc0a301ae1c22074c005005e2c8454e814714662b345798adf083a0a8401f81f080ff02cc03f8605043a03fc5a286630c6616dc03f81930c1e18142de8195155a0b1c8ae80e884a300142db8a33159a28c459240ff80fe181407f821d832a19ea07fc5b70cc62d14319807f0326183c30285bd032a0b1c8ae80ff01d31ac438b81790a9d01fe03f80b388461694276407f8c0a01fc33d807f1bde2d143e686b1000a16f40d485f90cc63f4c31980b3232e087455c8a950f963bfc552841d01d21ebc1338f5a843b2d1433186330786465a03fcb450d6201fc0d5854f0fb62d1406e864f0c9a436c28b8b450cc63a248cb8285222e40d41f08463009e087454a8a4b00fa29e210ec3b701ff16ac590407f968a1f6c03f40b3843a2aa40638a28811f15f41ce857a80ff198c5a28e8904a20a148cb8fd303521f34358860d0c9a183c327854f21b6159c81a86eb0a02023c05e807f01661b5c07f87e115722ad42708a7880ff0014017804523661d44384826300fe039434983111f5903fe744864f0c9a436c81a86b101fe1b5c0ff8a770f72453c3ca800507ae198c31983c322851d461be87508fcb00141eb86050b7a09f484447e384123e3a03fc60f0c0a3ef403f47e1800a16dc3fd881107be208a280c50100091f7679488ba828f2ab40a38b208e2f193c19a860f0b6e181416188bb08ce232c1db87ca827b1c5c09e42518b6e16f4128838522b91f367fb8ffc8f9700141eb8fd48b7300141eb85b70b722b147ed8a18827b2ae409e8a7884c7099c1318ac68f73181431b91170c751e7e30f8fa68f370cfc66c47918c2e11ac31d45978b2e23520e0cc3d03822f2a280c413083a2cfa126ce2d1cde093401183e888431404024883508411e263f585f109324014285913286831dd433d433986720d04639833f1a9d1dd600186668e3b182c31d44f9a10218ea204c4f908110cee27f809309a50ce61a0833b0672318a385c50b0cd105ee3fb817b0ff9170e6d68d3b1b3608f42e1426d84ce09b41318d2884c3330c66a8261198913ee28080490e39081e10384fa8a1f00ac0178c2e885b143c2868074881310b42044427a00a388421343a98e160ea41df8d668edf01ac3b7470b9b0a0eb46af417f8af61c2a026c17f00991aae3558dda8ecf187c3e543af875e33a23b1cfb50cc501de32f80768ebf05fc3af87888ebb2b8450f47578746199a3a7d12b14b91a1e2fa83e30d0e19aa026c7b900a60e64723915b009910963018662809b1134225804d00490fe61fc84248e9b197c17f8b00897f0bbc85143bb85fe12fa0e3c1c707751cfe332834b14dd1ce614c830b04651abe32886ae8e5f182431a470b8c2636aa2c6d17108f90f4e8aa8af707a515ae2b5858d1a0d071e0e38d83077a3592365c5af1936077461b46b18c9a461c00246af8ec60dc2350c115022e0d3a14dc29b011d12ae3ba853881fb03f4255468784fa09322f3c64f23460cd22c3c5e70d0d073e2c38601039e2f1218acd77197636945cf8c31062a363a2cbc5ab0b2d179e44f85e68d0f227c69085951a3109fe13f8a868c7f08ac87d445188a232fa167ce5d0c620b3a2cfc5ab0b3d161e0e9860088a335e45d08c331b52364418ac3150d421142205c40b0b0e420a205c47f210617c4205463981c237fa151c273054500ee020803b180115ae2c6856a8c032fec65981cd18f50ece40e85450ffd071e1db83b31abd06f60e381bd22c9071e65981c717a916362c68a4f188e072c61f45e98c1618e22f3c5a70b2234722d7c1d103ae31422d1c5a718a9167e2c88ca48b2f169c64f458d837a06e463d41bb837606e45dd407d80fa1b2c2f5458997f631ec0e08d068b0f10b4240429f853e34dc43f8d608ad732940e78c5a86cb122c2468e1686c30d941b0449d8ad612722c0c49b09a915d632a86ae85472594170429f853e2e141528d2e853f0a8c14f8b788ad715ac2c985871a0915ae6dc858d1a0515568a089fe8a6b037452f423f847e0cba0b9c29302e513d631f8fc70c710206006808089db16ac5a64085810a13b2278c66f0ff112766838dbb0b3e36f2242c87310f20f7c43740819bd20202233c8e706ee267a20cc49d1ddd0fd61fa8418813b0f7c3c14081813a) (q (ReplayFast.packedGroup 6 0x398432c8a5d109516de4268107114916d617f866f0e861d2476e8e6114ba21422d7d0ef112d16362d58d568b1716b462b456b8a4e1a0a2b3c5491c9914ee7db85fd0be20bbc145867304c641c473486830c760af423582e104be008c00d844e8a0319cc13182ed1c2113b62f78eb309e6198a139c5ed0bbe09cc83044e189421eb471844c99cba099a261c4c32222272a261c9cb0f9e2464261888520e22732261c4c313020e0e1c18e3689870dd417e84c310062722261c3930aae290c89689c0895712640e9448385120bf41bc86d288ef05bc81644238e3a0b82087c4390e5e45ba032c56b021e019220ec3170c75106e25f87dc802b16c432b801488271b7c7558024881f1294128440d84720032120c5f507c61a1c3358241236e09321fcc65b07f10f86333831f05550f2606b8e5a800b00147ac43b7800a26721d9c0050f21009e0028026873b00147b44333800a1cfa167c005059d0c960029118827f001409f4203800a080a18cc0052055095e0028256862f001453242ad800a0ab2189c00508ed03c600280f0858f00147b342c5800a284a15ec00520f10ade00287be8107001404142b3800a0ada155c005171908660028218854b00147b242a1800a41ea13cc0050f2d099e0028e4684c7001482a4251800a3b12112c005202d08760028f488403001480c41ff800a3dba0f8c0051e9507b6002877283d3001430b41d3800a194a0e7c60b0c6906fe0998131003201a405c41bd803a008c22586c482fb111c23d4165a142002a0a4c0cd09721e0a09eca252135035600280d515b904e61ca8de280cb15ac03286cb149e30fa094c27914b1043e0e586ca81ff03fc08781d70396077c5e3410f81fe06f465281d317cd03fe07f810f0252326a087c1bf03922f3207fc1bd1a0d03a6002840e8193163424040b382ba073a03fc4ab1c91004e29f801280cb06fc2d7404f8b160c5a023c55b1c8100e6155863e805f19d44c8402d8c1241ca00ac65f0eb1004e32a84c8801b19542614007805a001a002c013002a0034302867900ca060c7298a81008e00e40328005022e3f342db80150f8e004c3028679164628fc56c82a50f6d0016009800d00ca060c729801500b200bc002805f091e118c3028679008a013c024804304c616d43878aa1151a296c35485ea80cb183400a80050026016402f802f001a011c247848300722952023c02f001a00e400986050cf20054021804500be16dc0cb81850d6e394c49685b509ba2c8c5508a8d14b629c40e686d906220c643e38ad8800b00e400986050cf20054006806500fe060c7298047095a2a0400a804903d2004c02180051682296c5a38a3f07921a8a023c0131ca600bc00a80490086011402f800d000a24b42da804680ff004c017801500b2017c006864d0d6e06cc49681ed22d901960098005005e00540248043008a017c0068197030a1adc7298a99125a011e5508b41151a296c5a384dd039a1ab201cc02f0006004c00a805f00720032009c0150c1e004c02386bd0cc9011e009802f0cc2299c0068911005e0054023860d0c1e40947f6848280271814009867b002600bc307864f001a06241b7807f002a066c032833114fe0c4c3e4406581d200be00a800d000a0f5c3268605229a00bc33c8681009201143f083b3029100be00a8663005e18cc3078b0c805f183c00681890342181433d864d000a0f5c8a680150cce011c306863b1222153c7f6853a802b003400a802f02b20fdc059800d00ca00bc0ac86050cf605f433240b3801a0054070860502ae028c05984350dfe18da059c00d02ae005407080a30cc5005600a800d230a1394059407f801a066c0cf80c90b7a183c30282c70b6e193c198825300fe19ec3ee40c98c1e1814163864f0b6e19843f2867b01920cd43ee825080ff193c1988fcd000a0f5c5798a69159a28cc58f82b316110196006802f02b2000c03284350a2a004c0cc86b680cb02cc0178003001a10e4009803983321adc496402f8cc6003400a896f0ccd00563339185001a037c0ab846e80270684006c02f002a003432786050cf61994319803900260cc4032811707660c92032c00d005e193c00983310072010c02286050cf601fc30684cf031e295c2a781ff1c621e8a009c015005e1994319803900fe004c0328e87099e043a032c0151e6600bc332863300fe00e4021840d001a0c4c3e187c1002a00bc3328633090e2adc1e08b108073005401786650c6601fc21c800d0c0a19ec07f80390272055404687b500c904e6302867b0d6e059207fc64f06620cbc0aa8e7c8073005401786650c660034302867b00fe16f42dd80390a2605540a7854f027a1ed43be86d7013201963ee9183155900e600a802f0cca01fc21c828c805f0054006807f000a00bc302815b0cc20a0433d82011fc6087407f843501c646cc1fb87a507c22b6c01c80650b72013c11281390d1e1c540f8811704c74514231800514ae13741d98629168108962d28a8c843b0804006860500fe19ec00a84cf031e03fc21a80e308662b2c8a24201802a00340f885e700fe19847db41f1802a01fc0ad8e96802b181400a8636827b16f42dd854f0efa06aa00ac07f0cc23ee2006c015001a01fc0aa813d0c6619945298e9683d30014209841b1679003600686b7002a01fc00186050cf2295c0f8866502b6) (ReplayFast.packedGroup 6 0x21f48818e37032a01dc2be88710a8e1fbc4394077a0e221f4310886509ba1a0c2a8856d0e4e21dc33684971ca210a43a1887300ee215c357834d19911abe14683f30c7a1994356c48d07450fce2ff848d015e0fcc70a84228d031a04038846e8d57264c4d789b505b2267a276c4ed09322f7c28582090bde13fc04990050c8f045c32345f789322f7c3f5850b0956082427f84091c420c8480244c58c420b5415e863a879725344a5872d129d06ce24d85490ce606cc6f482910a8e17dc0c684c50b0106ce0f686830ad2454c2a481af0ce6264c4d48e690d5a1d9433286ab069a0c7c190828d03661ae41e546ad8bc617c43bd87ec8d571994331815b1d2e1dbc8a2863c8797152408b849b0fea199431e833320ea0e8a00ec01d003202641e5451f9df2147c21f85008d5310a42c880428d47052c732469da01e3dda349c9831356398c4c6468782de138230bc37d0b4514064e389c50a02245c3418e690b3638e430b838f138625fc46388d08a0344444e244f38bba17c4031866509e601bc6fb834d0f490e2e4fa838993ee14044cc907111320e4c343838b11c20e2449588c70b3627ca1c5c38b0d0f38dc4fa464d8e3a19ec73b45019c7227da13ac6831cd2166c3108e370fa2226c00186630bc617ec888885b10ce09d4007863b0a02212a008c0110c9908fe008823e84eb004413a45af802216ba270c01109c1104e0088412881f004420741bd802206f2273c01109cd1a0600887568cf700444b7442d802210b233cc0110ebd197600886ae80ff004403f436580220d92237c01108dd0e8e00883a28103004404042578022095a146c01105190236008808c8ca7004440b464f802228da017c011005d18fe00888928c1f00443d044e5802213921fec01107f90fde00883f681470044051432d80220cb22ffc0110f61173e00887ac8b6f00443d445a380221e722cdc0110b9d164e0088798849700441254279802209e22c5c0110f251596008878e894b00443c5448180221e1a235c0110f090b2e00882ca888f00443be43e980221a721e5c0110ed90a76008872484b3004438f420d802212920ecc0110e31071600886fe828f004437e412580221b7a03ac0110db5017e00886c4804b0044012405d802201d202dc05b1b7616a46db405b8b2636ca02cc0590b56168a02cc58b190d01260ec8c46808b07145ee4017a206065471b4011802e011402485050b22167402d8011225a145c02c868308d6017c2bc86730cc600141438497225a38e402e405f853a209a02cc683053a051a022c0170022016402f8045024a44b42479153150104960248016808b005c022912d108a016e896801100b2017c2479153105d011600b8045009344b442240458022016402f8045087e123c1f78579225a209c3d1864f0ea9011689687fe80871864307401780220164024804300be011400b848f0eb6440c2b285ff0d06154440e8839105e10a43ff4017802e017c1f44045802e017c1f48045104221142a58833100e1d6c3108def107a44343dd86192336004a022c05b008901763d187f30efe1f5a02dc01100b6016402f848f1c6e0fbc1c48a570c7d01160248043008a17fc2a740458022016402f848e802300440928e690c42016c02c8043008a017402f8e370cf206840ca820d00161e9a092ce691089004612c8845024a118c0084259824a118c3b38259002220e212cc12508c6004412c8e390fe5096623180110fae01242ee88410c5616c425f87b714ba1c0c85e87fe8023188431d86070022005c881854b089e0c5a092c1250ece20244068621221a0e0c6f787e70f861f7c3d585e3020d049624080430092166c09280c90bc617d412c847d088e0f2c42280430092096423e8447024a016c2b985790faa1ffc2db882e8c9f1d0c39b86430fad16de02288270f46394410d87430e6e1f5c321811f0b450f2e02d805f225a44342db85730a2a0f2a240c0490086154424085510d06203a14ec4990539185e33886168413082407445f3836217cc0da4145a17205140e281b9195519363c381d2847f006c3c383a3047d106e32c86dc8137106c3ee862306e6193478082ef0136445c31b464d8fba19d4223826288ef055c1a741af8a9215c423b416582ca06ba323c4cf022a18fe3b186668c530afc7aa866289df187c277453b8c4614ea30bc623097e3edc13182ef095e0bb421b8e108c1f125421f8ea886bb057c4bd8e6b06b90cee2a6833a8c1b39ac4bd433b8cf218942858671067618160748bde836706bc0d985f981b2088a2f7ced30fd20cee24c833a87c3000c1f045ed800637da263c4c703a505360a6903c8bd7000c03745e7885e40ca2dece5d04c6034222acced16d6115467845bb80e239922dcc30d02e23a6a2dbc807104220cc25a883c8b5f05e456a43cb9d2e199a13ac5af0d06154487785cf04ea0fbc1cd82d110f221c442b887310ee12c42d882fb0d5619743f6427587de19cc16883cb04e916d62a7841884eb09d42d7c53d220616ba1e5cbdf0fd63a8424c80e90ede446c27f83cb200909d6341856907de09d444e889510c2229c32c90e505de12c424a85b484eb0d4434185690aa20fbc33986670cc60a04074834f0bc618bc33d838b0b9e09d42048837092216e42db8849020e22422dcc85b10be217413d88588b6f16dc6e887490b6a))) (q (q (ReplayFast.packedGroup 6 0xa247be87030e021f448818a0d0a9a273c1c5861d1422106c3418a010ae643844f141d59bde1ff20b2c4bf01a104e617f8395092e15840af85230d9a04e20b0c1171db6085c26d40b3a18a0592024c0b302c201245ea41d183a207545e142b5863e074a0c5c18d03150a766e585a71b9108063fe804311ed03be0778200801b124c00642598caa0c0a11fc9750c4208fc4b38def0ffa25dc8778769225a39a4886896d10d2257c48384830736253a11fc9750fa225cc32d85b322061884896910d0a960e0c4af890712da25544a7865905fa3a92112c511145d04de3418e690a1634d42bb831b0c8e17ba015c1370055044e01381130c7a089433083b4844b0c1401381130e3a0dbc43d837f0cee074c1128117008e3a341ed4225804e044c182871d06de05e41bf85b48227089408b83051d8638740b68225022605e40c7837f004e210c54c857f045337242d68d248227044c114850d051908961828e8d060a0894761422985e61a02112c305066a05d411282b503690896182837f0cee0f6c0e9418b831e0202013c027018b0d340898ed0804f009c0628027060a19dc0c581d904b20aac0e984a30cee05d433180050bfe1234227418b804e062c071846e8317062c3418e37004e0c1433b82251eee3b0c04081790a9e085c0e94225844a062c3418e37004e0c1433c822921320cd41f183650c2608fc0409149022e38043058a99047a1ff433d83f1185508a6112832b045217fc73b91488453038406e816d035508960c58683004e3b4411280e10452020211fc1170a9d08a60c78ef2844b009c2ff866a83170c1433b822500ba122c0c54225860a19dc246818b811e0a740e9408f8af6023c7344027860a009c198833502b6139c13e80090cc239dc01ec47905c1009e71b8155007a10d41828677022e3b841fb90eb052a437c7bc8e99031605d40c78163044a009c207823f01ae123417083fb153208a45d18c07103208f404a403d886a0c140b6845b007a037411081aa88b7055408b85650a2900f61d18330805700f4015895a83af17fc31e4105820a07740ef81d71765110e5e981db188910260ab87c487b714ac10b854e87b3131c74343cf8ce607a202dc05b1a06340468343cb80862762164c62305910ebe2d885b313a90eb6046912085670eb41d7422b9bea20b2063c3e310f608ac159908c8183031c0608b7e818f2fb40638b56878b129c1ea40a381ba028a0dcc1b90b4e2f8a1cbc66f0e99027633a809c86bb0e5c1ae42578c96095a00ec385003906ce33b81b2874b16e434243898582170a1bcc67705490d6e40a85f50cc90d0e1a185a50b4233e21a1ccfd0b5a368a19ec5110a26017219dca1d0086285a18dc5730ce618143c442e9835a0ca40d842a9843a0602137c1cd15ad08fe2168503056e128c11f820c84b717348ae422781ea07e474e4209886a24b20f2c0dd00b9058e21a851482c31804082c10503aa07445de4105979a076c61f410384a20e8204bc4a900490146177828b2211010e081804300a2025c32b85430605040e2df807a812f37bc4ee407b841227fa028c0510086195c2df85b10cda0ba415384950676201440088db1316186c11c82fd06f20a240f281631a5a3c14154826f020601ec04b81050d3e0c742ec86e10de61bbc0b08e091bea1a642e58f7d07b61a3434a834304b5058e1bc82fd0472178c32b86e70de21bec18d410385120de417e82390c36125432b86970d1e1a7c36a838902060e9415486e70dca1c4c37884f11bea0c6c1ad8f7d02c60cf412d85cb044e0f6c344425b8baa096a1d2c07b012d0e26144837905fa08e430d86570bb21ba40b1809683cb17944ed87d113b901ee1bc807b0886079219dc5bf05d20a9c021865700260cea180c0030cc50ba61748300802708e430c80128677150447483038d521654214430187062772174c2e9070627fa174c2e9070623fa174c619008608e4009405180a227fc02885bf04130e0c6f782a680a3014402189dd1bde0e0c46d81071315014624a80430cae10fc2a184b50212163c02840439262082449085bf1146150c3968595008508262c8893108522482053c28905fa0f7c05386a50b8a1d4c1d290f883cb125414482fd0bb20d6c38187051c121a446ee84bb0a4106ce24f830d03a502960148988813b1284883801080ef17c43018422808f13541e784da805300a43418e690ce601dc2cd89a921de0fbc02386aa80ef00a473490710ce626842cd91031c6e1884262819500ee21d41928e67134a265c6f3809c80ef39a43418e3706e618843e8859b071e1544838867321de0fbc00183410676198c1a382092222379c2f185fb08121dbc27f848f092218ec1748077078a1c343a08e2f0d260e2a03bc5ad0b56086c2428dbe808f13b42fb40298b3601dc34185510366118c2b680470052252c896895080531a0c2a880471cd20f2c01489af225a0e22014c6190b62047c32f838f0cda10fc24b8e510a821d143a187490e421cdc2748b010da2190c27583030602169c2d580410052117422d81e507b201e434580a48797266c89689b4808f12b428383cb008e1cd43a0872b0e6637544d541b380ee1a0c2a881b30a8a141c26e898f129e086c2438f0b008d13766ea87ef0e52252438d80468367137434190710afa06cc401899e80ef1374838868310f2) (ReplayFast.packedGroup 6 0x19aa296c6670cf6198a16dc48b0d5902c616d82dd016208cc04b4329864e4492174c16f05d1025e33a8097002104f600d801f027903be33a90dd01de0ca415a852f035901561ef805487b714b42e7401380260f6a19dc0130675029600980a48137004c04d45e580261d722ecc013160917560098a7c8aab004c2aa45cd80261f721c3c013070d172e009918e8477004c11d40ed802603b22e1c013227516fe0098a988b73004c78f45b5802633322c8c0131a7d163e0098d0e8aef004c5704561802628722adc0131035154e00989788a9f004c4a8454d802625c22a5c01312d1151e00988a08a87004c44a45218026249228dc01310d5140e00989a889e3004c45344ed8026280a275c01313fd13a6009889c89bb004c4ae44c7802625f2262c01310f912d600988ae8953004c50544a7802626f2251c013143d127e00989ea890b004c4ee4483802623fa23fc01313c90e36009838c88cf004c4a244418026218221fc013127910ee009854e8853004c445440d802627421fbc01312b10f2e009891e875f004c4c44393802623621c1c01311e90dfe00988ec86df004c4294365802623f21a0c013141d0cd600988aa8657004c4eb4303802626d2180c01314310ace0098962854f004c4fc4291802627c213dc013125d09d600988e6828f004c4ef40e78ede46dc247407f828e456c03f8371089611341868024800f039c003424d83ee37fa120c0d7001211ba0d8c48b08fd028e7808fb7014612fa07ec2010a7e004c7b68377135d03be0d881b501fa03ba115c013117d0806009846683ab17fc146863682930a340b9410794ea018203dc19b030614e2021c0131162047c4be40338026285a00bc8b1002700cc02183ef1342004c6f788030ce218843418e69026e440c1c18e37002e166c3b491110682154429e80e900061ff487a84c50cc6178c03d810711a6233c460884708821cc2083c0131bde200c083838b118610fc42541078066004c6f7880304f60f7c3c1884c80f737bc40188b3116a12d445b4043802637bc021880311d600cc3108e6711be166c3fe827b098500ce0098def006612b44019111049a0802019cdef225a23a2009c013006601ec14883110905029e1c98557140901ee0098033225a093403d4033a25a004c02183830066265c2cd8e69222227bc1c788c7125100ce0098383006600a4280403390060e2c1bb82890a0239a43b4838f04ea18346ec40138026010c1c18803095a1884886824d21ea38dc4d08033014e21744998769127d029e1b9814903aa029c08384c30bc60c020eac803065628420a4cdef1006260c4d189ab07be000c11c83031a8216ac6654033900612b4310910d1bde093487a89a11c6e086c0ea8149047200cc4c183df0606332a019c3730726029c019800309850526256880322061884886824d03aa086c0db8def21ea38dc0d481a7002e2684338891b12660f7c00183410606343407489370b4e052467082cf1a15076618281d92291004e888822b0086004c256824104f60e0c126893506de1da4849885e8483093421d401384561254336865900260dfc1c187d1049a08fc4db8a1b14ba3c54380422b84820e0c1158495054e444448442a78086130c1f78377051244443b4891515622162120c22b22222482115c3830622010c26184ad1bde0a9c1158e37000609041e5422b85fa0dec734838f1efa08ac1bf42a78086130c153837f13150a9e71b80030cc6178c007894680870a9c3368497075e0d9402183831cd20e3c19a82b3118e00a44a3433587061f4415383af06ca44b432b8def066a140447283f711850cd61d780431cd20e3c881853d07061f441538365092e154c6f7842911ae230432d82fd09e20cd2021c36506220a9c896804286cb0c441b2840d049a2762206c31106fe37bc2064365862237bc1b2840d849a1ff21fbc2fd07ed0d961bf82a71ca21d24730836512ee0e0c24f42b38b620aca1d7c48522220a9c25684971bde1f441c1824d0876103445983af1212247432a8237120110ee0218942881b141c2a98e510e5a1d243fe8941121e398421d840d124615e442f449f94ba26da242d12d054e14048888e510e9239841c18def116a242c52e8902881b0ddc2064483a22224c2206c2891cad0a9e153848510061f441c19111225a24ec49c891b121a0e2c32d866f0a0e124c482916a854f0a9c2428def10061f441c191031cd244b429e838f071610344c188d3118e273a206c4930a0e103433782fd0906124c2838def10061ff4479865b22d50a9e2428803222224fc40189d3100637bc47b837b062228441c1912d1362029c15344858c4a4434126440d870637bc40188c5081a26aa159c65f0cae19120b5c2b302d510fe21f87308907231c1bf4391872221b41c9895288bb20ac8688d0685d70efc55382ea88b7053c1634397892619541cb444f81a61afa142cbdf0fd60a14350441b8ab63bb209cc21b02710fde2d9917c87e305bc821437f86560e0c1b7c59b00522612195c289220614f43418e690b3615441c788130a9a152c382869120e20d44188832b0a3e057c444873311350d96188824d9bde440c71b85f50eb61534120800300de10c412641218ae2048219ac51b0e02204a195c8a503ab075449c431b95262e3c6c443039f3a3e0c33241d583aa26ac1c982fd0cde)) (q (ReplayFast.packedGroup 6 0x79c01f80410339069e00081e7007e0104238819d9aa60b4c16e82270755033e0678ddf0002089c06780012216067401f804107560b4c6a98cdb08e213dc0d38d54819f000405b80ce833b0004102819d019d069e2d48d56833b000401f80411bbe45a40f382dd1aae336c6a984710b523552067ce430c92269a044c2b70ccd014e1df8454809b05b402983991d9a26cc0ce81db009a06840d38e6903e901361cc816d214a076c0ce865122b626cc76682950cee013404780030eea07dc3318063236e033c6fc83b705bd01361cc816d214a39a40ed819d1dea19dc4d986511d9a456c02688c901120e1c10340898c260a14044420783d6351a0fbc2070bba109417341f5887607d43b088e283eb1dd43f58789107e3ed20f5c561090608e423341e58796150421f41db936605b41cc915b052a014c33b82791c5218bc178880a833b05b41cc915b00a616bc85286510ade38f47668ef513660134044c5610906119c242849f0f7a13aa026c399052a1e7c139861f0e8e0134133825701120b9a06ac31301a9065e31a842f20e5013e027822882fb210c0be80c28233065c0f240e187ba07d2061c829104903060ac80c10186038421a84e70d86193416f40c38cc2030c28681c50c79030e0ac80c10cc218f406f846b0186067431184311bda0a043d285dd0a2204642da84a90ac2129c27584830926195411b84c68363033c0e9419d9de23a5a061c6610c7a037c7df846a80fb368c6cf8caf18ee2fdc061807c823339a4060c1db02b20dbc1269021044607ac08c819d018231e42ca8c75086a082402e83a31e061a0c2778f6104fa281c1b688a90472317a0cec15906de4084126883b038a1b0c3268352818304640ac836f044607ac126866103b619fc0258375033a10d427383350412017436184ef081212b47818f610bbe03046b28bf9185a32c47a386b3202503063098a0706da22a423182390f02308c6538be90182288a0cec3750cc218f41b7824d08d610ac16884110cfe1cbc0d881590446012c08c81db1d2e0c440ce8bf91b4a36b46168d5101860994015419d8c26418c0cf859517ea2e546ce896b185104660ac836f0006198408c84350d86177c0fb848e82330dbc1268683034206740018159044607ac81086610cfe18f4397846b0362418c218851102310f76284845908a62d820fbc67f02b20f741fc81f71e563ddc31e43f98b26034e07080d287bb012c33f806b050217ac126863703420f4c81d41db83b605641b7822313660dd41d18435097e172a1bac36f049a05647a9822286df037c07086610c79076e3b781591d2e05641b9836f0b9a1f140ed436f82b2088c1b98ecc86a70b7c33f82e0866b1a04332843507450bf61e58375075d02f605f908501790be611583770a9d034e06f80d309f10a4e30a82e08427358c1df8d808317060c0c54035806a13c410985471c72131428d84291ca21d2429d8e6114ba0dba109c6830ae6150c71c84c5006a13c42cd83350426110428d82ff026e19b427484f3092a439432a8ed90969084e34185730a8600d4278813709d243943a186f11c7213141ba82fd0b360cd401a851b06920d4c29d836e806b38e401a41c185260a5c04b4035806a43bc2a34035806a10a487885430382018c25a403587ba454c2a190ef0a8e15642148487087a152424d859b03da144c288833505f2186401a836f075a178c2f883f9096900d6734838f0a8613143378673051200d438190cd042612d21eec42921de13a42a3859b21e20cd43f7854283833ad43bd41bb93fa06ec0e041c3991e36f40e18d248453137c11443978fe206f421d436d91de15e40f9431d823e08aa18dc54909c50bde21d85f285eb0bdc74142b199e61e6c62c4285850a130212dc179087504b631e825b0c7502e609680b883a30ac40e8844285c716c41cb42c984721c4c37885c91bba0d4c18e8271083e26b2091c4950aae048a160c60d0eed09be1be811284bb0e6433b80e884a70e441d08cf6842717742858511145640c408b805683e71a0c309404b8096038406981f30442060c26780d909a2037c035863d0cc2084c13583bf0635084e31e85f10492121434189bb08fa4554011825f0845010e02184a883eb32243608c8083e737dc025419788ae11646cc404b9e7e41c402541738c262932025c173125a10e40cd87d9032e08240c181990096073c1b684850aaa0f740bfc5d9094d05ce28881510222060c79f804b02e6084c1468acf03ad05ce0a8804b0a223cfc0fa83fd0bfe39dc171406f8b46026a025c1990fb23cfc0fb81f30336065c0b984e504a6012c08b820900de164c0f581f303ee408408c872f20c501f6232807c823316fc3098cc11746323c6038a4d04dd012e0b982f11e7e05cc12981f703e6012c0a8819b0b260cf41cc81190b9a007c25285bf02fd012e2728151032e1f6404682f504ba0b243ad85110095097621a81ce84a73cfc0fb868282e73cfc0fb86831e7e066c12e819703d607cc0fb90210582164c037811704a60e640b942538bfa44820b9c7d90eb6118c0db85cd018210dc50388ef115208e40b982531a72317c6538be90a3201f221bcb991b56366c3648bf88583054481281d684bb07ac0fb90631e06182412e892c83cb114c5c941db8582428c7b09121086e0792022c1db008917be0eb85ff1d2e) (ReplayFast.packedGroup 6 0x4840d6801b0a7a04b402984c3043602fc13491671a12115401583bf183d014e029805b0436459c08f83f680b7124c084823f0ffa047c10d805a80a702fc4f085010436022c02980ce80a3005c04d838d01ea06aa017c00721de39a46fb839b220a3cfc3418673059a00bc31785ff076e0b140aa844d0a4e01ca017c00721de1a0c2cd90f1220a37dc79f801721ce4514734806f073612fc23482d500a20afc28286730cca10cc8db80f1066600bc3c180cd0376080425984bd0d0615442cd82f9014a16d439d85b880df17c425882d10c7901468af85251479001e2cd8006801717042d285c10b3a03a45f181cd1941001e341800b00a201fc29880070ce6098a003c007001601442a4807f02ee02ec0da907f00de0d0a05dc0070016014403f8179071902ce059838d0f1902ce156813f0369022e62a8a63063901fe2a4849b20861824226844b00e613d426c4073835a0ae486040518d0615c42b4800b093615242c0903f15a63de426c805100af061c0c04051a08618242258f7b0b7613d2012c017036a3cd4557400b80160094223800702f2126c3398056804b001c005805102f204540888673004a07b4118830f00e60edc405402580160634003806f0a9200940d7915307920d0a028c5310d05002e0d78017022215248a98025000e19cc8218f030ca618242b490a100de002c04581bb034607b41af822d00a20e32005c01700fe02cc005838d01aa176a045c60901aa0412012c151030606bc8218e651eee0922003c49b0b9e410c08b8007093613642948682800f126c2e790430936173c33981d30126022c1838311095a001c0f48623004a0edc002915d0d0639a43b581171ee2198419b8187032204ec05e85fd0bba097c4f080bb021a16b4067c261183e033c671410d93c204ec13685ad077e308467780cf882a291a05dc0bb07860efc67840bb99ca0f046ae408b8ad23ce42669064804b05dc24d8e690d0614a433981d306120c1c01283e5022e1ae433283a306660bcc0ed81b4800f19cc24d81d306120c1c305808b004a0f9400390f120e5001e04982270116182c24d867303a60c1c3018309004a0f1c2e78251062212b48828263002e033c8ae81171ee207f43308337030e06442fe8e69067a144c20e83170176090409d80071476043435a86ed04520f0c555422984d20bac66e40078782459c38383bf0e46335460f8cc500f20cfc00342278bc20b5c73440498092005a111c5ff0cc90126032844f0091087657b902308f50856049847a839337fc33340f780ca03dc1b841c787420192082ce5d049101160e38045177a07246284049820a0122104c017108615fc0fcc1f90b1107c631184c9097d060631e8607043a17c42fe887b0cc2092438e82471e7e24b402582cb03120f4c17a847d06b609fc0c08683079e15f40bc81ed1f5e14720c0c58301860abc11e85d51af6364c1d88daa8227160c72d808705ba12fc6fb8ec90302044c1b3825503e208cc31f4181810e159c0c04207871e00fa0eec1b70186160c0ee81f989fa0d520eec1b70b06030c2c4416982de10ea02fc1dd09ad004e02f80170732017c00b85790dc607e4319867b0fa6004c894860708f2098c7a7819108c1004e02f80170af207e433d87d3091a122c19686330dc614d416d838d0c0e05a40da830f0026074a0fcc05f002e198c0fac48d0916056c27386c31cee44ba02fc2db036e18e434186070742017c0308a8903ea096c0fbc555103107d603081ed03a6004c1c3881883df2e842d58b7280bf06dc34183a105ba181c1679037052a11b418c8f9d0e7202d42de81cb08e218e40f7805f03be06cc331863f07da207c0d641ef8c0e16f40e586391d922a2433181d3043a004c1ec81b483cf0d8c01341df887616fc53540758e7201d2032c0650422005a0eec2170875076e31e91210a69072e31682bc838f01140e581df176900d631182ef0765005e01a801680df0dcc2a4806e834f0304331417f82663b842134149872a106a022c1dd008901ce0398148818b0df4062403b88960f12000c001007500be294802e829b1fac5ef84ab084e0c847da40f59e6a06ea075cd97032a061c001849c81d331642ce8c56819f14cc0c040b7860a0cba02dc0eb189500fe01f8e69002e01061ca84c6807f39a4026817e8033169c2284001808200fc000805b1d3a3e3c0a680e9003e0064207867305ba0e44596405b807e0b4c16e83a8808300fc1698001040a07bc0b5403f807e0004020820503de085466d4041807e016c66d80411aa60004067858c80b7016c00081a72201016e01f804100b6354c23880b7007e16b46aa40cf89ee1bd205bc03f00b603d466d405b85ba02dc067804100b636c40e390470721071e02080011f1e3c6c6c583a71a2d016e000805b1f1e385437a866a80b711d42388001080a13dc02d801f1ffe3eac335405b88e2000427b9047019e3b3c1c8805a819f033c00080b7016a0a540e382dd22b60dc418680f7004a100c50441c7852a02d405b80cf000200fc0208d5308e2071c8ad8371061a104c07b41c7807e0b546a480f519b6000401f825d077a35320d3c0191d9d03d635d8000819f033c0008a9703ce03d416a83ff033b0d8c0e340f5834e00040fc80cf01ea079c54b819d1ec6076c0ca808483b7021c07a81f906d6104c721419d8002)))) (q (q (ReplayFast.packedGroup 6 0x135a009c05f00ae004c71c857f010a02d405ccee10316019205ac67709aa02d413780b8816b03dc0ba80b4817318540638214816b02bc07b8171024a189c23d40af85320c2c772408580ae004c71c857f00eb085c042405f802638e42bf807500bd022e26d81a3149901d605782f30815017e01e8057002638e42bf805f07ce19a42f885f50bf63e0c2ff8445043a045405a82dd00ea135a02fc0131c7215fc02b826f0ece018c2f791b7043a045402f84da802738e400b80570afe022c05c86330cd63e3c009802a8173022c421857f002e02e405d80610026067205dc677064902e62bf8017041202c672180fe8117015c264862d0cc5015e02b808b1cd2013405c85130a2215fc42180b1051a05aa05cc04d14da013404580b91e1a005c734857f1086096c2df81c28173013404586f51cd215fc032408b809a022a058cf791cca40fc205408b8152015c058848d0916022c00b803d017602e428a85bf02aa053c53583630e2102e602b80b10d06210c245808b017102ee02b80b10d06210c245808b087602e628986f5051a004c05640b180ae00f43b380a90d06043c00a8843016202ec526843b0a26006c05c40bb81a2112427c40b18126177410e408b811602a671c857e8117015c0698f3e80af00f402680170152144c37a808f03e6015c05880bb1cca17e40608f79207e012c31e887b04920f9c2f88f831eaa0a6c0d9808b03a206842668f510c7d02ee02680a9011e07cc02b80b10dea144400b806105aa40cc31e8661015902c6341867702e20da405882d520ce396c1e482dd020a18f443d806b09623d5408940b186d20d8c37a85110a26005c058826f155e0a3406582e1207a0ec45dc40b9851a18f2058ce651ef2060202bc0a9011e013437a8513002e0124058802b1cca3de402b40b1809a1bd40478683009207cc83383c9040e23c42d68d068153013400b80a91cd216146fb8a6d014e3c340a780b901fd02a602686f5009a29b41378df7011e00f4054817106c63a1c21d87108153077c00b40a780ca396c1044097949a0052012c017004a0d8c083408b802a14f446681e4807b013401e407f887e09ec85b852080fb090c76e401d85e210b200ac07d075e0074242808b005e005c1ca80150986001c20680ed0aae3b5c3828691026e16fc28f407d9c72121200ec485003a38e41d7401d86e60d441bb82fd07260a2c242808b002a130c339862305de098c17a8ebd003a083400881d300420f4403f869a802b1214003840d0116005c0178139075e1a0c2cd8e69065600541e5837d04de031401387d500f9022e838848480ef0e1403b407f8c46428c89083b3222d01f635c871d1d3100f617783810cee098c7a7828f03e200f203bc28b0c460bbc16182451d7a007417a842d00ee097c89882e10742082c10284fa80ef10042f883a30cd101ce233837b090501be055820e80b7091c28a4059804604f2029c675073a0c9c10880b1041d014630f83ea806b45742f4402f805e001c341857d09ba04dc003854d0b3608fc15982d907ed00c6003843b0b7e33f2017ce69000e0fdc2a6800b073600a2005c00b0af20fbc7348683002e0e3c33984c30a960bfc1ae82c100620dfa005c5791cd2005c0af8683071e145c339849700160fdc72887491cc200bc1ac80a7045600c61438034805f0d4429d82f880370fcc2fd828c8017125c2bc801702be1a0c2a88e69071e0bfc29186f90e6a3c1c7bf8642800f39a400386830ae200bc0058531003619cc48883170c5e19aa017c00700161a0c0c38571030615b4028802f06620cdc18380310d3a04b2017c02f01361a0c2b8800b000e01440c385290036084c2ce8d7f077e3582028d18b02ae39a435c834e808b175c40a4031800e002c0c381851e01001e0178683001614c4297856d0ad2001c3398177008a166c018826307190116005800700361a0c2b4852f0a5200bc0bb85310ada19cc2cd803101360d82018c4f3002218a46f383d4805f05e4005c00b0036199a005ce390d0615a42b88f8f002e15b400d80070a2e19cc734859b006213cc34083db0cc6379c31482f304c600ec0e08005001619fc06c842308f20114292802f0332014c02884c30a0e174414f85c280a309ac1dc805080a70804280805180fa046453d402f805e140407082b3023e0a42017c051005e168425d8a8280a3014402984b7190232dc0e68bfe80a731fc5fe81cd196901465d68c0f039a3062017c5d1097230545d881cd1839002e00d86830ad215c42b68e690062198c1ed8673000e166c6f384f30c5200ec0e080050d0200bc00581c102ca0b7405481ab012e12041938232805f0c8401781d280633e3c073876f097e37fc2f7815300a1002e73486830ae2005c2b6801b00a6002c292856b002e016433980310ce618c418b4031922600c41dc80e7056a06ea02cc0590ee2165c0e681b880a71a0c2b685710ad2006c0988053201e1062029c6830ad215c409881330036007c73487e30ada15ac3358e690ce6403c03b862f0839011633984f30362199a017c525083100ae02281f88037001c87790f1220a37dc3399145005e18f400d915f1cb6074c211822f00ed006e00390ef1bee43c48a2802f0c7a178c0eb8155026a091c2198683220a39a40378469097e0e6c15f859b21ce005c79f850500a20c4409484231e6a) (q (ReplayFast.packedGroup 6 0x1c2c583a08057010400880170002161c025804f005601243078e6d032a063c72d863d0e3a21ec418806b05ea198440a809a809f001c000804b0a92010400b805d009e018202ec0010096152400885870082005c16a863d0cc2014c12d8145077e0aea029c0070741012e0038041000210ec74080050742005c303802b0092021c15440418c0e01040a582a4808300442c3860703fd00460088041086a3de40018fc100963b8480581aa8097010421a903300020044001850b1ef2005c030802b155e001c21d825b0942040c04d40418022010400dc83b0035010680786070549006e0318b2e80231a7400380410002403c00d8011002e012c03081dd009f096c1d0404b81ae11ba020c0070036005c00085490d3a00141d0802b0792012200dd00f026100467bc84352066006c0009151000e3de42a4805c8003001c00080170082012c1fa804f086a40cc02980c300361bd4065801118a619848938e4d00bb00141d04011800e000400b804b009e0fd421a903300a61bd402080cb0186004462940538096013c00083f5086a40cc00b850b0006014c7708fc10369014e00381f68097000402586391ef2199a025c00700a600048c580410c7a092443d8dcf07f6012c28582cb1bce025a029c0070002030c02080530d3a0156025800700ae03041d083a880a7001c00080c300821a7431e82490bf63934496804b853a16842ce8dc68087037c3518ad3084101060038001002e01042ae849e808300040298007094a007c00b821b098e010402a81330096010c254812b0b3a2b4c6464055800e4274079809d02f2026c1d080ea80a7000400b8053050a16fc10d8d2512222b4c3334053800e0e1c000804b800e005c10d8d2500861a8c64740018002013c00ec21f044217fc02e4001800200742fd8764803b001c0008f57091e088407183f50a1607cc1c38d25078635ea000c1b70c0e014c2df8001201e3a247e0848f0442038c06b83f50bda06d417b801d076a198419480a307da0f8c2cc817a803b2e8c6bd8c07144e36aa000c04f043e08840eb85ff000219ac0e28681236d0006027821f044217fc0eb8053003a001c02780c10b7e00540f98515009637246e68d9309d6104421584311442143c24482710282000402a8dc280bb069c332405382de3e0429b860900a63efc02782490e5e0a0c2db4053a2a214b41fa403b87be005201bc50b1ee100c63b7863d03ea4512017c3a3044500a63118c5d0e4e17fc1d6400b86fa00a41f44007800e04dc0054007807641c40178e39000e005c2cd8e69006202941c782ff00a60e2c1a0838308fe00dc3818721228e0052029c0a505fe1a0c2a8859b000e16440af805301fa17341008ef909e612540918743051201f41b2405382be0bfc734838f0d061544018859b000e0d5c38187010e0a1a4436789b904ea0a9c0a3855b0436186c144856303c2078c558874b023a027c320823b059213cc03f403b800e14ea018c6830ae6002a014c26f0d72159200dc01700563c3407f40118cc2056c0b1863d1d2e1984029815b02c61cf43ad8df7086618f400584eb08760a043d2803b00ba00c430380c1002200a400d40118a5605dc008405d8c7a056c14087a50c0e06940d4908b00ba019c04c864f1d2d019e00a815b05021e942ee803100cb002c02dc0650945014e0ad805b09ce19843978053002a181c39e800b00ce10cc215803100d201c40be8a4c80e301a406080ef043202ca034c0c105d205bc10c81ac80cf1cf427386610e5e014c0ad85150016139c00a842b1ce215ec0b940538062014a02ec72f039e0c6406880c88063056c060803080a7139c060866101b60a040ad805d08621e942828fb7009e002c3ad85dd01b61cbc0688a5f08fa15ec29c849109d6005402980650fda19bc2f2855307760c02032c49f0b6618ac03380650ffa1fbc1bf4067847e1fbc2a540658e9e140c3f7830280a7151400a403184de3a5a014c34f073a0ad418f852500a6071a00dc4330016181c060866103560864078826f0a4a0e746f881c6801739a40188683000e0e7c2be800b0d02198c034801a8017001c71c86830afa0054014800b0b36019427980070716005c2da802f068215d427640658a26144435740318d06001c33980650af2005c71c853b071a1734033807100ea086c01840758a261444146801b101618f473b866504ee11cc17040718182056400d866480cf019c8c584770ccd019e00b8d5908e60c9433181bb0c5a0a82032c683000e0e7c2be405f8be212c403382770cc9014601e8005060a0df435c91588033006418a4025834245d2009c057039200160548017043600143418843087616fc69240058026023c02b805f004a18442ee8051052a005c33b806500c205d41e6858703ce0014073866a80a305fc1bc80211cea01c4028826680cb015c009808f004a179c2c3402580be004c047868300ae157c01284d70c8e134a012c683002e19dc10b808106e60d8c032802500c2132c03a81cb0cc501d6045801480cb3e3c333405f8026023c341801700ae19dc032865d00ea0f2402f4065811e1a0c04286110bba005c058802b00ca029c14a8e6d00d60b7c12f818b015e1352058c017037e02c203ac01300ae023c341807480bf0c940ee401380ae38e42bf805f00260216042865d042e062c26d40858172) (ReplayFast.packedGroup 5 0x13c020802305f6006c019800f00e60d242f185c50fd600ec021401b80e6006a006c0150a0e003200dc04f0046195c020808700563cb437786f71bea3c3c52e8017009a00c2000c04b00010066668802e802701a429e807100230e14125811709363dc402c87f509b212947bd83f10982144c0148056801301d401840018c0e000400880130012161c00e801b024e3a24146848f003201ac05585f105ca05340fd843b0ef23ce200ec011009a004c004858700220074033816f037a403c010806d00d602ac17980dd00de101c20b812f0bba06ac00f80f921fa097c14940218012004c00e8067000200440b785871eae0e5c3ad8015222e123c7db85d300ca010a00ec0130012161c303801d0c620bbc319803f010607bc0098009004219ac2c38011036e000403c80a10d4e403c0cb80e70d8e020421d81690a2e44fc09780e502ce167c65f403f8012004c00e82d5007e1172003c00700ed01ce00380728113001c18d4087800e07aa042c00704a50206003816080ff001c421407d800e0cea03ac0070bb101c6003855480d3001c1c34067800e184a030c007042d017e00385ca80bb001c2c7405b800e15da02bc0070b05013e00385608097001c2bd4049800e15fa021c00709d5010600384c68067001c2544031800e129a017c007094500b6003849e8057001c2414025800e00ca011c00708cd008660285ab17cd007600080130012161c00c85fb1f8217f4008900f222e02ac00e80070c0e00840b0843b058e44fa010c76f0159007605590370b0e181c7e390230042008c131824f000e07bc0db812f00de065411e80950b962fe200cc6630013001c00980110002181c00c801d0c26015c0128513042e1444266875b001212c42f8805f08b600bc23c8fb7066601bc17981930b960e22004c00700020094266875b0a22085c2898019003a015c30980130022181c15f828d001200ac31e8fb7228a3f04191838d0b9a01ac1518388805717fc0e980ab08b60c3c07d806e8013001c28982170a220a3400484cd099e181c33285ff03a604a4055830706120b8414982970c7d00263038661006218f473b81d3069600245304025803210ec000401d80320004285843a8033004c008860702de3d5c00c810b0a1a000c270802d0b16026c330883101123f040d54019800e00447ab915102de06f481885dd21921d6c00a804d097e016c2754013803a00460038001008200ac0d081890092012c00880df0086004c1d04011800200ac0c480110082012400c918b0c7a1c742f88053004a23ec2114019800e004401580010342066c0c4819f0082012402583fb207e0b5433f80188097))) (q (q (ReplayFast.packedGroup 4 0x60c29f821b0561002e001802500120d1c007804f0056186c0208a5d05fe1c0c38087051c121a4400580430932142c08b870b0102135445c85e307ae14f400a85510b8e19046f2400b804a017432a8018800700241a3800f0056013c02086750016005c86f80530062017c52e87010e0a1b3c00684a10556173c10d80370cce000c0ff80850672462c03d804511f5003600b804100660b8c021808902ba0522005c009068e003c015804f008205bc2708033001600c452e870105c6010c08b8f7109361524112904280170f9c1be80b70c2e010c11a853d00190026007804f005616c402080090066002c0218655092608dc01890df00620134002c37d004e03140028ef300fe39940c4804900a9002e004800f0056002c018830507ce0df41a5867d1e62425c1b5816d02f20142005c0410066297417f80750e021c1455d86911e0e005c005849b0039002e019800b003b009400dce510029002e2e783f08013003c01580410016126428582511db600c4004809314ba0bfc2ee84ff0e0200bc08d8abb00b60d1200cc04121ca12540168edd0031002e02780430caa003c0158041001600c402f866f14ba0bfc380801b07c2000c0128063092a3b74017401b80160024021804f0036014c00a80710d0e0964012401b802a379c6ca400f8056) (ReplayFast.packedGroup 3 0x188c0318fb7097e098c2fd82ed2046075408a84d700c2011a000c003007a00140058549001200340038000801b317434040098a160022005c11700220a1402380098002144c0144005809e010c0018385000a00947db8f01002a178c048845e800b000c01e8607008600c400286510b9e098a002c04f000600ec32a804105fe19bc1c280130b620aac019865f02860404198834d0145000e007802b008200241a38003004a002c0198005006229743828691003500161be8027016e00140b691491ea200e401a400b800600940048347001e01040058031060a0e942b283e706fa076405b8ed12162010c00b8e13031e)) (q (ReplayFast.packedGroup 1 0x1f4311800705de12ba003c6231f6e0a2c25f85fb0406458a002c0030c460054002850b0a22144c019808d005212bc016802f15d21dea002c6070006) (ReplayFast.packedGroup 0 0x166c0008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23733 : (runProg 6 (evenMask 217) (s23733,get4 s23733 0) p23733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h91 h96 h102 h112 h120 h122 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u48 (R u32 Z3274 32) 48) 64)
  have u62 := (R u64 (R u48 (R u32 Z3280 32) 48) 64)
  have good : Claims4 f s23733 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4509 u63 63) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z746,Z5790,Z746,Z746⟩,⟨Z1799,Z7019,Z1799,Z1799⟩,(R u53 Z2735 53)⟩,⟨⟨(R u65 Z206 65),(R Z4991 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z6194,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2028 u119 119),Z7268,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R Z3209 u122 122)⟩,⟨⟨Z440,(R (R Z5315 u91 91) u102 102),Z440,Z440⟩,⟨(R u57 Z1250 57),Z6476,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2240 u123 123),Z7455,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3593⟩,⟨⟨Z651,(R Z5523 u102 102),Z651,Z651⟩,⟨(R u78 Z1534 78),Z6821,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2451 u112 112),Z7693,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4588 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z786 78),Z5954,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u4 Z1836 4),Z7071,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R Z302 u23 23),(R Z5027 u62 62),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1088,Z6278,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z7302,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3376⟩,⟨⟨Z514,(R (R Z5362 u63 63) u102 102),Z514,Z514⟩,⟨Z1317,Z6550,Z1317,Z1317⟩,⟨Z2320,Z7480,Z2320,Z2320⟩,Z3675⟩,⟨⟨(R u78 Z694 78),(R Z5550 u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6875,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u64 (R u48 Z2468 48) 64),Z7754,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,(R Z4114 u62 62)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4704 u62 62),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z894,Z6018,Z894,Z894⟩,⟨(R u53 Z1885 53),Z7180,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z340 4),(R Z5103 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1123,Z6338,Z1123,Z1123⟩,⟨Z2161,Z7392,Z2161,Z2161⟩,Z3427⟩,⟨⟨(R u4 Z560 4),Z5403,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1358,Z6638,Z1358,Z1358⟩,⟨(R u48 Z2350 48),Z7541,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3735⟩,⟨⟨Z710,(R Z5663 u102 102),Z710,Z710⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6911,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2572,Z7805,Z2572,Z2572⟩,(R Z4268 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4950 u62 62),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),Z6110,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1950,Z7212,Z1950,Z1950⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z378 68),Z5149,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u87 Z1178 87) u119 119),Z6412,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2198,Z7426,Z2198,Z2198⟩,Z3501⟩,⟨⟨Z618,(R Z5468 u91 91),Z618,Z618⟩,⟨Z1475,Z6758,Z1475,Z1475⟩,⟨Z2414,Z7647,Z2414,Z2414⟩,Z3794⟩,⟨⟨Z728,(R Z5724 u63 63),Z728,Z728⟩,⟨Z1734,Z6940,Z1734,Z1734⟩,(R (R Z2665 u119 119) u123 123),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4532,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,(R Z5810 u63 63),Z750,Z750⟩,⟨Z1814,Z7037,Z1814,Z1814⟩,(R u117 Z2740 117)⟩,⟨⟨(R u65 Z214 65),(R Z4996 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),Z6213,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u48 Z2045 48),Z7279,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3317⟩,⟨⟨(R Z462 u14 14),(R Z5328 u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),Z6494,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u60 60),Z7461,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3613⟩,⟨⟨(R u78 Z682 78),(R (R Z5530 u62 62) u102 102),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1545 78),Z6826,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2456 48),Z7708,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4058⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4618 u63 63),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z840 65),Z5970,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),Z7131,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u87 Z310 87),(R Z5035 u63 63),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1101,Z6302,Z1101,Z1101⟩,⟨(R u121 Z2128 121),Z7340,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨Z532,Z5373,Z532,Z532⟩,⟨Z1326,Z6570,Z1326,Z1326⟩,⟨Z2325,Z7490,Z2325,Z2325⟩,Z3707⟩,⟨⟨(R u78 Z698 78),(R Z5557 u62 62),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6886,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u48 Z2472 48),Z7760,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4910,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z905,Z6038,Z905,Z905⟩,⟨(R u117 Z1913 117),Z7188,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z347 4),Z5110,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1127,Z6354,Z1127,Z1127⟩,⟨Z2167,Z7402,Z2167,Z2167⟩,Z3445⟩,⟨⟨(R u68 Z574 68),(R Z5420 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1395 32),Z6662,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u78 Z2381 78),Z7575,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3741⟩,⟨⟨Z714,(R Z5672 u102 102),Z714,Z714⟩,⟨(R u1 Z1663 1),Z6920,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,Z7837,Z2582,Z2582⟩,(R Z4308 u62 62)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4960 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),Z6130,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1998,Z7227,Z1998,Z1998⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u1 Z392 1),(R Z5156 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z6426,Z1182,Z1182⟩,⟨Z2212,Z7431,Z2212,Z2212⟩,Z3531⟩,⟨⟨(R u78 Z626 78),(R (R Z5479 u62 62) u91 91),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1487,Z6781,Z1487,Z1487⟩,⟨Z2439,Z7660,Z2439,Z2439⟩,Z3823⟩,⟨⟨Z733,(R Z5742 u63 63),Z733,Z733⟩,⟨(R Z1760 u102 102),Z6949,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2691 u56 56) u60 60),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4556,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z754,(R Z5827 u63 63),Z754,Z754⟩,⟨Z1818,Z7047,Z1818,Z1818⟩,(R u117 Z2749 117)⟩,⟨⟨Z228,Z5006,Z228,Z228⟩,⟨(R u117 Z1059 117),Z6224,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2083,Z7290,Z2083,Z2083⟩,Z3337⟩,⟨⟨(R u78 Z473 78),(R Z5338 u62 62),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1288,Z6510,Z1288,Z1288⟩,⟨(R u124 Z2282 124),Z7468,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3637⟩,⟨⟨(R u78 Z686 78),Z5537,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1554 32),Z6836,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7724,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,(R Z4076 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4646 u63 63),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),Z5986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1859 68),Z7160,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2901 120)⟩,⟨⟨(R u87 Z321 87),(R (R Z5056 u62 62) u63 63),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1107,Z6316,Z1107,Z1107⟩,⟨Z2141,Z7359,Z2141,Z2141⟩,Z3413⟩,⟨⟨(R Z544 u91 91),(R Z5381 u63 63),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1337 u122 122),Z6602,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2336,Z7509,Z2336,Z2336⟩,Z3713⟩,⟨⟨(R u78 Z702 78),(R Z5565 u63 63),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1617 32),Z6897,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7779,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z4158⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4916,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z914,Z6062,Z914,Z914⟩,⟨Z1931,Z7193,Z1931,Z1931⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z361 68),(R Z5128 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1160 87),Z6370,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2177,Z7406,Z2177,Z2177⟩,Z3467⟩,⟨⟨(R u68 Z583 68),(R (R Z5429 u62 62) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1447,Z6682,Z1447,Z1447⟩,⟨Z2401,Z7594,Z2401,Z2401⟩,Z3763⟩,⟨⟨Z718,(R (R Z5685 u62 62) u102 102),Z718,Z718⟩,⟨(R u65 Z1698 65),Z6926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2608 u122 122),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4968,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),Z6154,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2010,Z7245,Z2010,Z2010⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z421 65),Z5166,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z6450,(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨Z2219,Z7438,Z2219,Z2219⟩,Z3566⟩,⟨⟨(R u78 Z631 78),(R (R Z5486 u62 62) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1499,Z6789,Z1499,Z1499⟩,⟨Z2443,Z7669,Z2443,Z2443⟩,Z3837⟩,⟨⟨Z737,(R Z5759 u62 62),Z737,Z737⟩,⟨(R Z1764 u102 102),Z6979,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u124 (R u120 Z2697 120) 124),(R Z4414 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4582 u62 62),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R Z5855 u62 62),Z758,Z758⟩,⟨(R u4 Z1828 4),Z7060,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u78 Z262 78),Z5013,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1067 117),Z6248,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2112 121),Z7297,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3357⟩,⟨⟨Z490,(R Z5354 u102 102),Z490,Z490⟩,⟨Z1305,Z6538,Z1305,Z1305⟩,⟨Z2299,Z7474,Z2299,Z2299⟩,Z3645⟩,⟨⟨(R u78 Z690 78),Z5543,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u87 Z1593 87),Z6845,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7742,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z4090⟩⟩,⟨⟨⟨Z88,(R Z4688 u62 62),Z88,Z88⟩,⟨Z882,Z6002,Z882,Z882⟩,⟨(R u68 Z1864 68),Z7176,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨Z329,Z5082,Z329,Z329⟩,⟨Z1116,Z6330,Z1116,Z1116⟩,⟨Z2151,Z7383,Z2151,Z2151⟩,Z3420⟩,⟨⟨(R u4 Z551 4),Z5391,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1346,Z6618,Z1346,Z1346⟩,⟨Z2346,Z7527,Z2346,Z2346⟩,Z3721⟩,⟨⟨Z706,(R Z5579 u62 62),Z706,Z706⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6906,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7787,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z4186 u63 63)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4940 u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z940 u23 23),Z6082,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1942,Z7198,Z1942,Z1942⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z5136 u62 62) u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1167 87),Z6386,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2187 u122 122),Z7419,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3491⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5452 u62 62) u91 91) u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z6745,Z1471,Z1471⟩,⟨(R u48 Z2406 48),Z7633,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3782⟩,⟨⟨Z722,(R (R Z5697 u63 63) u102 102),Z722,Z722⟩,⟨Z1718,Z6935,Z1718,Z1718⟩,Z2634,(R (R Z4366 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4973,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),Z6174,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2021,Z7254,Z2021,Z2021⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z5181 u62 62),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z6462,Z1235,Z1235⟩,⟨Z2226,Z7447,Z2226,Z2226⟩,Z3574⟩,⟨⟨(R u78 Z635 78),(R (R Z5501 u62 62) u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1505,Z6801,Z1505,Z1505⟩,⟨Z2447,Z7679,Z2447,Z2447⟩,Z3861⟩,⟨⟨Z742,(R Z5777 u62 62),Z742,Z742⟩,⟨Z1782,Z6998,Z1782,Z1782⟩,(R u124 Z2707 124),(R Z4478 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4510 u63 63) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z747,(R Z5794 u62 62),Z747,Z747⟩,⟨Z1802,Z7027,Z1802,Z1802⟩,(R u53 Z2736 53)⟩,⟨⟨(R u65 Z207 65),(R Z4992 u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z6198,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2029 u119 119),Z7269,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R (R (R Z3258 u119 119) u123 123) u128 128)⟩,⟨⟨Z450,(R Z5317 u91 91),Z450,Z450⟩,⟨(R u57 Z1251 57),Z6478,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2241 u123 123),Z7456,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3594⟩,⟨⟨(R u78 Z679 78),(R Z5524 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1536 78),Z6823,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2452 u112 112),Z7694,(R Z2452 u112 112),(R Z2452 u112 112)⟩,(R Z3967 u62 62)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4600,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5958,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u4 Z1837 4),Z7085,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z303,(R Z5028 u63 63),Z303,Z303⟩,⟨Z1090,Z6282,Z1090,Z1090⟩,⟨(R u121 Z2123 121),Z7303,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3380⟩,⟨⟨Z515,Z5367,Z515,Z515⟩,⟨Z1319,Z6554,Z1319,Z1319⟩,⟨Z2321,Z7481,Z2321,Z2321⟩,Z3677⟩,⟨⟨(R u78 Z695 78),Z5551,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6878,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u48 Z2469 48),Z7755,(R u48 Z2469 48),(R u48 Z2469 48)⟩,(R Z4116 u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4730 u62 62) u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z895,Z6022,Z895,Z895⟩,⟨(R u53 Z1891 53),Z7182,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z341 4),Z5105,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1124,Z6340,Z1124,Z1124⟩,⟨Z2163,Z7398,Z2163,Z2163⟩,Z3430⟩,⟨⟨(R u4 Z561 4),(R Z5407 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1359,Z6646,Z1359,Z1359⟩,⟨Z2353,Z7554,Z2353,Z2353⟩,Z3737⟩,⟨⟨Z711,(R Z5666 u102 102),Z711,Z711⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6913,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2576,Z7812,Z2576,Z2576⟩,Z4272⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4951 u63 63),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z976 4),Z6114,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,Z7217,Z1977,Z1977⟩,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u68 Z379 68),Z5151,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R u87 Z1179 87) u119 119),Z6414,(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2204,Z7427,Z2204,Z2204⟩,Z3505⟩,⟨⟨Z619,(R (R Z5471 u62 62) u91 91),Z619,Z619⟩,⟨Z1476,Z6760,Z1476,Z1476⟩,⟨Z2416,Z7648,Z2416,Z2416⟩,Z3799⟩,⟨⟨Z729,Z5726,Z729,Z729⟩,⟨Z1736,Z6941,Z1736,Z1736⟩,Z2666,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4546 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z751,(R (R Z5816 u62 62) u63 63),Z751,Z751⟩,⟨Z1815,Z7038,Z1815,Z1815⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z5000 u62 62) u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6214,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u120 Z2062 120),Z7283,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3319⟩,⟨⟨(R Z465 u14 14),Z5330,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u121 Z1279 121),Z6498,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2271 124),Z7462,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3614⟩,⟨⟨(R u78 Z683 78),(R (R Z5531 u63 63) u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1546 78),Z6831,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7715,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4626,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z843 65),Z5974,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1853 68),Z7132,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u87 Z315 87),(R Z5045 u62 62),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1103,Z6306,Z1103,Z1103⟩,⟨Z2131,Z7350,Z2131,Z2131⟩,Z3386⟩,⟨⟨(R Z540 u91 91),Z5374,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1328,Z6578,Z1328,Z1328⟩,⟨Z2328,Z7502,Z2328,Z2328⟩,Z3708⟩,⟨⟨(R u78 Z699 78),Z5560,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1614 32),Z6890,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7763,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z4148⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4911,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z908,Z6042,Z908,Z908⟩,⟨(R u117 Z1914 117),Z7190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z351 4),(R Z5113 u62 62),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1128,Z6358,Z1128,Z1128⟩,⟨Z2171,Z7403,Z2171,Z2171⟩,Z3446⟩,⟨⟨(R u68 Z577 68),(R Z5421 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1435 124),Z6666,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u78 Z2384 78),Z7578,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3756⟩,⟨⟨Z715,(R (R Z5678 u62 62) u102 102),Z715,Z715⟩,⟨(R u65 Z1689 65),Z6922,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z7843,Z2585,Z2585⟩,(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4964 u62 62) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),Z6138,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2005,Z7234,Z2005,Z2005⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5157,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1205 u23 23) u56 56),Z6430,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2215,Z7434,Z2215,Z2215⟩,Z3546⟩,⟨⟨(R u78 Z627 78),(R (R Z5480 u63 63) u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1495,Z6782,Z1495,Z1495⟩,⟨Z2440,Z7661,Z2440,Z2440⟩,Z3830⟩,⟨⟨Z734,(R (R Z5752 u62 62) u63 63),Z734,Z734⟩,⟨(R Z1761 u102 102),Z6971,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2692 u56 56) u60 60),Z4400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4558,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z755,(R Z5830 u62 62),Z755,Z755⟩,⟨(R u4 Z1822 4),Z7048,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2750 117)⟩,⟨⟨Z244,Z5007,Z244,Z244⟩,⟨(R u117 (R u87 Z1062 87) 117),Z6226,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u57 Z2086 57),Z7293,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351⟩,⟨⟨(R u78 Z478 78),(R Z5339 u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1299,Z6520,Z1299,Z1299⟩,⟨(R u124 Z2284 124),Z7469,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3641⟩,⟨⟨(R u78 Z687 78),(R Z5540 u62 62),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1556 32),Z6840,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 Z2461 48),Z7727,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4082⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4648 u63 63),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,Z5990,Z859,Z859⟩,⟨(R u68 Z1860 68),Z7164,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2904 120)⟩,⟨⟨Z322,(R Z5076 u102 102),Z322,Z322⟩,⟨Z1113,Z6318,Z1113,Z1113⟩,⟨Z2145,Z7367,Z2145,Z2145⟩,Z3415⟩,⟨⟨(R Z545 u91 91),Z5382,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1338 u122 122),Z6606,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2342,Z7518,Z2342,Z2342⟩,Z3716⟩,⟨⟨(R u78 Z703 78),Z5572,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1618 32),Z6901,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7782,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z4167⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4919 u62 62),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z915,Z6070,Z915,Z915⟩,⟨Z1935,Z7194,Z1935,Z1935⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u68 Z365 68),(R Z5130 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1161 87),Z6374,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z2183 u122 122),Z7407,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3477⟩,⟨⟨(R u68 Z586 68),(R (R Z5430 u63 63) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,Z6716,Z1450,Z1450⟩,⟨(R u48 Z2402 48),Z7615,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3775⟩,⟨⟨Z719,(R (R Z5686 u63 63) u102 102),Z719,Z719⟩,⟨(R u65 Z1700 65),Z6928,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2611 u122 122),(R Z4330 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4969,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),Z6158,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2012,Z7248,Z2012,Z2012⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z422 65),Z5167,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u87 Z1218 87) 120),Z6454,(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z2220,Z7440,Z2220,Z2220⟩,Z3568⟩,⟨⟨(R u78 Z632 78),(R Z5494 u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1500,Z6790,Z1500,Z1500⟩,⟨Z2444,Z7671,Z2444,Z2444⟩,Z3840⟩,⟨⟨Z739,Z5762,Z739,Z739⟩,⟨Z1765,Z6989,Z1765,Z1765⟩,(R u120 Z2698 120),(R Z4416 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4583 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z5856 u63 63),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1831 4),Z7062,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u78 Z268 78),Z5015,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u117 Z1069 117),Z6252,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2115 121),Z7298,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3372⟩,⟨⟨Z493,(R Z5355 u102 102),Z493,Z493⟩,⟨Z1310,Z6542,Z1310,Z1310⟩,⟨Z2316,Z7475,Z2316,Z2316⟩,Z3647⟩,⟨⟨(R u78 Z691 78),Z5545,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 Z1594 87),Z6852,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u48 Z2465 48),Z7745,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4092⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4690 u63 63),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z885,Z6006,Z885,Z885⟩,⟨Z1871,Z7177,Z1871,Z1871⟩,(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩,⟨⟨Z334,(R Z5086 u62 62),Z334,Z334⟩,⟨Z1117,Z6332,Z1117,Z1117⟩,⟨Z2154,Z7385,Z2154,Z2154⟩,Z3422⟩,⟨⟨(R u4 Z554 4),Z5392,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1347,Z6622,Z1347,Z1347⟩,⟨Z2347,Z7528,Z2347,Z2347⟩,Z3722⟩,⟨⟨Z707,(R Z5580 u63 63),Z707,Z707⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6907,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7788,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z4188 u63 63)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4942,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z942 u23 23),Z6086,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1945,Z7199,Z1945,Z1945⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z5137 u63 63) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u87 Z1169 87),Z6394,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2188 u122 122),Z7420,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3495⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5453 u63 63) u91 91) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,Z6749,Z1472,Z1472⟩,⟨(R u48 Z2408 48),Z7634,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3787⟩,⟨⟨Z723,(R (R Z5701 u63 63) u102 102),Z723,Z723⟩,⟨Z1720,Z6936,Z1720,Z1720⟩,Z2649,(R (R Z4368 u63 63) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4974,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),Z6178,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2024 u119 119),Z7262,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z5182 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z6466,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u123 123),Z7448,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3575⟩,⟨⟨Z637,(R (R Z5502 u63 63) u91 91),Z637,Z637⟩,⟨(R u32 Z1511 32),Z6803,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2448 u112 112),Z7682,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3866⟩,⟨⟨Z743,(R Z5778 u63 63),Z743,Z743⟩,⟨Z1787,Z7006,Z1787,Z1787⟩,(R u124 (R u120 Z2709 120) 124),(R Z4480 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4511 u63 63) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z748,(R Z5795 u63 63),Z748,Z748⟩,⟨Z1808,Z7028,Z1808,Z1808⟩,(R u117 Z2738 117)⟩,⟨⟨(R u65 Z208 65),(R Z4993 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),Z6202,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2030,Z7275,Z2030,Z2030⟩,(R (R (R Z3259 u119 119) u123 123) u128 128)⟩,⟨⟨Z456,(R Z5319 u91 91),Z456,Z456⟩,⟨(R u121 Z1268 121),Z6484,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z7457,Z2242,Z2242⟩,Z3595⟩,⟨⟨(R u78 Z680 78),(R Z5526 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1543 78),Z6824,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2453,Z7702,Z2453,Z2453⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4614 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5962,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z7090,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2784 117)⟩,⟨⟨(R Z304 u23 23),Z5030,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1093,Z6294,Z1093,Z1093⟩,⟨(R u121 Z2125 121),Z7304,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z517,(R Z5371 u62 62),Z517,Z517⟩,⟨Z1320,Z6562,Z1320,Z1320⟩,⟨Z2322,Z7483,Z2322,Z2322⟩,Z3683⟩,⟨⟨(R u78 Z696 78),Z5553,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1611 32),Z6884,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7756,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,(R Z4118 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4732 u62 62) u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z901,Z6030,Z901,Z901⟩,⟨(R u117 Z1909 117),Z7184,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z345 4),Z5107,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1125,Z6342,Z1125,Z1125⟩,⟨Z2164,Z7399,Z2164,Z2164⟩,Z3441⟩,⟨⟨(R u4 Z563 4),(R (R Z5417 u62 62) u63 63),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,Z6654,Z1364,Z1364⟩,⟨(R u48 Z2359 48),Z7557,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3738⟩,⟨⟨Z712,(R (R Z5670 u62 62) u102 102),Z712,Z712⟩,⟨(R u32 Z1627 32),Z6914,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2580,Z7833,Z2580,Z2580⟩,Z4282⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4952 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z980 4),Z6122,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z7220,Z1984,Z1984⟩,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z387,Z5152,Z387,Z387⟩,⟨(R (R u87 Z1180 87) u119 119),Z6418,(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2207,Z7428,Z2207,Z2207⟩,Z3527⟩,⟨⟨(R Z620 u14 14),(R (R Z5472 u63 63) u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1478,Z6761,Z1478,Z1478⟩,⟨Z2419,Z7649,Z2419,Z2419⟩,Z3806⟩,⟨⟨Z730,(R Z5730 u62 62),Z730,Z730⟩,⟨Z1740,Z6942,Z1740,Z1740⟩,Z2669,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4548 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z752,Z5823,Z752,Z752⟩,⟨Z1816,Z7042,Z1816,Z1816⟩,(R u117 Z2747 117)⟩,⟨⟨(R u65 Z219 65),(R (R Z5001 u63 63) u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),Z6218,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2066 120),Z7284,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3321⟩,⟨⟨(R Z466 u14 14),Z5332,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u121 Z1280 121),Z6500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2276 124),Z7463,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3615⟩,⟨⟨(R u78 Z684 78),Z5534,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1548 u96 96),Z6833,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u48 Z2458 48),Z7719,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4066⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4642 u62 62),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z845 65),Z5978,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1854 68),Z7134,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u120 Z2897 120)⟩,⟨⟨Z316,(R Z5046 u63 63),Z316,Z316⟩,⟨Z1104,Z6310,Z1104,Z1104⟩,⟨Z2136,Z7356,Z2136,Z2136⟩,Z3390⟩,⟨⟨Z541,Z5376,Z541,Z541⟩,⟨Z1331,Z6592,Z1331,Z1331⟩,⟨Z2332,Z7504,Z2332,Z2332⟩,Z3710⟩,⟨⟨(R u78 Z700 78),Z5561,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6893,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7766,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z4150⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4913,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z911,Z6046,Z911,Z911⟩,⟨(R u117 Z1917 117),Z7191,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z352 4),(R Z5114 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1157 87),Z6362,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2173,Z7404,Z2173,Z2173⟩,Z3462⟩,⟨⟨(R u68 Z580 68),(R Z5423 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u124 Z1436 124),Z6674,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u78 Z2393 78),Z7585,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3758⟩,⟨⟨Z716,(R (R Z5679 u63 63) u102 102),Z716,Z716⟩,⟨(R u65 Z1692 65),Z6923,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z7849,Z2599,Z2599⟩,(R Z4312 u63 63)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4965 u63 63) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),Z6142,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2007,Z7235,Z2007,Z2007⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z415 65),(R Z5163 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u87 Z1211 87),Z6434,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2216,Z7436,Z2216,Z2216⟩,Z3548⟩,⟨⟨(R u78 Z628 78),(R Z5482 u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1497,Z6785,Z1497,Z1497⟩,⟨Z2441,Z7663,Z2441,Z2441⟩,Z3833⟩,⟨⟨Z735,Z5753,Z735,Z735⟩,⟨Z1762,Z6972,Z1762,Z1762⟩,(R u120 Z2693 120),Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z756,(R Z5831 u63 63),Z756,Z756⟩,⟨(R u4 Z1825 4),Z7049,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z249 u14 14),(R Z5010 u62 62),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6234,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u57 Z2089 57),Z7295,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨(R u78 Z479 78),(R Z5352 u102 102),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1300,Z6526,Z1300,Z1300⟩,⟨(R Z2290 u112 112),Z7470,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3642⟩,⟨⟨(R u78 Z688 78),(R Z5541 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1559 32),Z6842,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7733,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z4084⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4674,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,Z5994,Z864,Z864⟩,⟨(R u68 Z1862 68),Z7167,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩,⟨⟨(R u87 Z323 87),Z5078,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1114,Z6322,Z1114,Z1114⟩,⟨Z2147,Z7372,Z2147,Z2147⟩,Z3417⟩,⟨⟨Z546,Z5384,Z546,Z546⟩,⟨(R Z1339 u122 122),Z6610,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2344,Z7522,Z2344,Z2344⟩,Z3718⟩,⟨⟨(R u78 Z704 78),(R Z5575 u62 62),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6902,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7783,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,(R Z4182 u62 62)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4920 u63 63),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z916,Z6074,Z916,Z916⟩,⟨Z1937,Z7196,Z1937,Z1937⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z366 68),(R Z5132 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1163 87),Z6378,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2185 u122 122),Z7411,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3481⟩,⟨⟨(R u68 Z587 68),(R (R Z5448 u91 91) u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,Z6719,Z1469,Z1469⟩,⟨(R u48 Z2403 48),Z7620,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3778⟩,⟨⟨Z720,(R Z5693 u102 102),Z720,Z720⟩,⟨Z1706,Z6929,Z1706,Z1706⟩,Z2622,(R (R Z4362 u62 62) u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4970,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),Z6162,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2016,Z7251,Z2016,Z2016⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z424 65),(R Z5170 u62 62),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u120 Z1221 120),Z6458,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2222,Z7441,Z2222,Z2222⟩,Z3570⟩,⟨⟨(R u78 Z633 78),(R (R Z5497 u62 62) u91 91),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1501 32),Z6791,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2445,Z7674,Z2445,Z2445⟩,Z3841⟩,⟨⟨Z740,(R Z5766 u62 62),Z740,Z740⟩,⟨Z1770,Z6995,Z1770,Z1770⟩,(R u124 (R u120 Z2703 120) 124),(R Z4418 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4584 u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R (R Z5862 u62 62) u63 63),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u4 Z1833 4),Z7064,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2763 53)⟩,⟨⟨(R Z277 u102 102),(R Z5019 u62 62),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1076,Z6254,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z7299,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3373⟩,⟨⟨Z505,(R Z5357 u102 102),Z505,Z505⟩,⟨Z1313,Z6544,Z1313,Z1313⟩,⟨Z2318,Z7476,Z2318,Z2318⟩,Z3651⟩,⟨⟨(R u78 Z692 78),Z5546,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1595,Z6860,Z1595,Z1595⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7748,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z4098⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4692 u63 63),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z888,Z6010,Z888,Z888⟩,⟨(R u53 Z1874 53),Z7178,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩,⟨⟨(R u4 Z335 4),(R Z5087 u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1118,Z6334,Z1118,Z1118⟩,⟨Z2156,Z7388,Z2156,Z2156⟩,Z3424⟩,⟨⟨(R u4 Z555 4),(R Z5395 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1348,Z6630,Z1348,Z1348⟩,⟨Z2348,Z7531,Z2348,Z2348⟩,Z3726⟩,⟨⟨Z708,(R (R Z5586 u62 62) u63 63),Z708,Z708⟩,⟨(R u32 Z1623 32),Z6908,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7791,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4944,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z944 87),Z6094,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1948,Z7200,Z1948,Z1948⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z373 68),(R Z5147 u63 63),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u87 Z1172 87),Z6406,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2189,Z7423,Z2189,Z2189⟩,Z3498⟩,⟨⟨Z599,(R (R Z5462 u62 62) u91 91),Z599,Z599⟩,⟨Z1473,Z6752,Z1473,Z1473⟩,⟨(R u48 Z2410 48),Z7637,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3789⟩,⟨⟨Z724,(R (R (R Z5707 u62 62) u63 63) u102 102),Z724,Z724⟩,⟨Z1724,Z6937,Z1724,Z1724⟩,(R (R Z2660 u119 119) u123 123),(R Z4376 u102 102)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4977 u62 62),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),Z6186,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2026 u119 119),Z7266,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z5185 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z6470,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2238 u123 123),Z7449,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3589⟩,⟨⟨Z639,(R (R (R Z5508 u62 62) u63 63) u91 91),Z639,Z639⟩,⟨(R u78 Z1532 78),Z6818,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2449 u112 112),Z7688,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3868⟩,⟨⟨Z744,(R Z5781 u62 62),Z744,Z744⟩,⟨Z1788,Z7011,Z1788,Z1788⟩,(R u124 (R u120 Z2710 120) 124),(R (R Z4506 u62 62) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4512 u63 63) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z749,(R Z5806 u63 63),Z749,Z749⟩,⟨Z1813,Z7031,Z1813,Z1813⟩,(R u117 Z2739 117)⟩,⟨⟨(R u65 Z212 65),(R Z4994 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1023,Z6210,Z1023,Z1023⟩,⟨(R u48 Z2032 48),Z7278,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3263 u119 119) u123 123)⟩,⟨⟨(R Z461 u14 14),(R Z5321 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),Z6486,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2243 48),Z7458,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3596⟩,⟨⟨(R u78 Z681 78),(R Z5527 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1544,Z6825,Z1544,Z1544⟩,⟨(R u48 Z2455 48),Z7706,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z4052⟩⟩,⟨⟨⟨Z35,(R Z4616 u62 62),Z35,Z35⟩,⟨Z833,Z5966,Z833,Z833⟩,⟨(R u68 Z1848 68),Z7114,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z307 u23 23),(R Z5034 u62 62),(R Z307 u23 23),(R Z307 u23 23)⟩,⟨Z1098,Z6298,Z1098,Z1098⟩,⟨(R u121 Z2126 121),Z7310,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨Z526,(R Z5372 u63 63),Z526,Z526⟩,⟨Z1325,Z6564,Z1325,Z1325⟩,⟨Z2323,Z7484,Z2323,Z2323⟩,Z3684⟩,⟨⟨(R u78 Z697 78),Z5554,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1612 32),Z6885,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z7759,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,(R Z4120 u63 63)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4909 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z903,Z6034,Z903,Z903⟩,⟨(R u117 Z1911 117),Z7185,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z346 4),Z5109,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1126,Z6350,Z1126,Z1126⟩,⟨Z2166,Z7400,Z2166,Z2166⟩,Z3443⟩,⟨⟨(R u4 Z564 4),(R (R Z5419 u91 91) u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z6658,Z1394,Z1394⟩,⟨Z2380,Z7561,Z2380,Z2380⟩,Z3739⟩,⟨⟨Z713,(R (R Z5671 u63 63) u102 102),Z713,Z713⟩,⟨Z1659,Z6917,Z1659,Z1659⟩,⟨Z2581,Z7834,Z2581,Z2581⟩,(R Z4306 u62 62)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4956 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z982 4),Z6126,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1995,Z7224,Z1995,Z1995⟩,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z5155 u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u87 Z1181 87) u119 119),Z6422,(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2210,Z7430,Z2210,Z2210⟩,Z3530⟩,⟨⟨(R Z621 u14 14),(R Z5475 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1485,Z6779,Z1485,Z1485⟩,⟨Z2438,Z7657,Z2438,Z2438⟩,Z3808⟩,⟨⟨Z732,(R Z5731 u63 63),Z732,Z732⟩,⟨Z1746,Z6943,Z1746,Z1746⟩,Z2670,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4552 u63 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z753,(R Z5826 u62 62),Z753,Z753⟩,⟨Z1817,Z7045,Z1817,Z1817⟩,(R u117 Z2748 117)⟩,⟨⟨Z225,Z5004,Z225,Z225⟩,⟨(R u117 Z1058 117),Z6222,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7287,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3325⟩,⟨⟨(R u78 Z472 78),Z5334,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1282 u91 91),Z6502,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u124 Z2278 124),Z7464,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3620⟩,⟨⟨(R u78 Z685 78),Z5536,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1553,Z6835,Z1553,Z1553⟩,⟨(R u48 Z2459 48),Z7720,(R u48 Z2459 48),(R u48 Z2459 48)⟩,(R Z4074 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4644 u62 62),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),Z5982,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z7149,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2898 120)⟩,⟨⟨(R u87 Z317 87),(R Z5049 u62 62),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1105,Z6314,Z1105,Z1105⟩,⟨Z2138,Z7358,Z2138,Z2138⟩,Z3412⟩,⟨⟨(R Z543 u91 91),(R Z5380 u62 62),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1336 u122 122),Z6594,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2334,Z7507,Z2334,Z2334⟩,Z3712⟩,⟨⟨(R u78 Z701 78),(R Z5564 u62 62),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6895,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u48 Z2476 48),Z7772,(R u48 Z2476 48),(R u48 Z2476 48)⟩,Z4151⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4915,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z913,Z6054,Z913,Z913⟩,⟨(R Z1919 u102 102),Z7192,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z353 4),(R Z5127 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1158 87),Z6364,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2175,Z7405,Z2175,Z2175⟩,Z3465⟩,⟨⟨(R u68 Z581 68),(R Z5425 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6678,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2395 u102 102) u112 112),Z7588,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3761⟩,⟨⟨Z717,(R Z5681 u102 102),Z717,Z717⟩,⟨(R u65 Z1694 65),Z6924,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2607 u122 122),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4967 u102 102),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),Z6150,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2008,Z7238,Z2008,Z2008⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z418 65),(R Z5164 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z6442,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2217,Z7437,Z2217,Z2217⟩,Z3563⟩,⟨⟨(R u78 Z629 78),(R Z5483 u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1498,Z6787,Z1498,Z1498⟩,⟨Z2442,Z7665,Z2442,Z2442⟩,Z3835⟩,⟨⟨Z736,Z5755,Z736,Z736⟩,⟨(R Z1763 u102 102),Z6978,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u124 Z2694 124),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z757,(R (R Z5837 u62 62) u63 63),Z757,Z757⟩,⟨(R u4 Z1827 4),Z7053,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u117 Z2752 117) u119 119)⟩,⟨⟨(R Z250 u14 14),(R Z5011 u63 63),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6246,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u57 Z2095 57),Z7296,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353⟩,⟨⟨(R u78 Z485 78),(R Z5353 u102 102),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1302,Z6534,Z1302,Z1302⟩,⟨Z2295,Z7471,Z2295,Z2295⟩,Z3644⟩,⟨⟨(R u78 Z689 78),Z5542,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1565,Z6843,Z1565,Z1565⟩,⟨(R u48 Z2463 48),Z7738,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z4086⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4686 u62 62),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z877,Z5998,Z877,Z877⟩,⟨(R u68 Z1863 68),Z7173,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨(R u87 Z327 87),Z5080,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1115,Z6326,Z1115,Z1115⟩,⟨Z2149,Z7373,Z2149,Z2149⟩,Z3418⟩,⟨⟨(R u4 Z548 4),(R Z5389 u63 63),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1340 u122 122),Z6614,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2345,Z7526,Z2345,Z2345⟩,Z3719⟩,⟨⟨Z705,(R Z5576 u63 63),Z705,Z705⟩,⟨(R u32 Z1620 32),Z6905,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7784,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z4184 u62 62)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4938,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z938 u23 23),Z6078,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1939,Z7197,Z1939,Z1939⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z367 68),(R Z5133 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1166 87),Z6382,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2186 u122 122),Z7418,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3489⟩,⟨⟨(R u68 Z589 68),(R (R Z5449 u91 91) u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,Z6721,Z1470,Z1470⟩,⟨(R u48 Z2405 48),Z7624,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3780⟩,⟨⟨Z721,(R (R Z5696 u62 62) u102 102),Z721,Z721⟩,⟨Z1712,Z6934,Z1712,Z1712⟩,Z2623,(R (R Z4364 u62 62) u91 91)⟩⟩,⟨⟨⟨Z175,Z4971,Z175,Z175⟩,⟨(R u68 Z1004 68),Z6170,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2018,Z7253,Z2018,Z2018⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z427 65),(R Z5171 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1224 120),Z6460,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2224,Z7444,Z2224,Z2224⟩,Z3572⟩,⟨⟨(R u78 Z634 78),(R (R Z5498 u63 63) u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1502 32),Z6797,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2446,Z7675,Z2446,Z2446⟩,Z3854⟩,⟨⟨Z741,(R Z5767 u63 63),Z741,Z741⟩,⟨Z1773,Z6997,Z1773,Z1773⟩,(R u124 Z2706 124),(R Z4420 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4586 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z785 78),(R (R Z5868 u62 62) u63 63),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u4 Z1834 4),Z7070,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z290,Z5021,Z290,Z290⟩,⟨Z1087,Z6262,Z1087,Z1087⟩,⟨(R u121 Z2119 121),Z7301,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3375⟩,⟨⟨Z512,(R (R Z5361 u62 62) u102 102),Z512,Z512⟩,⟨Z1315,Z6546,Z1315,Z1315⟩,⟨Z2319,Z7479,Z2319,Z2319⟩,Z3671⟩,⟨⟨(R u78 Z693 78),(R Z5549 u62 62),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1599 87),Z6871,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u48 Z2467 48),Z7750,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4100⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4702 u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z892,Z6014,Z892,Z892⟩,⟨(R u53 Z1879 53),Z7179,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z5100 u62 62) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1120,Z6336,Z1120,Z1120⟩,⟨Z2157,Z7389,Z2157,Z2157⟩,Z3425⟩,⟨⟨(R u4 Z557 4),(R Z5396 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1349,Z6634,Z1349,Z1349⟩,⟨(R u48 Z2349 48),Z7535,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3733⟩,⟨⟨Z709,(R (R Z5662 u63 63) u102 102),Z709,Z709⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6909,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2560,Z7803,Z2560,Z2560⟩,Z4258⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4946,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z967 u91 91),Z6102,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1949,Z7205,Z1949,Z1949⟩,(R u57 Z3015 57)⟩,⟨⟨(R u68 Z377 68),Z5148,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u87 Z1177 87) u119 119),Z6410,(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2196,Z7424,Z2196,Z2196⟩,Z3500⟩,⟨⟨Z615,(R Z5467 u91 91),Z615,Z615⟩,⟨Z1474,Z6756,Z1474,Z1474⟩,⟨Z2412,Z7640,Z2412,Z2412⟩,Z3793⟩,⟨⟨Z725,(R Z5715 u62 62),Z725,Z725⟩,⟨Z1729,Z6938,Z1729,Z1729⟩,(R (R Z2661 u119 119) u123 123),Z4380⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4978 u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),Z6190,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2027 u119 119),Z7267,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R Z3208 u128 128)⟩,⟨⟨Z436,(R (R Z5192 u62 62) u63 63),Z436,Z436⟩,⟨(R u57 Z1248 57),Z6474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u123 123),Z7450,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3591⟩,⟨⟨Z641,(R Z5522 u102 102),Z641,Z641⟩,⟨Z1533,Z6819,Z1533,Z1533⟩,⟨(R Z2450 u112 112),Z7692,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3875⟩,⟨⟨Z745,(R (R Z5788 u62 62) u63 63),Z745,Z745⟩,⟨Z1789,Z7012,Z1789,Z1789⟩,(R u53 Z2732 53),(R (R Z4508 u62 62) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23733 ok23733)
