import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s18683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131948912361518) (lf 155653) (lf 155653)) (node (lf 62125695688745) (lf 120960775381080) (lf 62125695688745) (lf 62125695688745)) (node (lf 107598678076773038304280644) (lf 6789149501329412243482) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 94566925844524)) (node (node (lf 81000834017446539126980612) (lf 1135009369000722486) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308705) (lf 990896381021896716) (lf 12819308705) (lf 12819308705)) (node (lf 7584211023) (lf 8560226089090658467876) (lf 7584211023) (lf 7584211023)) (lf 8926462006)) (node (node (lf 3825475609) (lf 102261427224634) (lf 3825475609) (lf 3825475609)) (node (lf 8707800064226900869260) (lf 8560117990604973473806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 211114286514272) (lf 138547525812326)) (node (node (lf 1351717) (lf 123153356161108) (lf 1351717) (lf 1351717)) (node (lf 12617996333166656897094) (lf 8560262109091584475156) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3440975) (lf 8412724198492798189612))) (node (node (node (lf 1597603) (lf 7600896326860307644468) (lf 1597603) (lf 1597603)) (node (lf 11363716797751741530132) (lf 7231790286609372577804) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 62129454243913) (lf 8191210137324945391642) (lf 62129454243913) (lf 62129454243913)) (lf 94566926450732)) (node (node (lf 3288473615) (lf 6040502326) (lf 3288473615) (lf 3288473615)) (node (lf 1630279) (lf 990873291411587086) (lf 1630279) (lf 1630279)) (node (lf 132507057856721) (lf 8560226090190170095654) (lf 132507057856721) (lf 132507057856721)) (lf 112159112200268)) (node (node (lf 745499) (lf 927853679062138956) (lf 745499) (lf 745499)) (node (lf 114912858267791) (lf 8560289127390813863950) (lf 114912858267791) (lf 114912858267791)) (lf 3375389) (lf 810742496966901804)) (node (node (lf 3288670245) (lf 1080987063388209238) (lf 3288670245) (lf 3288670245)) (node (lf 12765696389844703002650) (lf 6789122477532624715798) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3539287) (lf 102258474139694))) (node (node (node (lf 1368199) (lf 98961818550324) (lf 1368199) (lf 1368199)) (node (lf 1515577) (lf 6493947545257412608012) (lf 1515577) (lf 1515577)) (node (lf 811051) (lf 990883188224344096) (lf 811051) (lf 811051)) (lf 125353251864622)) (node (node (lf 14027071633) (lf 8053899318) (lf 14027071633) (lf 14027071633)) (node (lf 14564270279) (lf 6493947546356924235790) (lf 14564270279) (lf 14564270279)) (node (lf 8121131109) (lf 7674701319752812838968) (lf 8121131109) (lf 8121131109)) (lf 1135020364855738446)) (node (node (lf 2214813711) (lf 1026932873280389196) (lf 2214813711) (lf 2214813711)) (node (lf 101553310987325458780586000) (lf 8559982885914686996500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3522863) (lf 837764094328520748)) (node (node (lf 1400875) (lf 131949449314394) (lf 1400875) (lf 1400875)) (node (lf 52232909938767) (lf 7674638250666331865110) (lf 52232909938767) (lf 52232909938767)) (lf 3457383) (lf 1080966172666970158))) (node (node (node (lf 1646761) (lf 9298167918430513791028) (lf 1646761) (lf 1646761)) (node (lf 1532077) (lf 8191075021639542636556) (lf 1532077) (lf 1532077)) (node (lf 7315693613) (lf 990900780410650656) (lf 7315693613) (lf 7315693613)) (lf 98964972716084)) (node (node (lf 98966046916740) (lf 927843785873408058) (lf 98966046916740) (lf 98966046916740)) (node (lf 44535388872717) (lf 8560009904213916385294) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007707) (lf 8191291225207982391364) (lf 1007707) (lf 1007707)) (lf 138547525812310)) (node (node (lf 6375530511) (lf 1135020364117360718) (lf 6375530511) (lf 6375530511)) (node (lf 8855378520966094717072) (lf 7010555462912068419604) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3359035) (lf 927836089292013612)) (node (node (lf 11879686309) (lf 693631315072991244) (lf 11879686309) (lf 11879686309)) (node (lf 123710025212065) (lf 990910675344359446) (lf 123710025212065) (lf 123710025212065)) (lf 3539315) (lf 8053751854)))) (node (node (node (node (lf 1138821) (lf 1135039055815114798) (lf 1138821) (lf 1138821)) (node (lf 16174686381) (lf 6493893502061884063756) (lf 16174686381) (lf 16174686381)) (node (lf 129757943210148) (lf 7674638252865355120666) (lf 129757943210148) (lf 129757943210148)) (lf 94566925910060)) (node (node (lf 918828891447050372) (lf 1080976068271767606) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 104465954111648) (lf 8191291194421656813580) (lf 104465954111648) (lf 104465954111648)) (node (lf 7449731119) (lf 7010591501604692099110) (lf 7449731119) (lf 7449731119)) (lf 918836587491065914)) (node (node (lf 10805780631) (lf 1008908577958264890) (lf 10805780631) (lf 10805780631)) (node (lf 1695823) (lf 8191210130727875624974) (lf 1695823) (lf 1695823)) (lf 3514795) (lf 138547391594616)) (node (node (lf 125906229502117) (lf 131948912361556) (lf 125906229502117) (lf 125906229502117)) (node (lf 53332287348821) (lf 6125012669280108625942) (lf 53332287348821) (lf 53332287348821)) (lf 3244369) (lf 8855464070661142249516))) (node (node (node (lf 303109) (lf 8412553066105004310580) (lf 303109) (lf 303109)) (node (lf 12148056213) (lf 8191020978444014092300) (lf 12148056213) (lf 12148056213)) (node (lf 131957033566408) (lf 990906277566218266) (lf 131957033566408) (lf 131957033566408)) (lf 98964972404782)) (node (node (lf 5435957261) (lf 138546787303478) (lf 5435957261) (lf 5435957261)) (node (lf 927851487757353094) (lf 5903633721598635327502) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1085498367919587504) (lf 990893084902883376) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1080976069681348684)) (node (node (lf 10403070090) (lf 1008918473160163404) (lf 10403070090) (lf 10403070090)) (node (lf 122609439694991) (lf 7305586274501646270484) (lf 122609439694991) (lf 122609439694991)) (lf 3490079) (lf 837764092583657516)) (node (node (lf 7046897705) (lf 131948912361558) (lf 7046897705) (lf 7046897705)) (node (lf 139103322218701) (lf 7969714098252183502870) (lf 139103322218701) (lf 139103322218701)) (lf 3473755) (lf 6040240174))) (node (node (node (lf 1253511) (lf 98962087002164) (lf 1253511) (lf 1253511)) (node (lf 11511308765289750265880) (lf 7969687071156861091852) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1941707) (lf 8191147090228696973344) (lf 1941707) (lf 1941707)) (lf 131950455947310)) (node (node (lf 10134659219) (lf 138546787582006) (lf 10134659219) (lf 10134659219)) (node (lf 15638012101) (lf 7969687072256372719630) (lf 15638012101) (lf 15638012101)) (node (lf 8389566549) (lf 8191246182614638837816) (lf 8389566549) (lf 8389566549)) (lf 8926314580)) (node (node (lf 4228128791) (lf 113257751412814) (lf 4228128791) (lf 4228128791)) (node (lf 132505178595533) (lf 7010483405318030360596) (lf 132505178595533) (lf 132505178595533)) (lf 3375413) (lf 837764095536480300)) (node (node (lf 3154468875) (lf 123153356210272) (lf 3154468875) (lf 3154468875)) (node (lf 15101321423) (lf 7305739397988488773654) (lf 15101321423) (lf 15101321423)) (lf 3391851) (lf 112155958018094))) (node (node (node (lf 11476770955) (lf 1080962874669400116) (lf 11476770955) (lf 11476770955)) (node (lf 2072757) (lf 7010510422517748121612) (lf 2072757) (lf 2072757)) (node (lf 16175177957) (lf 8560226086891635212320) (lf 16175177957) (lf 16175177957)) (lf 98964972961844)) (node (node (lf 5838921751) (lf 1008908577555513402) (lf 5838921751) (lf 5838921751)) (node (lf 12249124496039062568972) (lf 7010510423617259749390) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484317) (lf 8191327255104513048646) (lf 16980484317) (lf 16980484317)) (lf 138547391594586)) (node (node (lf 10551960982613844508686) (lf 6040502356) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 5839167571) (lf 8560081965106489327636) (lf 5839167571) (lf 5839167571)) (lf 3506491) (lf 1080958476085788716)) (node (node (lf 8707655931444491223180) (lf 855766399216762902) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709890961617) (lf 8560289131788860375062) (lf 123709890961617) (lf 123709890961617)) (lf 3187075) (lf 131948912230446)))) (node (node (node (node (lf 1138823) (lf 98961684086836) (lf 1138823) (lf 1138823)) (node (lf 1080961228892078224) (lf 7969633027961332547596) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 57731273252903) (lf 7010591495007622332442) (lf 57731273252903) (lf 57731273252903)) (lf 918828890909671468)) (node (node (lf 5301985295) (lf 1080977167783411766) (lf 5301985295) (lf 5301985295)) (node (lf 55530505150531) (lf 1044956069225103372) (lf 55530505150531) (lf 55530505150531)) (node (lf 1974385) (lf 990893084231794726) (lf 1974385) (lf 1974385)) (lf 1008908580038639674)) (node (node (lf 12416393365) (lf 1026922976467779642) (lf 12416393365) (lf 12416393365)) (node (lf 52232104501263) (lf 8191237152325639897102) (lf 52232104501263) (lf 52232104501263)) (lf 3227913) (lf 94563637510188)) (node (node (lf 56628540203047) (lf 1135039055815114836) (lf 56628540203047) (lf 56628540203047)) (node (lf 66526963769429) (lf 7305604289999667413014) (lf 66526963769429) (lf 66526963769429)) (lf 3391829) (lf 1135001672419688492))) (node (node (node (lf 1351813) (lf 9297996781644673400884) (lf 1351813) (lf 1351813)) (node (lf 34638441930791) (lf 6124994649384040972300) (lf 34638441930791) (lf 34638441930791)) (node (lf 131957033337000) (lf 8191327230915257237530) (lf 131957033337000) (lf 131957033337000)) (lf 102263641554990)) (node (node (lf 9731956877) (lf 8053801014) (lf 9731956877) (lf 9731956877)) (node (lf 5973286983) (lf 7674521152677973508110) (lf 5973286983) (lf 5973286983)) (node (lf 958563) (lf 8560172052492199690288) (lf 958563) (lf 958563)) (lf 113258758062158)) (node (node (lf 2214813717) (lf 1135019264605585484) (lf 2214813717) (lf 2214813717)) (node (lf 8191291231262545068174) (lf 6125012668180596998164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3375405) (lf 94563771793452)) (node (node (lf 15637749927) (lf 1135039055815114838) (lf 15637749927) (lf 15637749927)) (node (lf 16913244364) (lf 6494001593950499291158) (lf 16913244364) (lf 16913244364)) (lf 3514795) (lf 8053506094))) (node (node (node (lf 1253509) (lf 1008905279020679220) (lf 1253509) (lf 1253509)) (node (lf 11585104751532957909018) (lf 6125039685380314759180) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1663147) (lf 990893083829141536) (lf 1663147) (lf 1663147)) (lf 138547525812270)) (node (node (lf 1220629) (lf 8265060181606887161914) (lf 1220629) (lf 1220629)) (node (lf 5302231115) (lf 6125039686479826386958) (lf 5302231115) (lf 5302231115)) (node (lf 7852433461) (lf 8191327247407931654200) (lf 7852433461) (lf 7852433461)) (lf 6040502277)) (node (node (lf 6375858209) (lf 1080977167783477326) (lf 6375858209) (lf 6375858209)) (node (lf 123709085573265) (lf 8191075026037589147668) (lf 123709085573265) (lf 123709085573265)) (lf 3408183) (lf 918828887621337132)) (node (node (lf 837764100167843978) (lf 1135030259722158176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53332690018337) (lf 8191183113528157863958) (lf 53332690018337) (lf 53332690018337)) (lf 3539307) (lf 113255469662254))) (node (node (node (lf 13624270987) (lf 102260219002934) (lf 13624270987) (lf 13624270987)) (node (lf 34638576148527) (lf 7231916387398939181068) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980484325) (lf 999920074293493792) (lf 16980484325) (lf 16980484325)) (lf 113258623778870)) (node (node (lf 10134634630) (lf 102260621885498) (lf 10134634630) (lf 10134634630)) (node (lf 121509793849485) (lf 7674638246268285353998) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040845503) (lf 1044956073788506192) (lf 16040845503) (lf 16040845503)) (lf 125353251881060)) (node (node (lf 15100813465) (lf 8053768276) (lf 15100813465) (lf 15100813465)) (node (lf 48933972254741) (lf 7969876226739257507860) (lf 48933972254741) (lf 48933972254741)) (lf 3260743) (lf 1026915279752052780)) (node (node (lf 34637904994319) (lf 972862188551864346) (lf 34637904994319) (lf 34637904994319)) (node (lf 1013431976714764448) (lf 7010483408616565243930) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3416479) (lf 6845841454)))) (node (node (node (node (lf 1335435) (lf 1080962874132054068) (lf 1335435) (lf 1335435)) (node (lf 1482805) (lf 6124985642184786214924) (lf 1482805) (lf 1482805)) (node (lf 1908841) (lf 8191183115727181119514) (lf 1908841) (lf 1908841)) (lf 94566926204972)) (node (node (lf 113259295359110) (lf 6040485942) (lf 113259295359110) (lf 113259295359110)) (node (lf 918844288368394372) (lf 6124985643284297842702) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454063665) (lf 7969849215037097885734) (lf 62129454063665) (lf 62129454063665)) (lf 102263642062906)) (node (node (lf 14564139161) (lf 1135009369001082938) (lf 14564139161) (lf 14564139161)) (node (lf 100949364644899552838074382) (lf 990910674807488526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3195149) (lf 94566053429292)) (node (node (lf 11208507526) (lf 131948912263254) (lf 11208507526) (lf 11208507526)) (node (lf 14564262040) (lf 8191048005539336503318) (lf 14564262040) (lf 14564262040)) (lf 3408215) (lf 927840484519739438))) (node (node (node (lf 319495) (lf 918833288083767348) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 7969669056758351577100) (lf 34638307581975) (lf 34638307581975)) (node (lf 892971) (lf 8560289133987883630618) (lf 892971) (lf 892971)) (lf 9060384814)) (node (node (lf 10805715085) (lf 123153356161078) (lf 10805715085) (lf 10805715085)) (node (lf 7047094345) (lf 8559964868217642598414) (lf 7047094345) (lf 7047094345)) (node (lf 811059) (lf 8560226095687728234544) (lf 811059) (lf 811059)) (lf 1080977169192976462)) (node (node (lf 156132798840852) (lf 1080976068271849548) (lf 156132798840852) (lf 156132798840852)) (node (lf 8781650092016033906830) (lf 7674539170375017906196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3408175) (lf 1080958476085542956)) (node (node (lf 12416589993) (lf 1135030259721961562) (lf 12416589993) (lf 12416589993)) (node (lf 53332690034767) (lf 7969741119849947774998) (lf 53332690034767) (lf 53332690034767)) (lf 3506533) (lf 102260219002926))) (node (node (node (lf 1384593) (lf 1135006070466101300) (lf 1384593) (lf 1384593)) (node (lf 12819325083) (lf 7231844329804901122060) (lf 12819325083) (lf 12819325083)) (node (lf 8389533805) (lf 990896382364074016) (lf 8389533805) (lf 8389533805)) (lf 837768495797583924)) (node (node (lf 99516071190675) (lf 927843783591706682) (lf 99516071190675) (lf 99516071190675)) (node (lf 13893198019) (lf 7674566188674247294990) (lf 13893198019) (lf 13893198019)) (node (lf 8120901689) (lf 990910678028714046) (lf 8120901689) (lf 8120901689)) (lf 131950321729622)) (node (node (lf 4228079631) (lf 1080977167783510094) (lf 4228079631) (lf 4228079631)) (node (lf 132506252353737) (lf 6789149498030877360148) (lf 132506252353737) (lf 132506252353737)) (lf 3178809) (lf 918828890037256236)) (node (node (lf 11068532859376786292748) (lf 131949449314406) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510288929) (lf 990896381692985366) (lf 6510288929) (lf 6510288929)) (lf 3391859) (lf 1135020364117164078))) (node (node (node (lf 5167489035) (lf 1026922976333217846) (lf 5167489035) (lf 5167489035)) (node (lf 1564859) (lf 8560081960708442816524) (lf 1564859) (lf 1564859)) (node (lf 16980484269) (lf 8560036937906308562980) (lf 16980484269) (lf 16980484269)) (lf 131950321729590)) (node (node (lf 3825410071) (lf 102262635151418) (lf 3825410071) (lf 3825410071)) (node (lf 130306155323533) (lf 7010591488410552565774) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533793) (lf 8560289168072744091736) (lf 8389533793) (lf 8389533793)) (lf 131950321729638)) (node (node (lf 3422871587) (lf 8053801044) (lf 3422871587) (lf 3422871587)) (node (lf 52232775721031) (lf 990906277163565076) (lf 52232775721031) (lf 52232775721031)) (lf 3457357) (lf 1008900880974168108)) (node (node (lf 91277957943849737030778894) (lf 120958628094008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 827491) (lf 8191075029336124031002) (lf 827491) (lf 827491)) (lf 3539325) (lf 1080987063388209198))))) (node (node (node (node (node (lf 548869) (lf 8053899310) (lf 548869) (lf 548869)) (node (lf 62125695688721) (lf 5682236762817187397644) (lf 62125695688721) (lf 62125695688721)) (node (lf 107598678076773038304280612) (lf 7010510430214329516058) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 94567060062252)) (node (node (lf 112711552868493) (lf 112155823800374) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515697) (lf 990899679556829196) (lf 1515697) (lf 1515697)) (node (lf 7584210991) (lf 7674638259462424887334) (lf 7584210991) (lf 7584210991)) (lf 8053506055)) (node (node (lf 5972959257) (lf 1080966172667232314) (lf 5972959257) (lf 5972959257)) (node (lf 8707854109071898132620) (lf 7674701296663068655630) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3162371) (lf 131949449314309)) (node (node (lf 55528894275619) (lf 1135030259721961556) (lf 55528894275619) (lf 55528894275619)) (node (lf 12617996333166656897046) (lf 999920073488187412) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3457359) (lf 8855446056262632734764))) (node (node (node (lf 7158066364012550996100) (lf 837768492375031860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11363716796102272647188) (lf 7674512144379207122956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 62129454243881) (lf 990899680496353306) (lf 62129454243881) (lf 62129454243881)) (lf 94567060668460)) (node (node (lf 5435957263) (lf 123151745466422) (lf 5435957263) (lf 5435957263)) (node (lf 56630687899719) (lf 8191020979543525720078) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057660081) (lf 8560262118987189125158) (lf 132507057660081) (lf 132507057660081)) (lf 112159112216652)) (node (node (lf 6107389979) (lf 927853679196356684) (lf 6107389979) (lf 6107389979)) (node (lf 131406606508239) (lf 5903633724897170210836) (lf 131406606508239) (lf 131406606508239)) (lf 3490077) (lf 8264952087519248678956)) (node (node (lf 3825541157) (lf 123153356161110) (lf 3825541157) (lf 3825541157)) (node (lf 12765696389844702937114) (lf 7010483406417541988374) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3359067) (lf 112155286749230))) (node (node (node (lf 1630343) (lf 98962086985780) (lf 1630343) (lf 1630343)) (node (lf 66524279136309) (lf 6789095450437302304780) (lf 66524279136309) (lf 66524279136309)) (node (lf 614443) (lf 8560036935707285307424) (lf 614443) (lf 614443)) (lf 8926314542)) (node (node (lf 14027202705) (lf 138546787434550) (lf 14027202705) (lf 14027202705)) (node (lf 15638012103) (lf 6789095451536813932558) (lf 15638012103) (lf 15638012103)) (node (lf 8121131093) (lf 7969849224932702535736) (lf 8121131093) (lf 8121131093)) (lf 8926216276)) (node (node (lf 4228128795) (lf 113255469711438) (lf 4228128795) (lf 4228128795)) (node (lf 101553901350691461298454544) (lf 6125039689778361270292) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3244337) (lf 837764094462738476)) (node (node (lf 3154485291) (lf 1135039055815114842) (lf 3154485291) (lf 3154485291)) (node (lf 6376087639) (lf 8191147084731138834454) (lf 6376087639) (lf 6376087639)) (lf 3506535) (lf 102262634922030))) (node (node (node (lf 7379454317793767374980) (lf 1080962874132447284) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 2072763) (lf 8560009903114404757516) (lf 2072763) (lf 2072763)) (node (lf 8389501005) (lf 8560181050895361425440) (lf 8389501005) (lf 8389501005)) (lf 1026919680013271092)) (node (node (lf 98966248267908) (lf 9298086856935755857978) (lf 98966248267908) (lf 98966248267908)) (node (lf 12249124497688531386436) (lf 7010501416418004992014) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007675) (lf 8191327254005001420868) (lf 1007675) (lf 1007675)) (lf 9060532314)) (node (node (lf 6375858199) (lf 1080977168320561230) (lf 6375858199) (lf 6375858199)) (node (lf 8855446076609906966672) (lf 7674638249566820237332) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3391803) (lf 9298086849239174463532)) (node (node (lf 11879686285) (lf 693635713119502356) (lf 11879686285) (lf 11879686285)) (node (lf 123710025179345) (lf 8191327228716233981974) (lf 123710025179345) (lf 123710025179345)) (lf 3252619) (lf 138546787287086)))) (node (node (node (node (lf 1204357) (lf 138546787581998) (lf 1204357) (lf 1204357)) (node (lf 132503030833297) (lf 7010402336126691033100) (lf 132503030833297) (lf 132503030833297)) (node (lf 1062977070777794724) (lf 990888685379911706) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 94567060127788)) (node (node (lf 918828891648401540) (lf 113255335444534) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 13356277955) (lf 8560226075896518934540) (lf 13356277955) (lf 13356277955)) (node (lf 1974511) (lf 7231952430489609371686) (lf 1974511) (lf 1974511)) (lf 102263507550266)) (node (node (lf 12416393367) (lf 8855446063959214129210) (lf 12416393367) (lf 12416393367)) (node (lf 52232238784583) (lf 8560145012202737745934) (lf 52232238784583) (lf 52232238784583)) (lf 3547567) (lf 94561624244268)) (node (node (lf 6641602578041397330052) (lf 8053899348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 66526426882133) (lf 6493947550754970746902) (lf 66526426882133) (lf 66526426882133)) (lf 3293521) (lf 1026915281094344748))) (node (node (node (lf 565253) (lf 837768493582991412) (lf 565253) (lf 565253)) (node (lf 101167217803412) (lf 8559955859918876213260) (lf 101167217803412) (lf 101167217803412)) (node (lf 131957033566376) (lf 8191291202118238208026) (lf 131957033566376) (lf 131957033566376)) (lf 8925921326)) (node (node (lf 3288604689) (lf 123151745499190) (lf 3288604689) (lf 3288604689)) (node (lf 109964519030918) (lf 6493929531958414721038) (lf 109964519030918) (lf 109964519030918)) (node (lf 1085498367919390896) (lf 8560118009296671146032) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 112159112495180)) (node (node (lf 12483518610) (lf 112157031825484) (lf 12483518610) (lf 12483518610)) (node (lf 122609439662223) (lf 7674521155976508391444) (lf 122609439662223) (lf 122609439662223)) (lf 3522847) (lf 918828887084285996)) (node (node (lf 11342766245) (lf 8053899350) (lf 11342766245) (lf 11342766245)) (node (lf 15034196172) (lf 990879889018322966) (lf 15034196172) (lf 15034196172)) (lf 3490139) (lf 123151745204270))) (node (node (node (lf 1384583) (lf 1008905279020646452) (lf 1384583) (lf 1384583)) (node (lf 101716906541208) (lf 990876589812301836) (lf 101716906541208) (lf 101716906541208)) (node (lf 1941675) (lf 8560081971703559094304) (lf 1941675) (lf 1941675)) (lf 8926461998)) (node (node (lf 10403094675) (lf 918836584202731578) (lf 10403094675) (lf 10403094675)) (node (lf 14564335817) (lf 990876589946519566) (lf 14564335817) (lf 14564335817)) (node (lf 8389566517) (lf 8560181064089500958776) (lf 8389566517) (lf 8389566517)) (lf 131950321729620)) (node (node (lf 6375612439) (lf 1135020364117213262) (lf 6375612439) (lf 6375612439)) (node (lf 123709085573321) (lf 7674566191972782178324) (lf 123709085573321) (lf 123709085573321)) (lf 3424565) (lf 8855274919476792344620)) (node (node (lf 12550774955) (lf 1135030259722010720) (lf 12550774955) (lf 12550774955)) (node (lf 15034212558) (lf 7674674279463350894614) (lf 15034212558) (lf 15034212558)) (lf 3441003) (lf 1026932871938015278))) (node (node (node (lf 13624254603) (lf 9298239976024551850036) (lf 13624254603) (lf 13624254603)) (node (lf 2072749) (lf 990883186882166796) (lf 2072749) (lf 2072749)) (node (lf 16980517101) (lf 990910676015448096) (lf 16980517101) (lf 16980517101)) (lf 1135006071070359604)) (node (node (lf 84023517546404981246148614) (lf 102261427175482) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12249124497688531337228) (lf 990883187016384526) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980476124) (lf 8560289158177139441734) (lf 16980476124) (lf 16980476124)) (lf 1026943869269082208)) (node (node (lf 10551960982613441822734) (lf 123151745466452) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 6107603027) (lf 7010591491709087449108) (lf 6107603027) (lf 6107603027)) (lf 3522875) (lf 94566053740588)) (node (node (lf 26941189349415) (lf 120956346195990) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709890961569) (lf 6125039693076896153626) (lf 123709890961569) (lf 123709890961569)) (lf 3219847) (lf 8053768238)))) (node (node (node (node (lf 1204359) (lf 98961818304564) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 990869992742436876) (lf 3691421747) (lf 3691421747)) (node (lf 13208364209916567371846) (lf 7674674281662374150170) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 927836090164428844)) (node (node (lf 79174434898054) (lf 113257751363638) (lf 79174434898054) (lf 79174434898054)) (node (lf 55530505183301) (lf 5534689832924518449166) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856716849) (lf 8191183122324250886182) (lf 62129856716849) (lf 62129856716849)) (lf 1026922978548154426)) (node (node (lf 14563877013) (lf 8855464078357723643962) (lf 14563877013) (lf 14563877013)) (node (lf 100949364644900102929465414) (lf 990900779202691086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3260681) (lf 94563771727916)) (node (node (lf 88858040197222780681601030) (lf 138546787582036) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15034163400) (lf 7674539171474529533974) (lf 15034163400) (lf 15034163400)) (lf 3424597) (lf 1080958476622889004))) (node (node (node (lf 1613957) (lf 918833285667848244) (lf 1613957) (lf 1613957)) (node (lf 34638441930775) (lf 6789077436038792790028) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080992018976014504) (lf 8560262112390119358490) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 112159112134702)) (node (node (lf 10805715087) (lf 138546787336246) (lf 10805715087) (lf 10805715087)) (node (lf 7047028807) (lf 7969669057857863204878) (lf 7047028807) (lf 7047028807)) (node (lf 958547) (lf 7674737344151785357360) (lf 958547) (lf 958547)) (lf 113258758094926)) (node (node (lf 2214813709) (lf 112156226535500) (lf 2214813709) (lf 2214813709)) (node (lf 8781587041621250719886) (lf 6493947549655459119124) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3391789) (lf 94564040228908)) (node (node (lf 11879653541) (lf 138546787582038) (lf 11879653541) (lf 11879653541)) (node (lf 138553499295948) (lf 6789149499130388987926) (lf 138553499295948) (lf 138553499295948)) (lf 3391845) (lf 138546787041326))) (node (node (node (lf 1384581) (lf 98962892341300) (lf 1384581) (lf 1384581)) (node (lf 11585104751532957843482) (lf 6493974566855176880140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 130857723052202) (lf 8191183119025716002848) (lf 130857723052202) (lf 130857723052202)) (lf 98964972421172)) (node (node (lf 3556941843) (lf 918836585410691130) (lf 3556941843) (lf 3556941843)) (node (lf 6107537483) (lf 6493974567954688507918) (lf 6107537483) (lf 6107537483)) (node (lf 8121131097) (lf 1044956072177893432) (lf 8121131097) (lf 8121131097)) (lf 8926216278)) (node (node (lf 1812127759) (lf 113257751429198) (lf 1812127759) (lf 1812127759)) (node (lf 132505178595473) (lf 8560009907512451268628) (lf 132505178595473) (lf 132505178595473)) (lf 3424567) (lf 918828887755554860)) (node (node (lf 1417261) (lf 1135032458745266276) (lf 1417261) (lf 1417261)) (node (lf 6510338129) (lf 8560117995003019984918) (lf 6510338129) (lf 6510338129)) (lf 3285391) (lf 113255738097710))) (node (node (node (lf 11476885643) (lf 102260353220662) (lf 11476885643) (lf 11476885643)) (node (lf 4228341815) (lf 7674638245168773726220) (lf 4228341815) (lf 4228341815)) (node (lf 15906676941) (lf 1044956070567280672) (lf 15906676941) (lf 15906676941)) (lf 8926167094)) (node (node (lf 1253401) (lf 1008908577555529786) (lf 1253401) (lf 1253401)) (node (lf 121510062301381) (lf 990888684574605326) (lf 121510062301381) (lf 121510062301381)) (node (lf 15973728446) (lf 8560289163674697580624) (lf 15973728446) (lf 15973728446)) (lf 1080989263820882020)) (node (node (lf 15100813457) (lf 138546787303508) (lf 15100813457) (lf 15100813457)) (node (lf 12544308436063486623812) (lf 990899680093700116) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3342663) (lf 94564845797420)) (node (node (lf 34637770711055) (lf 120956614631450) (lf 34637770711055) (lf 34637770711055)) (node (lf 1013431976714698912) (lf 7674566195271317061658) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3441021) (lf 131948912263214)))) (node (node (node (node (lf 1597579) (lf 98964100005940) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 6493920523659648335884) (lf 29140480991253) (lf 29140480991253)) (node (lf 62129454243941) (lf 7674701303260138422298) (lf 62129454243941) (lf 62129454243941)) (lf 1026915281966759980)) (node (node (lf 1187857) (lf 123151745450038) (lf 1187857) (lf 1187857)) (node (lf 1026930679425286276) (lf 7010429358823966933006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7583965233) (lf 990896382766727206) (lf 7583965233) (lf 7583965233)) (lf 1135009369605242938)) (node (node (lf 7969822190145161576596) (lf 1080966173204283450) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 122609573945547) (lf 8191327224318187470862) (lf 122609573945547) (lf 122609573945547)) (lf 3408145) (lf 810742494550982700)) (node (node (lf 3288670247) (lf 8053801046) (lf 3288670247) (lf 3288670247)) (node (lf 123159866572952) (lf 8559982887014198624278) (lf 123159866572952) (lf 123159866572952)) (lf 3424599) (lf 1008905279020367918))) (node (node (node (lf 581639) (lf 927840484922605620) (lf 581639) (lf 581639)) (node (lf 11437260579666835947558) (lf 990874390789013516) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 909387) (lf 990882088712699936) (lf 909387) (lf 909387)) (lf 8926183470)) (node (node (lf 11879456909) (lf 1135030259721961526) (lf 11879456909) (lf 11879456909)) (node (lf 7047159881) (lf 5903651735997144842254) (lf 7047159881) (lf 7047159881)) (node (lf 679987) (lf 8560262124484747264048) (lf 679987) (lf 679987)) (lf 1080977169327194190)) (node (node (lf 156132798840844) (lf 112158239801420) (lf 156132798840844) (lf 156132798840844)) (node (lf 1712209) (lf 7969687075554907602964) (lf 1712209) (lf 1712209)) (lf 3440943) (lf 94566053494828)) (node (node (lf 15637815465) (lf 131948912361562) (lf 15637815465) (lf 15637815465)) (node (lf 6510338139) (lf 990883187553255446) (lf 6510338139) (lf 6510338139)) (lf 3359079) (lf 102260353220654))) (node (node (node (lf 1646737) (lf 1008905279423381556) (lf 1646737) (lf 1646737)) (node (lf 12550758555) (lf 7674566187574735667212) (lf 12550758555) (lf 12550758555)) (node (lf 7584194605) (lf 8191210140623480274976) (lf 7584194605) (lf 7584194605)) (lf 918833288956182580)) (node (node (lf 810731505810817156) (lf 927843783860142138) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13893197963) (lf 7969714093854136991758) (lf 13893197963) (lf 13893197963)) (node (lf 66527500640313) (lf 1044956072580546622) (lf 66527500640313) (lf 66527500640313)) (lf 131950455947350)) (node (node (lf 6375563279) (lf 113257751461966) (lf 6375563279) (lf 6375563279)) (node (lf 132506252353681) (lf 7010510426915794632724) (lf 132506252353681) (lf 132506252353681)) (lf 3227961) (lf 927836086876094508)) (node (node (lf 11068532857727317475340) (lf 1135039055815114854) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510223393) (lf 8191210135125922136086) (lf 6510223393) (lf 6510223393)) (lf 3424627) (lf 5772050478))) (node (node (node (lf 3020038157) (lf 102261426962486) (lf 3020038157) (lf 3020038157)) (node (lf 1564857) (lf 7010591487311040937996) (lf 1564857) (lf 1564857)) (node (lf 15906480301) (lf 990888686051000356) (lf 15906480301) (lf 15906480301)) (lf 131948911968263)) (node (node (lf 5972893719) (lf 1135009369000951866) (lf 5972893719) (lf 5972893719)) (node (lf 121509793800333) (lf 7305739393590442262542) (lf 121509793800333) (lf 121509793800333)) (lf 8121098337) (lf 131950455947366)) (node (node (lf 11208532131) (lf 138546787336276) (lf 11208532131) (lf 11208532131)) (node (lf 52232775720983) (lf 8191291198819703324692) (lf 52232775720983) (lf 52232775720983)) (lf 3490125) (lf 1026915279752085548)) (node (node (lf 1450033) (lf 972881979761164350) (lf 1450033) (lf 1450033)) (node (lf 843875) (lf 8560009910810986151962) (lf 843875) (lf 843875)) (lf 3383707) (lf 123153356161070))))) (node (node (node (node (node (lf 548883) (lf 138546787434542) (lf 548883) (lf 548883)) (node (lf 11216124826914795094032) (lf 5903597691702104670220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 107598678076771388835266596) (lf 990883187821690906) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 810742499852582956)) (node (node (lf 774698310208405636) (lf 112155958018102) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515681) (lf 990900779068473356) (lf 1515681) (lf 1515681)) (node (lf 7449927759) (lf 990888686185218086) (lf 7449927759) (lf 7449927759)) (lf 138547391594550)) (node (node (lf 5973155865) (lf 102262635184186) (lf 5973155865) (lf 5973155865)) (node (lf 8707854107422429315212) (lf 7969849201842958352398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3416479) (lf 131949449314311)) (node (node (lf 55528894341157) (lf 125351171489876) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617996332616565440534) (lf 1044956069761974292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3490127) (lf 1008900882584829996))) (node (node (node (lf 106501) (lf 837768492777685044) (lf 106501) (lf 106501)) (node (lf 12416622757) (lf 7969660049559096819724) (lf 12416622757) (lf 12416622757)) (node (lf 66527500755017) (lf 990900780007997466) (lf 66527500755017) (lf 66527500755017)) (lf 1135001673023848492)) (node (node (lf 2214731789) (lf 131948912230454) (lf 2214731789) (lf 2214731789)) (node (lf 56630687948871) (lf 8559955861018387841038) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789224625) (lf 7674674293757002055728) (lf 132506789224625) (lf 132506789224625)) (lf 112159112249420)) (node (node (lf 6107389979) (lf 112155958083660) (lf 6107389979) (lf 6107389979)) (node (lf 122609573945487) (lf 6789077440436839301140) (lf 122609573945487) (lf 122609573945487)) (lf 3522845) (lf 810742498980167724)) (node (node (lf 3825606697) (lf 1135030259721961558) (lf 3825606697) (lf 3825606697)) (node (lf 12765696388194831515674) (lf 7305631311597431685142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391835) (lf 113254932594734))) (node (node (node (lf 79791760605869320014184452) (lf 1080962874132299828) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 66524279119897) (lf 7010456379322219577356) (lf 66524279119897) (lf 66524279119897)) (node (lf 109412288176133264657432618) (lf 7674638256163890004000) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 9060532270)) (node (node (lf 1543675923) (lf 131949449314358) (lf 1543675923) (lf 1543675923)) (node (lf 14027399365) (lf 7010456380421731205134) (lf 14027399365) (lf 14027399365)) (node (lf 8121131061) (lf 990896383974686776) (lf 8121131061) (lf 8121131061)) (lf 123154228576340)) (node (node (lf 6375612443) (lf 113255738146894) (lf 6375612443) (lf 6375612443)) (node (lf 101553901350691461164236816) (lf 6493974571253223391252) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3260721) (lf 837764094731173932)) (node (node (lf 3959791659) (lf 138546787582042) (lf 3959791659) (lf 3959791659)) (node (lf 6376087631) (lf 8560081966206000955414) (lf 6376087631) (lf 6376087631)) (lf 3539303) (lf 1135009369000722478))) (node (node (node (lf 9597722763) (lf 98964100399156) (lf 9597722763) (lf 9597722763)) (node (lf 16980074677) (lf 990882087370522636) (lf 16980074677) (lf 16980074677)) (node (lf 8389500973) (lf 990906277968871456) (lf 8389500973) (lf 8389500973)) (lf 98964972814388)) (node (node (lf 1237015) (lf 102260353433658) (lf 1237015) (lf 1237015)) (node (lf 12248998395249496195084) (lf 7674584203072756809742) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2072701) (lf 8560262135479863541828) (lf 2072701) (lf 2072701)) (lf 131950321729626)) (node (node (lf 6375858191) (lf 9298239990318203011150) (lf 6375858191) (lf 6375858191)) (node (lf 8855446076609906933904) (lf 990888684977258516) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3440955) (lf 94563772039212)) (node (node (lf 130304007577741) (lf 855765299705135124) (lf 130304007577741) (lf 130304007577741)) (node (lf 123710025179297) (lf 8560262110191096102934) (lf 123710025179297) (lf 123710025179297)) (lf 3375481) (lf 6040502318)))) (node (node (node (node (lf 1335429) (lf 837768490630168628) (lf 1335429) (lf 1335429)) (node (lf 16174686377) (lf 7305550241306580729868) (lf 16174686377) (lf 16174686377)) (node (lf 127558718357668) (lf 8191147086930162090010) (lf 127558718357668) (lf 127558718357668)) (lf 837764097616855084)) (node (node (lf 3154255887) (lf 113255469662262) (lf 3154255887) (lf 3154255887)) (node (lf 13624729795) (lf 990910674673270796) (lf 13624729795) (lf 13624729795)) (node (lf 16175194319) (lf 7674674288259443916838) (lf 16175194319) (lf 16175194319)) (lf 102263507599418)) (node (node (lf 14563877015) (lf 1008908579166224442) (lf 14563877015) (lf 14563877015)) (node (lf 44535523106831) (lf 7305793436785970806798) (lf 44535523106831) (lf 44535523106831)) (lf 3383707) (lf 918828887084220460)) (node (node (lf 8412526040113556504708) (lf 138546787434580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48934106603545) (lf 6789095455934860443670) (lf 48934106603545) (lf 48934106603545)) (lf 3342673) (lf 9298185928430976794668))) (node (node (node (lf 1155205) (lf 8855274923874838855732) (lf 1155205) (lf 1155205)) (node (lf 34638441930803) (lf 5682272791614206427148) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080992018976014504) (lf 8560226083593100328986) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 9060139054)) (node (node (lf 5436088337) (lf 6845841462) (lf 5436088337) (lf 5436088337)) (node (lf 113263121064070) (lf 6789077437138304417806) (lf 113263121064070) (lf 113263121064070)) (node (lf 1085498367650955440) (lf 990896383437815856) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1135019265209892940)) (node (node (lf 12483518602) (lf 1080976068271833164) (lf 12483518602) (lf 12483518602)) (node (lf 131406606491791) (lf 7969669061156398088212) (lf 131406606491791) (lf 131406606491791)) (lf 3162407) (lf 927836086473244716)) (node (node (lf 11879653543) (lf 138546787434582) (lf 11879653543) (lf 11879653543)) (node (lf 16913268957) (lf 8191075027137100775446) (lf 16913268957) (lf 16913268957)) (lf 3539291) (lf 6845546542))) (node (node (node (lf 1646727) (lf 1080962874132316212) (lf 1646727) (lf 1646727)) (node (lf 1531963) (lf 8191048000041778364428) (lf 1531963) (lf 1531963)) (node (lf 1958091) (lf 7305739403486046912544) (lf 1958091) (lf 1958091)) (lf 9060679726)) (node (node (lf 10403111059) (lf 918836584336949306) (lf 10403111059) (lf 10403111059)) (node (lf 15638077641) (lf 8191048001141289992206) (lf 15638077641) (lf 15638077641)) (node (lf 7852564565) (lf 8560226100085774745656) (lf 7852564565) (lf 7852564565)) (lf 8926462036)) (node (node (lf 4228128783) (lf 113255738163278) (lf 4228128783) (lf 4228128783)) (node (lf 132505178595529) (lf 7969714097152671875092) (lf 132505178595529) (lf 132505178595529)) (lf 3473717) (lf 837764096744439852)) (node (node (lf 12550758563) (lf 1080987063925211232) (lf 12550758563) (lf 12550758563)) (node (lf 1843297) (lf 7969822184643240591382) (lf 1843297) (lf 1843297)) (lf 3457387) (lf 112158239719470))) (node (node (node (lf 10403045515) (lf 918836583665713206) (lf 10403045515) (lf 10403045515)) (node (lf 138550948823212) (lf 8560036924712169029644) (lf 138550948823212) (lf 138550948823212)) (node (lf 16175177933) (lf 8191327234213792120864) (lf 16175177933) (lf 16175177933)) (lf 102263507337270)) (node (node (lf 83573018345606) (lf 1080966172667183162) (lf 83573018345606) (lf 83573018345606)) (node (lf 121510062301387) (lf 8560036925811680657422) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958111) (lf 990910679236673616) (lf 1958111) (lf 1958111)) (lf 1026943869403299936)) (node (node (lf 1318945) (lf 6845808724) (lf 1318945) (lf 1318945)) (node (lf 6107619411) (lf 990893083023835156) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 94564040491052)) (node (node (lf 34637904994343) (lf 828747000475746330) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709890896033) (lf 6493974574551758274586) (lf 123709890896033) (lf 123709890896033)) (lf 3375485) (lf 138546787303470)))) (node (node (node (node (lf 1335431) (lf 98962086740020) (lf 1335431) (lf 1335431)) (node (lf 3959857203) (lf 8190993956846249820172) (lf 3959857203) (lf 3959857203)) (node (lf 13208364209916567371814) (lf 7969822186842263846938) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 94566926155820)) (node (node (lf 927820697673220230) (lf 1135020364117164086) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 55531042086981) (lf 5682263785514463297550) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161873) (lf 8560118003799113007142) (lf 7584161873) (lf 7584161873)) (lf 1080966174076698682)) (node (node (lf 12416458905) (lf 1080966172667330618) (lf 12416458905) (lf 12416458905)) (node (lf 100949364644900102929465358) (lf 8191246159524894654478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3293449) (lf 1026915279751725100)) (node (node (lf 92370185240710) (lf 123151745499222) (lf 92370185240710) (lf 92370185240710)) (node (lf 123159866572952) (lf 7969687076654419230742) (lf 123159866572952) (lf 123159866572952)) (lf 3490133) (lf 1135001672419835948))) (node (node (node (lf 122887) (lf 918833285802065972) (lf 122887) (lf 122887)) (node (lf 31339772698647) (lf 7010438364923710062604) (lf 31339772698647) (lf 31339772698647)) (node (lf 893027) (lf 999920073890840602) (lf 893027) (lf 893027)) (lf 113258623778862)) (node (node (lf 11879456911) (lf 1026943867054456886) (lf 11879456911) (lf 11879456911)) (node (lf 5436416069) (lf 990874390923231246) (lf 5436416069) (lf 5436416069)) (node (lf 958515) (lf 8560181059691454447664) (lf 958515) (lf 958515)) (lf 113258623975502)) (node (node (lf 1812111373) (lf 1008918473160179788) (lf 1812111373) (lf 1812111373)) (node (lf 8781650092566125297806) (lf 6789095454835348815892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3440941) (lf 1008900880973873196)) (node (node (lf 12416524453) (lf 1080987063388209242) (lf 12416524453) (lf 12416524453)) (node (lf 1826911) (lf 7010510428015306260502) (lf 1826911) (lf 1826911)) (lf 3424613) (lf 918836583665713198))) (node (node (node (lf 1646725) (lf 1080962874132348980) (lf 1646725) (lf 1646725)) (node (lf 11585104749883086422042) (lf 6789122472035066576908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1941613) (lf 8560118000500578123808) (lf 1941613) (lf 1941613)) (lf 98965106638900)) (node (node (lf 3556974613) (lf 918836586618650682) (lf 3556974613) (lf 3556974613)) (node (lf 6107553867) (lf 6789122473134578204686) (lf 6107553867) (lf 6107553867)) (node (lf 8121032793) (lf 8560289150480558047288) (lf 8121032793) (lf 8121032793)) (lf 9060434006)) (node (node (lf 4228079639) (lf 1135020364117229646) (lf 4228079639) (lf 4228079639)) (node (lf 123709085556937) (lf 7969732111551181389844) (lf 123709085556937) (lf 123709085556937)) (lf 3473719) (lf 918828888829296684)) (node (node (lf 26941055082509) (lf 9298240002412830916708) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510338081) (lf 7674701301061115166742) (lf 6510338081) (lf 6510338081)) (lf 3482023) (lf 1080977167783411758))) (node (node (node (lf 13624369291) (lf 102260621656118) (lf 13624369291) (lf 13624369291)) (node (lf 4228341807) (lf 990888684440387596) (lf 4228341807) (lf 4228341807)) (node (lf 15906676909) (lf 8560289137286418513952) (lf 15906676909) (lf 15906676909)) (lf 125353251864630)) (node (node (lf 1677910037) (lf 102261427191866) (lf 1677910037) (lf 1677910037)) (node (lf 130306960662733) (lf 8191147080333092323342) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389599345) (lf 999920078051590232) (lf 8389599345) (lf 8389599345)) (lf 125353252028516)) (node (node (lf 123156108083344) (lf 6845841492) (lf 123156108083344) (lf 123156108083344)) (node (lf 12544308436063486623764) (lf 8560172037099036901396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3375437) (lf 94566053756972)) (node (node (lf 91277957943850287122169894) (lf 1044926379995193382) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1013431976446263456) (lf 7969714100451206758426) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473789) (lf 8053801006)))) (node (node (node (node (lf 1335443) (lf 1135006070465806388) (lf 1335443) (lf 1335443)) (node (lf 31339638464533) (lf 6789068428839538032652) (lf 31339638464533) (lf 31339638464533)) (node (lf 66527500755045) (lf 7969849208440028119066) (lf 66527500755045) (lf 66527500755045)) (lf 94567060521004)) (node (node (lf 1140973581) (lf 131948912214070) (lf 1140973581) (lf 1140973581)) (node (lf 1026932878448541828) (lf 7674512145478718750734) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192074449) (lf 8560145025396877279270) (lf 132507192074449) (lf 132507192074449)) (lf 1135009369739460666)) (node (node (lf 1269787) (lf 9298239979323086733370) (lf 1269787) (lf 1269787)) (node (lf 114912858300559) (lf 999920073085534222) (lf 114912858300559) (lf 114912858300559)) (lf 3162391) (lf 6862999537914772619308)) (node (node (lf 3825541159) (lf 138546787336278) (lf 3825541159) (lf 3825541159)) (node (lf 123159866572952) (lf 6125039690877872898070) (lf 123159866572952) (lf 123159866572952)) (lf 3473751) (lf 1080962874132037678))) (node (node (node (lf 1171591) (lf 8855364995867386429492) (lf 1171591) (lf 1171591)) (node (lf 11437260579666835947542) (lf 8191029985643268849676) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 909355) (lf 6789149504627947126816) (lf 909355) (lf 909355)) (lf 9060401198)) (node (node (lf 14026940557) (lf 1080989262411497526) (lf 14026940557) (lf 14026940557)) (node (lf 13490512069) (lf 6051225688587089690638) (lf 13490512069) (lf 13490512069)) (node (lf 13651140117477859147826) (lf 1044956071641022512) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 113258624122958)) (node (node (lf 156132396138508) (lf 1135019264605601868) (lf 156132396138508) (lf 156132396138508)) (node (lf 62127843434573) (lf 990876590349172756) (lf 62127843434573) (lf 62127843434573)) (lf 3457327) (lf 1135001672419295276)) (node (node (lf 15637881001) (lf 8053899354) (lf 15637881001) (lf 15637881001)) (node (lf 6510338135) (lf 8560036930209727168534) (lf 6510338135) (lf 6510338135)) (lf 3408231) (lf 102260621656110))) (node (node (node (lf 1384601) (lf 8855446060660679245876) (lf 1384601) (lf 1384601)) (node (lf 104466155389082) (lf 7969714092754625363980) (lf 104466155389082) (lf 104466155389082)) (node (lf 8389501029) (lf 8560145022098342395936) (lf 8389501029) (lf 8389501029)) (lf 98964972666932)) (node (node (lf 83572884127876) (lf 8265069188806141919290) (lf 83572884127876) (lf 83572884127876)) (node (lf 927853687049044106) (lf 990879888481452046) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13872496542763149099064) (lf 7674737355146901635140) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 8926462038)) (node (node (lf 6375858203) (lf 1135020364117262414) (lf 6375858203) (lf 6375858203)) (node (lf 8855446076609906966728) (lf 990883187419037716) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3277113) (lf 927836087010312236)) (node (node (lf 97318390292621) (lf 138546787582054) (lf 97318390292621) (lf 97318390292621)) (node (lf 123710025212121) (lf 8560145016600784257046) (lf 123710025212121) (lf 123710025212121)) (lf 3473779) (lf 6040485934))) (node (node (node (lf 5167521805) (lf 1080966172666970166) (lf 5167521805) (lf 5167521805)) (node (lf 1564849) (lf 990893082486964236) (lf 1564849) (lf 1564849)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999)) (lf 131950455947318)) (node (node (lf 2214797333) (lf 1008908577555562554) (lf 2214797333) (lf 2214797333)) (node (lf 130306960629901) (lf 7674674275065304383502) (lf 130306960629901) (lf 130306960629901)) (lf 211114555015280) (lf 8926462054)) (node (node (lf 11476967587) (lf 123152148201556) (lf 11476967587) (lf 11476967587)) (node (lf 48934106488855) (lf 8560226080294565445652) (lf 48934106488855) (lf 48934106488855)) (lf 3539277) (lf 1080958476085837868)) (node (node (lf 26941189365777) (lf 120959030550590) (lf 26941189365777) (lf 26941189365777)) (node (lf 1876069) (lf 990882088310046746) (lf 1876069) (lf 1876069)) (lf 3244417) (lf 1135030259721961518))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131949449314350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914660876304) (lf 6124958620587021942796) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 129757943210180) (lf 7010555466210603302938) (lf 129757943210180) (lf 129757943210180)) (lf 810742499986800684)) (node (node (lf 918813498284261508) (lf 112156226453558) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1450145) (lf 990906276626694156) (lf 1450145) (lf 1450145)) (node (lf 7449927727) (lf 8560081975002093977638) (lf 7449927727) (lf 7449927727)) (lf 138547525812278)) (node (node (lf 10268893333) (lf 1135009369000984634) (lf 10268893333) (lf 10268893333)) (node (lf 8707854109071898083468) (lf 990896381156114446) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3449251) (lf 1135039056419192944)) (node (node (lf 125905692598437) (lf 125352379449428) (lf 125905692598437) (lf 125905692598437)) (node (lf 1777753) (lf 5903651740395191353366) (lf 1777753) (lf 1777753)) (lf 3211601) (lf 1026915279886385196))) (node (node (node (lf 172037) (lf 8264979113515059462196) (lf 172037) (lf 172037)) (node (lf 12416622741) (lf 990873291277369356) (lf 12416622741) (lf 12416622741)) (node (lf 66528037642341) (lf 8191246166121964421146) (lf 66528037642341) (lf 66528037642341)) (lf 1135001673158066220)) (node (node (lf 3288473613) (lf 8053768246) (lf 3288473613) (lf 3288473613)) (node (lf 98530627489893313900199942) (lf 5682272792713718054926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1085498367919587536) (lf 7969822198936891752496) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1026932874152804428)) (node (node (lf 102264984453258) (lf 112156226519116) (lf 102264984453258) (lf 102264984453258)) (node (lf 131405666967695) (lf 7010438369321756573716) (lf 131405666967695) (lf 131405666967695)) (lf 3408159) (lf 9297969755648862617644)) (node (node (lf 7046832169) (lf 125352379449430) (lf 7046832169) (lf 7046832169)) (node (lf 104576584825607806998102042) (lf 7674566193072293806102) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3440987) (lf 5771804718))) (node (node (node (lf 1187975) (lf 98964100251700) (lf 1187975) (lf 1187975)) (node (lf 11511025036863824265240) (lf 7674539165976971395084) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1958125) (lf 990888685782564896) (lf 1958125) (lf 1958125)) (lf 131950321729582)) (node (node (lf 1812127763) (lf 1135039055815114806) (lf 1812127763) (lf 1812127763)) (node (lf 14564270277) (lf 7674539167076483022862) (lf 14564270277) (lf 14564270277)) (node (lf 8389566565) (lf 7969885253729721565240) (lf 8389566565) (lf 8389566565)) (lf 125353251864660)) (node (node (lf 2214780943) (lf 1080977167783460942) (lf 2214780943) (lf 2214780943)) (node (lf 123709085573325) (lf 6789122476433113088020) (lf 123709085573325) (lf 123709085573325)) (lf 3309873) (lf 8412553061706957799468)) (node (node (lf 3959808043) (lf 1080987063388258400) (lf 3959808043) (lf 3959808043)) (node (lf 6376054863) (lf 7010591492808599076886) (lf 6376054863) (lf 6376054863)) (lf 3359083) (lf 112155823800366))) (node (node (node (lf 10403029131) (lf 1135006070466199604) (lf 10403029131) (lf 10403029131)) (node (lf 1482925) (lf 8560027917512914272268) (lf 1482925) (lf 1482925)) (node (lf 7315497005) (lf 8191291205416773091360) (lf 7315497005) (lf 7315497005)) (lf 1080962875541815348)) (node (node (lf 5838675991) (lf 102260621869114) (lf 5838675991) (lf 5838675991)) (node (lf 12249124497688531386380) (lf 8560027918612425900046) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1711436586065756268) (lf 8560226107782356140102) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 8926462042)) (node (node (lf 10551960982613844508694) (lf 1135020364117508174) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8855446076609772716176) (lf 8191147083631627206676) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3473723) (lf 94564040474668)) (node (node (lf 15906218125) (lf 120956211978260) (lf 15906218125) (lf 15906218125)) (node (lf 123710025113761) (lf 999920073622405142) (lf 123710025113761) (lf 123710025113761)) (lf 3449251) (lf 123151745466414)))) (node (node (node (node (lf 1597573) (lf 918833285130797108) (lf 1597573) (lf 1597573)) (node (lf 16174686353) (lf 7674485122781442850828) (lf 16174686353) (lf 16174686353)) (node (lf 129757741613220) (lf 8560081968405024210970) (lf 129757741613220) (lf 129757741613220)) (lf 837764097751072812)) (node (node (lf 5301739535) (lf 113255738097718) (lf 5301739535) (lf 5301739535)) (node (lf 1613893) (lf 999920072951316492) (lf 1613893) (lf 1613893)) (node (lf 1958095) (lf 7969822193439333613606) (lf 1958095) (lf 1958095)) (lf 102263641817146)) (node (node (lf 10805780629) (lf 9298167921729048674362) (lf 10805780629) (lf 10805780629)) (node (lf 52232238784527) (lf 7674728318260832927758) (lf 52232238784527) (lf 52232238784527)) (lf 3178761) (lf 927836086473179180)) (node (node (lf 1368103) (lf 131949449314388) (lf 1368103) (lf 1368103)) (node (lf 66526963769431) (lf 7010456384819777716246) (lf 66526963769431) (lf 66526963769431)) (lf 3375445) (lf 1080958476085936172))) (node (node (node (lf 1220741) (lf 837768494790950964) (lf 1220741) (lf 1220741)) (node (lf 31339772796967) (lf 5903633720499123699724) (lf 31339772796967) (lf 31339772796967)) (node (lf 128108407095464) (lf 990910675612794906) (lf 128108407095464) (lf 128108407095464)) (lf 102263507337262)) (node (node (lf 82209907429036952849072140) (lf 131948912263222) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 5436416071) (lf 7010438366023221690382) (lf 5436416071) (lf 5436416071)) (node (lf 1085497268139327664) (lf 990899681972748336) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1135019265344110668)) (node (node (lf 102264984453258) (lf 112158239785036) (lf 102264984453258) (lf 102264984453258)) (node (lf 8781650092566125297862) (lf 990874391325884436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3309863) (lf 94563637575724)) (node (node (lf 12416524455) (lf 131949449314390) (lf 12416524455) (lf 12416524455)) (node (lf 138553499295948) (lf 8560009908611962896406) (lf 138553499295948) (lf 138553499295948)) (lf 3318163) (lf 131948911968302))) (node (node (node (lf 1187973) (lf 98964100268084) (lf 1187973) (lf 1187973)) (node (lf 11585104751532957909034) (lf 8559982881516640485388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1958059) (lf 7674674284960909033504) (lf 1958059) (lf 1958059)) (lf 138547391594542)) (node (node (lf 84672462880915) (lf 918836584605384762) (lf 84672462880915) (lf 84672462880915)) (node (lf 15638143177) (lf 8559982882616152113166) (lf 15638143177) (lf 15638143177)) (node (lf 7852564533) (lf 990910677626060856) (lf 7852564533) (lf 7852564533)) (lf 138547391594580)) (node (node (lf 6375612431) (lf 113256543469646) (lf 6375612431) (lf 6375612431)) (node (lf 132506252353743) (lf 990879888884105236) (lf 132506252353743) (lf 132506252353743)) (lf 3506485) (lf 9297996777246626889772)) (node (node (lf 12550758539) (lf 9298240000213807661152) (lf 12550758539) (lf 12550758539)) (node (lf 6510338137) (lf 990893083158052886) (lf 6510338137) (lf 6510338137)) (lf 3506539) (lf 113255335444526))) (node (node (node (lf 11476787339) (lf 927843783054671926) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 7010555458514021908492) (lf 1564735) (lf 1564735)) (node (lf 16175177901) (lf 8560262115688654241824) (lf 16175177901) (lf 16175177901)) (lf 102263641554998)) (node (node (lf 10201784454) (lf 102262635135034) (lf 10201784454) (lf 10201784454)) (node (lf 114912724082829) (lf 7010555459613533536270) (lf 114912724082829) (lf 114912724082829)) (node (lf 1827007) (lf 8560262142076933308496) (lf 1827007) (lf 1827007)) (lf 123154228772960)) (node (node (lf 794657) (lf 131948912230484) (lf 794657) (lf 794657)) (node (lf 48933972369429) (lf 990896381558767636) (lf 48933972369429) (lf 48933972369429)) (lf 3547567) (lf 1008900880974135340)) (node (node (lf 26941189316623) (lf 855768598240018458) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709622460577) (lf 6789122479731647971354) (lf 123709622460577) (lf 123709622460577)) (lf 3391869) (lf 123151745499182)))) (node (node (node (node (lf 1204363) (lf 1008905279020384308) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 5903624713299868942348) (lf 3959873587) (lf 3959873587)) (node (lf 13208364209366475784230) (lf 990893083426488346) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 94563637493767)) (node (node (lf 113259362508934) (lf 5772050486) (lf 113259362508934) (lf 113259362508934)) (node (lf 125907840311491) (lf 5903624714399380570126) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584161841) (lf 7674701309857208188966) (lf 7584161841) (lf 7584161841)) (lf 102263507845178)) (node (node (lf 14563942553) (lf 102262635282490) (lf 14563942553) (lf 14563942553)) (node (lf 100949364644900102929432590) (lf 8560226076996030562318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3326217) (lf 1080958476085477420)) (node (node (lf 11275657350) (lf 6845841494) (lf 11275657350) (lf 11275657350)) (node (lf 15034163352) (lf 990876590483390486) (lf 15034163352) (lf 15034163352)) (lf 3359063) (lf 837768490630152238))) (node (node (node (lf 188423) (lf 8855355988668131672116) (lf 188423) (lf 188423)) (node (lf 34638307680279) (lf 7674521151578461880332) (lf 34638307680279) (lf 34638307680279)) (node (lf 893003) (lf 1044956070164627482) (lf 893003) (lf 893003)) (lf 8926167086)) (node (node (lf 14026940559) (lf 1080987063388209206) (lf 14026940559) (lf 14026940559)) (node (lf 5973352521) (lf 8191029986742780477454) (lf 5973352521) (lf 5973352521)) (node (lf 811091) (lf 990906279042613296) (lf 811091) (lf 811091)) (lf 113258758193230)) (node (node (lf 2214764557) (lf 112157031841868) (lf 2214764557) (lf 2214764557)) (node (lf 8781650092566125265038) (lf 7010456383720266088468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3457325) (lf 1026915279751790636)) (node (node (lf 15637749925) (lf 123153356161114) (lf 15637749925) (lf 15637749925)) (node (lf 53332690034775) (lf 7674593214670058078230) (lf 53332690034775) (lf 53332690034775)) (lf 3457381) (lf 927843783054671918))) (node (node (node (lf 1253521) (lf 98964100300852) (lf 1253521) (lf 1253521)) (node (lf 94905178124557991190806554) (lf 7010483400919983849484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7584194661) (lf 7674701306558673305632) (lf 7584194661) (lf 7584194661)) (lf 837768495663366196)) (node (node (lf 5704687637) (lf 927843783457488954) (lf 5704687637) (lf 5704687637)) (node (lf 13893214411) (lf 7010483402019495477262) (lf 13893214411) (lf 13893214411)) (node (lf 8121032761) (lf 8560226103384309628990) (lf 8121032761) (lf 8121032761)) (lf 125353251864662)) (node (node (lf 6375563287) (lf 113256543502414) (lf 6375563287) (lf 6375563287)) (node (lf 132506252353741) (lf 8560027921910960783380) (lf 132506252353741) (lf 132506252353741)) (lf 3522871) (lf 8855355984270085161004)) (node (node (lf 11068532859376786292772) (lf 1135032458745413732) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510288977) (lf 7969849206241004863510) (lf 6510288977) (lf 6510288977)) (lf 3359091) (lf 113257751363630))) (node (node (node (lf 1155085) (lf 1008908577555300406) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 8191147079233580695564) (lf 4228309039) (lf 4228309039)) (node (lf 16980484301) (lf 6789149506826970382372) (lf 16980484301) (lf 16980484301)) (lf 131948911968261)) (node (node (lf 2214797335) (lf 1080966172667199546) (lf 2214797335) (lf 2214797335)) (node (lf 121510062301325) (lf 8560081961807954444302) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389599329) (lf 1044956074325377112) (lf 8389599329) (lf 8389599329)) (lf 1135032459349426276)) (node (node (lf 2617548835) (lf 131948912263252) (lf 2617548835) (lf 2617548835)) (node (lf 12544308434414017740820) (lf 990900779605344276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3440973) (lf 1135001672419557420)) (node (node (lf 91277957943850287122169870) (lf 120958627897400) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1013430876934635680) (lf 990879889286758426) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3506557) (lf 138546787336238)))) (node (node (node (node (lf 1597587) (lf 7527109350565335220276) (lf 1597587) (lf 1597587)) (node (lf 11363716797751741530148) (lf 7010429357724455305228) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 66528037642343) (lf 990896381961420826) (lf 66528037642343) (lf 66528037642343)) (lf 1080958477495304236)) (node (node (lf 2214731791) (lf 8053751862) (lf 2214731791) (lf 2214731791)) (node (lf 1026932878649892996) (lf 7969660050658608447502) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132507191877809) (lf 8191237165519779430438) (lf 132507191877809) (lf 132507191877809)) (lf 927853682350473292)) (node (node (lf 483355) (lf 1135009369001230394) (lf 483355) (lf 483355)) (node (lf 122609573945543) (lf 1044956069359321102) (lf 122609573945543) (lf 122609573945543)) (lf 3277079) (lf 810742496564248620)) (node (node (lf 7046766631) (lf 123152148201558) (lf 7046766631) (lf 7046766631)) (node (lf 12765696389844703002698) (lf 6493974572352735019030) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3490135) (lf 98964099989550))) (node (node (node (lf 1237127) (lf 927840487338524724) (lf 1237127) (lf 1237127)) (node (lf 11437260579116744491030) (lf 6125012663782550487052) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 811083) (lf 7010510433512864399392) (lf 811083) (lf 811083)) (lf 8926216238)) (node (node (lf 11879587985) (lf 131948912361526) (lf 11879587985) (lf 11879587985)) (node (lf 14027399367) (lf 6125012664882062114830) (lf 14027399367) (lf 14027399367)) (node (lf 8389599349) (lf 8560289146082511536176) (lf 8389599349) (lf 8389599349)) (lf 1135020364721520718)) (node (node (lf 2214813719) (lf 112158239834188) (lf 2214813719) (lf 2214813719)) (node (lf 62128917192783) (lf 8191048004439824875540) (lf 62128917192783) (lf 62128917192783)) (lf 3506479) (lf 7527109346167288709164)) (node (node (lf 8560118009301034123428) (lf 138546787434586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6510338127) (lf 7010555464011580047382) (lf 6510338127) (lf 6510338127)) (lf 3424615) (lf 1008908577555300398))) (node (node (node (lf 1646745) (lf 1008905280631341108) (lf 1646745) (lf 1646745)) (node (lf 1532085) (lf 990879888347234316) (lf 1532085) (lf 1532085)) (node (lf 7315693645) (lf 990899680899006496) (lf 7315693645) (lf 7315693645)) (lf 98964972683316)) (node (node (lf 810731505810817156) (lf 927843784665448506) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1679437) (lf 8191075022739054264334) (lf 1679437) (lf 1679437)) (node (lf 1024123) (lf 8191246189211708604484) (lf 1024123) (lf 1024123)) (lf 138547391594582)) (node (node (lf 4228046863) (lf 113257751560270) (lf 4228046863) (lf 4228046863)) (node (lf 8265082710607389065360) (lf 8560036929110215540756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3309881) (lf 8412643133699505373228)) (node (node (lf 11611234445) (lf 1135039055815180400) (lf 11611234445) (lf 11611234445)) (node (lf 123710025212113) (lf 8560226081394077073430) (lf 123710025212113) (lf 123710025212113)) (lf 3506547) (lf 123151745450030))) (node (node (node (lf 5167751181) (lf 102262634922038) (lf 5167751181) (lf 5167751181)) (node (lf 1564833) (lf 7231979437793722482700) (lf 1564833) (lf 1564833)) (node (lf 7584211047) (lf 8560172045895129923620) (lf 7584211047) (lf 7584211047)) (lf 8053506053)) (node (node (lf 3825410069) (lf 1026922976333479994) (lf 3825410069) (lf 3825410069)) (node (lf 8117504253868195217548) (lf 8191183109130111352846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 211114554949728) (lf 138547391594598)) (node (node (lf 11476983971) (lf 1080987063388209236) (lf 11476983971) (lf 11476983971)) (node (lf 47834326425623) (lf 990910675210141716) (lf 47834326425623) (lf 47834326425623)) (lf 3408207) (lf 94566053789740)) (node (node (lf 62125695688749) (lf 1044942873944719428) (lf 62125695688749) (lf 62125695688749)) (node (lf 57731139018789) (lf 6494001596149522546714) (lf 57731139018789) (lf 57731139018789)) (lf 3309953) (lf 1080989262411497518))))))
set_option maxRecDepth 524288 in
private def p18683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc24b849b199a2c5c69780930546006c1558ce6903b015c40e8d4f021203c400b80931962335c24a8c4515e205046044cd7981e312c0a08af6996331a424b849b162e05046164ca389ea065c0778063013620743d888c10cfe1a0c651812d0842108c24a8ca519ae2f02096c81d195632e46438bc5033a03e469782af056a32d40968cb0994703bc40e8b5903da125c6514cd781f234ba651c0ef09f2126c45c8bdf19ae05cc13c8c69027e04ac616481d903a35e424a8c83194a08d45e0481d96b2125c24d8ccd046a2f7a2edc09300de01c4229437f832e10c42ed837f13b6202446389df103a06440868ca109ae13546474ca1992a1364651437f86fe202c46489dd03222d64643849519052d6624b8ca086ff015c1bf8b59022e04346d988c3083e2f14625813f028e303c57b806d01252d6656784d7092a3292567ccab09b232ea1bfc05716b21ecc46181ff083e1cf465081ef03da0dfc6a780f1002e09840498881023e2b3a1bfc1ff0e7a230c1bf88a896b3015c6d68805135a07fc07487911b62353c084810701e2005c13382610126219c48c8243023e2d640f78ac29b5b107c6d7810d1b69176e0cb843101de018c40e85db1b5a36cc461841f178a13ec45d81731896051c09f814b15ee303c65f806d079202626d9cd79083e26b40748495178135e66438cab046a2f1240ec9db1012231c4ef89b1032203a45de84d71765176e07785db101626cc46489dd032203a424b8bbc8bb703bc6d987b3118622a40ff841f0e7a32840f6837f84c2220413384e3083e0fec241881d098a35e45a185670aca17542f385c10bb6104c25e849b06fe2f7a6dac49b19de13646664db39b5e20144d681ff01d21e446d8cdb10486099c4334db189362f2a6d7c41f194206443f680e909362f7a650c49b194136b640589b3119227745d8c0e903222ec26d5c19117790a3619b8335051a0aaa517ca2f164604d45c34da986360f7c1af4da789c2138c48341d788c206140eb4da598be0ffc61d4da395022dbc09b8c589b4304c409b8a4a9b3f2e0c09b8a8e952f2aec5028135152d367614a8a8295472b3455181351429366e5fb8bab02a62b726ccc011002604a2541cb73184604d45414d97891a0d242554d95891a0d4c2554d9387f6363e2438d8e9b23074c1364d8f8322105268bc5610bf6345a286c50d0ac116de2db82529b1b11946c5c4cb09cd345e26f8d1689cf137c27345538aa615926c4c0e90aa7179c2a9823c8a6f175429b4d87805a00cc1ab83069a0b0b5467f4b4597da2d1409a8a52980306446444b43838e3412528cbeb14a204d45a14b5998022d640988c3c9b0b12341a784aa8b0717542c145b79a3215822dac4e3038e09c4127454d8b6e17542a645358b6a179c29a4d83889e12aa6c0c53d0acd15de2bb84bc991712341a784a683d300b401884a9089e07a25afc21d16bd31de018803318ee32541ff8c8a9aff17542db4d71868635c4022451d8bd214722ecc5f10bb212f26bec2050492156c2a14d7b86b6018a6bcc215042e20726bbc5e70aa535d62f385db097917ae6b385668b0f0e0469e84128a33161c2f585188ddb163c1ba46eb8dd61bb40314d739a1215426b8c5110bc61622096c28b055504ae0968017025535be129856b074d35b62708217024a342c1d0856b8ad615bc2d6459b8bce166a2c2c5b10b09345627181231a2935ae2b7856a9ad315546b3c5d50b813596271821704e6093a6b1c3630bd93586271812507760e8a69fc3fb1a7d357e074823e9abb0a942094d5b80fe0a541744d5986920cca696cd2d0089156e2f1855a8b9317242f8857e8abf16bc2af4d5786da0e0a286c50d0a61355623684a69a9b122c6a645cd8b9a11122f7c4c9108d141628285ee8b4717ec2d14d5380b6017c0ba4d51891613ca6a7c0cd01e10e5e1c4838287270e4c02f83969a9b09e4279441787f6105a2a0c061036206ac2a045ab8b5611122e3c50d0b8e11122e7c44503ea17242f885388b57173c1cf85098a1216aa6a5c5f10b49352600f81288af317542bc4d3b88b60cf4168807f05cd349e23d8d268a83112416b82d91a75142e28585409a8f14ec6a2c5e70b7d350e0e381f49a83070c0ff81f49a07340c2224d3f854a105a69ec5c10baa167269dc299081534e60e3821704ad34de1cf82e70b4617ec2ba4d358936125465f4d338b4617ec2f6453d8baa14f2698c0b3016a0a220cac041032934be12480450aba34b62e985129a5701040d68194810b00b40f180849a530f9c2554d278396114a692c2d708a5036e06580da9a47032c08880da857f0afc18f83649a43010c161806298d3125c24d8c689a3f00b40424d1d808206b40cb4d1b8ac617c42934d198a1a345e2f684e68967137c2b085690a1a14242f685ab07420e8c259843709cd05a613a809102d1345612a84bb074910160c284049a27344c27385ed0a1a15842eb824f088212f2689c4350872344625e824f0aef176c2f385648a0f03240704405852a133403f83f9080a16d428385350aee341c22182e89a1f015c1ca43638bf615821aec35d00b60d8a683c4671a0d34360e282529a17049412b4d098be2158a683c07f03b5341610a824e9a0717c42e44d01842e095267fc4e106d60e7a67ec4e1024a094a67dc07f027510ae0e381c50e3110a621480610855) (ReplayFast.packedGroup 6 0x229445f83c90536224445782a506da332c26c85868ba702342e888c519aa13641cc8cf88ba306ec21845cd816a025a2e5c1c30a810cc622683308b930f0c45745b791121ce40e188a507f616da2e0c5bf09aa135c6478411198d16fe145829e811b19f404688c5117e22943d783fb115e0db42ddc4e104d6098c134873910fa20640e1812104ea085412984c50aed16de45784e10b570db416985aa800f001c20245b38752222444e88af0b630b4c67f44238076108a2d7c4e31add16962708d368b3f137c6894597807a176a2c3c3fb0b0d16561698d148b2709cc6b6459189c6342a2c6c2ed1b5116262718b428b03138c686457b890635022b9c2711a71094e271825288030fe4200441387f6104a040c025010103ae01b80ea832700e40c9457189c63402153c03b054d10561fd84148a6717c4299456f8be216422b6c5f10b6514062fd85008ac717ec2dd45618bf6165a2a2c5d30a89155e2e985708aa715bc2ab452b8ade14aa292c56f0a49152e2d8859e8a8f16c42ca45438b6215ea294c5b10a51148e2d885228a8317542e6452f8bce152a296c5e70b25146e2b6858c8a2f15b42b945158b5e151a289c5af0a5d14462d785fe800f17a4003450f8bd214b225ec5e10979141e2ef84bc8a07177425e45018bae12f2222c5d1088910962e58444815f146c05740458a2e0112210c515008910162878044880717c42d283a6849f138c127425789c6095a128c4e304a109562718254874713841d143a789c20e9a1cfc4e1073d0e8627083a0874b13841d2437f87f2100a1a1c46708090ab62368d96855711b46c3408581760212154c03f1a9d0a8e0178d2281b700bc06d41998082066214fc04305550a7602182a88537010c15641978082065a044c02d0111021e016808681c300bc07040dd805e037204cc03d01310a66017850681e300fc07840ef807e03ba04bc03d012d024e01e8092812b00f404a408b805a022a06fc02f01bd03b601f80ec81c700bc071418b8062062a0c6c0310319080e0198298840300cc14e41fd80660a6a0f5c033053d04b626f8da6811b231c04684550892111c3d788bf090e0fec26f88a5025a231427b841d116e22f40f5847308ea222439c81c303fa224404883c705a20c642e4844483fb0f2404d8173037f0e641fa412d8892111c45f88a50f5e121c1fd80ef118a13dc45b81eb082616fc2f38581037e01640b9812d0862312c5e28cb502960ab41e48cbe837f22fc45281eb0f5e121c04d8891078e02440df409b87920a3404d832e825b016409641eb85420a9444883c9065d063e2af8248811b063c04641bf86320b54457418f918a1ebc45f848707f622942478891078e0a940c784d7037d063e45288bf091e224415283c70f5e02441568cc915f6061c27880b30511039e13c812a811b039c4638679118a023402c87af117e121c1fd88a509ee22dc0c78891030e0f1c15281bf89b2161c1b688ae831f0f242ed828c800f140c00341878f5e229445f82ad1122025c04882a515f5039e0738679011a22fc462841d117a135c26a8399114a22fc33c8c8f033205fc01084530556150466382a51121039e0c78419118a080c3d788bf083a22f433c808d037e061c39c81fd118e07b40f581ef00b2109425f8411033e03bc26b84d509ee0804073839904fe330a073c8a5118e19ec33b828904f2039c43e4201955a2f2404dc09300360aaa046c43106fe023426f819701de018c04d82010546080c6558d79190e2f1456784f7033a22fc45287af0736121c0b98c4b0512052413c887d038e144a151c9d9118a201c5d889ae8407135c26a8399194d080604d80ef032e04b40d382010e0a1c0c4ec88c5100e26bc0c880e9176e2ecc15c8203173a05cc1cd89cd07ae2ee2101c10107b6011428885e30bfa1402100c12d01de065c10187af117e109424388a50cf619dc25f81a70136137c26b84d509ee22dc0b9828904de09e443e81c7040210442a980e789be039c02285110bc6150c2c4820708ca0a8c09f85b68547313462782ad06120d0a100c1c7176630f40a3813f0401080e09680ef032e137c26b84d505461084101855387322f32210c19103d607b44d480e9178e09e448a82170aa63592151cbb3191e080c1cd827701d232244d4817304f2121c61e88f7028e04fc0e3820184a6066e6c081f8825b03bc0cb8431025a27644628807135e03a46d5412d81de065c21882010f5e22fc24388a50136137c27b88b702e60a24137827910fa071c151819b0842144c096442198aa1364210451381ce22dc1fd867b0cee04fc0a582530ace17542e084131aba22441e48cf308470abc6b84421873231ba151c3fb177a105462185bd027e17c42b18252840303bc0cb843104022ef464a8ca104660e6c10182a301d226a2151cc9d13ea121c6c785bf0bce14ec07482a303f209e40e388f68547051c0b98c42840703a43f44201897e137c100819103d607b44d480e917a62f74121827910c624541338d650f1e15842328d1884031fa4074812d97a613641cc8be4811b065c27a8ca300ae03cc40e87b1118219fc34188a7040204b42108423092a320c65284111a5e32cc04682ab15e2006c049412d8d0619fc0798cab1972321c27c819d049222e42ae81710ba6312c28980ad008a04b415b810d197508065ac82030402)) (q (ReplayFast.packedGroup 6 0x85c2cf4cbb838e07da2dfc2bd0b7d32e6019802d060132d608980e2872b045c1ca805b02e932ce1868384996302e40454cab821203ba653c0b3012d32960a98ad69947084c2a5c0d70441026e131809a872f0e241b4839709a2035c2a54ca186d2213264ac4c90f1d0ba616982e89927035c1bb45198b461482040c0a9068a14640404c8f819a03b2641c213047931be0e18b4298ab113c12e4c4f83020a3c2074c4d80ae0372621c07f05d130f60c284cf06fd30ce1098d74982b110c12b4be5824a09422f3c2750bcd2f8e13a81c70b212f76092825497a711742328788979b04845e4c36b0741263e16a8489063122fe0c88d5e897b154c25e48bd81220b440fc850b0889170e092889c8a970dd42b7859881370eb404683c90136270c4d8896501d20db416a839f0b4e166c1c282a513b5026e046809b133203a44ac89bb090a0a9445e84170b86152c1c2836912ed22f64dd81910fe5026e04d808c909b03a41c1c38b0705115610b88be8137213426f898f117a11542d3859b0136246c47688f701d20e2c6ab484d917a213422a486388c62062426c25f09be169c284859b0bee213410984cb1aea10d4273484d907a21344318bb981d22ece1528384976306446c98b599ad208ea2e5c4890b952d560e28d649687024424481f68137049410b809a931f12fc264898e963714042f64afb842e357a567c06113eb01741ce487d90fa242a4e6c0e9072f0da41cb48bf842620b22c9c0e91aad026e2c983a10882026a45ec36d06d625ba18ac2d50122122418a48af842e094244ec4b304a1224608680ee911309dc13987c090fb13dc48d481d86da071c2c94739835e065a381c05900ba05d233dc7f9100e13dc40446779a660e8a2eac05706cd172608f82508b772f8c0a38b1a8313062423a840e8b6f085412a406f80de02622d9c0691a3d16ae2688d748a2735fc200445582420e82145c28b05390e0608f85d28697152c283429b87521a0a047c1b103290236457808d07862292046c8af011e2314452829b118e0db404685b706961c0c24784f3070209fc1fa438186960e1c16082cf065e227416b84548537229404685b7011e0d2c381805b117e0fec24784f304f21ebc43e84870b56049444482d7065e0cd416082c300da30e426a8c30811f16dc45f86770cf622441e288c5114a0a6c04788c685370a9424283fb06da05e46ae841d117a16cc2d3859b113a0e2c1c0428188e213aa0dfc5970665026e284850680db01b4049408d914a172445f808d118e2294457836d07f6144a046c08d0e0616dc14d848f09e6026c140805706a206fa14dc8bf011a1c0c0cf88a5118a224414d82a519d613542ea8ce88a271ebc2dd88c4871b042c076419f837a10c2047c08f113905e616a836d0b7a170c6a585850a960e9c18c81530709023e152848505aa0db427083fb099233fc2d485a70b06359c2cd8d7506320c4c6ae84170702024404782b9033e05e41c684210a26064a381c5b7114a22fc1e488af11220db415283c9112222fc38180910f5d1c0e1e48891090a22bc16a83b5063215fc6a5839e8bc30e042edc59b0b4d175608c83988b8320641d1451580da0262102c4210a2a0812046c5db0b8217542db808d00ba229446284310e72178444e8369103a1c0c463418788be061a381c703115d207604685b70baa170402b848f013613ca39cc4d909aa33522f0c5e119a11c0e1c381170e06227422ac88909861ce422a85b08e070d1c1d483f28137123c45288bf07f619f43d784870b5622241a382d7013517062e0808d00ba175421888c500ae224438187ae8bab16dc046805d118a10c41e48891053622fc45282a5090a0ed42ea88af09aa135c1b682d50702331c2ce8117021a160c6268bc9028e0c6240ccd3309cd1e3e23284e68e730a3c14a88bd0e0b11c4203451d982a135c619440581d614742024703812e024457f84d7164116ce23885b309d51a0e23b84ea8cff01b404a45ff868e0b5c19745fb82de33ea2f8c40106e6151c2dc408d8bb602322e9c1c70be1023645f83fb0f5e121c46285b70ba602341a388890792123c27988a50b56231c0778351113a0e642fd838b19ea2f8c1f6814718d917ee45288c5113a0e641c58cd11636135c2cb8cf908e210a22d5c27910fa071c2d588ae8be3139c6b182528b57118c26f85aa8ba7224445f87af090e023419d8091113a174c45745e9816e025a2f3c1c719f9174e16a85d319fd178e2c185a88b6f22dc46287af09ee16dc46345e189ae33e22efc39101ae06145aa45dd86da0b4c1cf45d38b52160c18a45c191220f1445745b784d2098c40c887d04ea16240b7811f0ad2148c09c80d7113916be16a839e88ab0dcc29685a6882304942d7428d884214541034187852a1002046c5db051a231c45f87af090e023422a847708f216da046c08d0bb617444628d1d117e174c20e84d7117a061c20883c9080e0e6c2e045d3811a176c2e888c5114a22fc3d784870ba6175445b839b071e33bc1ed8c6f017e05d22e9c5d30bb71724452428d811a23142e888bf0cfa13dc45b85db083a135c45e8187091e0f241468411016a112404d4187914a1ebc45f867d053622440c382a5012202d457d44119a3a22fc6498411080e16fc66445db916e02342e888c5117e1ebc24385d50ba5175e0e382568bab) (ReplayFast.packedGroup 6 0x88a6e9c07f052a11846bf85790a6e061c17581d908320cec6e94e0b9aba04f2039c073024d1bb626183690716140437645c7824a138c5f18e030aca382c1d342d189120b442e34e4d93f634422fcc1c70aef049467e85691ad614242fc85769bd70dd42dcc5b9044115de27384371bd5141e1b584c3042a048c28383a5088610fc2bb82549c970eb466c485b8986216c4cf80d71c0d141e10a84c3088316b42848d6b04aa11042834e4984ea391e0488b049c8b168c5e444b3824a12cc2f341ad835a0842721c2490a3612aa720c11f185d38fe23584ea9ac7358c2c045cf87f6121c0c885ce9c7b06ac0ca4e3b9a823732711c8fd1c46237271ccb0717b2051c62c430186920b5c18042c5858a07aa71bc2c703d538d6238840e9c6700cc018840e9c6302cc2cb4e0786d2381a717c3fb1ae938b603480889c53085c2648e2896c32d8412a4e2b82460e92714c3690b3d32ce0748cb302d5389e09a8a5e9a0b0f046824e2582a62c7270ec3630b460dac0918e1c9c470f146824e2185a60b9a70fc1910af5105623f841f082934e602b8d388b73151c2a742e98b720ba214bc3730a8e141a010c021052e378270ec3a50886094a704c4c31c11150e2a1854e9c37110c12a4e19824637da70bc5250271385602f805d086514666fb85190279372e6e58df69c27168c1d24e118262305a707ce031c1b15941d28e0b887e35d2704c3fb1bc5381e1c583749bfb123c6fe4e059b022d0a701c4e30b4e16b46ba8d6b0882095a5e8c3c717a105e6152817917a5380663a8ae102c22eba6fec2d71bf904be00d812e86070b5c181412f803e04ba5b0c4b90a81076603f846703b129be5b08c07026a29ba629cc4917da055c5cf4aff9752058456d4ad595ba2eac0b08c70955b2ab46298ba102c22b52556caff17a2053c5564dff829e2aaa6fec347066927564ef89d5083a276a6fdc42713b937e65b28c0b026a29d226dc3fb0322136a6fbc36b1a9137d660b8c51026629f26a4c2d3074933ee03480868a3702ec0454401899a115c213836b052a0b4c2008cfb074910266f0840904050d0600d8d48808b011428d83409be7311c5b28131181537c65b68c17026a29f20d7c1af032937be03083989bdb0e2c67b49f9817a064a0dfc44f08a206fa4fbc9f913ee14026f5c36b074937a66e7825c9a2b345421884068813378403082c9031610226f3c4851bcb0a940bc84169bc713841b585d89bc3103c68a818a9bbf359c20b444585a611142a08d6b0b521652033c067011137761048ddb88de12aa6ecc53d0aa9375e10b812506da15dc4574dd5925e01fc3b54dd383f612b25acc19116b210746c94dcf8032007409445c185a617022b6c457083615b46e74d7b86b235ea6e8c19116b2373e20d8d929b9b08542e44cef842a33ba1bfc4cf0ace15946bf852f06fe135c10f4985884e261245ec48911790006158800082f30f140bc45a585a61692001c105000527d616789f481370ed404d4dbd858e0e62687c2cd1b79342e08b8d0e97a71214685457388b22f4a193c4e30ae50af6032832685170af41454aff828e052c57f4315878a0c526e5c56b04a906ee16684a5037610ca26dc5d90aa208ea124c0bd0115001616583988007136c124400180760df400280030002147c075467f816e0c9433f4dc98176064a6e3c0b500d9371606081749b87045c0ba4dc1864a17a2039c07500e6114a6dfc0c106cd36f625285d0887b0c9405b835e8827123416b846d08a50c4e221843d0b06359c1898495082536ee05a85969637362c1098b1a83ef120c0fb4db9912a0f2445d4db784b6114a6dac1ff15dd36ce05c819380ce347a0bbc177032536c617780869b5f0c9405b80949b5b005c0494dab802e347a6d4c11904950b0e161829e9b4f02e468f4d97837a018a058c0650162021a6c7c48f09e5343e16583ef0735032e0658d0e9b0f002400880629af306f4217406b868e0e4a034c06900d6114a68cc1ab1a31082e237820a821b043464743278162347a18ec31d064e114a6b8c469191535be08680ec807300e42afc4210abe091a6b6c01b0129343e08980dc8aaf0cac14e42a780b6343a001c5571a5a000c153456d86fe15b42de4985883e2612064c107019203726b4c10f01c509461288d658272357629185689317261c20d898a9a9f032c0704d4186c6152269cc017010d0a36055828c9a6f110c1d245f188be0a542f84d33876e0db41d0420b841612aa088c11101c534962d68d6b04a1348e16a83a29a3305ec0c54d15881e06dc2034d13816601b2686c4a3093e114a431c36d074d158e2b184e6895f218c2ee44ad895e111c2564d0b87f63572680c495062533fe08580ee8ac7158c2f64cfb9afe16a22dcc5430b7133e616481ea99e7084c2804cef838a093a294c0e90a52059a675cd930322154e2e28553047d0d761ae8367016e0ce2674c0650162024a183c0190166024a17fc30708920bfa673c2fd05e2114a250c10f01b907f60fe820308e6349224ec2cd06ce128424e845299af11a4217433787d212aa198c331066d27d64fa843099ab030c1b34cd1822e0e6a17cc06100b20d92177c2ef05f2114a666cd670a05332e06580dc9993019c043451780ca02c404a40059a5a011428f851701d600141534cc7899a133c260884699870db41b4897a997f))) (q (q (ReplayFast.packedGroup 6 0x1696233807f0b4917663a4834311a515f610984d10bb10b0e234848d069e36146dd8331066a0b6416145718b060c620f0c1e11a31150e0f18dc885d3022404580670a3632c400b805701be37ca0c3c187052a0ba2290c01700ae037a21cc41d032229b210fcd8d030a087c2f943d386da0f042d7413b85a6048c1e985750afa168c29283a307aa04ea1e9c2d302460f4c1d185ad0a4a35ac09d857107b610e471043d382460f541e9813b1c42148421c83630ae10ee609183b91a4508862a1822091a311b44f3454185a61502010c473004121660e68de8800706a4001430188da0c020c3c4cd030d1e6e2308c3c8bbb0b3c0cf403989962c6a014c0290071140e02c843284af367c638423b842e08ec2da416782ce130c12b89b90a06272c499450388c6139c3cd85ec84af26e412b850306d226e42ee82691091140e2ee84e3042e26e426182690b0a15947178852852f130c1fc8297052a117c28141678bba059a3cdc3630b091776139879a845f138c28341678bba059c4dc89cb1091059e2ee89b910b208bc139811f02de059c42448599372177414d8858909b0ab41e545dd8bba08bc1c882690726093409583ad1c8116860b7811f077e0c9c68d816882cf0da442680e9077a168429581668bbb130c2ee84f5137209cc21a8e290eda23444cc49e786ae12aa4e5c2731c51177614d89b904af095c27189bf0fee09cc2ee425784ae1fb24dcc4c306d60e7a4c7ce050b6923ce500889113d510d6232843491bb04646f7824a8bbb0fec2ee417f82fe0662468c357116f122c6ee4257842e09c412b899c909b0ef442648b588e238ca2fdc11f0b0a35742fd45c98a1a341a2c2c21704e6172229fc27110c10c5e18b85850a7d0e7e139839e8b6b085c2da48ab838e093a00fc01f01b921de6848d4b182a0e9a430c4c1042e090c0c28cef043e159242dcc4f1a0d095e09184e309860dac12b485181d21dda413c0e91339205e20f8bd28fdf0b4c2338c428a27048c6a445038a061354289437f830a11841bf479b9c76130c10b8e548ef3016402b824a8e6b0fec6668d928bf3359c6c9429787f20a5414b437783fe31ba116c4c3045a09bc11785f904c609ac13488770e6a205c67780d7042a1594296852f044606040c288b508e2103c147837706d622aa2fcc22f045a09bc26188bb115609e43d585f910ed176e048898e8ba7090c641454986d60e2c6ab422f845a09e411684c3025608bc134827b0f3623f44308827024213841b58549048627b4679422f845a130c137822f0f36176c3f789b9023e099c2e984650ef1176e116826f09860dac65f85da845f08bc47e479b842e138c116826f09861e6c428824311b9095e70182568f3708b413784c30f7e1e6c10b885a90c3130c1348ca3104d214610b88510f360dac0918e0f064d216e12180d71c7608822eec1c7042e130c1b48d108b270e2c1e185928bb7085c1b584e109861ff45f185651c5e272a1cfc21709c2049472882579c1a095a117c90f09ea242c11788d111e60e2c1e185dd0bb6164a117c22d0f7e122c1b5826f098611b4479838b0786164c2ce85990ac214f46a585e51c460e7c1a482ad088610ec21f84a703f6378c20c81f5045e1372425c46f09511c8e68b824e886b345c5aa421f8a5e087a116c22d086a1c8c13188ba8e4710d411684f5116e35341da82610e6a22ac376cc95024239142f645018986381a21ac22d0986098c12f843510c2090c10980d7044215241d689b909c20dac4f34435845a097c26f84351a9a13d442e82130dd910d611683b509be098412f84c30a0210d42f985ed0a5a166c42d83fb19e63284425443589be130c2738c95086a1c8c3b782131bd5167e13b83fb0b3d27de02b821093cf33cc4fb811113cd328e1218ca2860b04540ba4237806600b4182422d845a08dc2718d051156141c13488169a0b08b411b826904d6085c2618d050486035c110854906c609cc6e646ed938e268442e80d707f61bb2682c2170f3609c46824deb81ae1bb246ec58911ba1592682c39309c6130c425872306d20e2c0e28e4c91bb14bc2a5423b832215946bb823a8a030dac1b4899487070074093434b81ae140472b4237845a21dc261826911e6393c1b4838b0486084c06b8dea845b0d2c1168237069609cc116423784ea1eaa116c34b098621dc47e836b1c3a122c6a88e09076a08dc11688f307060e2c2cc85611a96179468285b109ba237446884190692355270ece4b121d377e6ef859c9a6f06446c984d7047527f620f88bd864e17ac6c9435f859a0d7a2cfc19111790d2e0968d37069623f4704887686970eb44fe84c3069626e41b581231aea380c2b28256869713d4261859f06960dac65f459f898622ac1b5859e9c13243c4848e090b323874725c4f5121538761b58d5111e60ed4426434b936a35441c98995076a0d2a69bce591a6e085c1c988f30716392a69bc8bb10ee085470e88170bda099c64a873484af34dc12b4e5991fa085c4554e578a9208826abc0e9078604846ab85db07413956121854a9ca706c40cb49fb832210521a5c21707160da42618273109a27ec1a54e5184e6085c0928e029c9f098c4134e3d87160f0c6184b61821e05d229ac1c508b62d820bdc17b1c79075e29a81d68a9b035c10a8185187a15341114d41842a07140c282551a82) (ReplayFast.packedGroup 6 0x9ac34586150ce6071c13884cc838309a41fc88b500a20024007805300aa141c16f845f052a0a5c235848b07321b4c27082d3085e322c25484a70cb60b7419d8d0d083a0b8c0e082d10d69196e14a80330436196a1b7c427083a1be214bc05300aa10cc14a8051005e00cc1cc865f0436109c6418a590db1086e14a802f006200cc6728b7518fe27fc1b7821b052d197e0198bf50cb7197c1c58ce48a0f22d4028805300aa141c21983990d462fd432d865f075237b2351c05300aa22d42838433005e29fc36c86a3084e035c1d48b8494ff0154028839900a622d4283843307160a6c01786a9191e109c5c045078556196c352826309c2141c34446d38d860144017803300aa19841cc86d301ae29661c58b70888b138422245c988d6122c254458188d612aa266c58104d213322c0c1850b9233ba266c07f005e00b4019865d0cce133414a8dd3144229fc2b3827f0b0204c452c42ab87520aaa647cc8f0d41181633381ff0c09328e06b8500994300c40198469081610646c986fc8b63099c12f860c88c7132423188190b61323e06b865a9907035c333454d899a11842a64c6f86861aa2627c625116a186a621c4671ab530f6363867502ce1a4a42fc02f0066217c017802d0c36305603f80d7144d300626c84d719ed2fd633184270ccd101601b8404969b107c3784a5d969a297409a8bf48b333584221859897cb118c2e04bdd82b6054c5d64bcd95be055c5544b7397e232945d14b1b9a4a0e8257dcb4f1c4e2fda538c1231a81277e14a807f14e127666d28c7293af09cc27184bf1bad274634281670d35272634988b50d352706342866b04861c220ebc4731c6506b60eb879a816b02d40d6431180e20262187c061032907760ee85b2861b0c3c670830d19bd0c3e188830f19b926de4bf84f5130526be1eb82ea934704240ba498b89aa0eda4c2c0b902e9260611687de92c7062447c82a511c1246e17b82489233005c250491784d20eb248ac0b302e92446131812a921b107420d83b6913b04941dd889c9213361c68f43a385aa0e8a1edc90907b60f64676490998d60f5c63249018862177416683f491eb30ec62381d514bd14ce29985388d8b08b436248f3875a0ec41ab8cb8918f1d141e187428673123c16b8338918b1234021803d05ae356245cc049009a0e62197c2c105960cba43bc6bb0d72008a42fc29510bd201e043808b08de01a211bc451089608da146c1a505191e166af8dd903f1170e0d28d7c876f27041db85ad1ad6170c48d812304a6201a2e1c3b70a1217dc3c243b78a0a170c1db89ae8b8704842e14553842a2f92085c10b191d14164e08505123604944628273042e26bc4ec880706da0f0c0c888770aa2178a282c2eb138209e428288c5079227644d78963090a37940c88806882f154c20b41f5890e07d2434c5a3096e16ba1a5c4e106d613441a5485f81ae2dca2f1c27315f50c6616a83d30bc60c623c9c779051116f60a08b088a0b27642798807091e23144b189af032221ec2de8d090a0a16d448d878584c6097c13089df10d236343c945c387420db44d745b7842a035c705825485d70bac4db45ab86d616aa2bfc1230b6d10de1b6851287470f141d14333838e2d0c6c08cfc85d70ccc3c282eb04d62742199c33305d62744463890d038a09a442f8215086e15fc2b28bdc8aff231c48684e313460db46ba443787f62722199c2eb13a209a442f84d113010bae463890d1172085c2bf83330b850b96175843705c923ae1b685c6896b11940e285690bee048c27384b504a907d613885b5032236040fa48df837a092a0e6c1cd04b9234e0348084918f26dc130878504c62744232825f10be13844e489a311720fec1b6803890f7121469f457f8afe22e2111c4d101ae088a3fdc277180115fe13b87fa884b121415283fb084a340c6a2857f1a022f4a415c031005e08aa3a4c8c702ce24722f2c48b1aa916660928bdd09760e821d3c1210b320e9a293cbe309760e9a0b4c12505aa05a42938d4b1a120e9c25d85d68bb313d44bb45998b5a14ac0b54593823e094e13a81c704a511e60e1811f08f105f60be81d08afb047c12a457584be04aa2b7c53d1a85158640c8bc88a4b123419744dd872208b223cc27504a50b46168857486670eec1e189a2855b0ccc6dd82ac880f377c1c2438181860d821b9c27507010d6664a811f1ac50c5e241809106ee0cfc18b42c3930a262a0f5c41f0836275a0c4c4791232062448a84f5122d062616181eb122211a447584791232132447a8369122e0e2c43d8ca10b3215842b785050bca0dcc147840708321374121882b03121492161c8f5163624241da81eb12220f1c46f82c31ae107ae4758917091623d443d81eb1bba1d242c98479123223ac2cc8505192907ae48b88eb08f2246427b890911ea0e2c1fe857d07d20f7c1a7835706b2237c46981eb078e0a54671457d91d6245c47a887b0afa164e2c989008afb166428284791232245c43d88f501d223ac1c5836909be23cc2be882b04ce149664a874888f309a4415852509d61494140891111d611dc23c85d88a4b23ac5e68909120229b42d68525024205bc09c80d704d220aa5e6c3a911a6240409088eb04d209ac415874916ab035c03f851896370ef447a4a6d87762f32500c48f065d27ae19789e785820a7a4dcc2cd1b2d)) (q (ReplayFast.packedGroup 6 0x159c2b28d671aee1bd433a8d370de1014600780310066014c02a8051092213d437a8431081901460178051187a1bd2028c02f08d20aaa027c00f006200cc320840f08d20702017c25f0011003e004825f030e0b72005ca2d028e280a004c1870016013c017800f00120a72017c03100661032004c30b009e002c01784f50011013e096805300aa10c2004c009001607a4096804f04c2188414b81d70de9013e028823701221a7a004c00b061608dc02a8053025a0024216800f005e13d404886bc801f002c096821b0dfa106c37a4009801e002c0288009009e08dc04a812d00a6075c171869f0d120844308809104ea36d2017c00f0012013c11b80951616003402981950012013c11b809503d200bc0188aed15ce2a940f6821d15ee0a0c580430b846e0154007805300160144004804f012a07a409681870d7e1ab437f81d70dee10b420d82970c4a098434d809104ea2c2a007c18704f2003c16ec70913a21b3a007c2790016003c27a8696801f002c16e800f04de07a418584f50df90b7616e800a861716240fa8567092e17e2007c00b030e1a1427a8680801704b4005830b0de60dbc1db400b825a061c383830b0de611740068009001608dc00788770df21b640f484cb0ac62f4a185c051025a075c35442e3806200cc029805508ea10c4205405180a208dc09686b9030e1afc27a86bc838307043234051825a014432382dd830e0a7632781c189ea192a028c04f00aa04b411b82df06c2002404a81e9005e00c40e0809115ca2a7410e8afd00a2014c12541c1867a04b4244809103821be41da86d90dca0a9418c41c1809e0154096823705be0d840048095005a003c019829d03820b8450a830b141908de11b82e30c9508de17182dd046e07a40c381ff0e121164265837f0d2e0854186c1c706190dfe130862085c70b7411b837f05c6061c32781ff04c218921bfc1e9098a061c171864f0d36085413a86df0dd20f0c47542e389ea0b7616e812d076e191c11b81e900a2013c004800d00a6024c0ca86790496084c12182e304f21a542c485651b121b62171caf903de322216ec12d0c8e09dc33c4237825a0b7411b864704f219e434a81f50df108de16e826f03d208dc265812d005e0034018803300a601540ca8431081a13d432586810dfa1bd410981911ba215b44868b5e85bb123c16e83c909e50b76096823705ba08f627c84f7076d08de0c389c1030e193c0f486df046e09bc13c86850d36084c074823d0aa234245f186e8846f061c3278051001a014c0ca86ff04961fec34241e9825a199c0c3866b09ea19a2096c2e3025a09846a683b504f2061c0058009006200cc094825d0896114420788f3046e07a431286190c2a118c30841e9830e07a435686a10dda1a920f4c18708ce217c36686cf0d86131409085c0825b07a4171818706fe084c1dc84c5025a0e7436743b98c961a5c37a85b50bd632821cec4cb0426090c096803100661b1c345863708d2102c13886c908322ec2096c187025a00c40198167187a18bc3468469081606241b584190e690dfe1ce867483d3061c13683fd00a601542378209085e07a2171c05300a2092c3348653001a0654314800b05c6195c13c866501da06441bf8663073b11a4719437f80a601541fe841d085e2ef463b823319390c3613a872285c7059c32e42dd8d8a1bba0c3c269030d0b4609b8131148107d60e381f485571a541db867902ce1b2a10dc36f1699061e0c3805100aa09ac1ce826309ca00bc018821b13921a4434586970cae177c306421b84361984131800b0012047c093821504d60b440c3805100aa0e7445a802f04aa15a429182ab01ae04e459d84dd07b20baa155c6c70d9a0dfc30a421b84d60b4410d8187116a048c1d582ab042a09542b4850905c61b141dc82dc85c71bd43668621198e035c53842dd84c622d40168033098a13ec16e8301187a19c431a853f0c250b7636586f3190629c430f42ab8cd20aac32e42d1838e0714300421b84d6086a155c1670ca5086e45a804f00a601542758e3f08ee10cc108821b0c5219a43028bf51979086e0278055030e0d9c02988b50866086c37986cb18de187a10dc18700a201541ce82ab0436109c36686ab0686188210dc02f005a00c4019821b18fe2d5c5338c8105c2323a155c187116a0144027805300aa1bd427d86ea8437061431086150436184214bc04f0062014c0e981ff030a084463e4265832221ea0e0c30d161e2c441858b0c830f22d4272805100aa061c37a81c105561a9c36386d707320e2c132807f04d6313a132c8b50d8e00bc0168a2501ae198c1328c3c838322d40c38053009e015414d86a708661bcc37a8641005a09ac108861b03fe01fc378841f14f1061e45a805300aa070432582970866061c14d8632830f0a5c323863f0c6e109c22b802f006610040c38295026a2dd214bc63f09820aac31986370c760dac1c585f1083a190a0e0c8b5001a00cc029805503821b9c14b846b0556122c35586cd0dba0a5471f8195085e1bf43408c8b094e064435e83df0782327a14bc26b03820f3428286cd00a6015445a8433009e00c401982110c4207fc14b86ab075232f465783ff18f50a5e016803313bd070614d826b03821a840e0861508be098c14b81c107f2070c36586c30d16120c22242978382124415586a104c6) (ReplayFast.packedGroup 6 0x2a1c09a8c288b6b31a42da4647986a04fc5f3435d891e0a7c2cb80930892006c19789e706b9190e2cb80930892006c4f546339756057c56e45c78b8e18cc55c463f970a04dc548461f8c7e311a30cc6190c862d02168c61f05a204cc50d4643826e293a320c131026e291a1c1c383154118fe53a813716c918ee0f98c848c6f2ebc63a815717f518d624789ea8c67052c590462980c218a2317c05b00ae0e62315c2cf086218a602e83988c4b13745cb46098c12052c09f8c0c8c43368459e8133144d187e1688b328c37290c09b8b348c3304c40998a2a8c2b28ec09b8b2e86bb123c1ae8a008c272eac62c815517ed003e007800c837306e40a68382820304dc54240f5820203d2308cb5314c604d45fd460d826a296a1c1c137142502b660480ad15e107ae0f58dfb13a500ae00c8382804f009c0158025144103d607a8b2301f22d1a160c2c1027e05145f442c19736052c61c429f86620b0414f45ef95c22ebc0af8c5c847308e46608bd5046a325a11cc239179608c45db4239846608e46464589846608e4648457d8b1215f219ac5ef15b10b660a78aa6853f123c19a833105b20a7a2becb730afa2aec0af8b868c132e2c0a28bc28c0b04fc0a4814b1841040607e81008c033114604813f178117e62fc8c0702be2e2a2fcc15902a62efa2f8c5e1101613ec3fe40f581fe03f407a8ba08b1315f42c4814d02922a9a2f1c495178902b60a98bc0814729e424a8a72813b178c569809d14a5027e04f80a3015907960f28ad8814702a40518a04815b296c04e8ad8813f0294056809f141d17be5d3816118cd07960f28c568b83051c0a58af48203040407b8b248b6b311424a8c4a84572da424a8b62837317042da8a92836706cc0dc822a8bd72b4c5cf81611891178e052809f1411178627a84f905d5177e56385d5828e2e4a050c0a1014e28122e3c14f028e2fa2081c0f702062cb22e0c147029a2c9a2dac149153516c60f681f1153116ae24d8a8a8b4b0bac11e88c88b33126c5be459198820674628441185a610422c4cb8f17e2051c562457d8afa05640a18155155115f65b98141027e2aba2a0c57b0a8204fc0a28ab68af715ec2a08bcc8af72aec5c3816117f115de5c68b25026a28ca221c191078e0a94221457181d22ed21e9c36d0bc20f4a2b6c3c91b1d158e2688c92825b0454060812c87430db41e183a0888702442448d5f0f0a155422185708aaf02cc2ab832b1ad9154614a83be8a97023412183b68a8305045ee453f80ba27da29acac117da051c5c544cd8eca25bc44b87db099a25b2299cb2b1696051c54e433d867a1692283c3691771141611d87c6884b2cdc5f8813714890c4e189842489d731645b78131183d13760728d9b027e051c56544cf803a037a266c1ff03e9131e09a8133169113060aa8bac88f3047c09088fc88eb2a3c61a81351705118e134883288bb035c22e445b838a08542be424780fe116c0e282d31c32048c2d485ad0af214dc6b582e703b2124c12341b1808206c4031445f81ae05bc53681211c2e16b222ec16f023e35942be4343868623b222bc217038a1642222c05b00c2084221cc1210e8910ce219849b092e30b2219cc09092a303a06ac2a505c5001e06a8006885b01fc38f441b9732051c566440d98b62f6c09f8c20881707142338444880321b4109881e87ff2094109887487f3035c18643d19a12352c2cc43bf8e2a1e1c39b827703221dc43bd83bf0e8e071c10b85911ae6178a0cdc191090e09dc0e38217033616421d3c091074d0efe3bd82630f1a0efc3c087870ee21e2c27a87891a9a1cdc1e481911bce1d7a1dfc4f70f150ee620d879a873b017c2ea430f836e06f41154225844a062a183c109060e0c3c031437f80d236c21bac025014e34b21b9c45904e106b60ff81ac85cb01fc2bc853710b60b921b7c37517920f4409c402389c21502010c47308a6349c0e7802100450d8615283c716290cce1098bb0801300246bd432d80123482011c0090045018e0048062862f0efc18b432989c216aa18cc277117d0c362678a70861708b44db42e387820c6216ec275066505a613a8168843f132c10f427189920dca0d6c1c5035905e62428178847709c411d42ab878e32ca14ec4e31bad0a5e13a85c6848f138c29a403989be00e2014c1a1005109061b68d56846f13242bb41bf889606fa10dc4d10a9503ee2628c32800303ec00041e1845207820f4c141156907960a6815f174d075e52f8c6503830b8462f4187865a0ca422941778b9a0cb46dd412d801226e202ac0ff043a091a029c1a103da05da028c249010e0794034404f838607fc2bd853303b100ce02d8059086100c625f84c912f100be25f84cb0bdd00b60138025142d003e0f881ef193500365798aeb03da2c1a004c009009e20ac1418053001a065401983fd005e00b40188055085e003c10b862f0d2e16c40c4841d032210e463c81d5190d003e01980090c5600bc33682670c12003c263845d09ce17b41b18478809f003c01984c708ba013c028830d0c550146027800f0066131c21a804f001e00cc263845d0012139c2f683630b6a099c300404f809e0904019802f0c5e19b434b818904ee2d62027c82b001100ce017804f0d2e00bc02780330d2600c420784690d2a13d4007404f809e00c40198051081e19d42da821704e2)))) (q (q (q (ReplayFast.packedGroup 6 0x30740af8b948b33056415d44c18b32130215dcb091842054c5ed414d85620aea0a1c14d028616f20a6cc21029a2b322ccc5990c0a2e640a88b8e8c1b055c0ae8ba28b33050c09f8bda87ff16641ff4149829218cc71c42bb8576318a304c0bd049216cc17744c189822fe2281c05b0a051686428873c872316841c883890fd516863f0838f0fb50f562228cd482fb114c034817c879f16841e783d518d5168667a83d918e10d26046823d123a20242d08964855b12341a482ac87070e0c56e460185de12aa2ffca6b16ba04dc62045f996de307c09a8a808bd717ac5a88a61026a2fe22d8ca8916f604d461541c18b6207040f681f1140d07060e08a0a8b6316c409a85ef8bde07b40f88abe8bdf2b140f78c028b6316c45ad81ef153517ae2f58b3f026628a22f5c137026229322f1c4731bc1176e2458dda8bab2f9c7128c348ba305640af8b968b9f173c30941498ba205240a38b068ba32f640a68ab48b9f173c0a4813f183d173e5cb814317b10b2e16782cb095916ae01e80430661050658e81411869166610b82151029066e048819a8af7332c2be454182b62b5a1f1c5f907c5106e175822d12510b662a0857b0836052c16c400b8262002a2a1c13508650c2e18582ea8a8304742a04533878a176a22bc27308ad01560d1805482d30f140b44225879237f2081c10f130903f607e8102836b06d41124499837a24021f1caef15560554560439b84b20a221c0cce90c490d760a2814f15950466034811886a31de40c9403b807600d4589432f96ee309409a8a8485b703041b2429f846608c45dd41c183de29a208cc6011a3d04060808b76819730a46058499186d02b60e08a5e80d731945bc8137150d01465508a13026a2b2a002c11900a2044c035848f0c5e00141cc829f065e0b6c04940a18142191c0a2814b172d02865fb8bab02ae31c2035c11900a20324089849100d6095c00280a10196173429940a1850e01aa036cb1f19b6056461b406b80a2044c00284910c56166406580c90b550146448806d0232124405680a100a201ac17b8ce90c56150c2994257859e1742035c06d0cce0282028c0ad02320144035806d014202b42e6854303d1014603680a1017602b408c849106a2123c028825686a302ec08c84910b9a0e041f989f5199214ca028c05107e5095e1cd835c814302b40368ce902321244050406b80d60fcc1c941e58b9e06220dcc12b03d102b6143806d015a07946d940ad892204643158d0b00da33a4056406d912201b408c83930c5e06e404b8093091e178c2ff41b984ae0e4c1f483eb023212440dc4257823201b41c983e306a2095a1f1c1171a1619921a8c3f3068e17a2160c63f18e501b644881190baa363c13e81190baa17ac24885ef07360d44304806d0c560f8c24b82c08c13124408c85d50bd6028631580a08bdf04642ea848f053e18bc321435d854e0d722f5c48f1a160a7c05986428bab17542f58491070204642e681b98c56171c24a81b88bd70a1c2eac119092218bc3158097014216661c984910c56342c2cc40a18142125c2e3c5c71c010e06165838085830b0431b439b85960e6a056c4330baa02b433144f398aa13ca2e0c96105aa26fa005c137001502862e085ea813b028404e45c18b8237fc5e1425784ae2b540a586148bab125424d8d35178a058457b459987d6177a299c57b0baa125416045178c3604cc0988a1c866b0cd459c864117e50cd619a86410266288a19ac60d169506e62998335026e06e21f1c60918a5046608c80cb0a2d046608c851707c618bc0c943e38a2e0796130812a837328dc0a38a0e82330e4c28b83e303720f7417f82c7025607941cc811904f218bc314849105120984108439d873a16d20dcc1b90256145a1cec0a3026e08aa0f2c3e5072906e6248839307ca09e40f283c907ba0e7428b810d0a2a06e20f2c2cf0ba216620dcc27903ca06e46d141e58bde12540f2463b8a860a22221c2770885145e27783930c76044c1ee83e307ca0f2432e864f0a2e19966de82fe8c9f03242be463b87260f24327851707c60f9433288910c7519961c983c907ca193c28b86568cc3005c6b74657912215f2327c39307ba0f94312463b84fa14d2300c47b03be114a168c2d1168902ae2da84330c7604c432740a1815602822eac6570c0205042ea4601958e04fc558400f801e2e4c563815f1835003e300800f156118060ac815317a902b630080ac8ca7243c27d891e8b4b178445d84910b49180624b815317bd178e00d89e68b5716d4219813f0b56126c2f145ab8b6a180424b86528147028c24b85aa8cbb19741ee83928b4b13ec2d2465d87260f2432e85cd07260f9444881e88cbf09f42be465d89220e7431484910bbe0b3c218439d85960f8c1cdc39d073516660cf8288845708ac24b85988cb7021c0f380688bbf198432f45358a6a199432d865d0bbd199e0f1851a8cc3126c33046538ca610ca332c49b0a69198e5788497162d198624a8cbc8cbf32dc24b8cf08cbb050409f849b1561196e24d86568a6b14d432d8141027e2aaa32dcad302a62e7a32bcba715b2054c5f94653827e2f7a327c22b09321662312c62115f513766148b79026231920f4c62509ba07a46cd463b886616d43278131092e2df2007c15516050036007800d0c7632b2327cc0916c604c4622464b96f2) (ReplayFast.packedGroup 6 0xcd4687861107aa0bcc38282c3071223e413988a6805b020c05f826b00da04ac0328425094e000c01980f50ce200b40028136805b07ec09583b509b20bac1eb83d9066a00b451780c3057e343c01b82330c22053443f88b10e7606a4697815f07a201ec05740bf80da04ac17880658066000c04181e3010a005c09580650a7e03b2032c08500ca15f2036c03300da02fc5b0406d818200cc001806c818300cc04180c1000604ac13583ad02061972060c1e30b11020e13e803280db14fc071400380660a1c095803300da020c13e8209094e09b4272846b02ee000c32b8136800704ac13e84250922136417583d7066a129430884fd1a3a17f419f855b0462000a041c03300d3083c104808b08da347c245806880db00cc104826d08d616241e58e3f0756015e18082d70b7e0ab2019c08300ae04ac019828505a209ec0368cff02760cd406082f906ca092a09dc4250936023409d813707ae09cc485413b959e36a2081c1030b4a1784139865282070234139887d123901b602b8033010604ac245806d0c4a09ec42683af0796160467f80c1864a15f2036c703022a092a02bc1110067020c115805700da040c0608033054e04ea036c22b00da09b42358d950795015e02b822a801f0f8c24d800e8457020c11c81030e06354c6e1822b05f60d9c218813a85f708ac0818dc313461c0c11c806d010604ac245826d04fe17242c0835f064a065c17d83e30b7a070426c87cd0f621c643e185fb05d508ae0818dc31346354c381823900da020c095884d04da09fc23b843102760b6c191832505ae114c0bf82fb04560bac1f185bd03820e4217ec3b7045713642de413b825608ac09d42fb8c3215dc0aa815f158508e65b0810389de0a22036c083025609ac11c83af02060bec3128df11bf2030405985db0c96126c1db84d704fe00cc03642fb80ae040e041826b04720ebc09581030c4a37c43818d531b860bec1b3843103710bee31289a31aa6176c21e817c8207020c1358239075e04ac14c8b61051237d431f826f020607a4181809709360c942634103851213c42ed861302060d7a11cc08304d611ec17e823901820eb417d4303811a152c22a885510ba21ac44e882c85fb11ec041826b0472354c4d1827f109a0eb417d82db064a19ca17dc303079508e6041823904d604ac178c3ad0c4908e611c805780ae038a11cc29908f609ac0958b61051213c41d6859703d105f613f85d082070c940f4408382061de4041826d1a3e022c23b84ed00d1040e041826d0256040c3818d53017209fc6e189a31962369c4268477032e10c4034848f05b605f4219847909f6047c11c417d825604ea081c08304da040c095828909e205f404580890492160403484e908e237cc17884dc82fb0a24278808304da040c095847702fa0a046f9860900d213742c08d1f05e3126c1538503027505f6041826d08ee0a24278810312360bec178858105fa0a9c095817d081e140c055813a810709ac041413b876e196c09d83498242047c481413b8a3a0f5c26c8c128107020c13d8285025633a408cccff0af9020e04180b904fe268c67486728107079c081807702560a242788083075e37cc31b8cfb017a082c26e849b011a152c41b885510ba04ec416408383be079c095808319ce37cc31b811905de180416b84dd0936152c1a4885c860b02e418241b99802177c1db41038b1209ac67483ad02060a640dc40e1802e0382339c12b075a1742338c54b011a09cc416466d81ae146230ccb6b14f604d460841dd83ba1e7209bc13714b9133e0cb819900ba133a308c6190c2119ae26b82c08cd3112c6c14131965204c45c8466582662a322c4c0e301c2015c6d5429f8b120a7c5e7466391ea27641df437f817a0dfa19fc33f14a1197660f8c5902662a0232dc22d12fd04de09b8a2502662cea09bc1370262292219fc33f143204cc598433f826e04c451f4239867e08e443f464f8e3a1c7c39281670e35191e5088adb026e2a7a19fc3b7067e2382230c7e30f66059c3e2421f8e9226420eec8090f5e1ffc38b8213043d076e05d81dd19cd06160c2846103b5190e09a8b7e8c83210c41281671029016e5bf8c6b026e2a3202cc08901160924333801b0032016c02c84ad081210ba31fcc47181604cc53a463798a238445b645cb96da314409b8a7c80470fec2438022899712fc265884e86270a94189459588ca172a298c8a112d2059c4cd44b7838a076429885a306c61652205c2d30962102a220c21509a21102258c4b1096d07ae0f589d48c6724940b388848c57090c253423f842e22bc6b9823e8973132425f88ee896f12dc25c8441074916be10a8dea87a7260417543c186da0f0415285af07a616a46b384d517a516d626584e7007217b421f8e12843f090c10f4543842a1314220c4e30881145e29f8288894f145c253410182023182263cc65185204cc5434425884a131c52b8131143d129e5a38a55026a2fba051c4330b6a04cc051444d981a29dc09a8b668893112422684a685fb0bf432d808a85fb0bf408c422b8456150c05144c1838229ba206c4c10819186e1bd8379174918563068bf102c62e1a309c20910950d9602f805706c917462e88b0717b2054c60f45d18ba22b2c0aa8ab48b7b16f43098bd702a62c12309c15502b22aca2ccc5990576055455b45bd9592)) (q (ReplayFast.packedGroup 6 0x6fa0e0c9431292235c1b683a1097e39420a2c121028a0e8c2d485ad0b06359c6b581b90a66164c4b18189054a21cc4fd88f6837316b46b581b90f5e13d43d841b98b0a1f0c3dd85490f7105160a281b9011a21bc1b9888a837306e41db89470a9225420dcc459037209c40dfc8e10a9223620dcc4f5129105163db87a50fa238a43e7408187ea0f241da812105be0f3413c81bf0922122c45b809911a207ec04e825f005e02040a283a30b4e142429685f70f1e073413b873b0e361cbc6518730828b04840dc8277038102060178121028a0e8c2d485090a7a160c2fb878f039a02445a183150a66282c58281c9056202020e6c7190e161c442a48712828b05140e0c72d0dda222a0a2c14508ca1d843ad85490eb906e60dc84650e1d06fe04d83c904be00bc22c812109ea139c2f685a307420e8c4a94145824205142648560828b250c0a2883a83731f443cc81450f4906d61d18bc9129501d603a825c8367048c20541af843e0eda0d4c191034f12ec2034197933a25744df88b30fee241c10b8442832b2be45748235155d061e0908be482ef0e2c28080d1026d056609b84d9094d053610984428297247c4d988c9103a202a0a2c36d0b69050e0a18aff029e052c55941438b7631b209dc0b10bd5042e206810b0c2a18145c74119973228f40998bac821f054430a40f181e2043c0ae815102ca2aea087c0f102862fe40ac8ade81e303c4087854117e1043e0a2814f158903c60a18c5a816302c416c80ef1a7203c2086c11d0b3104060598100821705143064103877a2732080c041060d036e139829c819f0f1c28340c1883624bc27b8930817709a407140b592f6252c4c6817912e502ae026804706cd01960098064813b02ec0ed880680cb012406e4017802e0a14143800304d202746a98703072a37040418431075a019204ec01704fe000c12f82690139020e2458082813b32ac3394099891611b404e806f0131027624683251b7612aa016ca39175204cc5ca4017800609a41d68003019e089c277828901b609a400b80c9005a03046fa806d0afa02d4013402d802e02ac04e802c8157000c13480cf01b602ac13e83af01fb03242e740ab800602ac067c017019e000c07e8667017602740d9821081fb033c00b82bd01b613bc08c828881eb222404640cf8006245c06740db8aea000a067c00304be04ac31240c1857a15f2055c4ef044e0a22042c13314d501b62d2808c80d704ac2be4021951a190c617401784ce000e010800304c21624035800304f200840368261123633a403d809d002e02e414389a3001e026a00bc0030042098413c806b00f60274036891b002e0a24060819f0156026a00bc0030042098413c806b00f602746748017010901b6001827904c201ac0108ce900f602740368085050e005e29f801701da15f2036c0030042098413c806b00f6027467480cf1aa61c0c18280b90862370c2d9806d00c9033e14487791a3e005c1c6857c813b122c236860911a612aa03dccb10116146c3c9406b8042000c03582611b6501b603682ee80d70084001827904c20d4431d4027804e08cc1188a31171204cc5ce4027813a08d45348c3f0266300a010c0211ad2008414c8027000609e42be8279017e0c94195825d037e1de4698402180d6000c1318287050a09fc1d68027000631540138df10e06000c0e681950042354c12e8cd11956112c71882fd00f617c2035c021004e000c3128263013609e403584248133114c0c3831080d717c413b85a48043122c013800304c609e40e6825d089611440e7809901b6354c38182871956020c03584a9019e3714217804900420ecc2e840db8006009c13c825d0896073c04c80db053215f206dc003004e09e412e844b039e02640e68199067e10942be8cff1122129c09b823109b2036c17581f307b22a5a04cc09902ee365404940db8f621e9c1c787aa813b2e8c51a8133171d01ae0878dc500d501ee0e083e280eb01bc2be406b8cd2097202dc075025100b623680570795009e0018263075a009c689802d004e0a1414387031aa610c41ca805b00cb06e46548ccf0186334a02dc00304c2098c14382590e06354c6df806d05b60b5c6db819708e600342f881dd076d00b6001825b04c6016c01683ae80b7009c14387031aa6000c12c848b1956020c668867f032e01ea013c05b01b60a8c013800304b2098428b405b8006098c1d6800304c6009c6e7825904c2016c03580650506172c04e83db0615027600282570cd60eda032cda30512187c0d7849b076e17fc0f6880909ee1fe202dc67f02920334085851701d9009e0018263075a353c12c802700d603d41418dc70b96019402d803b821a0522013c00304b609641e5841304c6122c6e783411a9e0eb46d1849104c219fc18d8d0d069a0d4c18f8383013a36dc144861f04061274080803b03e211a40da802705820acc33181a719fe0e4c07e820481eb0a2425681bd0916030404140bd88de122c67d80bd0415030e24b898a8183017c030824a817f02642908096815f19946354083895a335c255407b801a0f4c1c88cd91632057c5f0406d86460b6a032c4d9135d00ce1228204800700cc1418002805b104c1e5400380060a1c019400380da020c00180330256019425380bf04d600b403d8891026d01ee09584250c4a136417583b707ae) (ReplayFast.packedGroup 6 0x90c2dc817681b7239c4b48269108622644bc82730b0a03a42b28d770ba50166017811d00b20ea406d80fb075209a413581450272046207dc3a904d209ac0a1875081b704c44654059805e04740168059005a036c09580fa817b122c05e8e4281f738642d68d6b0b4e14b4091846b09160ea4134826b1c5a044407d8177102604f4398411184e6115c2a9864e81f7206c09e873a81b704ac091846b09160ea4134826b1c5a036c07d8841112e1d94121827300fe290c13d8a4481f7048c1b6843701f6150c40840fb86da0904269839e81b71dac44f8971038a09cc1b683c30821016606d81211bee169c29685a90af20ea4134826b00b22d5408840db89c211ac245812b07522394134826b02420db41d0882310e21d0471688ef0b4e01fc4f080fa805b036c1d4802d0163233c493893f02ce221a016c3a901b600b4058811f04d204ec0b38641027a09ac399413d80fe07142db413b823e215c45880d70b0a15a4291813d00fe04de135877e81632264139897904d219046e685651aee174c0748968805b240c4738269104a035c48284c310ea0ffc121802d11b602c413587448163088469d402d90ea04ac1e480b111e204ec074838b0059036e1d480db026e09a40a18131028a04e60e2836b0242035c10a85b70afe0c342b385650ad214f4296852f0a12148c2b1822317920e9409c828f030207540a8814f087638d465d87ca826304c443641438242232c41981c50afe15a428483a1124904de06d83a904d204ac0908137038a050c1238dcb08aa02320a1c4b7038a06cc090807f08ce074c0a1814b08ae15fc408414b85a6159c2b485790a120b9c1d18493128d050e1e480b1099a0f0c5264137824201fc23382d3026e0dac6fb85a90af20b9c19d83f5076a0f24336882d067a208209bc87111da119c16984e10f72070c0ff827703c9036e13480db075204dc0a1836b028a1344135839f0e55051640781671071050e1358750826f09ac39f40db8256036a088c74d0e3a328c3a140db84d2036c08881211bee09ac1b584410c9d04460908df70b4e0dac270826b0c9e1d3439480d7048603ec4f1811113d9036e169826b02421cbc327876b0e82131425880db0ec904c646a85491199046639581670eb1016616982690e3a01fc62187ef105211ac08c805914920dc428c411d84c600ba08cc3411b9e1022078c21501ae0942072cc2717320df46184099826e02642f5409d84f213ca017c02f02d600c41ef809d06b6122c6a88d4d06ae201c137812b0bd20b640cb813b029502761ef85e9013a04ac07882d901920ec417b85eb026e09ec25384d9138a0f144b3409d87be17a413c825f04c213cc42c82a907620bcc2f1842903d6171a04cc37b06f204c430d402f82d600c41ef85e9005e0d6c2458d511a9a0d5c403826f02560b64072813b013206a41e283c312a500be1ef85e907620bcc1aa82f505ee027468a802f025603c2017c25f04c213cc0178573023a0aa427385f50bda35fc6b385a302320edc0a189a7109e1dd41dc89aa82870e8445887f5137a09944ad409d84de09e4095809d05b204ee0648cff02b102760a2809d12f104660a1811909aa04ea0a5c8c9136603a41e1814b013106a64cd88b1137a1fd4482819f81d2064408f823e82d700c41a383b0829703a415480e717b504ee0cf85c68233050c26c8aac813302c409d80c90231020661884d9183100e61fd84bd063100c601c8081076200c44bd8907138a059c459403187ea0264018409d8fea24141b983b681330f240da809d10ea22c4447838b09ea023424588d101321ea413e8e48813b0f2407489cb0352241446d848b11a202641c5816b013a02440a541b58a6223c20d4c9cb120a13d4481416b8fca272c3de403191ce00c44bc8899086a1d9c45b85d88073020401c899d19860fd44ce83c912ba0ed445989bf104e1214152840703221fda01cc08100720ec20a5cab30192191a01cc27910b20fd41e483b5029606640b580390bca026420c825f0352228445887a9115a0da4152838b0912161a0d4c1a9132e26f43f8838b04ee391a0d4c09b0fca266c4248277019f090c199409b819e34f45e9403984be026c01c84f5116105ae4a6895b0fa6223c4ab838b04ee064464c403988b205ac4cb88530fe20da407480d704ee00e44f480c913c905ae22c816b192a362c130872082d717d42f98d670b36033c3f282770322364c24a8c9682970ed44b48945113225d40748485054a1f7404fc1a9088502061d883f50102027c1da83c9024206d42d68d6b0a56169c2cd85a90b060f340e081210296118418a8593037d027e1da83c9024206d42d3859b0b52160c16f83cd038206e418a8533055e05ac248848b0132234404e809f068a162c28884fe82d70ed409081b50b52169c2cd81b90b5a14ac29e809b02d622a446483c1118507064b38955129615246dc41bf91f622046618277055505ae048827706ee05ac13085a083731fb43f18805019e1eca040c3f507920ed409083b1010206e445b81bf074616b42848d6b0bee07042c984b50399070625c878f0e9a1d0c3a085490e5106fe0e081c9037e21bc44583590e5906e61e48121028a03d40e483a30b5206e42c182750a6613d44b141c9838209d413b886e83831edc3eb87a502ce1f3a0dfc12103822f242d68d6b0b26))) (q (q (ReplayFast.packedGroup 6 0x386c032408386d6158a032c36b1c55018e289856b0afd013665a8d690059012e1e180e4808f01340258046809b01243df87bb077a1e5c3d080e9072e1ee2025c7c302a2012602587b500921eec3e182690f8a12fc3de83c3095d012e3dd829b0f8a052c1ab846d0916179446884191b7608943db818902f21ef2024c7970092012c1e487b680971ef41da87bb0f860b5409088630b4e14b465187b880931eec02483c30f7901263cb87bb0f861ef409587b90242035c71e8cb5167d011e13487c4808701640238931008613d449740478f8e098c465892f1106085c02083c306da0a5c26284628087010c4978269106624ac13188cb1106090c282404392561f1c243892d0182220c492819104ee03a402182791196085c22181db19d62484150841907920d3c0da4043924a24ac2b689211bce01064bc803f807e239c08f804111321f740ee8974808300fc47387dd113222f44ba403f8082098c4bd81b9007e25da020c7dd04be09e42b6884312d225144ba814d113100fe27c8110807b08b408c4027884e06b200ac1c7046d004e227844b016e165a005c00b0259002600580088023018c005c00b002e009a005c027008200440098129007a00fc00583df03d1002e0088013025200f401f857d001609f413c8535008e192437d867d03220052020c02707c20102013c027007a00fc0098011008604a416c827f0ad9010e013800b0155009e013804307860f1c35940438d620f1436a4027807e00f400880130252010c0438027008e30c45cc8c27159a0df435880910c79011e090811f0d1d009e0088013025200fc01e82d9004e01940414027808e0124025804d004d021e0088013025200f402180990092011c0ba83ef066205b404e8169001600140434099807a00fc0cf40878db619240f286ba810709fc01e803f05760434551815f173101060088013007a00fc094817c804f0984484400b8016005c0134015808200f401f80151712051c55f400b8022011c2458013025200f401f80830afa09f44688087001613941d8804900260374312408384fe009c1f08011002604a401e803f0ba1009e6a68027007a004c008803f024e0b62013c27f1aa10056020803d007e054a005c00b04c6002c3288041007e09e40f58687023a1b82005c0150d3a19440058627023e122c38086130d0e106445e400b802a19446c880470022074c68f869d038e004c01e803f024e047c13a85930ace14dc29e80270d5e231436080911686280c56281d504fe2af455d822900162a52013c0470022074c68f8041007a01fc0ec8a0303de28fa00ac26b04d20054301860f0c16188c30382430476187200ac2690092004c008812701be011c020803d007e074c68f81c1004e18b432a8275042a00542be82870981009e13480470022074c68f81c1009601241258013024e037c020803d042e0054013828704e6130409e4027808200fc01384a6802b09a4023801103a6347c0e081c5002a012c0c581d10026049c02480df08d6010c01f804d04de09f4127848b0b92159c217808308a60a0471a833b05da163413f8dbd05ca026402c41c18096012412580130022049c06f803d007e18c433788b90d32196413b824302b209fc0e04153973a2b440a98bea83ef137c0e1859e833b03e40ce41eb8ca21c040c8868683cb0244021803d06c1008e0e18022832b024413b819483bb135c11d40ab807a010c2d583390155076e0c88416839b2a0453a81ed14d507260e4882f023e211c42b81db0ad214240e68bc883b7215c0e4882f0bce1e7a0e7c12506da085c1398b1a839b0f0c42741c98f3e072400182eb04f209846a68d8f10361c9443283b7107e213c13b82a5062d07263cf82790ada20fc048884f10ca0a9424282e310ad015e1f08056838330445e3815315f106fe6db80728373353412f8002833b067411a8404820b0adc0828420836b112429241a9837a0cb20cfcd9905b105a637186b70c8a05a40c4403180620fda0cbc12506da2d0c16a84030a71060609283c505aa149a0bbc3c9000a053a0b5c3c907e5054627b87be829f00b41f8414b8f8613d43e0414385d608b4088413d8c9a059c31c413b89be1652098c4bf0f1d044608888e904c6046608888e9023204c44bf813980063532098c5e11305047613b85708233044412f88e88223226c4b5827312fa226c0cf87de80b30164088893c80b31f2402c88cd110a085c1398119049e15946bb85671ace24ec69b89368233016446681c70f91016608c811d127209e46a6856d04c20ed4491893305aa097c090867700b1047627a893a8233044449e893509ee24ea088c93b04c618cc466410f8b8a33ac285815303f1042e0c884151a8e387a038c41f02f1015e1ee802c803700b402b801b07ba18bc314809d04be09846d482110735006e01683dd07d204ac317889100360b6202bc02d00ae0f746a64057805a0f74317889109ca015a00dc0970126006c038863480af0ec4095846d05b233a402b809681f70b2c04140db878612ca05ec40d021e042a058c0910a7a160c18a849b03ed01663a98d8d106900b602c802f023a0ea40588059005e047406d802d025614c408f84e304d209ac05e838b0c8227c42d740bd90ae04f43bf402d805e0474095802d075211ac05e805901b623c4134882507fe21d448280d709a2) (ReplayFast.packedGroup 6 0x39c13f805d0c12038c0ac400b8016098c13481c9002600841d482eb008a014410a81c500c6117402040638392085412a85690a4614242b2852d1a6625c426880d706d60dba028c8ef08be2412022c00b04d600841d482eb04d207243bf845f0ed5008613182690256004c0e4802501ae2cf400080208017098c022800b11aa09a44778007120a004c09580570392013406b8b3f078623e2022c00b04c60eac00388d48017002c09b8045001601fc13480410392071412680130b6d011649f800b801609a40e4821500a207140318043024615fc02283290ac9018e13481c9038a11c42bf81b3096e159c23e81fb05ca0cec2498581076d014613481c904d61dac3ac836b0856018a005c269001601cc0e4821500a2163c041826b0aa21d62039c1c500160dac13481c907f2018c4a0400b930e09ac6ea876b04d2002c0e440698bde2ffc0f98ac080cf048408f88fe80cb0eac003406184c604ac22685b109360edc1a4808080bf03040b1816502ba2a9a02dcacb02c22e5a02ac041078625ba01dc5ef180d00d6143800904fa015401a8113019215ea01ac287001201a402a827d006a00ec3124055806a371c0004009841a0a1c02a8017006a0fdc004820909460d5c124849f00b6017c06c81071b8209f412f80730af9016e14386250506046c066805b037d017e1438055002e00d41fb82991b82353c32f4055806a0a1c1f883cf028500f601e82ea806b09f46a8803380ae005a015c02d07ed00960038683008500866b4802a800f09ac13182690256001c0b7816d05be050c00081e90532188412480890cc20fda005c1c508b614340c240078016001c488828100fe0efc03e8077004a0b7c134828700421244142827f1ad201540278df91be217e46ce8a83006a06940f8842d0ed60a4c0194021850e0a04010876900be302c24b8429186d017e131808480430a1c14083bf05be09a414a8d69150637e471b8cf9058a00842ef80c300c230da003c263001601dc134800700021894015c29903d1001e1348281001601fc1df807705be04bc015818d187608040eb8c5f13b20a4c14a82910376311c0d0807f00f201f4012842d1a9e185c0c18b4f01a6001a005c2df0016017c52f8067023e2fda02fc24d196204ac08f8a4a80170b7c13482811c7e017c0328cb1050e29d424b849b15222a1c0058a7d1c2a37141f783e7151a098c54784d9118e02ec0e48c1511dd019652f824905d2126c632406182421df202fc26304d20a043a5882d0686244a02accf9058a12b2029c217038e121c0c88d93021e22f2028c12300c9013e0008050808b10fc258403787d2021a014c84502ce20b200fc5f10cf500761398277008d006614f80948027048408f890480231744000cce90022029c00980290002004400f8227182e08a45fe8bf701922e5c07b8037008a006400e8c4d012501160098c2917ee292c0128d2b011e18fc61b80cb03aa0ae41464029800202dc0498019033100060098011003e089c60b822917fa08645258bf701922e5c07b8037180a08d40008c2f005201140728c28808b011415a80c5184501160d180a5004a157a014cb97046a2fdc05280f70bd230a401482af056a30941458c2280032e5c60282350346292c5fb80a501ee000402285e91851011615b802980521734605400194962fdc0528b9706120004612832b0141007e00880e1003e36bc02283f7002d011665a80108027014c13d8013002e02ac00fc01101920282009c0ab00a6034405580eb00260cac1f940138156004c6fa80110192015407c80eb098e0c2401b83cd01be0abc027837d015e007c09f8df514be009405480ad008a017c2c8401f8226112c22382c7003e07f2027c2af01560044064805501f2031c01b805304de04fc090811f14be1b4447880a9033a018402f87e50846011402782610ed903ae00880ab0192039619280a081bf31840998a848027004c055805301a317a427783f2802702ac0b58013063903160898dbc81570044053c0b31b5a128202fc1a3034a017c0f0863e812b326c14f8bd9046a3312042c11f087101860428c4080a7014c07e801080bf30ec0998a6480ab28ec0998baa80a700440598b610ada246404a40118c4a02cc008827f0bf2055402981091b5a03b2029cb2f026a28ea008c05f167a292c068862501660a1c142827f1bf237c42fc801100a630dc16782c9059a008454182ff0c960dc4170804280a718940598a4b167a034402f82871bf20a146f8827f0bf2004403080ab172e03fc053849709ae170c0f681011809004607f81a5014e00440628bfd00aa07542ac855d0a1e15140298207180a125c07240c5835606dc6028c3703da125c26b85c28157189413f85f9006e02ac0b1847481572cf43128a4b050a37c407f82871bf2029c05580d1004a37041f2864b01be0082055c05f122a189202fcb3d1496034431280f3021204545cb8df1006e031402f80eb0a3e041414380ab1bf10416312811700420adc1588c29065e0c842f4405f8c4a045c0108109172e017c1bd837d186a155c19740e5836230da068c0d100ee189409a828504fe37c42fc823319562e5a06fc1a5020a13640c740dd85760306060815b02ae2aba060cac502c22e3a055c1a506e9026622180e9078e0a940d3408787da00b2018ccb51ad200c2032c5a306c6)) (q (ReplayFast.packedGroup 6 0x394c57c84d71615008e037851504b9007e04f801f11460bac4cf87e704ee042c0dc89a0803f008c02c827903a615b4025807104be027415485151b9e06640238037006200bc01f807b050a12641ce801e80f7002c4528951032a1fa2038c057008f008c02c804b04f215b400588a512a21fa413b8091008e2c1a025c48b006a2342011c467013e012c03882eb133e1f9c09885f500462652025c46705be09e40e9856d04be01ec0508d4d076a015c42c8199009601fc031808900f202140e184e10b3d01fe265807f030e1f9203fc03500fe0732025c08b0f4e204c446804b1141028605088a7011613d445240a18016119c03087e912a207dc4d4409f813e08f412f83cd0271027e1e6825f001604e403040998322121c04c405584fe004200fc08d005a006c1c3805504820182003c007003d026e00381ae8063001c0184095800e1702036c00700d9024e0038880811f001c459408b800e22a2044c0070fd9021e00388e2810b001c4aa4083800e259a040c007139d01f600388fa80f3001c4ce4077800e26fa039c007112901c600389a480d3001c4ee4067800e2322032c0071015018e00389ac80c3001c4d8405f800e259202ec0071011015600389c280a7001c4ed4051800e09b2026c1991b9e0372025c2d51b1a17d42f68869027501162f48ca707ed00ee00081e8807301a401d402f93f2064c6d9862f005500960de80fb0bb9004e193856b10c5002e005804d0bc2009401783c3009603a401c856d079205dc13c8cab0256004c5cc4039801600bc1e1804b01d20db4012803912be0b544018277074d00e6026800b005e0f0c02581cf01d2009402287d711c200e4109825f039100e61b684df007213244a4404b8096002c01780250f62224c241809101aa2302025c00b005e0f0c02685e1004a15b413c87b1096621fa017c025116200bc028847f001601342f080250fea256c13b856d04f2012c4824051804a26f2017c025137a00bc01288b0805f002c15283c709020094074809f0fe9002e01287eb009a1784012800b12a615b413c802e8017002c017c04d08b2009447c827112e1002e184804d0bc200940028091114e097c0e482791356002c0c8827700a2329c05f8515005e13aa028cae902f6133c39c8ae31536087457c404d804a002c4d980250016202c012800b00a2259c026891f04f209843ca88c90ada0bac4ee82771c3e14ec2cd810313250146012800b101627744e28de703222322026c0250016202c012800b13662774028804d1192012e10b804a80a3009400584831015012e18c80530322012c2aa404d84ea202a025c4970add011e28a8000807b048440c83a08053015c0004025807a011c00384f5004a0f240268025007a011c01481670792001c27a841f016900a61e4800709ea13ec02587ed12aa00a44ce404d937e20144b0802984ea00a2025c8c3009a36e2012c005007a011c126800709ea053c0b98cab02e2009446188a9083e047c459812b0786012c04081a91871009601e8005029e32ac0b68047000e13d4126811f025601443f680250fed0146139821713fa175c4df89ad0ad20f0c294404789ea001c02388a909ea001c023805104f22202028c4f5000e00f4023856d116622541e3812105aa218c2d48d67102e230a026c0711165011e01e800709ea013402382790fda15b43ec8805083e026c3f1404d84ee00f400384f5009a062413c89ad0ada03a44b0825f10ce174c2aa853d06ee09843c8404d84ee00f400384f5083e042c026874f019e099c418404d84ee042c00384f504f215b412f82610ec61ddc0a68726807b001c27d803c808b0b541b6845909be0a94189859d0709010e1e181ce805300a42b385a9030100a60e380b0804f055c0ad8ab4804b03a41e18b9880430eb4003c02504d200840218007005209f4235848b066e009a014c26b00420b7c0218007009a098c095800b04fe00b4002862f0c520234014808b1b5218aa021c02105be15b4003826b1222015c026807b1aa200dc01f804307d60a146558ca700be0182021c02d11ba0a2201fc287088a14fc1cc802c804f09fc016402580420b7c032402184c600841348043007e009443a8025007e009c0a1887108be2032013c025007e0ea41408878804b00fc005802707520a04012812b11fe019c4148243042627cc1a54027807e002c0a18189025601144128121004d0116023800b0486084c00e8bb10832011420f88ed08be240a022c0350b9100fe005804502ce00941d481430256047c013803e808b002c14d812b023e01140a1816f004e01043d4827501e101160a180270c81010e134800b008a207c200886d0486010c10d854f0a8e328c02c404584d2002c0218167101e08bc443402780060eec0b78bf9072a0a14040402184c6009c1348021103e002c200886d003a090c0c48b59008d00861fe800b04d2008414d800302860624214812b083a13ec4818349077630e2013c263008a009c14d826907fa002c0018143085204ac27d808d0692059c02a8989083a30e2013c04504d2009c0a28042804f002c13580510e56023401387a280a309cc121821510c21d5c3aa8dd10e1901161fe802108d600d424584a9083209a4005804304d6059c0a2854d0e55008601a848b0b0211ac25482cd04d2002c14d8393000635442178d7904d6) (q (ReplayFast.packedGroup 5 0x9844854023803e1e0c23284c9136a00f44d0401f8012026a00cc01f02ea042401080010031007e13f80b30172008400f80c90031007e010804f08ea05942fc401d84fe001a00dc279000d00662ea802700b5004e0098bf715ba056c638401386ba0502006c27d000f002c2b6801d0032023400983b70046003402b801b1956001c07a804d004900362b6800b0026007401183b7011a007c017800d033221646e780f50692307a017c8010faa0f043f4402582560d2401c89ef00921fcc4eb87e88047006428a8097194e006c144877904be089c07a84ea803b00746a880570ada004c1448cff004615f402285e9004a12b2011c007025500760038d5100ae15b46538cab02561742009c28700623544004856d0026007401f87a6803b002400e856d0062354402b8022802734741da85cd03f6004c01a81c704ea011c4c7802f03ea253a017c275008603a44ad8957032200ba023c1fb008e223406d888e808f09d40e3809116862b5c29d85390b36342416e825311562284456813f09762eca01ac189006a21cc43a886f078221fa01ac277032230fc5748147012200bc4704013802606240498087013201f2009c3b5038e09d4009808b00e6065c0474013802601e4031819b0109004e13a83b5008e03a40178191012a01dc09280128063002c004856d003203d400d802380460aa406484ea80471734035401f93321fcc4ac8099137500660188060801309e4003c0070016007c12e84f302fe015c0048cab00460234142801880470974227844b050e34a2004c007003e15b401180350afa33fc4488009051100d600f825d0396001c2b68035051214fc0778074806b007c003856d19fe01d200fc0350016001c2b6801f00a600c46a8804b07ce045412f828711be12b2018c0310119012e0038d5100ae0aa40254053806a0a1415480070036001c025c56d00460522023c06700d2019404c8082806b001c12f82a9001615b400f8035008e03a40258d51076e1e743ea824317a1012e0038035008e0aa402b885903320062023c0070ada007c01fc7ad0f4a1ec41e087a8806b001c154856d0046002c01f808d1a9a015c42c8199006a003201fc00704be15b4011800b003e03a413b8aaf178e024401f8d510a9620f201fc007003e03a413b805717b1001e00f800b04f2001c00b8d511b1e08f4036803180ba017c04c8052800f001c0dc806c800f0bac005801f0372001c018825f10b900c613b8081097e137c4e382430426136c1b689b4805f2ed44488cff19321364644401f813e007c01782610edd00be00f82790ada09843ae87310eea1dcc389809104ee06440118ae90e72) (ReplayFast.packedGroup 4 0x24095801b000e09fc001825f000a000402b8cab0021001e003800f00560034448803a800f001c0058249003e003a003c0070c4a00360198000800f003400380210019003e00b8000801b032402a803a800b005c002400780ae0002002c12b00030004003827f0002053c002889105b1001600280c9017a000413e814f0226002c0178398800b0014001c009000500161c08ce9000200dc0168005001a003c18780148003006401080010025006e1338261000704ac00d80210005006e0018051006e002c01140038006007400d8ce900250076001801b00a2077c0f181e7002e001c278837f004e0014015401b8006006c0288625004218940168037000a008a00dc003053200ec0018cb5005a0082007c0a30035000e001801d0031000e00183e700a209fc1438025005232ac00740298052000a012c28707ce009200ac0fb002900be1658014804f376c00a40258bb60052011c8b70029007e1ab8014803712b400ac0250046007c00a808d008600bc00d8026805f00544764027847a0442012c01512dd008e0208015876e005427b801e802b008c00a89988047008c00a801f011a272c48140238036008a00ac015011a15241db40158046001c137801f003623dc00a87e88047008c4da8025003e268406d87f8804b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18683 : (runProg 6 (evenMask 217) (s18683,get4 s18683 0) p18683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h94 h96 h106 h109 h123 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5303 u87 87) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1189,(R Z6673 u46 46),Z1189,Z1189⟩,⟨Z2581,Z7321,Z2581,Z2581⟩,(R Z4122 u87 87)⟩,⟨⟨Z251,(R Z5429 u91 91),Z251,Z251⟩,⟨(R u96 Z1638 96),(R Z6852 u46 46),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u53 Z2809 53),Z7555,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z563 4),(R (R Z5561 u109 109) u115 115),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1973,Z6990,Z1973,Z1973⟩,(R u64 (R (R Z3289 u32 32) u63 63) 64),(R Z4704 u115 115)⟩,⟨⟨Z864,(R (R Z5771 u106 106) u124 124),Z864,Z864⟩,⟨(R Z2210 u59 59),Z7165,(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3683,Z5172⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5329,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1311 u30 30),Z6740,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2672,Z7367,Z2672,Z2672⟩,(R Z4178 u124 124)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5473 u91 91) u107 107) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1765,(R Z6897 u46 46),Z1765,Z1765⟩,⟨Z2897,Z7621,Z2897,Z2897⟩,(R Z4474 u106 106)⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5653 u106 106),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z2010,Z7034,Z2010,Z2010⟩,Z3451,(R Z5080 u109 109)⟩,⟨⟨(R u4 Z982 4),(R Z5798 u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2318 u46 46),Z7191,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3724,(R (R Z5208 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5373 u106 106) u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1394,Z6767,Z1394,Z1394⟩,⟨(R u53 Z2732 53),(R Z7419 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4230 u87 87)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5500 u91 91) u115 115) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u68 Z1853 68),Z6920,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2948 57),Z7699,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4548⟩,⟨⟨(R u15 Z707 15),(R Z5695 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2052,Z7066,Z2052,Z2052⟩,Z3543,(R Z5105 u106 106)⟩,⟨⟨Z1023,(R (R Z5832 u109 109) u124 124),Z1023,Z1023⟩,⟨Z2412,Z7232,Z2412,Z2412⟩,Z3789,(R Z5231 u87 87)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5401,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6790,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u53 Z2760 53),(R Z7470 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4282 u109 109)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5539 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1937,Z6944,Z1937,Z1937⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7805,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4616 u107 107)⟩,⟨⟨(R u15 Z723 15),(R Z5745 u115 115),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z2079,Z7109,Z2079,Z2079⟩,Z3589,(R Z5145 u124 124)⟩,⟨⟨(R u94 Z1113 94),Z5965,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2484,(R Z7283 u46 46),Z2484,Z2484⟩,Z3841,(R (R (R Z5274 u87 87) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5308 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1223 96),Z6719,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7337,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,(R Z4130 u91 91)⟩,⟨⟨(R Z279 u78 78),(R Z5450 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6871,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u53 Z2822 53),Z7579,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4374⟩,⟨⟨(R u68 Z577 68),(R Z5567 u115 115),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1977,Z7006,Z1977,Z1977⟩,Z3337,(R Z4722 u124 124)⟩,⟨⟨Z908,(R (R Z5779 u106 106) u115 115),Z908,Z908⟩,⟨Z2243,Z7175,Z2243,Z2243⟩,Z3691,Z5179⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5334,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u94 Z1331 94),Z6745,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2713 u115 115) u124 124),(R Z7384 u46 46),(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,(R Z4190 u87 87)⟩,⟨⟨(R u4 Z347 4),(R (R Z5479 u91 91) u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1813 u107 107),Z6902,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2907 u128 128),(R Z7639 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4498⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z5665 u106 106),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2018,Z7046,Z2018,Z2018⟩,Z3465,(R Z5088 u91 91)⟩,⟨⟨(R u4 Z990 4),(R (R Z5807 u107 107) u115 115),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2388,Z7197,Z2388,Z2388⟩,Z3738,(R (R (R Z5214 u87 87) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5382 u107 107) u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1419 u32 32),Z6774,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u117 Z2740 117),Z7431,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4240 u87 87)⟩,⟨⟨(R u65 Z415 65),(R (R Z5506 u91 91) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1860 68),Z6927,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2952 57),Z7715,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R u15 Z711 15),(R (R Z5714 u106 106) u124 124),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z2059,Z7073,Z2059,Z2059⟩,Z3563,(R Z5110 u115 115)⟩,⟨⟨(R u53 Z1039 53),(R (R Z5844 u115 115) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u127 Z2435 127),Z7241,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3803,(R (R Z5249 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5412 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z6809,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u117 Z2780 117),Z7477,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4302 u124 124)⟩,⟨⟨(R u15 Z512 15),(R Z5544 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1949 u46 46),Z6962,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u94 Z3204 94),Z7824,(R u94 Z3204 94),(R u94 Z3204 94)⟩,(R Z4642 u109 109)⟩,⟨⟨(R u15 Z729 15),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u57 Z2086 57),Z7116,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3595,(R Z5153 u106 106)⟩,⟨⟨Z1125,Z6197,Z1125,Z1125⟩,⟨Z2491,Z7290,Z2491,Z2491⟩,Z3866,(R (R Z5281 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5317 u91 91) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1231 u87 87),Z6726,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2623,Z7344,Z2623,Z2623⟩,Z4142⟩,⟨⟨(R u15 Z301 15),(R Z5460 u91 91),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1718,(R Z6879 u46 46),Z1718,Z1718⟩,⟨Z2859,(R Z7584 u46 46),Z2859,Z2859⟩,Z4394⟩,⟨⟨(R u68 Z586 68),(R Z5572 u115 115),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1995,Z7013,Z1995,Z1995⟩,Z3353,(R (R Z5063 u87 87) u106 106)⟩,⟨⟨Z935,(R Z5784 u106 106),Z935,Z935⟩,⟨Z2254,Z7181,Z2254,Z2254⟩,Z3708,(R Z5185 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5338,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1346,Z6751,Z1346,Z1346⟩,⟨(R (R Z2717 u115 115) u124 124),Z7389,(R (R Z2717 u115 115) u124 124),(R (R Z2717 u115 115) u124 124)⟩,(R Z4200 u87 87)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1827 4),Z6911,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2916 57),Z7665,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4520 u107 107)⟩,⟨⟨(R u14 Z653 14),(R Z5670 u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z2025,Z7055,Z2025,Z2025⟩,Z3527,(R (R Z5093 u91 91) u107 107)⟩,⟨⟨(R u68 Z1006 68),(R Z5812 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z7215,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3763,(R (R (R Z5219 u87 87) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5390 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1470 u30 30),Z6780,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u117 Z2751 117),(R Z7440 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4248 u87 87)⟩,⟨⟨Z440,Z5525,Z440,Z440⟩,⟨(R u53 Z1874 53),Z6933,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2956 57),Z7724,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4589 u107 107) u109 109)⟩,⟨⟨(R u15 Z715 15),(R Z5721 u107 107),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z2065,Z7079,Z2065,Z2065⟩,Z3574,(R Z5128 u106 106)⟩,⟨⟨(R Z1070 u87 87),(R Z5850 u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2461,Z7245,Z2461,Z2461⟩,Z3809,(R (R Z5259 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5421 u91 91) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1564,Z6821,Z1564,Z1564⟩,⟨(R u117 Z2784 117),(R Z7483 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4326 u91 91)⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R (R Z5551 u107 107) u109 109),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨Z1959,Z6976,Z1959,Z1959⟩,⟨(R u127 Z3257 127),(R Z7838 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4674 u115 115)⟩,⟨⟨(R u96 Z803 96),(R (R (R Z5758 u106 106) u107 107) u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2151,Z7147,Z2151,Z2151⟩,Z3647,(R Z5159 u107 107)⟩,⟨⟨Z1137,Z6273,Z1137,Z1137⟩,⟨(R Z2503 u128 128),Z7298,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3875,(R (R (R Z5287 u87 87) u109 109) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5323 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1288,Z6735,Z1288,Z1288⟩,⟨Z2666,Z7350,Z2666,Z2666⟩,(R Z4158 u109 109)⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R (R (R Z5465 u91 91) u106 106) u109 109),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R Z1760 u106 106),Z6888,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2878,Z7600,Z2878,Z2878⟩,(R Z4412 u124 124)⟩,⟨⟨(R u68 Z592 68),(R Z5579 u115 115),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2003,(R Z7027 u46 46),Z2003,Z2003⟩,Z3373,(R (R Z5070 u87 87) u124 124)⟩,⟨⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R (R Z5792 u107 107) u109 109),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7185,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3718,(R Z5197 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5360 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1358,Z6759,Z1358,Z1358⟩,⟨(R u53 Z2725 53),Z7395,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4216 u87 87) u106 106)⟩,⟨⟨(R u68 Z371 68),(R (R Z5491 u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1837 4),Z6915,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2927 57),Z7676,(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4538⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z5676 u107 107),(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z2029,Z7062,Z2029,Z2029⟩,Z3538,(R Z5098 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R Z5821 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2403,Z7222,Z2403,Z2403⟩,Z3782,(R (R Z5225 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5395 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u94 Z1476 94),Z6785,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u53 Z2755 53),(R Z7457 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4260⟩,⟨⟨Z469,(R Z5533 u107 107),Z469,Z469⟩,⟨(R u117 Z1909 117),Z6940,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u64 Z3071 64),(R Z7787 u46 46),(R u64 Z3071 64),(R u64 Z3071 64)⟩,(R Z4606 u107 107)⟩,⟨⟨(R u15 Z719 15),(R Z5728 u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z2073,Z7096,Z2073,Z2073⟩,Z3581,(R Z5135 u124 124)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5863 u115 115) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u64 Z2473 64),(R Z7261 u46 46),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3835,(R Z5266 u87 87)⟩⟩,⟨⟨⟨(R u14 Z237 14),(R Z5425 u91 91),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z6827,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u117 Z2788 117),Z7499,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4354 u91 91)⟩,⟨⟨(R u4 Z554 4),(R (R Z5556 u107 107) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1966,Z6983,Z1966,Z1966⟩,⟨(R u64 Z3278 64),Z7846,(R u64 Z3278 64),(R u64 Z3278 64)⟩,(R Z4694 u115 115)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2194,(R Z7159 u46 46),Z2194,Z2194⟩,Z3675,(R Z5165 u109 109)⟩,⟨⟨Z1155,(R Z6519 u46 46),Z1155,Z1155⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7304,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3879,(R Z5294 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5304 u87 87) u115 115) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1192,Z6715,Z1192,Z1192⟩,⟨Z2582,Z7323,Z2582,Z2582⟩,(R Z4124 u87 87)⟩,⟨⟨Z270,(R (R Z5444 u91 91) u106 106),Z270,Z270⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z6859 u46 46),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u53 Z2810 53),Z7572,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4359 u91 91) u124 124)⟩,⟨⟨(R u4 Z564 4),(R Z5562 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1974,Z7003,Z1974,Z1974⟩,Z3317,(R Z4709 u124 124)⟩,⟨⟨Z873,(R Z5772 u106 106),Z873,Z873⟩,⟨(R Z2212 u59 59),(R Z7167 u46 46),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3684,Z5174⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5330 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1313 u30 30),Z6742,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2673,(R Z7373 u46 46),Z2673,Z2673⟩,(R Z4180 u124 124)⟩,⟨⟨(R u4 Z341 4),(R (R Z5474 u91 91) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1773,Z6898,Z1773,Z1773⟩,⟨Z2901,Z7625,Z2901,Z2901⟩,(R Z4478 u107 107)⟩,⟨⟨(R u14 Z609 14),(R Z5654 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z2011,Z7038,Z2011,Z2011⟩,Z3456,Z5081⟩,⟨⟨(R u4 Z984 4),(R (R Z5799 u107 107) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2319 u46 46),Z7193,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3733,(R (R Z5210 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5374 u106 106) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1398,Z6768,Z1398,Z1398⟩,⟨(R u53 Z2735 53),Z7421,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4234 u87 87) u115 115)⟩,⟨⟨(R u68 Z379 68),(R (R Z5501 u91 91) u115 115),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u68 Z1854 68),Z6921,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2949 57),Z7700,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R (R Z4558 u106 106) u109 109)⟩,⟨⟨(R u15 Z708 15),(R (R Z5708 u106 106) u107 107),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z2055,Z7069,Z2055,Z2055⟩,Z3547,(R Z5106 u107 107)⟩,⟨⟨(R u53 Z1027 53),(R Z5833 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u15 Z2414 15),Z7235,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3791,(R (R Z5232 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5408 u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6791,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u53 Z2761 53),Z7472,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z4290⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5540,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1945 u46 46),Z6950,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7809,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R (R Z4632 u109 109) u115 115)⟩,⟨⟨(R u15 Z724 15),(R Z5747 u124 124),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z2080,Z7112,Z2080,Z2080⟩,Z3591,Z5146⟩,⟨⟨(R u94 Z1116 94),Z6105,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2485,Z7284,Z2485,Z2485⟩,Z3854,(R (R Z5275 u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5310 u87 87) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1224,Z6722,Z1224,Z1224⟩,⟨(R Z2609 u113 113),(R Z7339 u46 46),(R Z2609 u113 113),(R Z2609 u113 113)⟩,(R Z4132 u91 91)⟩,⟨⟨(R Z280 u78 78),(R (R Z5454 u91 91) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u65 Z1689 65),Z6872,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 (R u117 Z2834 117) 127),Z7580,(R u127 (R u117 Z2834 117) 127),(R u127 (R u117 Z2834 117) 127)⟩,(R Z4382 u106 106)⟩,⟨⟨(R u68 Z580 68),Z5568,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1982,Z7007,Z1982,Z1982⟩,Z3339,(R (R Z5058 u87 87) u91 91)⟩,⟨⟨Z911,(R (R (R Z5780 u106 106) u115 115) u124 124),Z911,Z911⟩,⟨Z2245,Z7176,Z2245,Z2245⟩,Z3694,(R Z5180 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5335 u115 115),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6746,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R Z2714 u115 115) u124 124),Z7385,(R (R Z2714 u115 115) u124 124),(R (R Z2714 u115 115) u124 124)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u4 Z351 4),(R (R Z5481 u91 91) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6905,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R Z2909 u128 128),Z7641,(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z4502 u124 124)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z5667 u106 106) u115 115),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z2021,Z7047,Z2021,Z2021⟩,Z3467,(R Z5090 u91 91)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5808 u107 107) u115 115) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z7198 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3739,(R (R Z5215 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5383 u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6775 u46 46),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u117 Z2741 117),Z7432,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4242 u87 87) u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z5522 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1862 68),(R Z6928 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2953 57),Z7716,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4574 u106 106)⟩,⟨⟨(R u15 Z712 15),(R Z5715 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z2061,Z7076,Z2061,Z2061⟩,Z3566,Z5111⟩,⟨⟨(R u117 Z1058 117),(R Z5845 u115 115),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),Z7242,(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,Z3805,(R Z5252 u87 87)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5413,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z6814 u46 46),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u117 Z2781 117),(R Z7479 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z4306⟩,⟨⟨Z517,(R (R Z5546 u106 106) u115 115),Z517,Z517⟩,⟨(R Z1950 u46 46),(R Z6967 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7830,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,Z4650⟩,⟨⟨(R u15 Z731 15),(R (R Z5754 u106 106) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u57 Z2089 57),Z7119,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3596,(R (R Z5154 u106 106) u124 124)⟩,⟨⟨Z1130,(R Z6217 u46 46),Z1130,Z1130⟩,⟨Z2493,Z7294,Z2493,Z2493⟩,Z3868,(R (R (R Z5282 u87 87) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5318 u91 91) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1239 57),(R Z6727 u46 46),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2634 u59 59),Z7347,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z4146⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5461 u91 91) u124 124),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1724,Z6884,Z1724,Z1724⟩,⟨Z2869,Z7585,Z2869,Z2869⟩,Z4398⟩,⟨⟨(R u68 Z587 68),Z5573,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1998,(R Z7018 u46 46),Z1998,Z1998⟩,Z3355,(R (R Z5064 u87 87) u107 107)⟩,⟨⟨Z938,(R (R Z5786 u106 106) u124 124),Z938,Z938⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z7182,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3710,(R Z5187 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5353 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1347,Z6753,Z1347,Z1347⟩,⟨(R Z2718 u124 124),Z7390,(R Z2718 u124 124),(R Z2718 u124 124)⟩,(R Z4206 u87 87)⟩,⟨⟨(R u68 Z365 68),(R (R Z5486 u91 91) u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1828 4),Z6912,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2917 57),Z7667,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4524 u109 109)⟩,⟨⟨(R u14 Z654 14),(R (R Z5672 u107 107) u109 109),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z2026,Z7056,Z2026,Z2026⟩,Z3528,(R (R Z5094 u91 91) u109 109)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5814 u107 107) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7216,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3776,(R (R Z5220 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5392 u109 109) u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1471 u30 30),Z6781,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7441,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R Z4254 u91 91)⟩,⟨⟨(R u14 Z446 14),(R Z5527 u115 115),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u53 Z1879 53),Z6934,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u64 Z3064 64),(R Z7728 u46 46),(R u64 Z3064 64),(R u64 Z3064 64)⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u15 Z716 15),(R (R Z5722 u107 107) u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2066,Z7080,Z2066,Z2066⟩,Z3575,(R Z5129 u107 107)⟩,⟨⟨Z1076,(R Z5855 u115 115),Z1076,Z1076⟩,⟨(R u64 Z2462 64),Z7246,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3823,(R (R Z5260 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5422 u91 91) u107 107),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u15 Z1565 15),Z6823,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u117 Z2785 117),(R Z7484 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z546,(R Z5552 u107 107),Z546,Z546⟩,⟨Z1961,(R Z6978 u46 46),Z1961,Z1961⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7840,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,Z4678⟩,⟨⟨(R u96 Z804 96),(R (R Z5759 u106 106) u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z2157 u46 46),(R Z7148 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3651,(R (R Z5160 u107 107) u115 115)⟩,⟨⟨Z1146,(R Z6277 u46 46),Z1146,Z1146⟩,⟨(R Z2504 u128 128),Z7301,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3876,(R (R Z5288 u87 87) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5324 u91 91) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1296,Z6736,Z1296,Z1296⟩,⟨Z2667,Z7364,Z2667,Z2667⟩,Z4166⟩,⟨⟨Z334,(R (R Z5466 u91 91) u106 106),Z334,Z334⟩,⟨(R Z1762 u106 106),Z6892,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 Z2879 64),(R Z7601 u46 46),(R u64 Z2879 64),(R u64 Z2879 64)⟩,Z4414⟩,⟨⟨Z595,(R Z5581 u124 124),Z595,Z595⟩,⟨Z2005,Z7028,Z2005,Z2005⟩,Z3393,(R Z5073 u91 91)⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2293 u107 107) u124 124),Z7186,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3719,(R Z5201 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5363 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1363 u59 59),(R Z6760 u46 46),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u53 Z2728 53),(R Z7407 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R (R Z4218 u87 87) u107 107)⟩,⟨⟨(R u68 Z372 68),(R Z5492 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1838 4),Z6917,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2928 57),Z7680,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4540⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R (R Z5677 u107 107) u124 124),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z2030,Z7063,Z2030,Z2030⟩,Z3539,(R (R Z5099 u91 91) u124 124)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5828 u109 109) u115 115),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u15 Z2405 15),(R Z7223 u46 46),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3784,(R (R Z5226 u87 87) u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5398 u115 115),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u94 Z1481 94),Z6787,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u53 Z2757 53),Z7458,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z4266⟩,⟨⟨(R Z487 u78 78),(R Z5534 u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u117 Z1913 117),Z6941,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z3072,(R Z7792 u46 46),Z3072,Z3072⟩,(R Z4608 u107 107)⟩,⟨⟨(R u15 Z720 15),(R (R Z5729 u109 109) u124 124),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z2076,Z7098,Z2076,Z2076⟩,Z3583,(R Z5138 u106 106)⟩,⟨⟨(R Z1101 u30 30),(R Z5864 u115 115),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u64 Z2474 64),Z7262,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3837,(R (R (R Z5268 u87 87) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u14 Z242 14),(R (R Z5426 u91 91) u115 115),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z6830,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R u117 Z2789 117),(R Z7508 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4355 u91 91)⟩,⟨⟨(R u4 Z555 4),(R Z5557 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1968,Z6985,Z1968,Z1968⟩,(R u64 Z3281 64),(R Z4696 u115 115)⟩,⟨⟨(R u65 Z840 65),(R (R Z5766 u106 106) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2196,Z7160,Z2196,Z2196⟩,Z3677,(R Z5166 u109 109)⟩,⟨⟨Z1182,Z6581,Z1182,Z1182⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7305,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3881,(R (R Z5295 u87 87) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5305 u87 87) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1207 u32 32),Z6716,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2585,(R Z7328 u46 46),Z2585,Z2585⟩,Z4126⟩,⟨⟨(R Z275 u78 78),(R (R Z5445 u91 91) u107 107),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z6865 u46 46),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u53 Z2818 53),(R Z7574 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4362 u91 91)⟩,⟨⟨(R u4 Z566 4),(R (R Z5563 u109 109) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1975,Z7004,Z1975,Z1975⟩,Z3331,(R Z4711 u124 124)⟩,⟨⟨Z882,(R (R Z5774 u106 106) u115 115),Z882,Z882⟩,⟨(R Z2215 u59 59),(R Z7168 u46 46),(R Z2215 u59 59),(R Z2215 u59 59)⟩,Z3686,(R Z5175 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5332 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u94 Z1325 94),Z6743,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2674,(R Z7379 u46 46),Z2674,Z2674⟩,Z4182⟩,⟨⟨(R u4 Z345 4),(R (R Z5477 u91 91) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1782,Z6899,Z1782,Z1782⟩,⟨Z2904,Z7637,Z2904,Z2904⟩,(R Z4482 u109 109)⟩,⟨⟨(R u15 Z615 15),(R (R Z5663 u106 106) u107 107),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z2012,Z7042,Z2012,Z2012⟩,Z3458,(R Z5085 u124 124)⟩,⟨⟨(R u4 Z987 4),(R Z5800 u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2320 u46 46),Z7195,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3735,(R (R Z5211 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5378 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1410,Z6770,Z1410,Z1410⟩,⟨(R u53 Z2736 53),Z7428,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4236 u87 87) u115 115)⟩,⟨⟨(R u1 Z389 1),(R (R Z5503 u91 91) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1857 68),Z6923,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2950 57),(R Z7701 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4562 u106 106)⟩,⟨⟨(R u15 Z709 15),(R (R Z5709 u106 106) u109 109),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z2056,Z7070,Z2056,Z2056⟩,Z3548,(R Z5107 u109 109)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5835 u109 109) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u15 Z2416 15),Z7236,(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3792,(R Z5233 u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5409 u115 115) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u94 Z1533 94),(R Z6802 u46 46),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u53 Z2762 53),(R Z7475 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4294 u115 115)⟩,⟨⟨Z493,(R (R Z5542 u106 106) u107 107),Z493,Z493⟩,⟨(R Z1946 u46 46),Z6953,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3158,Z7810,Z3158,Z3158⟩,(R Z4634 u109 109)⟩,⟨⟨(R u15 Z725 15),Z5748,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z2081,(R Z7114 u46 46),Z2081,Z2081⟩,Z3593,(R (R Z5148 u106 106) u107 107)⟩,⟨⟨Z1118,Z6133,Z1118,Z1118⟩,⟨Z2487,Z7285,Z2487,Z2487⟩,Z3858,(R (R (R Z5277 u87 87) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5313 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1226 96),Z6724,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7340,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z4134⟩,⟨⟨(R u15 Z289 15),(R (R Z5455 u91 91) u107 107),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u65 Z1698 65),(R Z6874 u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2835 117),Z7582,(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4390 u109 109)⟩,⟨⟨(R u68 Z581 68),(R Z5569 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1984,Z7009,Z1984,Z1984⟩,Z3341,(R Z5061 u87 87)⟩,⟨⟨Z915,(R (R Z5781 u106 106) u115 115),Z915,Z915⟩,⟨Z2246,Z7177,Z2246,Z2246⟩,Z3696,Z5181⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5336,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1342,Z6748,Z1342,Z1342⟩,⟨(R Z2715 u115 115),Z7386,(R Z2715 u115 115),(R Z2715 u115 115)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5483 u91 91) u109 109) u115 115),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6906,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2910 u128 128),(R Z7656 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4506⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z5668 u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z2023,Z7048,Z2023,Z2023⟩,Z3498,(R Z5091 u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5809 u107 107) u115 115),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z7199,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3741,(R (R (R Z5217 u87 87) u91 91) u115 115)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5386 u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1447,Z6776,Z1447,Z1447⟩,⟨(R u117 Z2744 117),Z7437,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4244 u87 87) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z5523 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1863 68),Z6929,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2954 57),Z7721,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u15 Z713 15),(R (R Z5717 u107 107) u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z2062,Z7077,Z2062,Z2062⟩,Z3568,(R Z5112 u124 124)⟩,⟨⟨(R u117 Z1067 117),(R Z5847 u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2454,Z7243,Z2454,Z2454⟩,Z3806,(R (R Z5255 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5419 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u94 (R Z1551 u78 78) 94),Z6816,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨(R u117 Z2782 117),Z7480,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4314 u91 91)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5547 u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1952,Z6969,Z1952,Z1952⟩,⟨(R u127 (R u123 Z3254 123) 127),(R Z7833 u46 46),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩,Z4652⟩,⟨⟨Z758,(R (R (R Z5756 u106 106) u107 107) u115 115),Z758,Z758⟩,⟨(R u57 Z2095 57),(R Z7124 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3613,(R (R Z5157 u107 107) u109 109)⟩,⟨⟨Z1134,Z6249,Z1134,Z1134⟩,⟨Z2495,Z7295,Z2495,Z2495⟩,Z3873,(R (R Z5283 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5319 u91 91) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1242 57),Z6728,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2635 u59 59),Z7348,(R Z2635 u59 59),(R Z2635 u59 59)⟩,(R Z4150 u106 106)⟩,⟨⟨(R Z329 u79 79),(R Z5462 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1729,Z6885,Z1729,Z1729⟩,⟨(R u64 Z2876 64),Z7586,(R u64 Z2876 64),(R u64 Z2876 64)⟩,Z4406⟩,⟨⟨(R u68 Z589 68),(R Z5577 u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z2001,Z7019,Z2001,Z2001⟩,Z3357,(R Z5067 u87 87)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5789 u107 107) u109 109),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z2290 u106 106) u107 107),Z7183,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3713,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5354 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1349,Z6755,Z1349,Z1349⟩,⟨(R u53 Z2722 53),(R Z7392 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4210 u87 87)⟩,⟨⟨(R u68 Z366 68),(R Z5488 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1831 4),(R Z6913 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2918 57),Z7671,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4534 u115 115)⟩,⟨⟨(R u14 Z657 14),(R Z5673 u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z2027,Z7057,Z2027,Z2027⟩,Z3530,(R Z5095 u91 91)⟩,⟨⟨(R u68 Z1010 68),(R Z5819 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2401,Z7218,Z2401,Z2401⟩,Z3778,(R Z5223 u87 87)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5393 u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1472 u30 30),Z6782,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2753,Z7442,Z2753,Z2753⟩,(R Z4256 u91 91)⟩,⟨⟨(R u14 Z452 14),(R Z5529 u124 124),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u53 Z1885 53),Z6935,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u64 Z3069 64),Z7730,(R u64 Z3069 64),(R u64 Z3069 64)⟩,(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u15 Z717 15),(R Z5723 u107 107),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z2067,Z7090,Z2067,Z2067⟩,Z3577,(R Z5133 u115 115)⟩,⟨⟨Z1088,Z5858,Z1088,Z1088⟩,⟨(R u64 Z2464 64),Z7259,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3830,(R Z5264 u87 87)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5423 u91 91) u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u15 Z1567 15),(R Z6825 u46 46),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u117 Z2786 117),Z7486,(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4346 u91 91)⟩,⟨⟨(R u4 Z548 4),(R (R Z5554 u107 107) u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1964,Z6979,Z1964,Z1964⟩,⟨(R u64 Z3275 64),(R Z7843 u46 46),(R u64 Z3275 64),(R u64 Z3275 64)⟩,(R Z4682 u124 124)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z5763 u106 106) u109 109) u115 115),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z2159 u46 46),Z7150,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3671,(R (R Z5162 u107 107) u124 124)⟩,⟨⟨Z1151,Z6441,Z1151,Z1151⟩,⟨(R Z2505 u128 128),Z7302,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3877,(R (R (R Z5289 u87 87) u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5325 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1302,Z6737,Z1302,Z1302⟩,⟨Z2668,Z7365,Z2668,Z2668⟩,(R Z4172 u115 115)⟩,⟨⟨(R u4 Z335 4),(R (R Z5469 u91 91) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1763 u106 106),Z6895,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2891,Z7603,Z2891,Z2891⟩,Z4416⟩,⟨⟨Z599,Z5582,Z599,Z599⟩,⟨Z2007,(R Z7031 u46 46),Z2007,Z2007⟩,Z3422,Z5074⟩,⟨⟨(R u4 Z978 4),(R (R Z5794 u107 107) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7189,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3721,(R Z5204 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5369,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1364 u59 59),Z6761,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u53 Z2729 53),Z7412,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4220 u87 87) u107 107)⟩,⟨⟨(R u68 Z373 68),(R Z5495 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u68 Z1848 68),Z6918,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7683 u46 46),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z4542 u124 124)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R Z5678 u107 107),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z2033,(R Z7064 u46 46),Z2033,Z2033⟩,Z3540,(R Z5100 u91 91)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5829 u109 109) u115 115) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u15 Z2408 15),Z7225,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3786,(R (R Z5227 u87 87) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5399,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6788,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u53 Z2758 53),Z7459,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4274 u106 106)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5535,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1919 u109 109),(R Z6942 u46 46),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z3076 u59 59),Z7797,(R Z3076 u59 59),(R Z3076 u59 59)⟩,(R (R Z4610 u107 107) u124 124)⟩,⟨⟨(R u15 Z721 15),(R Z5730 u109 109),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z2077,(R Z7103 u46 46),Z2077,Z2077⟩,Z3585,(R Z5139 u107 107)⟩,⟨⟨Z1105,(R (R Z5866 u115 115) u124 124),Z1105,Z1105⟩,⟨Z2481,Z7263,Z2481,Z2481⟩,Z3839,(R (R (R Z5269 u87 87) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u14 Z243 14),(R Z5427 u91 91),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z6835 u46 46),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2806,Z7510,Z2806,Z2806⟩,(R Z4356 u91 91)⟩,⟨⟨(R u4 Z557 4),(R Z5559 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1970,Z6986,Z1970,Z1970⟩,(R u64 (R (R Z3286 u32 32) u63 63) 64),(R (R Z4698 u115 115) u124 124)⟩,⟨⟨(R u65 Z843 65),(R (R Z5769 u106 106) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2198,Z7161,Z2198,Z2198⟩,Z3679,(R Z5168 u109 109)⟩,⟨⟨Z1185,(R Z6585 u46 46),Z1185,Z1185⟩,⟨Z2560,(R Z7316 u46 46),Z2560,Z2560⟩,Z3889,(R Z5296 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5307 u87 87) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1208 u32 32),Z6718,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2607 u113 113) u122 122),Z7334,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z4128⟩,⟨⟨(R Z276 u78 78),(R (R Z5446 u91 91) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z6870 u46 46),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u53 Z2819 53),Z7576,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4364 u91 91)⟩,⟨⟨(R u68 Z574 68),(R Z5564 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1976,(R Z7005 u46 46),Z1976,Z1976⟩,Z3333,Z4714⟩,⟨⟨Z903,(R (R Z5776 u106 106) u124 124),Z903,Z903⟩,⟨Z2242,Z7173,Z2242,Z2242⟩,Z3690,(R Z5178 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5333,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u94 Z1326 94),(R Z6744 u46 46),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2677,Z7380,Z2677,Z2677⟩,Z4184⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5478 u91 91) u107 107) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1787,Z6901,Z1787,Z1787⟩,⟨(R Z2906 u128 128),Z7638,(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4490⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5664 u106 106) u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z2013,Z7044,Z2013,Z2013⟩,Z3462,Z5086⟩,⟨⟨(R u4 Z989 4),(R (R Z5804 u107 107) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2321,Z7196,Z2321,Z2321⟩,Z3737,(R (R (R Z5213 u87 87) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5379 u106 106) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1415 u32 32),Z6773,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u117 Z2737 117),(R Z7430 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4238 u87 87)⟩,⟨⟨(R u1 Z398 1),(R Z5504 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1859 68),Z6926,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2951 57),Z7713,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4566 u106 106)⟩,⟨⟨(R u15 Z710 15),(R Z5713 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2058,Z7071,Z2058,Z2058⟩,Z3550,Z5109⟩,⟨⟨(R u53 Z1038 53),(R Z5843 u115 115),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u15 Z2419 15),Z7239,(R u15 Z2419 15),(R u15 Z2419 15)⟩,Z3801,(R (R Z5248 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5410 u115 115),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u94 Z1537 94) 96),Z6804,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩,⟨(R u53 Z2763 53),Z7476,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4298⟩,⟨⟨(R u15 Z500 15),(R (R Z5543 u106 106) u109 109),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1948 u46 46),Z6957,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7821,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,(R (R Z4638 u109 109) u124 124)⟩,⟨⟨(R u15 Z728 15),(R Z5750 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2082,Z7115,Z2082,Z2082⟩,Z3594,(R (R Z5149 u106 106) u109 109)⟩,⟨⟨(R u94 Z1122 94),(R Z6153 u46 46),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2489,(R Z7287 u46 46),Z2489,Z2489⟩,Z3861,(R (R Z5278 u87 87) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5315 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1228 96),Z6725,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7341,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z4136⟩,⟨⟨(R u15 Z290 15),(R (R Z5456 u91 91) u109 109),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1712,(R Z6878 u46 46),Z1712,Z1712⟩,⟨(R u127 (R u117 Z2846 117) 127),Z7583,(R u127 (R u117 Z2846 117) 127),(R u127 (R u117 Z2846 117) 127)⟩,(R Z4392 u109 109)⟩,⟨⟨(R u68 Z583 68),Z5570,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1986,Z7010,Z1986,Z1986⟩,Z3351,(R Z5062 u87 87)⟩,⟨⟨Z917,(R (R Z5783 u106 106) u124 124),Z917,Z917⟩,⟨Z2248,Z7179,Z2248,Z2248⟩,Z3707,(R Z5183 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5337 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1343,Z6749,Z1343,Z1343⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z7388 u46 46),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,(R Z4198 u87 87)⟩,⟨⟨Z358,(R (R Z5484 u91 91) u109 109),Z358,Z358⟩,⟨(R u4 Z1825 4),Z6908,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2911 u128 128),(R Z7663 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z4508⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5669 u106 106) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z2024,(R Z7049 u46 46),Z2024,Z2024⟩,Z3505,(R (R Z5092 u91 91) u106 106)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5811 u107 107) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2398 u78 78) u109 109),Z7200,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3756,(R (R Z5218 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5387 u107 107) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1469 u30 30),Z6777,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u117 Z2745 117),Z7438,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4246 u87 87)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5524 u109 109),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u68 Z1864 68),Z6930,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2955 57),(R Z7723 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4582 u106 106)⟩,⟨⟨(R u15 Z714 15),(R (R Z5720 u107 107) u115 115),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z2064,(R Z7078 u46 46),Z2064,Z2064⟩,Z3569,Z5113⟩,⟨⟨(R u117 Z1069 117),Z5848,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u64 Z2460 64),(R Z7244 u46 46),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3808,(R (R Z5258 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5420 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1553,Z6820,Z1553,Z1553⟩,⟨(R u117 Z2783 117),Z7481,(R u117 Z2783 117),(R u117 Z2783 117)⟩,(R Z4316 u91 91)⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R (R Z5548 u106 106) u124 124),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1954,Z6973,Z1954,Z1954⟩,⟨(R u127 (R u123 Z3256 123) 127),Z7835,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩,(R Z4662 u124 124)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z5757 u106 106) u107 107),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z2140,(R Z7141 u46 46),Z2140,Z2140⟩,Z3620,(R Z5158 u107 107)⟩,⟨⟨Z1135,Z6257,Z1135,Z1135⟩,⟨Z2498,Z7296,Z2498,Z2498⟩,Z3874,(R (R Z5285 u87 87) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5320 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1248 57),Z6733,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2639 u59 59),(R Z7349 u46 46),(R Z2639 u59 59),(R Z2639 u59 59)⟩,(R Z4151 u106 106)⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R (R (R Z5464 u91 91) u106 106) u107 107),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1744,Z6886,Z1744,Z1744⟩,⟨(R u64 Z2877 64),Z7599,(R u64 Z2877 64),(R u64 Z2877 64)⟩,(R Z4410 u124 124)⟩,⟨⟨(R u68 Z590 68),(R (R Z5578 u115 115) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z2002,Z7025,Z2002,Z2002⟩,Z3359,(R Z5069 u87 87)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z5791 u107 107) u109 109) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z7184 u46 46),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3716,(R Z5194 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5359,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1353,Z6758,Z1353,Z1353⟩,⟨(R u53 Z2724 53),(R Z7393 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u68 Z367 68),(R Z5490 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1836 4),Z6914,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2926 57),(R Z7674 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4536 u115 115)⟩,⟨⟨(R u14 Z663 14),(R (R Z5675 u107 107) u115 115),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z2028,Z7059,Z2028,Z2028⟩,Z3531,(R Z5096 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5820 u109 109) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2402,Z7221,Z2402,Z2402⟩,Z3780,(R Z5224 u87 87)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5394 u109 109) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1473,Z6784,Z1473,Z1473⟩,⟨(R u53 Z2754 53),Z7455,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4258⟩,⟨⟨(R u14 Z459 14),(R Z5532 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u117 Z1900 117),Z6937,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u64 Z3070 64),Z7785,(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4598 u107 107)⟩,⟨⟨(R u15 Z718 15),(R (R Z5727 u109 109) u115 115),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z2070,Z7093,Z2070,Z2070⟩,Z3579,Z5134⟩,⟨⟨(R Z1098 u30 30),(R Z5860 u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u64 Z2471 64),Z7260,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3833,(R (R Z5265 u87 87) u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5424 u91 91),Z228,Z228⟩,⟨(R u15 Z1570 15),Z6826,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u117 Z2787 117),Z7490,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4353 u91 91)⟩,⟨⟨(R u4 Z551 4),(R Z5555 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1965,Z6980,Z1965,Z1965⟩,⟨(R u64 Z3276 64),(R Z7844 u46 46),(R u64 Z3276 64),(R u64 Z3276 64)⟩,Z4686⟩,⟨⟨(R u1 Z814 1),(R (R Z5764 u106 106) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2161 u46 46),(R Z7154 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3674,(R Z5163 u107 107)⟩,⟨⟨Z1153,(R Z6517 u46 46),Z1153,Z1153⟩,⟨(R Z2506 u128 128),(R Z7303 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3878,(R (R Z5290 u87 87) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1310 u30 30),Z6739,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2671,(R Z7366 u46 46),Z2671,Z2671⟩,Z4174⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1764 u106 106),Z6896,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2895,Z7609,Z2895,Z2895⟩,Z4470⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5584 u124 124),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z2008,(R Z7032 u46 46),Z2008,Z2008⟩,Z3427,(R Z5078 u106 106)⟩,⟨⟨(R u4 Z980 4),(R (R Z5797 u107 107) u115 115),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2316 u46 46),Z7190,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3722,(R (R Z5205 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5370 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1367 u59 59),Z6766,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u53 Z2731 53),Z7414,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z4222 u87 87) u109 109)⟩,⟨⟨(R u68 Z377 68),(R (R Z5499 u91 91) u115 115),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u68 Z1851 68),Z6919,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2947 57),Z7685,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4546⟩,⟨⟨(R u15 Z706 15),(R (R Z5684 u109 109) u124 124),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2038,Z7065,Z2038,Z2038⟩,Z3542,Z5103⟩,⟨⟨Z1018,(R (R Z5830 u109 109) u115 115),Z1018,Z1018⟩,⟨(R u15 Z2410 15),Z7229,(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3787,(R Z5228 u87 87)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5400 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z6789 u46 46),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u53 Z2759 53),(R Z7464 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4278 u107 107)⟩,⟨⟨(R Z490 u106 106),(R Z5537 u115 115),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1924,Z6943,Z1924,Z1924⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7800,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4614 u107 107)⟩,⟨⟨(R u15 Z722 15),(R (R Z5744 u115 115) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z2078,Z7105,Z2078,Z2078⟩,Z3586,Z5142⟩,⟨⟨(R u94 Z1110 94),(R Z5869 u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2482,Z7281,Z2482,Z2482⟩,Z3840,(R (R Z5270 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u14 Z248 14),(R (R Z5428 u91 91) u124 124),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z6848,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u53 Z2807 53),Z7544,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4357 u91 91) u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z5560 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1972,Z6989,Z1972,Z1972⟩,(R u64 (R (R Z3288 u32 32) u63 63) 64),(R Z4702 u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z5770 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2204,(R Z7163 u46 46),Z2204,Z2204⟩,Z3682,(R (R Z5169 u109 109) u124 124)⟩,⟨⟨Z1186,Z6623,Z1186,Z1186⟩,⟨Z2576,Z7320,Z2576,Z2576⟩,Z3891,(R Z5299 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18683 ok18683)
