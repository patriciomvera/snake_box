import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 1153049061915164752) (lf 90117)) (node (lf 11476967587) (lf 8043600165833586163756) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 1022424876948422668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500755017) (lf 1153018271562596372) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646745) (lf 3359067) (lf 1646745) (lf 1646745)) (node (lf 33538393350181) (lf 13825114190) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1022418281220735008) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 990882088712699936) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1089543) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8855419040162426601526) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 1044959920468590648) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 1153049058962374692) (lf 2023603) (lf 2023603))) (node (node (lf 14698373275) (lf 102263642062906) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 9372026965513663807564) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087631) (lf 1153009474932572172) (lf 6376087631) (lf 6376087631)) (node (lf 14093884496544902398014) (lf 8560289146082511536176) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102788) (lf 8412643133699505373228) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973352521) (lf 1022431474152505358) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110232232) (lf 990879889018322966) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 3457381) (lf 11476787339) (lf 11476787339)) (node (lf 103915460010125) (lf 126458467762266) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 1022420480512458788) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718415) (lf 7674674284960909033504) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256632912558071889926) (lf 13825515598) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 9298077849736501100602) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054535) (lf 124809335259198) (lf 14967054535) (lf 14967054535)) (node (lf 16913440996) (lf 990896382766727206) (lf 16913440996) (lf 16913440996))) (node (node (lf 10805747853) (lf 1080977169327194190) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866551) (lf 1144027563506466894) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376005665) (lf 1153030365653811212) (lf 6376005665) (lf 6376005665)) (node (lf 141304291885296) (lf 990910677626060856) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1220741) (lf 3522881) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 1135001672419835948) (lf 3825541159) (lf 3825541159)) (node (lf 5302214723) (lf 1022431474555158548) (lf 5302214723) (lf 5302214723)) (node (lf 1941707) (lf 1153029266813255702) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 3457393) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 2886000655) (lf 139654083887216) (lf 2886000655) (lf 2886000655)) (node (lf 8781587041621250719886) (lf 124809335062566) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057856689) (lf 8560172043696106668064) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972893719) (lf 16107217008) (lf 5972893719) (lf 5972893719)) (node (lf 8120639529) (lf 9298140900131284402234) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568620961942) (lf 140752723689542) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13872496543863466164280) (lf 8560118009296671146032) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797007) (lf 1026940570868416602) (lf 10805797007) (lf 10805797007)) (node (lf 1441185969645944864) (lf 1026940569861783642) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 57731139018789) (lf 990883187016384526) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 999920076172542012) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3490125) (lf 335897) (lf 335897)) (node (lf 15637815465) (lf 119859250413626) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 1022405086678351898) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501029) (lf 1153022670011826202) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 3187075) (lf 10805715087) (lf 10805715087)) (node (lf 7583703085) (lf 8486421108292781178934) (lf 7583703085) (lf 7583703085)) (node (lf 114912858316945) (lf 1044931878828441648) (lf 114912858316945) (lf 114912858316945)) (node (lf 958515) (lf 6936768495413189017636) (lf 958515) (lf 958515))) (node (node (lf 7969822190145161576596) (lf 100064618512438) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559979) (lf 1026932871938080844) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 17181728988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 8191210149419573297200) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966513807) (lf 1144046255808168048) (lf 14966513807) (lf 14966513807)) (node (lf 97926681079912863791333380) (lf 9298240003512342544486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108202919607636519910162470) (lf 1153040261392826382) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3178773) (lf 990910678431367236) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 1153043564893814872) (lf 286727)) (node (lf 12013887651) (lf 7600896322462261133356) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 1022439170599796748) (lf 13893165251) (lf 13893165251)) (node (lf 108807751488355205487591464) (lf 1153024868632461332) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 131955220676686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1022424878290599968) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 925807) (lf 1153012774809681952) (lf 925807) (lf 925807))) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 1026920778652483638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569923) (lf 1022424880169648188) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 8191147093527231856678) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 927853678659469319) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 113257751412814) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 7231916387398939181068) (lf 14967070927) (lf 14967070927)) (node (lf 141304358953151) (lf 7674692312553558081592) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1335435) (lf 1335435)) (node (lf 6912663591) (lf 1080958476085788716) (lf 6912663591) (lf 6912663591)) (node (lf 14027399367) (lf 1044959917650018318) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 7674593214670058078230) (lf 893003) (lf 893003))) (node (node (lf 42334217674763) (lf 3424615) (lf 42334217674763) (lf 42334217674763)) (node (lf 6936768500368374268044) (lf 139652607492186) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945547) (lf 124809335046180) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510992464) (lf 7010609512704666730528) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893331) (lf 1089620) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669463) (lf 8855364999165921312826) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564253847) (lf 1022425980218163268) (lf 14564253847) (lf 14564253847)) (node (lf 8121147447) (lf 7969930279830390702118) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832377997) (lf 119855827861588) (lf 14832377997) (lf 14832377997)) (node (lf 4228358201) (lf 1035953265466703956) (lf 4228358201) (lf 4228358201)) (node (lf 193520355377184) (lf 140752253452300) (lf 193520355377184) (lf 193520355377184)) (node (lf 3187075) (lf 140752253812792) (lf 3187075) (lf 3187075)))) (node (node (node (lf 122887) (lf 3227973) (lf 122887) (lf 122887)) (node (lf 7046766629) (lf 113261912113206) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1044959918052671508) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 8191327228716233981974) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 11142112670088564097038) (lf 7527109351664846848054) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1712209) (lf 1022418282294476848) (lf 1712209) (lf 1712209)) (node (lf 141303419314353) (lf 1153030366995988512) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825475609) (lf 983047) (lf 3825475609) (lf 3825475609)) (node (lf 12416630936) (lf 9298185936127558189114) (lf 12416630936) (lf 12416630936)) (node (lf 8120901717) (lf 1022439175163199568) (lf 8120901717) (lf 8120901717)) (node (lf 1024123) (lf 7305757426680649449520) (lf 1024123) (lf 1024123))) (node (node (lf 12819112087) (lf 1035953267547095140) (lf 12819112087) (lf 12819112087)) (node (lf 5570601027) (lf 1135026961187274842) (lf 5570601027) (lf 5570601027)) (node (lf 134705812644037) (lf 7674638246268285353998) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326217) (lf 1153029269497610302) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3178833) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 12483231802) (lf 3959791659) (lf 3959791659)) (node (lf 59928551661581) (lf 1022418280818081818) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389500973) (lf 1153030366593335322) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 8043708257722201391158) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579089) (lf 1022420481854636088) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 1153018272636338212) (lf 974899) (lf 974899))) (node (node (lf 1270046982567772170) (lf 1035927978913873974) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029098) (lf 1135019264605585484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 140752723886174) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 1153029268558086192) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999887088542466190) (lf 100067101294636) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 125907840344261) (lf 9372081028500401651824) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1153003977911222292) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293461) (lf 1153043563551637572) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286739) (lf 3391789) (lf 1153049062854688862) (lf 286739)) (node (lf 10773096719422698307588) (lf 8855274919476792344620) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 1022405085873045518) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1153035863748902932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (node (lf 97318390292621) (lf 14630469716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 124809335013408) (lf 1695823) (lf 1695823)) (node (lf 8523735119) (lf 7305703374689027883040) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 12214902838) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 9372026953419035902006) (lf 34638441930775) (lf 34638441930775)) (node (lf 12544308436063486623812) (lf 124809335242812) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 7674674288259443916838) (lf 2007157) (lf 2007157))) (node (node (lf 12684894363) (lf 1080976068271767559) (lf 12684894363) (lf 12684894363)) (node (lf 516151) (lf 9298140911126400680014) (lf 516151) (lf 516151)) (node (lf 14967070927) (lf 1153018271025725452) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099734106334) (lf 7674701319752812838968) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 819747502366670982) (lf 8412697176895033917484) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270277) (lf 1022405086275698708) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 1153018271696814102) (lf 909355) (lf 909355))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709974640019669132) (lf 138553766936676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 1022413883576811558) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488242360368) (lf 7305766425083811184672) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159251) (lf 14630821978) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1080966172667183162) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577716423) (lf 1022439174357893188) (lf 16577716423) (lf 16577716423)) (node (lf 17114783975) (lf 140752253665318) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832607381) (lf 131948912214021) (lf 14832607381) (lf 14832607381)) (node (lf 4228325409) (lf 126451891093588) (lf 4228325409) (lf 4228325409)) (node (lf 811075) (lf 1153003977508569102) (lf 811075) (lf 811075)) (node (lf 3326211) (lf 990899682778054716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1171591) (lf 3211591) (lf 1171591) (lf 1171591)) (node (lf 11342766245) (lf 126456051843126) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022408384944848918) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 1153049058022850582) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 3252619) (lf 5435957263) (lf 5435957263)) (node (lf 11142328850567661928462) (lf 8855274924974350483510) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5436448841) (lf 1022421580829409328) (lf 5436448841) (lf 5436448841)) (node (lf 9445818464107210014896) (lf 1153040262600785952) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805780631) (lf 16912539772) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 1135009369001230394) (lf 1531963) (lf 1531963)) (node (lf 12691900403601361141784) (lf 140754334384208) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2072827) (lf 8191201142220318539824) (lf 2072827) (lf 2072827))) (node (node (lf 14966841505) (lf 1135032459483644004) (lf 14966841505) (lf 14966841505)) (node (lf 14161584323) (lf 9298194966416557129828) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 7010609502809062080526) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260685) (lf 1153040264614051902) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3342673) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 13690896460) (lf 11611234467) (lf 11611234467)) (node (lf 12249124496039062568972) (lf 1022425977399590938) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177933) (lf 8191327230915257237530) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027202705) (lf 3539325) (lf 14027202705) (lf 14027202705)) (node (lf 131953275011216) (lf 9371873831031705026614) (lf 131953275011216) (lf 131953275011216)) (node (lf 1080978823360118928) (lf 1022424879901212728) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 111830139851395718072385586) (lf 1153024869706203172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269907) (lf 1135007170716205110) (lf 1269907) (lf 1269907)) (node (lf 9224227823600260169882) (lf 981896877006602316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1152999579327774732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131228) (lf 8560226095687728234544) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581216882830) (lf 11543412780) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1026932878448541828) (lf 1022399588180606988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 1153009475469443092) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227927) (lf 1153043563685855302) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 1138821) (lf 1138821)) (node (lf 774711505958748292) (lf 8855355984270085161004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028807) (lf 1022418280012775438) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 1153049057888632852) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 983124) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 140754333990944) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 8560081971703559094304) (lf 17114734831) (lf 17114734831))) (node (node (lf 1243039678253408260) (lf 12483354682) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 93696104730989123407855638) (lf 7600977394952135344186) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308436063486509076) (lf 140754334220348) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 7010609516003201613862) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832328853) (lf 1144026464598868044) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 1035941172046774350) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 1153022669072302092) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 1153029269094957112) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 1035927981061849222) (lf 1035922480349102124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 1022418280415428628) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 7010609507207108591638) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758734477) (lf 3285391) (lf 13758734477) (lf 13758734477)) (node (lf 4228259879) (lf 138553901154406) (lf 4228259879) (lf 4228259879)) (node (lf 122609439662223) (lf 1022424878693253158) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419363537) (lf 8560145022098342395936) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253401) (lf 15301640199) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8412697184591615311930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621060294) (lf 1022435875957178438) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16577781943) (lf 7231952435987167510576) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282853200020) (lf 9060679764) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4094042145) (lf 138546787582036) (lf 4094042145) (lf 4094042145)) (node (lf 1859779) (lf 7010483402019495477262) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 990906279847919676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335877) (lf 3375437) (lf 335877) (lf 335877)) (node (lf 11879653541) (lf 139650191573046) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 1022431474689376278) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 8560009910810986151962) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 7583703085) (lf 7600977392753112088630) (lf 7583703085) (lf 7583703085)) (node (lf 7583965201) (lf 120958091026480) (lf 7583965201) (lf 7583965201)) (node (lf 9445818463007429755056) (lf 1153043561135718432) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877013) (lf 17046757502) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 8855365009061525962828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232909840411) (lf 140752723837016) (lf 52232909840411) (lf 52232909840411)) (node (lf 2072701) (lf 7305766433879904206896) (lf 2072701) (lf 2072701))) (node (node (lf 12819062927) (lf 1135033558995271782) (lf 12819062927) (lf 12819062927)) (node (lf 46734412161093) (lf 9372026978707803340900) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1153029266276384782) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 990900782826569796) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253521) (lf 3473749) (lf 1253521) (lf 1253521)) (node (lf 12550758539) (lf 131955086458956) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1044959918455324698) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1153043560733065242) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 3441023) (lf 3422724115) (lf 3422724115)) (node (lf 3959873587) (lf 100063611879478) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 1022435875017654328) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1153035864822644772) (lf 2007219) (lf 2007219))) (node (node (lf 12550627475) (lf 1026922978682372154) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 8855473095452583051340) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353243) (lf 6493974566855176880140) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 1153040263674527792) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319065) (lf 131952938975276) (lf 1319065) (lf 1319065)) (node (lf 12027628456416746422278) (lf 1022413881831981068) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243941) (lf 6789194534027151147028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162395) (lf 1153040265822011472) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 999920078051590232) (lf 155653)) (node (lf 12013838499) (lf 8855256905078282829868) (lf 12013838499) (lf 12013838499)) (node (lf 13893181639) (lf 1022431474018287628) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642341) (lf 7010591491709087449108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646761) (lf 3391835) (lf 1646761) (lf 1646761)) (node (lf 26941055082509) (lf 119860592590926) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 1022420480244023328) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 1153011675298037792) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 125353386082309) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 981884782378696758) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 140749837197368) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 6789194543922755797030) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 1135009369739460666) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1135019264605880396) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 1153011673955860492) (lf 8523604059) (lf 8523604059)) (node (lf 14093884496544365527102) (lf 1153043562209460272) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8486430109994477797420) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022435872199081998) (lf 7047094345) (lf 7047094345)) (node (lf 1080992018976014504) (lf 1153009475603660822) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624270987) (lf 3506533) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884133) (lf 131956025983066) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 1022424878559035428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341966) (lf 7969822190140798730272) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1252013892092182534) (lf 13825064967) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 135802505339063) (lf 8043708259921224646714) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716441) (lf 1022439173955239998) (lf 16577716441) (lf 16577716441)) (node (lf 2023543) (lf 8191210143922015158310) (lf 2023543) (lf 2023543))) (node (node (lf 12684894357) (lf 113258758340686) (lf 12684894357) (lf 12684894357)) (node (lf 17114325179) (lf 1035947767908483156) (lf 17114325179) (lf 17114325179)) (node (lf 5973352481) (lf 7969930265536739541004) (lf 5973352481) (lf 5973352481)) (node (lf 17249059056) (lf 1153040264211398712) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 7046766631) (lf 1144008871808794668) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022435872601735188) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 1153030366324899862) (lf 1941675) (lf 1941675))) (node (node (lf 13892722831) (lf 3482023) (lf 13892722831) (lf 13892722831)) (node (lf 4228210703) (lf 16912449656) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125297806) (lf 1022439172344627238) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347121) (lf 1153029267484344352) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214797333) (lf 16107233392) (lf 2214797333) (lf 2214797333)) (node (lf 8120639513) (lf 9371927876426256826426) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568218308758) (lf 1022435876628267088) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 13872496543863466033208) (lf 1153022671488221232) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12819112091) (lf 119855828107354) (lf 12819112091) (lf 12819112091)) (node (lf 1441185969377509408) (lf 1035947769116541018) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 107598678076773038304280644) (lf 1153012773601722382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 140752253845564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3408207) (lf 598041) (lf 598041)) (node (lf 15637881001) (lf 125356808634426) (lf 15637881001) (lf 15637881001)) (node (lf 59928820162629) (lf 1022407285701640218) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 1153024869035114522) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 7583703081) (lf 8855355989767643299894) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 140752723509296) (lf 132505178595529) (lf 132505178595529)) (node (lf 1007735) (lf 7010555471708161441828) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 981884783385329718) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 1035940071327039564) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350227) (lf 17181925596) (lf 122610379350227) (lf 122610379350227)) (node (lf 14020088513050675347516) (lf 8560145030894435418160) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841495) (lf 138547525812344) (lf 14966841495) (lf 14966841495)) (node (lf 97926681115941660810297348) (lf 1135033558257041510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 140752253468686) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195157) (lf 8191327254005001420868) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 1153049062452035672) (lf 548871)) (node (lf 8338730055520019054755) (lf 837764094328520748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 140752723214348) (lf 15503777987) (lf 15503777987)) (node (lf 108807751488355205353373736) (lf 1153025968144105492) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1812045835) (lf 3539291) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 13825409102) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1022425977802244128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 6789194540624220913696) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 819749699107340332) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 1022425979681292348) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 8560081975002093977638) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 112159246417996) (lf 14698373275) (lf 14698373275)) (node (lf 4228341815) (lf 1144027563506171982) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 7674638245168773726220) (lf 17114587355) (lf 17114587355)) (node (lf 141304358887647) (lf 7969840217733447778360) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597579) (lf 3391803) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 94566053740588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 140752723230734) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 1153012774138593302) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 126459138850916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 1022439172210409508) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510992432) (lf 7969840204539308245024) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893331) (lf 688135) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 927843785873408058) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577667223) (lf 1022431477776384068) (lf 16577667223) (lf 16577667223)) (node (lf 8523800679) (lf 990906278371524646) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607393) (lf 125353251864660) (lf 14832607393) (lf 14832607393)) (node (lf 4228358193) (lf 1080989262411497556) (lf 4228358193) (lf 4228358193)) (node (lf 193519952724000) (lf 1153043559793541132) (lf 193519952724000) (lf 193519952724000)) (node (lf 3195139) (lf 1153043562746331192) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3260741) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 12214501430) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 140752723279892) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 1153040261929697302) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3391859) (lf 1140973581) (lf 1140973581)) (node (lf 11142328850567661961254) (lf 837769591886659638) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 5436465229) (lf 846773493613166640) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 990906277968871456) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972959257) (lf 1106040) (lf 5972959257) (lf 5972959257)) (node (lf 101717040758936) (lf 9371972912422530613306) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385241) (lf 1044959922079203408) (lf 5973385241) (lf 5973385241)) (node (lf 1040507) (lf 7674692308155511570480) (lf 1040507) (lf 1040507))) (node (node (lf 14966595735) (lf 1035953267681312868) (lf 14966595735) (lf 14966595735)) (node (lf 5033746499) (lf 1144034160576233562) (lf 5033746499) (lf 5033746499)) (node (lf 134705812644005) (lf 990888684574605326) (lf 134705812644005) (lf 134705812644005)) (node (lf 3178765) (lf 1153030369009254462) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3211601) (lf 1253511) (lf 1253511)) (node (lf 352291) (lf 138550948364346) (lf 352291) (lf 352291)) (node (lf 12249124497688531386436) (lf 1022420479841370138) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 7969930273233320935450) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 3441021) (lf 14026940557) (lf 14026940557)) (node (lf 97318323159184) (lf 8855364996966898057270) (lf 97318323159184) (lf 97318323159184)) (node (lf 1080978823360118984) (lf 846777893270290488) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 811091) (lf 7231952429390097743908) (lf 811091) (lf 811091))) (node (node (lf 1270064574753816586) (lf 1080963975053443126) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150620029082) (lf 8412697194487219961932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 140754334498910) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 1153030368069730352) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581619568790) (lf 102266124582956) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 918844288368394372) (lf 1144052852273938552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143297191) (lf 1153006176934510612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326229) (lf 1153035867104346182) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 837764096744439852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 1022407284896333838) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 1153040261795479572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885902347) (lf 3440993) (lf 2885902347) (lf 2885902347)) (node (lf 103915460059301) (lf 15301640276) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523139655) (lf 1022439171941974048) (lf 44535523139655) (lf 44535523139655)) (node (lf 1040495) (lf 7674638256163890004000) (lf 1040495) (lf 1040495))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 1135007169977974838) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544182333624451366932) (lf 1022439173821022268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389599349) (lf 8191183122324250886182) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832378011) (lf 112159246712908) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 8855464089352839921742) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 7231952416195958210572) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106302) (lf 990896383974686776) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 8855419034664868462636) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1022407285298987028) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 6936804516513626652694) (lf 811083) (lf 811083))) (node (node (lf 11610988683) (lf 3441003) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 139653278580836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945487) (lf 1022418281623388198) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312604388730732592) (lf 7674701306558673305632) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237139) (lf 14630469639) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 102262635135034) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14966907031) (lf 1044959921273897028) (lf 14966907031) (lf 14966907031)) (node (lf 2089207) (lf 1153043561538371622) (lf 2089207) (lf 2089207))) (node (node (lf 14832607373) (lf 131950321729620) (lf 14832607373) (lf 14832607373)) (node (lf 4228259873) (lf 1144040757645852756) (lf 4228259873) (lf 4228259873)) (node (lf 811043) (lf 1153006176531857422) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 1153029269363392572) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 11879653543) (lf 131953610063926) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 1022418280549646358) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 6493974574551758274586) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 11142328850567259275278) (lf 837769594302578742) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 7583965261) (lf 1022424879364341808) (lf 7583965261) (lf 7583965261)) (node (lf 8892402629997261095088) (lf 999920074293493792) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12416393367) (lf 17046683653) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 1144016568390189114) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564262040) (lf 124809335472216) (lf 14564262040) (lf 14564262040)) (node (lf 2089211) (lf 8560136023695180660784) (lf 2089211) (lf 2089211))) (node (node (lf 10403111055) (lf 1144039658738401380) (lf 10403111055) (lf 10403111055)) (node (lf 8338874188302428700867) (lf 9371981942711529554020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 1153024868229808142) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293453) (lf 999920076306759742) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1253509) (lf 3375445) (lf 1253509) (lf 1253509)) (node (lf 12550774955) (lf 119860458373196) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 1022431474957811738) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 1153040262198132762) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 131953274978448) (lf 981884780365381686) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080978823360086160) (lf 1022425979412856888) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023669) (lf 1153025969217847332) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 1144014369970962486) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 8486529206778466173004) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 1153002877862707212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131196) (lf 1153035865627951152) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1318945) (lf 119858310889516) (lf 1318945) (lf 1318945)) (node (lf 1026932878649892996) (lf 1022401787203895308) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 7231862348601457147924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277079) (lf 1153049061244076102) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 918828890037256236) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 1022420479036063758) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461608) (lf 1153006177068728342) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476770955) (lf 3375461) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 16912449620) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 1022408385884373028) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194319) (lf 1153018272367902752) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268876947) (lf 13690830853) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730988573316399126) (lf 8043699252721969889338) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967054547) (lf 1022424880303865918) (lf 14967054547) (lf 14967054547)) (node (lf 8389566549) (lf 8191201136722760400934) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684845197) (lf 981897974504865797) (lf 12684845197) (lf 12684845197)) (node (lf 8523341883) (lf 9298194954321929224270) (lf 8523341883) (lf 8523341883)) (node (lf 17114587343) (lf 1153024868095590412) (lf 17114587343) (lf 17114587343)) (node (lf 141304359002353) (lf 1153030368606601272) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 9298194935630231552044) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1022420479438716948) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 1153024868766679062) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288653839) (lf 139653412798566) (lf 3288653839) (lf 3288653839)) (node (lf 131405532684431) (lf 1022425978204897318) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 1153025968949411872) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910037) (lf 15436128358) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 8486484160886587736122) (lf 1515577) (lf 1515577)) (node (lf 999917878626533526) (lf 124809335324742) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2023607) (lf 7674674293757002055728) (lf 2023607) (lf 2023607))) (node (node (lf 990895282853200012) (lf 138547525812308) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 3825606689) (lf 139646433427540) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 7674566188674247294990) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 1153035866433257532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3391821) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 112162668904506) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1022435872735952918) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 1153009475872096282) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 3473785) (lf 5436088337) (lf 5436088337)) (node (lf 401449) (lf 918834385179476022) (lf 401449) (lf 401449)) (node (lf 101553901283135817486237712) (lf 124809335144496) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974965) (lf 1153049058693939232) (lf 974965) (lf 974965))) (node (node (lf 12416458905) (lf 837769595174993974) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 927853681478058060) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696389844703002698) (lf 140754334449752) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 7674701315354766327856) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966546575) (lf 1144040758115811430) (lf 14966546575) (lf 14966546575)) (node (lf 55531042054213) (lf 1135032458745413732) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 1153030365788028942) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244303) (lf 1153030369411907652) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384593) (lf 3490133) (lf 1384593) (lf 1384593)) (node (lf 837764100167843978) (lf 13691191372) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323589) (lf 1022407286104293408) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 1153049058291286042) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 1144014369366638646) (lf 3959840803) (lf 3959840803)) (node (lf 5704933443) (lf 120958627897400) (lf 5704933443) (lf 5704933443)) (node (lf 2056439) (lf 1153040262869221412) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 1080966174076698682) (lf 14698111123) (lf 14698111123)) (node (lf 8389107757) (lf 1035940072535146572) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 6789122472035066576908) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 999920075367235632) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 11543707692) (lf 1319057) (lf 1319057)) (node (lf 98531217785703672605851654) (lf 1022418279878557708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 6936768486617095995412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195163) (lf 999920077514719312) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 1044956074325377112) (lf 548869)) (node (lf 11476983971) (lf 819749698234925100) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 1022435872064864268) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 990893083023835156) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379454317793767374980) (lf 3440987) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 125358150811726) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 1022421579755667488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 7010510433512864399392) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 8926461959) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 8486529194683838267446) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 140752723574840) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 6936768496512700645414) (lf 2056403) (lf 2056403))) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 1035941170838667342) (lf 16980091053) (lf 16980091053)) (node (lf 8523604047) (lf 1153012773467504652) (lf 8523604047) (lf 8523604047)) (node (lf 115457101795695841518534718) (lf 1153049059767681072) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597575) (lf 3473719) (lf 1597575) (lf 1597575)) (node (lf 3691323431) (lf 8855364991469339918380) (lf 3691323431) (lf 3691323431)) (node (lf 7047159881) (lf 124809334865934) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1153011674626949142) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 14630715482) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 1022431475628900388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 990893083829141536) (lf 1974385) (lf 1974385))) (node (node (lf 1252030384833748998) (lf 13825531982) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 101717107859607) (lf 8412643141396086767674) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054487) (lf 140750239850558) (lf 14967054487) (lf 14967054487)) (node (lf 8523817079) (lf 1153025969352065062) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832378005) (lf 1135020364855738446) (lf 14832378005) (lf 14832378005)) (node (lf 17114325175) (lf 1080983764853276756) (lf 17114325175) (lf 17114325175)) (node (lf 193520355442768) (lf 1153035863212032012) (lf 193520355442768) (lf 193520355442768)) (node (lf 17249042672) (lf 999920075904106552) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 102266795671606) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 124809334915092) (lf 5302214667) (lf 5302214667)) (node (lf 1958115) (lf 7969930271034297679894) (lf 1958115) (lf 1958115))) (node (node (lf 13892706443) (lf 3506545) (lf 13892706443) (lf 13892706443)) (node (lf 4228177935) (lf 17046683768) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125265038) (lf 1044959919260631078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 990900780410650656) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825410069) (lf 983045) (lf 3825410069) (lf 3825410069)) (node (lf 101717040758936) (lf 8855464078357723643962) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777753) (lf 124809335406672) (lf 1777753) (lf 1777753)) (node (lf 13872496543862660726840) (lf 7010609521500759752752) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14966595739) (lf 1135026961925505114) (lf 14966595739) (lf 14966595739)) (node (lf 1597507) (lf 9298239996915272777818) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 6936768483318561112078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 1153043563014766652) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598057) (lf 3457359) (lf 598057) (lf 598057)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1022408385213284378) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 1153025968546758682) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 3375485) (lf 14026940559) (lf 14026940559)) (node (lf 7583703057) (lf 918834387595395126) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 140754334122032) (lf 132505178595473) (lf 132505178595473)) (node (lf 974947) (lf 7231916400593078714404) (lf 974947) (lf 974947))) (node (node (lf 50031738707987) (lf 1026920779524898870) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 1080976068271833164) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 1044959923018727518) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304224719069) (lf 1153025970023153712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966841487) (lf 139647037456504) (lf 14966841487) (lf 14966841487)) (node (lf 97926681115943860034904068) (lf 1144040757646000230) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 1153043559927758862) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227925) (lf 1153040265016705092) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 140752388325470) (lf 155659)) (node (lf 1351717) (lf 8043618180232095678508) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 140754333827084) (lf 15503843527) (lf 15503843527)) (node (lf 132506789404901) (lf 1153029266679037972) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812062219) (lf 3318163) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 138552290541646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1022431475360464928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 6936768493214165762080) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 837764097616855084) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930803) (lf 1035927977907241014) (lf 34638441930803) (lf 34638441930803)) (node (lf 46734814781461) (lf 1022431477239513148) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 1153018272770555942) (lf 1728691) (lf 1728691))) (node (node (lf 10805797013) (lf 981896874993221637) (lf 10805797013) (lf 10805797013)) (node (lf 516155) (lf 8855419053356566134862) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 990888684440387596) (lf 1827035) (lf 1827035)) (node (lf 141304358887615) (lf 8191201146618365050936) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 1135001672419541036) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 140754333843470) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 6936768487716607623190) (lf 909411) (lf 909411))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 131956697071716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1044959919126413348) (lf 122609573945543) (lf 122609573945543)) (node (lf 111225344864161882050265136) (lf 1153024869437767712) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1253527) (lf 1106004) (lf 1253527) (lf 1253527)) (node (lf 135801968320663) (lf 9298086856935755857978) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967005383) (lf 1022435875822960708) (lf 14967005383) (lf 14967005383)) (node (lf 8523800631) (lf 1153035864956862502) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684796045) (lf 125353386082388) (lf 12684796045) (lf 12684796045)) (node (lf 4228358177) (lf 125352379449428) (lf 4228358177) (lf 4228358177)) (node (lf 827491) (lf 1153049057351761932) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 1153049060304551992) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 7046832169) (lf 119858981978166) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 1022401787874983958) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 140752253534230) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3424627) (lf 2214731791) (lf 2214731791)) (node (lf 11142328842870677880846) (lf 8043618185729653817398) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 62127843434573) (lf 1022420481317765168) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419117745) (lf 1153035864554209312) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5973155865) (lf 16912523388) (lf 5973155865) (lf 5973155865)) (node (lf 101717040758936) (lf 8855473085556978401338) (lf 101717040758936) (lf 101717040758936)) (node (lf 8120901705) (lf 140751447810128) (lf 8120901705) (lf 8120901705)) (node (lf 1007707) (lf 7969840213335401267248) (lf 1007707) (lf 1007707))) (node (node (lf 12819112079) (lf 1080989262411497479) (lf 12819112079) (lf 12819112079)) (node (lf 13356277955) (lf 9372081016405773746266) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1153018271159943182) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195149) (lf 1153035866567475262) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3244369) (lf 1384583) (lf 1384583)) (node (lf 483371) (lf 139650460008506) (lf 483371) (lf 483371)) (node (lf 100344827885064449117683724) (lf 1022421579353014298) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177957) (lf 8191291202118238208026) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 3473789) (lf 11879587985) (lf 11879587985)) (node (lf 131953275011240) (lf 927841586850152502) (lf 131953275011240) (lf 131953275011240)) (node (lf 941365585509941392) (lf 855785090914435128) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 990893084097576996) (lf 811059) (lf 811059))) (node (node (lf 1270064576834265106) (lf 100064484589622) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224227824150619963546) (lf 8486484170782192386124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 140753059471464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 7969930285327948841008) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581619568782) (lf 112161729380396) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 8412634141899923931268) (lf 124805710831654) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 6493974571253223391252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 1153040265150922822) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3359023) (lf 548899) (lf 548899)) (node (lf 10773348921001831055364) (lf 9297996777246626889772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5436416071) (lf 1022408384407977998) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 140752253517844) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5033385995) (lf 3473761) (lf 5033385995) (lf 5033385995)) (node (lf 95119232770189) (lf 15435874388) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139599) (lf 1044959918857977888) (lf 44535523139599) (lf 44535523139599)) (node (lf 909391) (lf 7969786161343779700768) (lf 909391) (lf 909391))) (node (node (lf 1243006692703223812) (lf 12483338298) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 34638307581975) (lf 1144014369366933558) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308436063486623764) (lf 1044959920737026108) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 8560118003799113007142) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094669) (lf 1135019264605519877) (lf 10403094669) (lf 10403094669)) (node (lf 1040447) (lf 9298185947122674466894) (lf 1040447) (lf 1040447)) (node (lf 17114587343) (lf 7305739392490930634764) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099733975230) (lf 1153025970560024632) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 981879284820557868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 1022408384810631188) (lf 14564335817) (lf 14564335817)) (node (lf 811051) (lf 7674674279463350894614) (lf 811051) (lf 811051))) (node (node (lf 13758472331) (lf 3457387) (lf 13758472331) (lf 13758472331)) (node (lf 4228259883) (lf 131956831289446) (lf 4228259883) (lf 4228259883)) (node (lf 131405666967695) (lf 1022420480646676518) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 7969849211738563002400) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 14630838362) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 1135009369000935482) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 140752723673156) (lf 16577716375) (lf 16577716375)) (node (lf 17114783927) (lf 6936804530807277813808) (lf 17114783927) (lf 17114783927))) (node (node (lf 846764701211852940) (lf 131948912214023) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107697) (lf 131949449314388) (lf 4094107697) (lf 4094107697)) (node (lf 1876195) (lf 6493974567954688507918) (lf 1876195) (lf 1876195)) (node (lf 3449251) (lf 1153030368875036732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 12416524455) (lf 12214796342) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1022424877619511318) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 7674566195271317061658) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9297996782744185028662) (lf 1450033) (lf 1450033)) (node (lf 5436448785) (lf 1022431476434206768) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107209818288) (lf 1044956070567280672) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14563877015) (lf 17046741118) (lf 14563877015) (lf 14563877015)) (node (lf 34638576050203) (lf 9372080998813587701818) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 1022439175700070488) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 1153024870511509552) (lf 2056411) (lf 2056411))) (node (node (lf 12819062935) (lf 1080990363332509798) (lf 12819062935) (lf 12819062935)) (node (lf 1613893) (lf 1080989262948466788) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 990896381156114446) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326221) (lf 140752253861950) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384581) (lf 3391829) (lf 1384581) (lf 1384581)) (node (lf 11611234443) (lf 125358016593996) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301387) (lf 1022435873004388378) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484325) (lf 999920073890840602) (lf 16980484325) (lf 16980484325))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 1035927976699134006) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823225868432) (lf 1022431476971077688) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2007267) (lf 1153030367264423972) (lf 2007267) (lf 2007267))) (node (node (lf 1532059) (lf 918836587625283642) (lf 1532059) (lf 1532059)) (node (lf 4094124077) (lf 8855464088253328293964) (lf 4094124077) (lf 4094124077)) (node (lf 139103053766861) (lf 1153003977374351372) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345000124) (lf 990910677089189936) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270361) (lf 125355869110316) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1022405085738827788) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1153011674492731412) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293463) (lf 990910679236673616) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 9371864818334892130348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 1022424877082640398) (lf 5973286981) (lf 5973286981)) (node (lf 8855486620552901755048) (lf 7010483406417541988374) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3391845) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 17046683732) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232104534087) (lf 1022413883442593828) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114718439) (lf 6936804522011184791584) (lf 17114718439) (lf 17114718439))) (node (node (lf 83572884127876) (lf 13691297868) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015777091763) (lf 8855355991966666555450) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564352199) (lf 1022431477373730878) (lf 14564352199) (lf 14564352199)) (node (lf 7852564565) (lf 1153024869840420902) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832328845) (lf 981897974504865799) (lf 14832328845) (lf 14832328845)) (node (lf 8523341879) (lf 9298239990318203011150) (lf 8523341879) (lf 8523341879)) (node (lf 6376071249) (lf 1153025967607234572) (lf 6376071249) (lf 6376071249)) (node (lf 141304291885296) (lf 990906279579484216) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 9298239971626505338924) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1022424877485293588) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 7674701301061115166742) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 4228259855) (lf 16107110512) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092566125297862) (lf 1022431475763118118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 7305793446681575456800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214797335) (lf 15435874311) (lf 2214797335) (lf 2214797335)) (node (lf 8120639543) (lf 8855419042361449857082) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621060246) (lf 1022439174492110918) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 66527500640313) (lf 7969822198936891752496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990895282853150860) (lf 139646433132551) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1441185969646010416) (lf 1144052852273938516) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1876069) (lf 1153009475066789902) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 990910677894496316) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3440973) (lf 335889) (lf 335889)) (node (lf 15637749925) (lf 113262180548666) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921925) (lf 124809334931478) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194637) (lf 6936768489915630878746) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 3506553) (lf 5436219409) (lf 5436219409)) (node (lf 925745) (lf 8043699250522946633782) (lf 925745) (lf 925745)) (node (lf 114912858317001) (lf 1022439173015715888) (lf 114912858317001) (lf 114912858317001)) (node (lf 958563) (lf 1153012775078117412) (lf 958563) (lf 958563))) (node (node (lf 14563942553) (lf 837769595309211702) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 9298086866831360507980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696389844703002650) (lf 124809469722718) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020088513050675347516) (lf 7969849220534656024624) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841499) (lf 1144040758250029158) (lf 14966841499) (lf 14966841499)) (node (lf 55531042086981) (lf 1144039658134372452) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 990906276760911886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260687) (lf 7969930296323065118788) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646737) (lf 3211609) (lf 1646737) (lf 1646737)) (node (lf 1417261) (lf 138552156323916) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1022408385615937568) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 6936714450018637217824) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422740499) (lf 3506559) (lf 3422740499) (lf 3422740499)) (node (lf 3959840787) (lf 8412697182392592056374) (lf 3959840787) (lf 3959840787)) (node (lf 5704933395) (lf 124809335210040) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 140752253648932) (lf 2023651) (lf 2023651))) (node (node (lf 12550627467) (lf 1080966174210916410) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114732) (lf 1080976068808933452) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 138553297944780) (lf 7010483400919983849484) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544902529118) (lf 1044956071641022512) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 138550008840236) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 1022420478901846028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731273498665) (lf 7010555462912068419604) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244315) (lf 140752254009424) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 140752254074968) (lf 90119)) (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 124809334849548) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738601) (lf 1153022669609173012) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 126457662455886) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 1130507970812559392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 990883188224344096) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 11543814188) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 8855464076158700388406) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1022421581634715708) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 990888686185218086) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 927853678659469317) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198956) (lf 1080977167783460942) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364451407) (lf 6936768482219049484300) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953199) (lf 7010609525898806263864) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 1035922479140995116) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 1022439170734014478) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 6936723451720333836310) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 138553095848026) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 1022435873675477028) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129454063665) (lf 1153022670414479392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252030384766599174) (lf 688133) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 135802102669479) (lf 8486430117691059191866) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667271) (lf 140752723623998) (lf 16577667271) (lf 16577667271)) (node (lf 8121147495) (lf 1153030367398641702) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894349) (lf 1144027564110495822) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044470) (lf 119854821228628) (lf 139650796044470) (lf 139650796044470)) (node (lf 193520355442720) (lf 1153040261258608652) (lf 193520355442720) (lf 193520355442720)) (node (lf 3162371) (lf 1044956072177893432) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 3825541157) (lf 112162400469046) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1022439171136667668) (lf 6107521091) (lf 6107521091)) (node (lf 2056431) (lf 1153035863883120662) (lf 2056431) (lf 2056431))) (node (node (lf 927820697673220230) (lf 3539313) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449403407) (lf 139654889193596) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092016033906830) (lf 140752723427366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 8560181050895361425440) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5972893717) (lf 1089656) (lf 5972893717) (lf 5972893717)) (node (lf 12416630952) (lf 1026922977675739194) (lf 12416630952) (lf 12416630952)) (node (lf 5973385289) (lf 999913473130086480) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 7231970450385677025328) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805764239) (lf 1144034161180262490) (lf 10805764239) (lf 10805764239)) (node (lf 4765294659) (lf 9372026973210245202010) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7010555459613533536270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 1153049060572987452) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3490127) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 368683) (lf 131953878499386) (lf 368683) (lf 368683)) (node (lf 59928820162573) (lf 1022413882771505178) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501005) (lf 1153029267081691162) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 3391869) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 927841584434233398) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 846777891659677752) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 8560081973902582349860) (lf 974931) (lf 974931))) (node (node (lf 50031738707979) (lf 1035927978779656246) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911211163) (lf 112158239785036) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 140752387334238) (lf 122610379350171) (lf 122610379350171)) (node (lf 141304224719037) (lf 990899681972748336) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 855771900466610318) (lf 1144052852877934716) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125907840311491) (lf 1135039055815180400) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 1153049057485979662) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277077) (lf 140752253911108) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3375405) (lf 140753059414120) (lf 548875)) (node (lf 55528357404707) (lf 8412553061706957799468) (lf 55528357404707) (lf 55528357404707)) (node (lf 8486430125394151096454) (lf 1022399588314824718) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659625) (lf 1153030366190682132) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511147) (lf 139651802185806) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 1022435873407041568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909415) (lf 7010555469509138186272) (lf 909415) (lf 909415))) (node (node (lf 14161240211) (lf 1080958476085460999) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930791) (lf 9371981917422762115126) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 1022435875286089788) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 6936804525309719674918) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797005) (lf 1080976068271767557) (lf 10805797005) (lf 10805797005)) (node (lf 8523341883) (lf 981897976518230094) (lf 8523341883) (lf 8523341883)) (node (lf 140202699612367) (lf 8560081960708442816524) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358756543) (lf 1153024871048380472) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1144008871808499756) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1022399588717477908) (lf 14027399365) (lf 14027399365)) (node (lf 909387) (lf 990888685111476246) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 15301804132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 140752723410980) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510795824) (lf 7231979448788838760480) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282175639) (lf 14630469637) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 9371873833230728282170) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14161600663) (lf 124809335308356) (lf 14161600663) (lf 14161600663)) (node (lf 7986798647) (lf 1153040263003439142) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 126452897726548) (lf 14832279693) (lf 14832279693)) (node (lf 4228325425) (lf 1080990361923141716) (lf 4228325425) (lf 4228325425)) (node (lf 843875) (lf 1153002877996924942) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 1153025970828460092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 7046897705) (lf 125356540198966) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1022405086409916438) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1153043560464629782) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 11142328850567661961230) (lf 8412553067204515938358) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 7583965263) (lf 1130506872374657072) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 990910676015448096) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268893333) (lf 16912449543) (lf 10268893333) (lf 10268893333)) (node (lf 12416516248) (lf 9372026955618059157562) (lf 12416516248) (lf 12416516248)) (node (lf 8120901657) (lf 140752723771472) (lf 8120901657) (lf 8120901657)) (node (lf 1007675) (lf 990895283926171696) (lf 1007675) (lf 1007675))) (node (node (lf 14966595727) (lf 125353386246244) (lf 14966595727) (lf 14966595727)) (node (lf 13624713411) (lf 1035953266674679908) (lf 13624713411) (lf 13624713411)) (node (lf 134705543946405) (lf 1153022669206519822) (lf 134705543946405) (lf 134705543946405)) (node (lf 3244301) (lf 990910678028714046) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3260753) (lf 1646727) (lf 1646727)) (node (lf 3959775243) (lf 113263388508236) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 1022424877887946778) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980517101) (lf 1153035864151556122) (lf 16980517101) (lf 16980517101))) (node (node (lf 14027071633) (lf 3506557) (lf 14027071633) (lf 14027071633)) (node (lf 1080961228892078224) (lf 9298086854736732602422) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855378520966094717072) (lf 1022421581366280248) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 8560118002699601379364) (lf 679987) (lf 679987))) (node (node (lf 1270064576834265098) (lf 100064618807350) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224218816401005428890) (lf 8855419052257054507084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 140754334580840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 990906279042613296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999903581619536014) (lf 113261241024556) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1026930679425286276) (lf 1022398488668962828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 7010483405318030360596) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 140752253927494) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 8043699245025388494892) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 1022413881966198798) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 1153043560330412052) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 16107044948) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232238784583) (lf 140752723378208) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194343) (lf 990888685782564896) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981044251920580612) (lf 12482723847) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 9372080996614564446262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308434414017740820) (lf 140752723607612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 1153022670817132582) (lf 8121131093) (lf 8121131093))) (node (node (lf 12684845205) (lf 1135019265344110668) (lf 12684845205) (lf 12684845205)) (node (lf 4228341815) (lf 8855473096552094679118) (lf 4228341815) (lf 4228341815)) (node (lf 1827023) (lf 8560117989505461846028) (lf 1827023) (lf 1827023)) (node (lf 9445881521099197104318) (lf 990899682509619256) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 106501) (lf 3309885) (lf 106501) (lf 106501)) (node (lf 1035927981128999046) (lf 9371972904725949218860) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638077641) (lf 1022413882368851988) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 1153022669743390742) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 3506539) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288686607) (lf 15436021862) (lf 3288686607) (lf 3288686607)) (node (lf 113813078204559) (lf 1022421580158320678) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192074417) (lf 990896382364074016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1499287) (lf 15301910628) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651826838) (lf 1144016568389894202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577519767) (lf 1022431477910601798) (lf 16577519767) (lf 16577519767)) (node (lf 2023655) (lf 7010591507102250238000) (lf 2023655) (lf 2023655))) (node (node (lf 990879889287708812) (lf 8053751815) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4094107681) (lf 1144046255204073556) (lf 4094107681) (lf 4094107681)) (node (lf 1892579) (lf 6789122473134578204686) (lf 1892579) (lf 1892579)) (node (lf 3482023) (lf 7969930291925018607676) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 15637749927) (lf 138550679928886) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 1022425977131155478) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 990879889286758426) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3424633) (lf 5435957261) (lf 5435957261)) (node (lf 401453) (lf 9371783759039157452854) (lf 401453) (lf 401453)) (node (lf 7583965257) (lf 1022435874480783408) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464106941382832) (lf 140752253616160) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393365) (lf 17046683655) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 8486430127586663841868) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 1044959922616074328) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056379) (lf 7231979457584931782704) (lf 2056379) (lf 2056379))) (node (node (lf 14966546583) (lf 126452897874022) (lf 14966546583) (lf 14966546583)) (node (lf 55531042021443) (lf 9298240002412830916708) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 1153025967741452302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 1153043563148984382) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646725) (lf 3424597) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 126457528238156) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 124809334964250) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 140752253567002) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 1080963973643927606) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 972878681226281016) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 7969930278730879074340) (lf 2007251) (lf 2007251))) (node (node (lf 1794203) (lf 981886982408585274) (lf 1794203) (lf 1794203)) (node (lf 8389107771) (lf 1026932873280389196) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 1153006176397639692) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513899808129212) (lf 8560262124484747264048) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270353) (lf 126455380754476) (lf 270353) (lf 270353)) (node (lf 56630151028807) (lf 1022407284762116108) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 1153012774004375572) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 8560262142076933308496) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 8043708252224643252268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 1022425976594284558) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 7969714098252183502870) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3424613) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 125358956118106) (lf 130304812916909) (lf 130304812916909)) (node (lf 43435743043599) (lf 1022418281489170468) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 7010591498306157215776) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 13690830855) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 918836586618650682) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352151) (lf 1022435875420307518) (lf 14564352151) (lf 14564352151)) (node (lf 16980549861) (lf 7674701309857208188966) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832607387) (lf 1080977169192976462) (lf 14832607387) (lf 14832607387)) (node (lf 12819325111) (lf 1135020364117508174) (lf 12819325111) (lf 12819325111)) (node (lf 6376071201) (lf 1153029266142167052) (lf 6376071201) (lf 6376071201)) (node (lf 17249059068) (lf 1153035866164822072) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1155205) (lf 3440961) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 9372026947921477763116) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 1022425976996937748) (lf 6107537483) (lf 6107537483)) (node (lf 2056429) (lf 1153025968278323222) (lf 2056429) (lf 2056429))) (node (node (lf 5301739535) (lf 3441009) (lf 5301739535) (lf 5301739535)) (node (lf 7449485327) (lf 138554572243056) (lf 7449485327) (lf 7449485327)) (node (lf 8191291231262545068174) (lf 1022435873809694758) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057856721) (lf 990899680899006496) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410071) (lf 15436144742) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136281) (lf 981886981401952314) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108004269683425430) (lf 1044959921408114758) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 13872496543863466164312) (lf 990893084902883376) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805797015) (lf 1026940570734198874) (lf 10805797015) (lf 10805797015)) (node (lf 1441185969646010400) (lf 8855464095949909688410) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 59930430971973) (lf 6936723447322287325198) (lf 59930430971973) (lf 59930430971973)) (node (lf 3178761) (lf 1153040264479834172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3457357) (lf 598033) (lf 598033)) (node (lf 12416589993) (lf 12482936890) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 140754333909014) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194605) (lf 1153018271965249562) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 3539321) (lf 9731956877) (lf 9731956877)) (node (lf 3288703017) (lf 8412634131997808754742) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595533) (lf 1044959919931719728) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 6789194542823244169252) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 918834388602028086) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 981896874993287244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696389844702937114) (lf 127558584336488) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711436586065756220) (lf 990896383437815856) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12819030159) (lf 1144046255673950320) (lf 12819030159) (lf 12819030159)) (node (lf 97926090784102505085681668) (lf 9372081021903331885156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1153035863346249742) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326223) (lf 1153035866970128452) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384601) (lf 3277145) (lf 1384601) (lf 1384601)) (node (lf 33538124898341) (lf 139651667968076) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510062301325) (lf 1022413883174158368) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 7010501426313609642016) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 8486484158687564480566) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1022439173552586808) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 1153043561404153892) (lf 2023635) (lf 2023635))) (node (node (lf 14698111115) (lf 102263507845178) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 9298239989218691383372) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 7674566187574735667212) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 140752253747248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106405347334) (lf 1022421578413490188) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642343) (lf 990888684977258516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277083) (lf 1153043564356943952) (lf 3277083) (lf 3277083)))))))
set_option maxRecDepth 524288 in
private def p34371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xda2351c72b0e9a0dcc1bf838514d22b0c136839b0f0a23cc47b87bd0f66239441583570dc21d7a24ec4910ef604bc552874d046207fc34082230d4a1a8c1178a55073a1cb43c288f311f61ef43db88bb10362194857826d04ce29a44fd849d099a29ec1bf864b0c76179e05c82b0893b1a043b1412f8462081c0ff8223025e2adc2f386970d3e1a741178abd15162b1452a90c7093a1a045458ac50e5a1d2c2bf878511f61edc40d886511e61ef445d84cf0ec642ba85fc2f906ad1d8e31586370d5e0adc252449d8b0a2954396874b218e1a0432586470c8a18ec3c288f311ee23ec3de87b30f6e239441588cb1036127427b86f70ba62a64557871d0b5a196437882f914d2062c1b7837305ba1d8c1658ac304ce0e044fd449d94aa1924323857302c60ad40c58a68856b09b417c835e825f08c4018894b0bb204bc391872f0e56295456286a10a06162c15a840f085604dc29e42b58e5e432452a412f8bb208c4018894b025e15fc15a8abd0d3608dc39d8503026e432429e842b081d0ad685f8ac30bb208c40ff86a5056a432c388871921862aba15ad0bf158604bc32d87490b5e08c410386810446239447387bd0f66205445288af11e622f42f182b5158a431c3bf42b58b5e1a0411186a11516128424b849d0d5e18e415a90b8a19742fc8678ac2a187191431d90c2825f42fc56185d90b5e08c40ff86810c8a18ec11190cb157a4354557812f0bee18842ef8433114a175c3de871121a1435685f8ac321962af432d85af046207fc34082230bf21c642ef88a50f7a226c45d88e50b8a196c3a486810c9618ec3ae86ab06e60a0416a90d3855627ea097d0cb157a42fc56185af046207fc34086450c76088c2e985d50e2204bc2f188a50f7a434647290cf8cb6428e3a4875a825f1bdc37985d912960fd48518ac5046e162c2a18539025e43362188552a1471c4432d874921461ecc473875aa19742fc56187490bb216bc11882070d02088c4a58699046e2b14863878511f21ed445485e307ea432285dc6450c7642ea85fc5af04461a0411881ff040e42fc2f183f50bb2252c11b90c98a061cec2c681370a85431e3258647218d42fe340864b0c8e229445487bd0f6a23e454c90bf157a1a64562874b218a1e14863c389073629a40c58370a18b1a6c54586990b0a2b12860c5030ad51df63a5877ca17f1a942ec86450c76430485f8aaf2187174c81d85d6a17f22ec44d85af0d02192431d871d217d430645d889b0b5e1a04324863b0e221c7c55790bf8bf219642e183d507ba29ec2ba848509921aa285ec4f91531428e395874b0d02428a85dc71f0ba542de44088f510b1428e47b877c8bd7057c1a74231929608c411985eb0e721a7c34e8a8b158a04dc851857f0b0e2a942818542a1471a74562869f15161a5c55e8223214642da85cc68105ba0b4285bc64b0c8e42dc1cd8a69215b0bfc85650b78d021d2c16e878311e623ec3de87b71176206c165862b099e1aba851c74b0d02088c1c490a307120e7c85950b58f0a23ec3db881b215d42ce53490b184da42be16e82caa15b05d41b850ab910242a647a88e4a14f230c40d50a59036230c47d50a390361edc47d8782a14317dc1ea85c10baa2aba84fc0ff0239427602a8230a13722e43e25099879a103a84bc04304a207fc10e509586420d1208cc03d028e143c08c509380aa094c118416f86460d320b6c16f001a05b2848c10502061c3a02cc05d00b2022c055508f8e021c3429c508d8082055c042508b83fe0862844c05504e208ca843ceb108323ae2763c25304a20aaa760c6770ce2187275ecebd1d8e104c7604ebd8832107c75e5085840a09ea841c42708521212840c75704e6195283fc4490ca941f600780010a1e0f7a83dc03f054a120405d453180aa0954042452d8a6214b4387507980ae10b404250779db61a9c76650758b6e1d4c398870e9007238c401484f91c2213a839c7bd20e323943b1506f8ea219d438f8772a0db10dc04248b7916e1d8c47287bd105223241ab86350de122de313862b0de20d5c46688d91059218643086390f7222da835c8f5105141a63a582f90e5a0d7c822877ea0cf41342d2506591ea223a278c7b311ed13ae275807d09e1418e13b8279202b40542b95061881200ca82fc7550aee417a82ec57902ee1d4482e505f82ee41762c6905b8a0615b22e8c5b50ba141661b5836d0df2190c3bc50578fe223443ed50558e761c3a829c74b0d2641461ca8782a09f1d2c34884430efa1b9c2ad48418f762102826d01d111d412e3b0862b06ad41263aa85030b12114c2b550478eaa140c2c484530ae541063a590410f7a239481e882b0f6623dc3c087830db618943ae503d86b21b8481e504591ee410e474882aa0831d2c41488f306b21ba43c0503f8996169281ec35b0c561d7281dc4330c4140e63a5888111061ef43d988e511ee1d6c312877ca06f09cc1b650358e961e0447b87b3110610fc335902f0dd6156a819c5490e8540c622985030ae540be3a5869304ce1dfc816c639205723dc1a4c8e911610d1e1a4807f068d40a638986670eb9409e17c835ca04b1d34811c4f90ab5408616b8693072a0ef43bf901f9076407647a88f2a03719a41bd8760a03315c4386836ea02f15c480ac5090a1600ca809c7350f31186e03c807f05e9186630c80830c35) (ReplayFast.packedGroup 6 0x9cc4fd82770c9e192c321826520c62a943a690311296251c88b8ac50d260d847e98a550e5a0e743c288fb0f6e206c432910d06ca0b5c86390bb059e08a487a80bd156e2a2c39b85f508860fd420590eb094600cc56184c90996141c099811114f607a40d091198af6122a886d117158a3f4c52a839d0e5a1a4c13989fb0c9e192c13290310eae0dac38082d7218e42ec7b08fd704520bb4364910c9fa71d5c17f839f06d50d8688b8361158a40c41ca8fd70f3e1db47e9511784ee192c818875712960e8c88990130e62295455b8239222b08a41c88f22a2271d5c1d18798a0c71d5c4a58947031615cc386906320621d5c1b8836f07120e8c1b98ac50e961a4c3c188f30f7a23941c1837f158627ec3348760a22342a440a510f81860baa178c26105d50bb6178807b05d944362f78ab6a06340c456287330afe1d5c1d187990c921a84545910b0b022a92885c7570316408a884c73b026e0ce22a0c8810f7a22ec357453b8a821bfc29d51078d2644163a5872d073a1dfa881c5831549440634d8654a06305d481850ff88aa114401950fd8e961d6c87dc7bb21f31d2c395868b0efd178e2d785e2a1eb088c11490f5156d40c62bf87570b0a160c5459031154943de2db869f21eb103439b85f4a1e71c6c54c50f18f761d82877c79b0f2543b612b82510ba543ae3a5866921d61ef4472875b0db61b74816877ca1d7220445790e98ab61bac31c50e78f7a22bc31c50e58c720b2c45888e9102d438e31c88e511ea22ba763c6731d8e08ca861c5b70b7608ca444c7b9111142ee1118f63072a430a454caa50b0e110c3a590bb1151438633390e0a177161c34890bb110543862c3874b21be1d6c47287bd110223cc82750df8b0e110c348874b0db61b7c3be90d30ab543764748882a1b7116486cc4570065435e227844b006515a621d874b02c615a455285870abe43563be90d389e2220a868c8f31ec54316472875aa17713c47b150b985c21aaa85ad0b511f142ce373877ca14316e42dd8032a0a32a6433d8ac30e361d72811c5030b1a15ca7b1c74b20a13d66461885e9eaf239c47488bc8f531ea43eb80c09dc7407445d4dc78cfe4202670c43f0e9620aa454d023153120ae47b87b3110623cc3de88e50eb61b7c2ad481d8e961dfa3dac2e10d5d1ab62da871f0cea174a249c5b50cf24202118c73b0f6904be2498ac5072a18ec097825104622b0c129864b0d5a19a433389fb14f602e415647bba15223ca356c63b0c8a04bc12b825104622b0c3568493158a0b343a482530d02192c3bf88f30f7a23943ae837305560dec4fd46ad8e221c642e98aae892708c4561812f04a2095c12a8253010601ec340864b0c76088c4a586a10d321a745458abd156e196c2498a55047200a401880c7081e0e443568a6907461a6455e86a115160b746e38f5909423d943c58f608d5b1cbc3a4826d05f21ab41ab837306f2434a356c5af105620bc3d987b7102e229c45a82d30d5a178a249c73509260e241c68a6905fe1ed609b83328dc71c342a146ad893e18e2249c699157a196c34e8ab70d422a2c3a486810c96191c322863b12960b742498a6907420bfc1b48f631dc63d941b985f921421e2c5578f571ec2174c84c87111eb21d7425088f1217217863dd881c89271d241bb826d0596205440b87bd0f662394415875d0dc20d5a118c63b0c9604bc11889fb070a3b1a118c12f19c208c456282cd8e561cb455b822d14a908c667086e3025e094412b90bb155e19942d6868104461a8434c869d15162af455b826705b208c41668815102e20643de87b30f6a22ec45888a90d5a18e424985e0859b04bc1288699157a1a7455b82310d422a2c12b8253010601ec3408223059a16647c0849b09e63dc2670c12f04a2095c85d8aaf0cca16b41298681044642cc56286a10d321a745458abd156e099c16c823119c2177c45288a711521ef43d987b5117622c440c86ad0c72125416650b3a1a2431455e874b0d020e543bf88fb0f6e206c85950d18d02088c863c74b218d432640c90b591b222a2859c12f0d02192c31d8223093a27ec763838121651a8e13682ca893b099c16c82ca846317dc2fc90bb155d04be0978ac50b3208c21a4c3490c7108c61188029040e04bc56286a112961a7411b873512960e9409b8333069e01e40ad80c703dd04be0978aa50e9a08c411190c9093a15fc2c38a8b0d3e1a6c55b8abd05ba0e542d786810c921dfc47988f911f61ef43da87b7117622a440d85e305960b441fa862b017a12fc26486ae893b08c4864812f154a1d340ff868104461274545869b157a43443518637072a42d2868cabd0d02192c31d90d1072a1df447d87b710360b2c13389fb05560ac407482f2a1a3192c31d82d505b2434a864c72b0e5a2adc1178a548d470dcc0978aa50e9a08c40ff86810c9618ec11186a314d209b41cd878511ee23ec3d987b7105622c440d835705961bb416a8639219227ec1c282ad158602e43338a7a8d4704bc552837f13f6088c3a68681218d12760978aa50e9a08c410381ff0d02088c4a5849d157a1a5c55b82370e561a8c4fd90c784ce0e5486350cb8f0a429416550c984ce1d341cd90c78f0a430e47d87b710360b5c16546a38d2e2adc395874d0d02192c323863b0d460aac16a83950f0a23ec3db881b059609b453490af873e)) (q (ReplayFast.packedGroup 6 0xddc1c791248eff19cc55e8685204d0b363398abd0d0a19fc53d90e115160b341ca877e86ab13f44fd8673157a1b0c562867f14f6447447288f5110223b446188b50d0a19e455785ad0e9e195c27b8503154a438421f8a8b0c7215841aa88ab059b1cac55b87230c7a18ec2068ce1059a17d2670c6730cf2190431e863b081a12f42f684370c4522ae27e89fb0ce62af43618ac50d0a1d3c3bf885f91e623d4472911c904b20943b4c8c311551b0e054863f0c7642ba27ec74f0cae0de485984fc8c130b5c16744fd905209a41bc874f015218fc31d84fd158a16643cb9121071242fc52a44fd873609a41bc869309f502a632b86c3158a1d2c1b28a6901522a9427e8abd0ce219cc337866d14f627ec5618aaf087e09a42d6911d11da230c45a86930c7113f63618ac509fa02a488144fd8d862b14342836514d21d2c27e838f0f0513f63618ac506ca29a43a5865711e623d447284fd14f619fc33d905113f60de456144fd91f6230c45a86c3158a1a140548aa506ca29a43a58657087e338456186750cfa2abc4fd85ad04d218e2054c6c3158a0d9453480a90cfa27ec3378abd0cea19ec3b5876906ea2abc53d8a9907ba251c7d883f3085e134c7dc40a98d862b0c05489fb0ce61e7227dc8f310520d763a5877f0dd20d5a054c6c3158a0d94534826906f2447447588d910ee23b4461885f1142195c4a4894515321c6c1ae862f0c5a1a143458abd0ce219b453d8aaf07ba11ac2e185c708e2035c2118249041e02a430488ad111a1f1c3d780670a96144427d84fd002d0d7647288f510521b0c562836514d21d2c320863f22361ba41ae81632045446e47986c3158a0d9453490278e960e3c3bf46c38d86446c56146c3825e29a43619027154942ce47a90b2a24b1d3c320863f0ae6058c88e8359224741ac47250278b26448452a911d11ca23d4414837704da0be43a786410c7e18ec813835702c60e242b986ff0f31448631f863b074a404a88fc74f071642fa361d11b0d8629ec33887a4a23b1d3c32b875b0ec21c641bc8aaf0cf227ea361d11b158615540978a690f4a0ddc361867313f60e1c16b845b0afa3d3a88dc12f14d21e6c33d867d0ed21dac55e8a7b13f60dd426982e11f723d3c88bc0f109ea445604182f4825f166409750e98e561a2c3be50db8c9a1c242b850b391ca42ca44bc187112d42f630d909b84be0d3a82cc4df098140c62248484a02f27ec3358a7a916310cc0424883910622c48744365825e0d942c68aa48f671d5c454836f20320c1418390da86cb42f481883950d261d2c1b28a550e5a1e1447b87b31106156c2218a8b0b2e04ba3fcc8e10ff1359e84d806691531d5c6b3436586ca22a26b3c65304ee09e480b48a98d26359a1b2c365073e0bfc349874b0eae22a4552818b06e209cc1c1905913f522a647b87b311060e7c17f874b20621d5c88a837102c6157c21d88a886cb0d9488ac653115304bc885859711522a2a886c439010943d645888e910c543c62f4861ea1d719c436747bd8d0a1ef286cc6850ef9431e45a8638a18b1a643c850bb8ce6114c88050b3a1e61d72857c7330f2142b63ab870d060a0c1c86c857291cf1ecc473506385fe08c2415c74d087e199c4155059958619a41bd90f11acd40d61768f7a8f7b1d340c387bd112d3f4e52a8f2382ea3f4a789c67f1e253c6e139837f1e2702e415747bd91021df43de86db21893c2647a88809acf40c47b148978e9a157c2ae862f2165206e3a587828f731a443c147b78eae4162340c8e711d220f22b4c72d0f01061e3a488f311ee1ef43d988e51106061a1b0c7b9112d061e2af855d0c521b7c3ad412f825e194c0c383610ad21e7c0ba881a8ad30e0c32986490c821d5c4a5894706da0d941b4818314aa1be438083050ef2444c87f8ac515161cb4348856886c3061c09786490eae1e5c562865320623f5c1c990ad14a9061e0978653087640c41c483a3073e2b1452a83470e5a061c561879f1f56359c0ba836106fe27ec334902e86c30e7c3ab8f12830f40c41c483a3158a1d2c1cf8a550e5a1e0447d87b710ca23cc3de888f0d26194c3ab8383030e05d41b74187887640c44a58947060a0c1c86b90ff14f62a2c26584a30b4a0fd42a2908e825f40c43ab894b06c200a413c8187103604bc3408f1b073e29543cf87a30cde19542db8f089e370d8413c8187025e1a0440d87571e450d863ab836102ea206c09786811e363c8e1b8836d0e1619543b5879e9e370d840ba812f0d02206c818875712960e7c52a879f0f4619bc32a85b70b763c2655b82390452330a340c81b158a418c55290310eae1a041c4839f14aa0d1c3968fab1ad219547848f1386de3f1418283b5076e3e0c76c909303923ccc1898e4e9e1340c43a6878111e61ef4472865706e6414453d903506fe27ea340c81b158a40c43ab8f08825f206c56290310eae1a040978f0986e20bfc52a83931fad04be0979031073e29541a38fab1e660c4c1148e4f156e077c0e486971bca3b6415d83b71f063f141bf82ec8d0304bc340881b158a40c4791839f14aa1e7c3d183470e5a1a5c35d8ab70452431c7848f1313f60ed41c08f1a9e4704bc56290310eae0dc417f8a550f461a5c55b839d04523c8a40dd0310eae0e8c1b8870105fe444c52a812f0d3a445455b43658eae0bfc857436182ea) (q (ReplayFast.packedGroup 6 0x2132438c83910e1215e41c8856908f22344564837911a20da406c88d1019202644688088f57238c3d5480b91c6211a3fdc8e30ff51e9e47087a68f93238440546f1919e1bc23e3c8c90de118e6459863880cf1f2403347c18f8e019a3dfc7c100cd1ec63df8066802f1ec400b47ad8f5a005a3d7c7af002d1eae3d58016a2db0f74331871d08e2029c158820d0b8d1ee63a587b886af1d3c1ab435f8e9e0d7a1acc74f06b11d863a48760a0531d2481447858e961e122afc74d0abd156e3a6855a8abb1d342ae45618e9a15822e2c5ad0b89171e2d685c6a28719cc8a151218ea6448288ec5b72239452e26f914aa28b19c48a24f1b8cfe3c6a236c75708d915c63aa857089e31d5c27850c58ea64312857c753215d45ae128909ca1db16d4876509f8082427a84cc0572131408e3aa9022a0b71d5482d507b81d641ea119c055046508d602a82348473015411c440f80ae103a3cac7530f291e4e3a987928f2f1d4c3cb47918ea61e423ccc7530f31404e3a99012846f015411b421b8086086a2b7c7550add15b63aa856c86e31d5c1b845738eaa15ca2b5c7550ad51dd63a88774841716ec10543d38b720f4a063c051018d17d62db85f4817700fc05d411d808204722e9c5b50ba517ce2db85f28be316dc2f845ef8b6e17ba2f6c5b70bd9086602182188443010c110421d8086087210fc043043d0fb602283ec87d701141f543f1808a0fc21f7c04507dd0fce02283f286d31d5c1b4436b8eae0daa1b6c75706d90dbe3ab836e8bab16d42ea45d78b6a175a3bcc7510ef11dde3a887768ee71d443b947718ea21dc28abc74922ad45260219148a1b71d5486d50c380aa430a6c1c2850502360a3d3c7a7002d028e0518654a2d3019c08a87e30f8128f616e82d71479459e387811122bd459638791638a0a141c01951619d5a3eec2d18fbea2bf193c32680a5214145767828f35062638b28adcead1f1e0eec7aa51598d16177a73ecee1076639f28abc74d0e9e2d02884c2ff073e4422252c43d099612928a1c2e9228545567d583bb1db1454e6eb82bb1e493a0675f85c11d0145462c285831721453e22a80c5014945360af8344a2971a6c22484c2a29301b4011821ca28f014c02a8338a28b1a6c26f86d4a2871a6c27286d490531d24414513f8b5e1a3c397913ea28309b489ec39b227944fe11485dea27b1a4c27dc74909f5432686482caa0e31d24838513b8e3219843aec7490eb9204e4618812a273110c81251378ff205a289ac26d223d1d7e3a4875ea2670a3c32a50a984460b5416550738d2e1b4227dc75d215213ea432c8c310c920a68398828a1f71d2487d875ca263147438750d1807e010c868512f84d20dd488f50f585ae43d2896c64b0da944ae853882e902b23d440a5129847a3312813d02700cd449e03390270161434613990d0a24b01c403a82eaa2431a643c9511d8d2e17ba88dc5992189440e835883aa1eb099c1654881910223d444785a4a1c342dc23550d186fe0ac2450c8c311411ea602487a8a1831a2c2ee47c391a21f0c033486790ce019a436c06710da084285fc89f11b223aa859c15301094196290852903dd1fb647087eca0a3056c77f48cb91d2232c37850378a1e1f163e280668fc7238c3f1502b80ce02ac813c7cd0f81407e07a81229f730c6447c882391b2208a466c8d9119a1bc23ebc8e10fad2b561c7839315a91f3647187cc9f6304dc19a4f6382ba3bfe076808499c30de448349c181de02124dfc37714c523ce3e688e30fdd22d602587ef024522be1ea8510915727044df80849107019c109886d90061f023e2c7c5022e22e43f348678f862344436485f84be0baa402c8d11009216607280849067407c1de478382be02123add0250e3618a43ad457188a64302285d0db0ae21954285850904ea195e138803289e305d4236c37f206d102e183830521ad0d963a783990ad10b368328880815302a4534812f86ca04bc56240a98cae0b34561866f0cf619f455e8a7b13f6102c552846d0c5e10f454580a90afe163c56284d321a223d445d87b488db0b34561867d13f609a433a8aaf0b5a19ec53d866f157a1d3c32b84f115161a1c2668639115e23d444d885911761abc54c871d07ba171c141846c89e3102c55282cd158619f44fd82690cea2abc2d6866f157a1d3c32b80a90afe163c56286850c7240ac7b140a9859a2b0c33d8a7b0cea2abc54c83dd08162a941668ac30cf619d405486410c7e251c2bc856b0a120fc47f3440b859a2b0c33e89fb04d219ec53d866f157a1d3c32b843f081615fc3c18a8b0b2a2b143428f6309e2220a3c1c40b0afe0b34561867b14f610fc33e89fb04d219d455785ad0cde2af43a786570c7a18ec34384cd0f0618e41fa88af11ea22ec35485f70bf22adc39b85ec8f071a1c266863921ea128a3bfc89910cd102e1668ac30cde2af433a8aaf0efe17e455b85f70cf602a431f863d0c76251c8578737158a17bc2f69097081a102c2038a8b07da161c7f485c11dfd1dfe1668ac30cf629ec21f867d13f609a433a8aaf0b5a19bc55e874f0152195c31f863b215e2b1434286c38c7222bc47a88bb21710d564218832859b0b341aa84fd8b322b121aac4fd13f619cc55e8685059a15fc3a7838f10be1e0a166c4fd13f61d3c3618ac5223a239447a88f306aa0b34552877f0dd2) (ReplayFast.packedGroup 6 0x37ca91fc69b09be1bf4224923e908f10846a5416f89be112434d816f0982079425e460b8f82211c30552618af61e7a0b7c31d02dd497e0a9834ca4bb1774520925b86ee284a2eec37b06ea2d4218ec3a5068d05be1c483f509be1a6c338816f0da617dc92484490bb210b4131861f0b2e130c2da805724820cec1a38323063a1e7c3a8871f0caa1c3c050916304e2073492b85dd0af6496a2eec7270e82236c3b4868f0bb9496e52182d724b33a5c7ba85a31edd495e5628717153949568b1853ca49701e41a752498e5643e485a88c88a5b1c3429e416f89be19c422492410d361b2412f852d00fa01e407180e9069a05bc2618489063a1e3c1e6879f24921d4492583ee8a5b1b2433884df0d364944296525384da0b3a928c7530f1e1e24148511b81020d32148c25f00ae11249208409080602140a9853d0dee1c34384924b0522446a927c88d11f114b62968346a1030e9c84082eaa49b07f41084c4d8182023462652478536086a296c31d0f3e097c26f867108921a6c1a78081081249242bd9246852314b432a84c305224912925c0570b6a174c29686550e1e080426180a122c5491e20487510892122c2428779053a491426192470a5949263b2871f07de1212923c5b507dd491607182eaa4870dec1bb89eaa483011401f8488a47f1c242cb84c303be14f291ec81b209a16a291dc6690ec1489e139922724731be41b752378fc61fba91ac64306dd48ce1248d66a4631c4c3af522f85fe0e841b5522d8fa21f9a915c07905e511c621f847090ff359c43f52298e4a1e0243fc87f0aa1489e33e83810ee548963338760a4471b9c317855aa44309cc1bf8368a43f23f4477881b0f02189436d90a2a43b2ca42658b1ca437192c1b852198cfa1dca90bc2ff0e1d48563929200a0371a4c80d5213841a1712908c69f0e6e10342f6520f8d26206a906c71b0ebd482e1808232a413034c058455d89f21572903c3f50a7d481619e8742a40743fc32a5201a1461eec3c051ff889247f634f91bea3f718cc2ad51f986e2067c1b451f7812e00ca8fac7370be940e617c8a66912f40e444b51f384520b2a412c72f045244fc4128316a3e3108c43350518d2a41428f7c27906d947b62fb85eea3d71f0c3ed51e9810601fc2a951e78e2645e28f2c653055d478e17c8358a3c317dc2e951df85ae3dea8eec2d70779476e0ad834ca3b301e427a518b86fe462a151c2a30ca9475e3f187bea3ab01e42a951d38e3645e48559020a3a306043d951cf889a46da8e6c67d070a1de28e5c37504d20d6a8e4c88d1059471e211824f10cf219c26d51c591ee239c85151c38cc21c6485151c18af61de23dbc3830f6d46ae27c91aaa37f103425e51bda362169a8ddc3d107d546e6398869d0f2146de33f80b9091546d6334837b0eb946ce81c855b0c5218bc85187bb0ef946ae38d875b2072156c47b91aaa363224444788e7203a46be85186250ef946b680e855b235718bc3be51a391121572876c5ed0be618ec87691a3213946a63dd875ca34f080c10c51a590f623ba8d1c1ff0ba5468634e8731085610e42f64ec99d9a3b2424c8dbca33f095c84e519d8a1e385a8cdc71b22f146661ef91979072019a8cac6750e3e1dc28c9c7150b8521be43788d287d319dc1f485d08de32224378517f8cea45fa8c2c3dd2309464647388d4a31f057c2a9518d8e2a17ec3a0518b84e60dba8c4c7130a921d6c46a8742a2ab45547c151878bf641f6331907ca30b4304810504fa09e40428c1c24f048223423add0dd11ce1d6a8c0c1210fda1ec28bfc71f0ba145f62e1917b8a2221ec45151798cce428a8bbd0ab214545d635090aea2e715242d251718af619ec3bb516f87ba3fa28acc67b0af61dc2893c43f0ab5446e1f78488a1df096411050cb84c21872863c4430ab5430628888771109425638b908b8a921cfa83ec3dd0b8541a63508790a0a3099c45644bf8c9212fa797cf2f0bb63fb2827cfab0e7a4022453c349114d412e444855aa07b0b0445650258bf61cfa810c43f2049407e01b91268a171d5428547638d2a1d8a80dc74b219522de3a488b6a0331d24825475b8e921d6a763c0551d8d40563aa901491eb010c84548e98e9240f2471c74b204123863ab901891b3161c82748d7873241a2468c5af22b1233e025901e919316bc86048c38ea6446a460c25f20a122e63a4901a9167054c84a449d8d1212722f3c67f0bcd22963a990ee856b0e5c15a45698e9615a244ec41d20f90d6e3a7835a8b8716b42e14115807204522eec5af0bb9084e01d8212842b00ec10a4211807608421f0c03d07c10f7e01e83de87c700f41f140af806e02ba055c037015502b601b80ac816300dc05841238096048a093c04b024d049602581248243012c09040c180920302115c04d04550f9601e83e4822f00e408b43fb809e0fea1fec04f07f90fe602783f88803013c20043ff809e0ffa3c0c74b0f01177e2d785de902323a4408485b91d2216a43ac8e910e92266474889c8f8f23d43e3486f91ea229240fc8f5103d1eb645c87ac909722e442548079172201a3e8c8b90fa11f7645c87dc90ab22e4437485391722152424c8d110911fc646887f08fcb23443f2484391a2214a413c843104d21ee44c887a915b230c863489f91862302446c8d911ad21de46c8876909b236444f48399072)))) (q (q (ReplayFast.packedGroup 6 0x13d2797cf2f20154a9e23f84f4a51303ac279522b80fe48aa941c25f05e5473e2bb91cea02318ec324848a8fd720e43f54f319c223a2607b92829d0706ac7fe408785ba021a3fac6a720210896041807b09e5021e399879522ea46e4352808709d64a9422d8f83254e3de421a84f300f6032407780e501d63a6c6e68d9103ea022405687cf0f961fc43eb80c109423dac2078529006238c411982250249021e399879522ea46e404387f509b23b340e68ddf019636940d48ffc8feb45d439987952372021c3fa8e890d4a0bb413e8e8309a63b3407682f3047609641298ef91e5a070c0e681fd042239bc6ef88010f5302343d44e898d4a133c7ff8ecd0b0203b4179825f1f3e070c0e681c91cde377c723808d027e4a2a741c6a50fea0bb48dc9175010e42bc324864b0c763a0c76b91b722ea46e45ab87330f2a03b41798253074a2b641148f309d071a941768e8301da06ac0d482f304b20ac2741c6a505da09f476684d725120bcc11d825f04c209641298ea71db63a0c74481fd009a4aac0a28df1036206bc15852ab807609f43df901f1006360410980b90bf22d5a944c0e901c636049448dbc8feb46e48ba80870e661e547b98e9b09b2134c7bf81a91b223dfc0d28e010fea04ec0e48e308feb3dfc0d281931c02397c07b808b0fea0452043c0871f064aa62d08f72810f07dc0fa86a505da09f495582f3010608ec12f826104b2094c95685a11f3e400477c8f2d076e00ec0268fbb053a4aa46d280c70056021c20780ab1fd61f3c957c4190f854ab613e81f703ea3ffc7d58f3309a6135c1db804d203e3f1414e8daaa55703a407192a91ffe36ac6f284cf09a64a26044928901814aa62d0859f1b4a377c7fe8ff9011202ac3e787cb0fe21f5c060858109423fac2948e47119e4a2c70881991cdd089616e86a509d6116c9528f0d009a08949538f79086a13cc03d80c901de03940758e9b1b9a36440fa8089006e02b47bf87cf08f21f0c7b4841f0c423e12953c5450b3e3a6c07781c909e610a429d52a581e213cc951c08305e51206320865305550cde23b84810ca90cbe19b8701065d4a860a3929f81ea0482148c0df05214a76072929b8962031a94cc20304394a5e2e5821ca52b018c02f8065042220243f487d31d5f045400680aa88033abc75a84010822154a758c5cd07dd3abe75b841d1d5e104420b8eb1079a1084759929388f20faa947c0f7022d4a2664380ae9d730284063440188023ad420e8eaf08423acc2088079084a3ae420b8eb1079a4a3c94484791d6d4a3e2008eb5083a3abc20b8eb1079a108475984251d7201fc208909925220faa946c40f0c1a13ca944c4f50c1a0fb2942c7ef246f1f8c08b44ef881e1834277508781ea3b0608b87e11d0b1fb44674e7f90121fa26dcc0892509321e3e687d88feb48b405646b5822a11ee91b8122880301e42088401251e13b4759841508363ac475783cd07d510060aa8e1d02b237bc07a807f00c6017c22d92931d5e11ec35a8eb308fa35f42009087096236e40449289119d100626f849100c6019420892910c42188c75885d90b7a173473f81150fc21f9c42788070802005410a46b588f611249498eaf02aa01ac039807f08223214643841508463ac475c851d0a4e14841e6840d250e3b04310870f0d36452c32a80a1041200cc08681ea88f74a4c75781551c3a05646f780f502be3a7c0318065082211ec759841508463ac475c83cd21320fbc2f485bd0b9a3a1473f831303fa048410a88090fe911ee9498eaf02be055403c807f082211cc23d84f3251a421c29383cd21320fbc35a86970bde081494a820500d601cc03f86f90ba64274181803304ea086294ac33321394a4e03c807f0822107c209841b1d723ac47599291251a13ca948c40d09be1882947c41125264a449478eb2a523104420a841b25223ac2949c4111d72421c20f929188120fac757528f89ea4a363638ebaa50b030494287d8a51703ec0b581230fe21ff235ac411190a321c27984ed0ce2195435a8697081e421a944d2850fdd4a1e2e483eea50b1f340565283811602ac0b587f90f950d7680e906b06b94a0638586fd066949fe3a7927d115a20bc47d835ca4fb1b94376927b903a49de8228356a4ab114c2c88572a0c3458c92a853902664182920c259043948fe12d821aa3bf04f493380fb0fb61fc40914a2783fa085411585bd0bb2187a458c0451161004e6b380670fe6215c090801307f10c8e3ab92430eae1d4418eca6b06ea27f2148c097017505be93784df0d3619c414886d304c622cc2248597097a10b402b84c3247e05bc920833b0caa02848df927706460c7424580df20f2423492a857102b6076413881b906e60e1c3cd8a2717862f9451c8bb38b06477a513ca270a92400c7fa85a11d9d289e5d9927b144d4986288887511a90c8e1918789074d0c7618e9260a4f71c944715279911a1d0293bc39f068d46fe34d84df0892165c8df525b8e3a1c5454c45dd8bba496a93ac625103949ce3a192718f8e234a928c74121031ba41ab42918d36137c2248597098612f491f86710d92097c071926f0522494484042918d36137c22484c301c612f43388323052149be3a887530f3d49b607d8120a4d7033c0668e92a4d3055c1a75267811a0302932c0db01a236d2931c7f1024137ce01c803d0076) (ReplayFast.packedGroup 6 0x2e5c14d867d0ef206bc0ce85b70b6a1dcc621857b0c9e16ec13e82e70d9a3b1c44181390292050c1a78c38910716d42dc83f1127a326c62389391866312461e8c351106310249cc5b50b720fc449e8c9b206e07dc49c8c62927b4e6c699841b1a9524e62da85b7009a252449c893d0bf6331264dcc9b225232b2631cc470f82359c40487e718c60454008821098c7318c94783b7193e0d3c0af8ca30a1e329a81bcc471a2a328461d8d09196a343464d939b0286220e2e0804d03fa036c4414c438d9218625cbc5b50cfa1bd41c287790af616e41f8864f27560abc15580b3035e4ec49b38b96985f052c0a18c42972f4eb49d7938d172e40dc9a78d00972f191409c814b027a050c6218c2f0aa614a421a85250da62e5a81bd037077230da81bcc472766020c036807f04b642842a98cc919e232cc079903719f14ece2da85bb04394ec62da9096a75f4d3c67453ad988e16d42dd8149043a452484b808300fe08ec850855301e60edc68a8ccd1876342465a8d0f206f036420f804d206d4eae021803f05614ea606993a7811602aa9d2c5b50b7649029d1c1590aa54e869c08ab6a73f34342d18d0e993709241218c9aa73b00f401d8ca2a737108c20f8d2a90db07f443653998f861efc3e78eaf8fc63aba9cbc48307e1311e01c803d18792e5e322864d097a2e5c6235395807245a29c9cd4b0b46355a9c8c04d009230529c7c097018d4e369c68cdf047e33129c6c24d048632c26aacd55191e324c2ce8c8c9aab35546a1859f1a9135562d185a11aa94e2e62185a318814e260af93878856154a61fc7f302452e5e2db8c49188230dc61a86a7187e125c2ed8b96a49701ec92553858102020c1a753839a8a1a9c66d4ee38cb23b8a5d8c5b50b6e2ed45d6cbad0bf22ec25b1cb6716c617ec5b053818bf22af29bfc5b50b6e098c30f8081069d4d3e2da85bb269d4df667e873d1aa54dee2e08c88a6f304f4091537790961fca62bc04f0096315a9bac6fd0e1216dc2dc853f0a7a12b420753739ada356439e8d04a6e310e430f536f8186130a9b6c78f0f454dae64893699a8a168c6a953678b6a16ec12e821ca2fb198c1ee917ca6cb34d42878d58a6c732242878c8ea6c316d42dc83eea6bf35646a785a3192d4d7623c935b885e0fb29acc2e704c61b429abc42f07dd4d5621780eb08fa13d29a9cc9f0b8233c29a8cc9119fa0eec66d52a781d64a9a0c4c0eb09d906160c4818521414d3e12d821ca69b325c68283bb19c54d2e12982328c3b16d42db808100fe1872862c79b21894d2621b86cb268f03c42795345870a4d0e38f8778a67f05fc0bd8032a1e31a842cd90129dff1a14392881c9bb310b477f452f809614bc6d84905a12e23d429bc6790ba114be297804f1bb614a46f0890521e2376461685c90a6e379a878d09f1b5e013c6ed85291bc2143c4954eff84ae43c2616c3cd07dd24160278ddb0a5237842998de5085216746ef4537809a370c9608dcf0e7a2522297c04f1bb614a429b8dbd02a237840268dc3009e376c029933f0a5e17a46f384070392375c9a191db1b9e0ebc39e8dcd120a3bfa297c04d1b86013c6ed8c2d185614bc0e482071bae08d49a1c25304aa37341d78dcea67f01346e1804f1bb630b4615832b0a5d14de99f8de08a5f14bc29b870ea683095411a533f809e376c2cf85331bc9427e0a7909ea67b0b1478245f384a609842f94369860a09dc1b4533b8bea467c2f653398bae09742e853378cfe0ac296bc71525ad4cd607480f109111ece0c085770f654cce36286bd0ca94cc6029805103e14cbe0c5932da15a062c9958370a15b1c34856532b8ca609dc13c9014a6530e84809532784c6056c1a753258e5a2072966d2cd11a54c8e226856aa6431e6c976531f82aa154a98ec02d04394c6e3ee87fea633234c3a15317876e1d0a36cd1a90ef91b5e36c863b0dad4c5685190ab218d4c4e350859b22254c4644090c6a61f0b348b9530da1464c2e8c8873ea42f1cd490b4f619ec20eb47a853098b161e62750ce931d660ebc75050ad8ae611648565307881a1cdc29c5305887a128a8cec6030e7d3fa67f4919d20114c0e1ea85c2a42f1d5c90b5301889a408a97fc18b24a94bf612c82eaa5f7165c09b853aa5f31d0497bc88d117d4bd61708288a5e70bfc1b450b98cbe42e2978c46b09921b3a977c60d0d2e1b3a976c699215d4bae39e8510a5d3493c40e52e79142221a110c25d04414b96342838f24fd4b8e1ea846aa5c3431c44488ef0ec14b7e19e838b225e440e88183bca5bb0b841de52db8d0a197426986a89dc71a1439286031dc62072967d2cf11f5226644c88bca5b349e447c52d78c06170a96ac89911a94b4e4509212a5a3407440e52cf913e1aaa966d01d0ef94b2e0ba918a9dc73b8c354410b8e36428a084c10b02121c3a964c3f90fbf215c3ef52c781a202b43e7884309320fe2962c50f01ea045a247c63b0c921222243c48f0c82121a961c30504ee0dba886c26322194b060a98255257f0c941a5507f87de0fac33b907ea57b1fb409051f58aa601fc8fa8620a57700dc06b87b0a573179425d840ea56f190c329848a913b2274056510d804600740af910ca56b215c3fb44c58a1e0f1c1ef44bf897e1312959c69d0f312b5e1ca838d07222b5a958c5a320114ab635282f2a237020c88d52ab81e2)) (q (ReplayFast.packedGroup 6 0x12c02e80f301924f3a277c02d043204ec025805d01e613bc9e752b580f2039c0778d8708ca3d2a277c42d003600bc6668ccf019241e40ad8e8d01a6036c0668d871e96371414a84b125720cdc27740619bf600bc2f480611e9a4ad4a0352c581ae3d2a95ac13b01e600b41e3850f043a16f41f1925f108911ee079847aa4bf1fb409140618bd201846fd843900ca3d1c92f87f78616047c010801b005a03243fb8084a4bf0f1c185813b0096047c01c805d005a1ec4427925f256a08d41a6915ca56b17641fe525f8616047c3fbc15f213a45722f4c41300ca3d1a030cdfb027600e40308f4d00ca3d1c1e38439009601740798021003604842f487ef0fe6176440588531ace0fe40648491010a0574746861f01a6036c2de8d871e960f8422d81888bd30484194d2b507f901960178eb080c300b4017940700ca16f410e405d80ba3cd41208f05047600b4030823280cb143c1e392a126ee0f8a030c02f00ba3cd41238ee1049e3d4c7588f4704823c142f48f49078e17641948e2d00ca018407983fd10ae1fdc091487d82ba039a2a8c551246e21f229bc5e9046901761a385371dc209247a9805d064f057c9f0405d9e9a03cc1948e2d0616018409087ef0fc61f3429b8ee1047a3c1419382491ea60c0c02e8f4724be0184962405d80ba00bc6668ccf08660fbc1f585c908b61c3c0878e5d1e9e120c9fb8d86a81310cc1f745378e7614daa03ceb11e8d497e6fd85cb82ae4f8229bcccf199a0c0c283870f04760c2c1948e2d00c203cc2f58f4d024200b411d821d0b9e3d1c3f787e300c203cc29b8dfb0a1e045a29bc23b24d10cb610c853704390ca611d8ccd199e497c1968f35064a0ca47828243047a3d4ca038ee0865b497c6668ccf0482091c1278f051dc23d4c19685caa4bf08eca04925f1e69502611d802d0482427478245cb8b960422a03c02d252f4a5c0845405846a3c12a01c50f28030fac7a353ff879a109c1f553fd88fa13b29fdc1a51e9d4fe606b846501594fde04580aca7eb1ccc9f9c595278d4fc620a83f8a53f098c042528582764a1494f53ef84aa0d129f6c43101094fae04480cb01814fa633686d0a7cf12442588f4927cb0f1c1fc53e38e6a1e529f0c263069d4abe02792aea7bf006c0108084a7bb080c1844eaf8f9a3aba9edc07900fa154a9ecc48307d54f5e02783c723314f56131861e813b050c947409b8136027432a53d389360302758c4331d6123d612888f4a7a3126406053cf80721f129e6c039028e10843e253cb878e176c1fd40af8112119405740e7807e039c04244ab895612d432a53c9886a13d29e3c6a10f314f161d2909ca7871c4c3ae53c1871e09a41ae51758b2a45d29dfc3d107e112ee25b84bb0ca94ef607b8114a7770a0c05745cb8b96425a9dcc04d0832176c3e0880d04554ede018821ca76b00ec0a0804b084a48ca9d9c23d03fa08529d7c26304b6174a843c13b210d1bc64298d67000a0fe207ec0fb01fa1bc42b0506d81e241b29d6c03d083a359a9cdc42f25254e5667783b11a0d4d4e1d983ad199944a68948ccd077633a2988cc030b463012894c3b707723322677c3b7075a33ba68fcd1f0b46347281bc09f21413b1e06691de9a6731d42d18c72972f193c5cb4c9389f24c425e7ccf5135f168c67c4939a03a1e02441c6a7191911a66188147191d046633e86f5070a1dcc3bc86fd0e12193c2da85b904fa15ec1f8888312722f3c6448119033206bc63082af17ea022c3f480ab191a032c36692ab09d6304421a8429096614e208cc883070a2f3c49c867d0dea1de42bc857b0ee630c408c85b50b720fc4644864f0b6e09f40b1819d055e2fd416a8c43192a1fa464686cd25562df4234843526c62eac4d6c5ff17511fa623280d7016104664418bcf186216d433e86f5070a1de42bd85b907e232243b9864f0b6e318407b8119192a18643638c43191a0aac63f841b2762097406e8c7d0c3e013411f8439191e051c9ca4119979e0e140da80b3110616d433e86f50ef215ec2dc83f10c9e4eac3ac87090e1604643f48111214220de037806b0aa51fa6322864d0b6e16ec02981550a52149485085531916324c09a8083086a08d464684bd18fa125c2ed8a86823331846188c8919061c2438585b504fa323c9b181190fd220dc1be8353190a26b48508111135e31ec2e08a92935f0a6c63f83b51902096c45949ad8b6a16dc4dc89ad0bf626ba5e7c67d0dea0e143bc864f03522e5a49cc8830cfa1bd41c287790c9e24e45cb819d0352318249cc7cf0fca220c33e86f5070a1de45e781a9016606bc61880f712723204631c145022924e60b1864f27564d3c49c82aa986704ec94f41318dfa1c2c19c91470262457a5eac6fd0e1607340e38338979f19f43278385172f2f3c15748838cfa0e143278b9711062f3e9d282b083eb07d43e74bb1876e34020fac1f50f85143621a855288d32df42da85b717622f3c5e08b7717aa1434341843f0ac21194234854096fb16dc6198bb107ba2df4623c5f916f530ce30185fb16f20f745d748838b6e16d433e86f5070a1dcc5cb8c430ef215ec2dc83f10c9e4eac0ce80b3035e0a6c441893918660edc68a8d09186a17046504c358b6a16dc5554c338b6a16dc680935315572aac55785ff155924e6384870b04be0d3c035815302224282441c6f5070a) (q (ReplayFast.packedGroup 6 0x38b400a8f5301ce3d340308dfb01e612bc7468ec1084a1794025803900ba03cc2178f4b01b645a22f2cf4f005e500c23c85a31e95172623c8f4e895f38b402580151ea6039c7a6842500c237ec02e80f3005e12bc95087ef0fda1f8c08b8f4f0352361c95d8f4b085e11e4a0144af805a0c2c84e84ae8a6f3a143d844af861645742e48344869717642ed940482c3116c05640e781ce05847a4842b00c2008400d834b010a3a346fd81551c5a03cc2579378869701e49c342a98d4a13aa0b0c061002a3d4c6fd803900ba0d2c7a5843502c238b408381551cba4f7c06480e5255e37143ed926709420aa20b0cdfb06963d2c21a806101e605843fb812a895f1fbc23dc7e302290d2e0738e8d01b60582154c5251ea10586027805d002a3d4c20c80611bf600e46b387e7021303cc08a40e780c200547a98dfb00ba008400d815d02123d2c21181611c5a012c1548f490696039c0428d870192038495d8dc50fae126404480c0869710c47a385370072017495787cf1e9e06a40c98d871cba022c9fc42a982c238b402580151ea604247a5842302ba018402e8021003610ac07380851b0e032407092bb1b8a1f5c044852127a63d420b0c5e9020e397400a8f5302123d2c0ae80611bf600e402e8021003600bc0b08f470862039c0428d870192022c95787cf015a116c1f54161809e041c72e842300720174a058d870253022c06b902727f101866fd81390276051471680611e69042621a816080c304d41a540159bf6008408480150286051c74682a91e9900560308ee11bf600547a684390aa610e402e80f3005a05540af8e2d022a1f843f387c9100e04a423d830b213911ee079812b822a4af43f041299e0a45745134015821212bc6fd805d01e6006c017812b022e1f843f387c9109611ec094845b066e3d1c20e93ad098a0f941ef8f490b7a005421690791bb2187c78285d90456172474680cd01b637147a584b1271d17260a8815b22b904a66fd84af021200bc09580f300ba04a47a593cd01b61206a058e8c825301840848dfb095e00bc095847b004e02ec24080f3022e1f9c02e8021003600b421b93df0b923d1c9d686bf0252175c31186c70ee63d3c0d4819d1d1a03346e2938f096640542be412990fa04a42f246bf886e19e435f862290fb1be437b8151031e04422f2c171037104a637c86f7033a04a408845c9805e0faa23dc05d01e6032407593cd1e950cde2418f4e8257143c7a38f4f08664f62084cdfb095e361c2f28109066e3d340a3812b00ba03cc2088437258a4f3a095cd870bca03cc6fd8109066e3d340a381170fc21fb423d93df0256048c716447b81e6051c08b87e7095e017401780c9279a4eb47a58f470b92188c27483ec866f12bc02e80f30042006c0178439250e3d1c23d8e2d0276045c3f087ed263a021406493cf08363d2c0b0833688f710e4257805d01e6008400d8155010a032423d93cf082617a62948f4888f7041c72e808b003610e40108155010a018c0a18e8d02c24ad40708f4b1b8a14a47a483c7258d04266fd8ccd199e042409d81471c5a17a47a641099b0e17946fd80f30042006c08b81090192034c06b8e8d1e9610dc042815108f638b2084cd870bca03cc6fd84af00ba00bc9e7841110fa116c084841d280104266fd8d870bca21f422d84af01e601749e78411022e1f843f6802f1e9a50042088ccd199e104c20d8f491e96149c0b081091d1a4ae4716487d81e6045c3f387d1015a022c72e81071c5a03cc23d81168bcb12bc6fd803900ba03cc01785e51e9a051c2878f471e9e10cc1f584791e96035c2109168895f012c2578e2c8bcb17946fd45e98a5604222f2c4390bca4c7c71645e5827603cc08a843901e61f843f682b3066f4de474642b382ba154a154c43910f901961548643056501866fd80611c5a0cdc746806502a200bc7588f470a1e3d34253c4390aa501966fd80611c5a129c25783371d1a0544032805d01e6008400d93cf0192021421b8f4b0a6f035ca058d86894f33346678147094e3d32257c02d026a14da19bc02f280e0184716802100360cdc2578f4b086e04a40424537809e01347a485371e090cde6fd8065066e3d2c257c4af09df168c7a644af80c238b46668ccf094f00b42959296866f032403c807d0286017407980e51b8a01249e780af8a1e154c7a6406580c238b42f48f4900ca3d1c20e85291e9901866fd80f3004e01847a4842d00ca3d1c057841d08363d347a581611d1a13bc94d813b083a3d3400d80f308363d2c21681611d1a13bc83c931d0fde009c0168ccd199e0f646c3907b066e129c2578655052a086219bc42d005a00bc20785e5251a13b410d8295066d0f6604483d889df106c7a5813b01ca03ac6e28d8701120f643f7937887b3017c3e687e3015a0f6408b416182ba03bc9ef40af80c23d240328f47085a37ec09d804b00720174010802d02c213bc03c80c90f621f0c3f687cf25723a3407380ef01c2361c7a58dc5015e09f410c44ef8276012c01c805d003600b40179079263a1fcc6b384ef04394c760ae8e8d257303cc9bc44ef82ba3a3421680db019a3d2c6e284b1251905860308f4900ca3d1c6fd813b0096047c02e80f3004e006c7a6850f263a13bc95c907902c24f3c9bb940b83523d3a9bbcd8701ae032c7a5929ba536371295cc50f0276) (ReplayFast.packedGroup 6 0x432611490c9280d229633788a50de61dcaa08c2630c454b3e34286591dfe180c967540f84d24bd2a06c3770eba2394835838f0e5a447c31891a8a7372394318939aa66f09cc97952418cfe4cdc92082aea5f34be4355540b952210fc53851a9a3522072a03c5f9227d26b630189ac944f08f451340fd8a0203f28fac43923e941862cb9060a05b1d2c81651c58cb647121ecc14307b115460a38550a7af104c9eb53b984864ee2970c58125c14a462169290999f196c667487d8cb621f29e0c37527810d2e392834a8bd303ec2f4527d8c5a49f22eec7590bb9461638e9184a7db0be49f653e78d3a4f9a992c6852649270602989c0895f0e142575405828a4ef23fbc0d10fed4eee06a93baa797107c9e554038282048a9acc67326b14e5619d93949b73032c6dc44c5882e1312a00c24704214636393918ca7a319dc9e852c58e624b1295cc0e92571493611e924ca5af196496b53458cea4d125cbc63d172d4fee0ab811ca5df19b497752278702489a923c259248d49ae068926aa4cb037493251838e56460a468c72b11a1233e09d88ce91931cac46448c38e66230a452c69911490ad63a782b49d73038c75c452f809214ba616c42718594e3e06f938ea1e30e9487853f188624d82959c731256545ae0ff916aa133109c84c53ed84d20e641ab53e78e624cea9efc60d0f4540b62d7902d21f147168e29324a7b3435c205817906dd4f4e19e8740a7a315ec9a246578f3641ba0bdc0b90b6a1134285848d0caa05ec0bf83e70cad4f361c28776a75b07ec0fc8084a73741ac1ab43e98c2a0fa29bbc44d0aee15ba9a1d3ff0bd94c762c3855ea5bf1894315927aa58f1ce42fa52c58b324aca3c1c25f0f054af61f6802b01754ae612c829b05e9208612c82188de3232c4108316815f0fac05783ee8027013c00986f100061fcc09052b5809605043e152a1810601f4175421383fa084a051c0e3018e3ae4051529b8b2e14ea94bc14d0f854a4e33986d2801700f442487c300160f7a946c64b0ca6131a104c20904f54a1e07280c6a0db0984836528581de13d2177c0f105dd497e1e6939aa44312cc8efc0e509d945a634d84490ce219528aec667087e11aa4e0c151138141ee39991209d830dd496f4e8582fa05e48504dd9887a11aa667c2e1236a235e7ab86ae90fb0b7435546d98852103a35fc7d70fda030400681208b931a2416744ef8cea4d0a257d2210cfa1be43bc44818a06162c2b5434b8e261b6219bc26d11ad0a5634b85ec821f05ac3fc87e0821b03d494240e78f9a4fda00dc66d0ba5001600281331c590056044810c800b0054746800527f637ea002c0e71e9a050400d80f3000a045c3f087ed021d00160028083005e143ca0185c91e8d043e0738f4d028203cc091410d819602b200dcf4b003605047a680e7a3d20012057c6770ba5006e00d8dfb002a4fec746405d852a1952016c3c727e1006e01c804b000a017401780af100e00b400d8d671e8e108c7a9825704ba3c1477081fd042a16f4a04402d81ae361c240801580960174017813d002a3974087810d020237ec01c802d1e96036c2578536815f1fcc467402d802a39740808dfb027a03cc9bc87ef0fc6045c073800500fe020c057401581e64de43f98853002a37140168f4b066e017c1a593e701cf039c7a3434b800a01ec01380c6866f00b47a5804b027a03cc9bc87f3002a3714002808300ba00bc0738f47007a359c209841f1e923d4c258840f0c260892073cf4f000a020c0179292805b012c09e80f326f21fcc3f787cd000a020c02e802f01b63d3c00d8f4727b2361c03083ea803700f420d8d66802b03348ef849101e64de43f987dd0fde1f3409e804b000a01ec041805d02363d4400a8f490a423d342d193ad1e963d1c7a7847909d90056046807b01061fdc7a584ed08b602b46c3847f1e9d001602e80f3005e005407f8e2d00960d2c746813d000a3d2c0168dc5019a039c7a6801b01d6361c01b83371e924de43f98d6708263d1c9cd8f4e866f0d2c7468015020239740738f4d005a371407f8e2d0a423d4408dc08d019a04f48ef85812515039e1a58e8d005a371406680051e96005407f8e2d027a012c02e80f3005e3d3c9cd80e71e8d00b60028f4b002a03940168d87035e3d3a016c015000a3d2c00d8f4d005a3d1c07f8e2d06963a3409e804b00ba03cc06980e7a75a30fa00dc0210036056421a8084805b00147a58015085e046c9ef400586963a3400a80ff1c5a0414081805d01e600bc25785e91b0e21f401e8f47000a037c2778021003605649f6400590fa001435f8f53005e00540818105095e0d2c74680db01fe38b409e81011cba03cc0168dc5066e3d243fb84990fb6210c3f883fb01ce048219bc87d007a3d1c017842707d621f401e8f4701e6017400a80ff1c5a0d2c746802f0206041425785e9066e361a43ec02f002a040c08284af06963a3406d80ff1c5a04f4025805d01e61792425c42b01091fde04693d08d7f00bc00a8103020a12bc1a58e8d01b603fc716813d0096017407985e5005e00f401d8f471d623b82257c411084610547a984af1e9117a601b80db027a012c2f2d25f0f6112be6668ccf083610847a38f4d250e149c387434ba7f60052073c30b0695018622d93f6802b04cc0738f4d00c237ec0798e2d002a3d1c2878ec0802b))))) (q (q (q (ReplayFast.packedGroup 6 0x2cf456884f90e520cf43a188af11aa221443a91270a2216041ea8b290bae4ce42e886a1068e40e410b947d285642745a68cf7081a47d2a1cc5490e3e19f49ee8ac9115d4f76269865d10ba224c45f85ab07721abc359862f25c717dc971518594b615248c293dd286f1c5c5a28ad107ba1ca43a18b3d11aa13e4a4353dd8a92134c8b283b927ba51c456753dd8cba1c5c394874311b648163449458a30b0cf41db916515a122be38b8877111a1d1c3a185f70dce22bc2e851658a921c5c26985ab112a224c450888d292e3ace3949204963713e48c24ac9867a29122a0cac9159e150456843d187a2058ca6490f11d662c7458d8b19099e16049ee4eb387a2532487884eb02e60e943d2838522ca064c75946e3874a1cd49628231026e1664a1e86e2a7bb4c3ca394eb3874a4f74a1b83a9076e299c2698eb2a86f43c41d2943925ce038c06353dda1e2492c06392e7874a04dc2cc81eea2cb0e1433e87790df2152481d8ff509a6132c594503b84621e1e9c2918e8a834b9c56643d1a992058c0b881730f4a0e1408c867d0a820cf41a394cb0e3e13bc0c9819d22ca50e41e8903b14b50f463a9864b0d3a1e2c3c393ab056250fc9ee8259042e1c3c179803300fa0f44a1b503b8f4a1504a65871f023219f4399903aa8733a7c1d583ad1d1540ee3a9903b299945963d2854129961c7c08c867d0ea61e243c6903b28d64594032503ba076010c8b2d3dd2872085c8b2503b8562174c2eb827104c2520481d54cd8ea61c5ca35806527ba50e410b870f00660f442e885f727a6235486e8f3714c1532e52d8ac9867a1ca456484f9167a506459c4ac98e2e15243a188d521ba21d479b851107ba2ce22a0cad115922b3432e8f3709a60b743448540a99305d41d1846ca87301bc01294a928724522a63c8770a21520e33491b505ae099ca4188ec8d1b16bc3468443115904d609a8507022121a643485109f631cec7d851dd87224772a62c1532135530e9ff85d0a98341aca5c54bf8c9a1c3aa5ec2d5055552ee34f85eca97318d43768356a96f114c2b747a78f4e1f2aa5ac83f1e7d52ce21187c2a96317dc83e54af83164c92434c5f707aa17423d4c7a910d152b621e88aca9571a544565495a4ce0524a4a54a980aa015c2fa54a7867a294aa52c2d7146551ce27c9472a94710fc237483f907e3d7aa50c1ff0465527e59c88a125ad3a8e1ea8ea2a5bb46d434092dca93b19e42ea4eb7875e0eec75b549b8cee174228bc039007a145aa4cc5ff0e4e1d0290dc2ff0742486c99452dd86f64b72979c3a125e5525e56492d7159d525621191eaa9271a241c682690cbe20bc8358813214e227c41d8289285e494c35786ab077a0f0412380cb002a108c0a49026a4a3044c05381b4907f0ec474b435b871a09b41ad483d84da0e341de883f107a22348219250a92330b424351e38716478aa47c697252552362d7868d115950a61818032a17350a485c548b8ac218dc1ad547d8e2e51f296bc3dd25ad52261f78486a90f21d428852eb8e2e17447be83d525d5521603f8622a907204c145547987aa1aa62648484899b133435448998d0e180c32c83dd099a4b5c44c86a8a4270f5445f848d109a484ca3751eda8f23cda24ec689214e227c24e91ed217152069ff933aa8ff429c44f82cb0d5647b611191eca8fb16bc393942aa8f71a7439885eea8f31d3c442888b119a0d54a3bc63506bd51d621883eaa8e7110c2b054718d125192a37c6410ca60ac2a36c2e11d8151ae021803f00c9506638b83dd28324b5496b54578b5a1d3c17c9456a8d3112424554678d12180c85c546587ba5152a30d4612135518e39b911ca8c301fc03c82eaa8bf03a405d45df867a08a42ef545d80f601e41a64be795860cf452b4be1a65642b41b74bd797ce2f5c2fd8be0a8b7180c5f146c384ce197c34486c28e5f0dc432586530f321bfc2b946f18b5e1cbc11486f0a8b3227c3574f3789f23cda8b6c8a11eb245b279bc43f0ac13a7e7c38f3707723a7aa2bc72924e25062a2ac6590c064b5c44c86aaa8a718ec3248484879f0f3c1f8545184be0d32a27c43107dd4b9e38e86590c0613e41ee843f0b864b9c2b0544d8d121aaa971d2e30ba1512ea11943507d551261e783ea947f0b5c16e8a3ea8835104562544782b20472a22c2ff04624424a21c25504653cf632485728d8717fc3614ea38992121a74acea3075e0ec474a4bd38bfe2f4a702cfa11c0a143c7cb4ea39e7a0ecc7515441867a2962a1fc05300a207baa1ed3ff0ba210b4a1b543b8c42174aa1cc3eb286f4ce431085d0a86b508c04184330432174aa19c17506d950c60ba836aa5e74bcc325901290df3d341d68e948bbf1c9c34185ff0bbe21bc3a0542f8cbe0a2aa16d0b925ee4f4aa15c74d09f2232aa14d2f70e7d509e0ba9324a84b0e4458b54238bae4ce410c532585fe0e7c1b852d387264c92967d0e711753bfe30187150cb24b3c77f82d511f64b4c15550a98d2e1b4c854911ca8433bcc1438d9ca1931a3c16e90c8a83f0b7496740c3818612fa284c7190a124bdca0c45098c061422a0ec72d203a41ac40e8631223d506e392872d15f1506630193d2a82f11342b7487d8e4a1c4c41e883b11ce407493a875c8a131a2443e44578a12115c2b55415889a02e4a09c67f09194f4e39493d2a80f180c96cd2d91dfd) (ReplayFast.packedGroup 6 0x40ec7de43c385ba513215ac74711b6235446f889f21ba210435586b1078618a42d0855a823713e438b811b28ae291a08dc4f90a921c5c56f838b05f21ca419e8eb304da0b7446d88d511a6237c85390dd208650ac40f88410b920ad431983190786046c2ad43d187a21502430c43107e515061be8541154520f64308dd88d67132425f45418a82152442685b3a1e22a222a0c549109a10fc3d287170d6616cc176854115d6280c16b83750cd620f43b68347294e3cfa41ec26d071a19d438f874f139a48442fb94a7107927366658b0b287a1c9c3478f49115a0d2446d88170e7e176c16545418a921c5c1c582f90e520cf42a085b182ca059c2d845b38cfa1524359871f294e22bc4428f3702ca059c52985b189f21c5c1c582f90e523acc46a88d310ea50ac40f85170a2a16c42d983170632013450046b389f215243a78717139a2c1c13683dd16361acc28885810d1e21e45758b0b114252c490849cd8a9213e438b838b05f21ca419e8eb30a822354469816502ce21d4a15881f0a2e14542d685b10b660c644e68a018f5604ec45a46b3887e13e42d6866307ba531c31c43d187a21aca462c89f11291ace1be8a0f0a921c5c50086b3118a0df2359c7170a921a0c134946d05c20dd4269865d15fe1a74398838d11461acc24e88bd105e21e4408835705161bbc23085109403134c32e88a30d6622fc21e888d143e3acc8788a00941f1c5c32e854909a610fc359c8a325ee1aca341c6830bfe1c9c85c4a098e3e19d42eb46c3874a3d7a1e8c37d0d860f44462c4d30a92197438b88a3117e2234359843d21e22a0a451c2dd24a122062a4871725ae180c45188a10dce236c39f43d186fa1b0c3d2838507a2134c2a4865d0e2e0b7434486af28ca22fc57e888d1d651b0e26985490f4a0e1432e8717087e33ac359c74f071a09b416e86890d5e22f4462904306920d8437294b9262e16aa2a0c4f923d90df61be86b314b60df435987a50a92150459e86c321e22ca4426c4cb0b022202361c549167a13e438b8ad10e520cf4a1b87430e3e19d445788db11aa22143b48875204214442c083d516521ccc2eb85d10d4245ac2fb913f169a10342fa45418a920df435987a50cba134c2a08a0d05c21b0c5669251117e2314426836125ae16ac59c871f0cea22bc1d882ed074a43c42758f5a8d87134c32e85490e2e1ca419e94190e862ce446d88dd11be223438f8675113e0d8442093dd0d5e16941de86830afe0e249598b3a8a83134c2a4837d0d661d3421f88810afe16042a083a521e24acc5048b270b5e1b0a2a0c37d0d66152427c88a30a8227ac17087a505da283c3b6834715923cfa507c43f0e9a134c32e8549141e28c2440c8812041283e17082ed04ce1a2435788bd118a0d241b08ccb076e16aa2a0c4d30a921e945078541159e0b843b6833d068e3cfc7d08f9d0c361432359c7a507061acc50bc175245d217602280430bad1ace3d286b310ba29cc1c186750e3e291c27c85490e2e1ca419e874311aa21d428883d502ea4b0ca11485d94f21c5c42e8a1715ba2dac3018689285921767c58a4709f21d342a483830e2e1ca43a188d511a643741d1817506d60db417b87010c961f1c3cc86330afe156a359c7a507061acc38f867510ba2a8c3d283830d661c7c33a885d07a30f44518c4d30f4a19d438f8549115e4f7467b945d275e0d34040815f19cd21762a4885d294e13e438b88af1f6e221446a8f3710ea058c28892c3168921762a4843f09f21c5c32e84d319d6217419e89e907460b8434483690d5e508c45f83d5298d217638b88af0e8e217497146b38706461455184d30d660cf451846b38cba280457e82e125ae180c42688bf0d6528c6269865d0a921c5c39494190e8628c446d82e12409494634486aea30b152438b918524a22354a538fb78e2e1d0c39487271f6e2c2a928c4f921ba21d481085110b020f745c991d587464fd28c2c54909f21c5c4518ceb230a0cf452751858e2e1d0ca4c8729160a3ede1d192c499d7134c32e843f09f2236c46a88dd1eb2437443a836108de3cdc28a85ab014e058c08981f303692d161ea942291471c5c7db437da992296c45187a506fa53241c2867d168a1c7c67586e386761b8a675c54919d6134c2659282968b228ca648549168a298c44c917ba1e229728b2c3a5046133ae6758cf69f6f0f748bd92d699d7492c9c2878719cf13d47db48a3a992296c3d2837d299215241c28717068e2b246758ce719ee134c59e8ad1207213e439492728a83152438b854102c6459419e8ad1159a525c56784f911460f7443d8510a2cb152438b94370cba134c8b281f323aa236c8c2949ea3ab1d1c3a186030e522b3a8c2c43f09f2236c46a8f5910ea11bc92885149f170cf452342cd859a408267bcf8b1f124f2421a91d487a30cf4526437d8f4a19f43ac94c907a233dc8c2871f06fa296a41ac58122710df613e8a670a921c5c26993dd10ee22bc1a183b714c20df42d584f9106a224428a87e521ba045407b8f36a8730e9496253398bee48428c2ca5b0a9246145a2cb45167a2c6c2c09283a1e22ca28c2c54909a60e9487884eb250622548c2949ea50716ac2d281f3075a0ee42bf8f5b03da038c1db92831f21461627c88951122228486e92d7224e16045924cf7a9921e948c28a5b0e3e19f438b85492872)) (q (ReplayFast.packedGroup 6 0x1a5c941860d0e6e424c88e53dd80424f72971c6730da120a6414835696d71a5c9414627a5c6189c3168b6b21454946928817aa81b0db43258a0ea7bb01ac08e538984be42328e0c67b23814dde86e84f90ac218cca15534388120f4a98bc66d0c1a4c5a996c5530a7d4c8e1ce8cd8a1db17449ff90ec802f215c00b5317a98617c2987c66f0e3e3e82984c12d094d4a0e3369282a5ef10dc27651c58d0a4712466c26d21cd0d961b28d1911f218b446652f1870650ca8c3c717230d4bae0c5858d26594b8e3a488cb119a23dc4758458a5af1c9486c4d198e9a1df447c8d1911ed4b462db86191ad94ae639c94baa4f70e6c349826d24f54a8e46688850ab5120685c864909014a0e30686d0a1cf1a5421e90e6a4fb110ca555275a092064c82352738c960aba938c57726450d2e349834aa4c319cc1564459a4ea428a0bfc17f08b215ca928c64b1e2544f61bc82690cd244f2917c53d2712150a909c5772829481639a903aa3f70864a1a943aa3e706048c551ed8e76140c09b858d0a790c061809428a3c705dc82d4a31946205dc8f15041871e41028f1c64921c947760c5905aa3931ccc387480fa782203a8bdc45322f54616337879b0ee145ee2c8856ea0b7163482d4e05808a0104702516ba08652e41a451658ad6067c2b9503b8f2a40ec3cc513984ce0b5c8f950e58a06162c2b950d58e4a404a45fc681117d42e63999308a0771a643d2502d881a1cdc34f933aa0270e5466c50058d1640b27d0c6971f413f3e2d7868f045243927ded0d520413ede30692109f4318349a185d09f3b198c1ee843f0d3219bc862857f2042221c4508f5920fa17dc9784f8b911240827bec67b0af61de437c92ca9eeb161c89c4d19919a43748fd4cf78d36137c3694ceba5be5032673c3831e451ed632f87b4927324e44694cd98d262072665c73922392dae96888e4969b1be417b877906e60d5a5a2d0d3218d178e85a85e28c6b18d493e4b3b9f7e3ecc2878e08967319a41bd91a8886710cc9b04b278dee150a585c53d0a7614142074b079dae3ea41dd8f7e95fb06dc56fd38f03d12b460d58d18959f164c257407d80fa4a8a564c5990f29298e33d857b07061dda454c181115128c62c590ae942f1cd41d291208e5f164c1d1818b0e5d283e39985992225280e2c98a0182ee4dda4e6c67109be51a246fc3d5115d22fe1bd91dc915f1c5c9308eb28dc7137c361c4490911174e26f8449236d12be1d29012893b464475943a1874a1664809435f867a0e2c1af8eb286fb079c3c781e886bf237c42083be825703d409d812a856b478c8e48eb282371e9408d867b0af60ad41be871f09de0e0c1af85490e2e2a8c27c85b3074a160441a88851e1221dc457888f0a2245cc2d383d509920ec41dd85d7090e4ae47af435f9546294c1af8a6686fb0df41d08aa3155a27e43a685ad0cca16cc221883520a2221a1d0c54906fa19ec2bd8385095e1de437c8a67074a40ec1c68fce86fb15ec2a494a70e2e2a8c5298aad1d660df446a85f70bf6437455a883524222a2215ac7a50cf615ec15a871f27a213bc1c183a1093a0dcc2a486c30e2e1a0c2e9833b04d20b8422d86e3125e24cc1c6949306ae20b617b91648dc70f441d290f1258a2a1a361c9f307a243c44f7449d893a0e822e9c2e105da174a24eca6107a245ea1d0c3a1093a2934a3689f2893b15241a3871709f20f441af8a4913d21a8432f82e10d06166c52892b30e620e24176849d1e7e336443c86e30bee4baa1d0c549068e1c5c4f58ac914c20b8434183d114ca3cfc7d08a5d0c36129c90842b5856a0e8454f83d121e22a121e8c4cf0b024c3c41a43a18f4a0ad41e883a08a830dd44f943d18c0615243d2857b06fa0f441c285408d5310ec354454185da0e3416e86c287a3152433d857b0ef21be41d2854120760ea47e743a187420f422e9cf750f0e3cfa1e8ca630706285a1d0c5490e2e180c2bd83a1070a0bb416e85d2874315ec301837d07a20bb41d082e10ba73dd42e98f7c874327ac1d082dd1ebe0ea47a743d18cf615ec05c83d0895f0e8425743d18cb2180c16e86890786484ca2a437d87a24e143c3941120090ad63d2857b068e0df42a482b5149a15ec54f833d0c060f4215ac717068e152427c82b5149e16b430186590dc715243a78717071a09b416e8689078622fc45e88bb111a43741a488150e7e20d421d92530e4e292405e8a510b321a84358c40d098d0f463588fa0856b0cf467d82b486fb1c5c2a483d1149a3acc46d889f153e180c1be43d18f4a19ec1a3857b0dc61de41c1873307a22912371c7a50af61bcc1a383d1148a293c3018659078622f486e8835262629221e8c5490e2e0cf47598fa111aa437441a83d10c061ac67d385d3894e10e4a4243d194c64c4c542437d8cb20f0a08dc3d1023629e21afc54909f21c5c1c582f9067a0ad44578635105a16c41af42b58e9e0be439492711d65046e1be8a730a921e9408d871f0cea0ad439a86b111aa174c37146b1a1ba20d435846e38e2e1b8c3a345d38bee17fc2e893ff14ee1a742f642b58f4a046c33a871f148e51b415a85d313d90ad627c85490e2e0e2c19e82dd0d120ad22e9c5f70bfe17442e993ff042e4f9c53b47658cbe503a08dc11b14ea1d3c2d686030cb209b434483c3117a0d2422186b1a1e229ba2a0c6f90eca) (q (ReplayFast.packedGroup 6 0x2b3e56785931e7953760bb8f3ca9b70ddc3af54d98cb6042aa6bd2110d8e47f2a6ad211260e4c2499146c18d82195289bc4090a8521f689b87e0877f0cf443e83bea9a70e3c1bb881d29a31eec9064bb58d22161c3be4bad97562ed42fd8bae935b26b45d654cf8bfe17e45ed51bd8e36152439291bca99b1a8425e51778cce1b9c36d9177224d487e415921f0f022224373945ca997224444790dd203a517437387809eaf3d5c451529f886e4a7aa63c17724a948161d29204a7c70e949f154c38e4a1df2938c58d24e146ae2c191aa9f7b160c7de475b8b06206c3ad88f6a9770574042842b296310d425f54ad840a4272436c23d10d952ae218804500a2038c3c154a783fa4ee2a42cf791c02143c7b44ec39d863b442878df0a8ef22bc54e53df87663e523e2c14701ee1f12457d415115e4f7c1c18a6ca8d313e428853df915e50545638a6d06fe1c5c4ff91b511d62234a4c48af915e2b1ca0a8a6d0eae25644aa830b068e0cf4a4c879f11aa3e3c68290dd11ce0dec8f3810b13fe29fc32d82730f662b048b48aa9106a2a3a457d41528d229b44aa8959103e2aa427c8549293222bc46d83d507ba1da4559906f22fe17dc9ef913f157551a6a0a8a6d14fe25544ac881f0cf6298c2bd8aa90f4613e4a4c8549115e23541ea90dd106a2a3c454c44909be1212453c8a7227d207e40f857911511eb63d687ff02d143ae26f869b21d5515e20e842122b9225644a85a4a8ab409c9d4541f868e3e52a0acced281705fc54e53cd887e22b22f7c6ad11ea17ba968c5b525a13df61c28f7ca0fb0e54a0f4ac98e662b22371c6710dc5238638e907c914b1e6c452481f8af20e0c0c0836f0df2207c4705377a0f2021402884bea61f01348c048698cc621a296ac737261d494621a84ec8f2f1e543cb86f30c761dca8c8c67d2799461e26f84bca24713242454dd9840a08e25e2c5ff0bf62ab25c8c88f22e515be2b791c290bb19d442e486987ba21a2518d46b0eaa15dc92848cb91da3d6443448998bf6461c96a90948adf17ec2b7483d887a20f2434c4cb1bb1207e32087788d6b448c89a45b186be22122c7c08d251515be8c8909486bf19d438f85490e2e21dc44682b590d24252137c13b08ad05fe19e838b05f21ca4a4c88d3103e0c6408f835f04de1ccc2c585030a8614f4215855300f205742c5850302fe1504063817703d109be13783770b622a9c15a835f0ad71e6c461435f99da09bc1bb835f158d15060bb904688af03d435a435fa0ba16c46768aa8856b0ad41af84570f4a1524a4c85b104de23741b08a3106ee1e945c88bc5099e021c2bf85a4890309b41ab445786be33b41378377158d0d7e15a8ced0b621524a4c826f11ba0dcc1ba836106be115c24094150af241bc3bb867d13de27e44f6889913e9120655180870afe16942678a8288af33b42d8826f0a8215e4137837319da0cf41c582b50b6252642a0837506be0be439488d3103e0c5c1118319023e162c27784570a061ccc240853d0a861e34215840f0aa652142f7454186e60dd408d835f8f462aa42bc87770cfa27fa15ac2b50f4a45d41378377056a33b456342b587160cf4676872905f20c2ca4c88d50b6209bc1b98541056a15e48ba8aa8856b0c2c17c8729067a0e2ca4c88d50b6209bc1b985410af2046c3d1426f8b620be4394838b067a5264469881f0632235482185490e2e0d7c15a8357027a09bc94545418ad641242a0456ba0861c5c3a787a30236114c2c7856b0ade13dc0b19477119516c6a4c88d50a920cf438b872905f216c49bb45418eee19f41a385411f1d4c8e39b9454974b160c5d24ced8e5233b4991512fa17e428a676c8f9111a526447b9043225e27c4a34867d11ee4374a2b8ced0e221b7c38b91c10ef229c42bc945d152133b6185834711ee0e643bd872905f20d44a55833d19da52b4a55855528d223eca53857b1526502ca3e8a70a94f23e4411839905f21ca419e8317044651a433e888d28ae529aa56c8f9111a4f4c2fb882307320be4394833d062e51a433e94570ef61c7c83793d10ba24ffc3d194990bee088c2f68229152952aea5588f9111a526454854ab91f2208c1cc82f90e520cf418b8223111a51a433e94570af213bca53c7770ef21bcc9e985f70ef61e8c88e9499067a2a4c8c68a94a93f17dca3143ed879a0fb2676d42b074e33b2a34c30b0ef60d441d383990ef61e7ca3450338e2e40caa4cc5490e2e3acaa34c30b28d1525e34d84c0a9271bac893548789a619743574b7f899e2dfa982c4cb26094c0e36984850bee4c0a8d8d1b10b49116646a88d311ce407422c52038d36480a900c5832401520633394aca8fb16b4331874f0d2609b445653078b2e4c1a1b2c2f90e9e0d92a39d01d16890d962c184f906c9467638a919ca8e3134c5374b458b0a1ee23c2c7850b0e2d1298bc697262d51a61a3833d1f29519619e8318a8bb160c8935459a8c62a82a2bc37305f21ca493d503f8b0a40faa2ac40d0a851e1634885870f0951360ac81b699d70be41cc8ceaa87f190432486d08be30404a2345ed8d2e17c2203c6110e6e1a5c20385eca87b4adc15743378d260cdaa1dc3f509451ace1fa86b30d5d50de0b8813303d550a60998110a83302d4227848aa82b19ec2ba8776a82309cc175540fa5be46a2313c4f90c4d20a61368828a507) (ReplayFast.packedGroup 6 0xb5c08c85b5148628dc517871511c228742bd8d5eaabf54dca928bd32abe1b243668ac50b6a2acc38a864d0c7a1bd454e88e10a9229fc6ab91c127e24442aafd5250c7a1bd43b8857b2abd558e21c9556aac31c74470555f8b7216d41f88d35153a5576aae83dd14fd55762da8ab2aab7191431e86d10daa4d34aacc2632985555e1309276aa4316d42dd9520aaab0ee468455538b76087aaa8cc7f0502320aa97c8e7227554963cf952526fe54baaa7c37714d94d965fe8d0908ca3432625d3651895552e5fa8c7f050631ea633cc6718d20eec630552faa5e552c3cf934caa9b10e493b554b826e4a02a97c5b70b7654bc9a5952f25021bf438581c90661552612b8232aa8f0dc41c3552f8f3e2f4c37e870b2a92551ca9755498dfa1c2c19895478c8a16d431e85b70daa1b4421b82570c3d551666d8ca90506301aaa1ccc9193e0a0c5fd5541848e092c64e553faa5e0cc2679ccb30bb633caa41c37b290554f613e82eaaa7716dc2dd934aaa7310bc9b055378b6a16dca5755359d0a0dba940c5b70b764d2c940537ba6f631eaa99c1a1031a457aa98d39f190554be0e48334a983193c31e82ad05ce430a897c64d0c7a53025eec5bb0b722f722e1d12f0b852f4e3d18bd2aa5b30dc2878cd2aa5718f437a81a703521de2a94c07700de1bf4384870b0e061bd40d2819322cd2f4e2da85b70c322b045e98d6caa4f06a424250db995e338c1418c0a97cb1bf4384870b0e061bd40e481c322cd2f4e2db8bd297bb4cfc86d4bd397a6180c2fc8be497a716d42db8bd317b954962da85b7295e35b2894d129190632041da8c7eaa4716d42dd82992a43096410d5383a706357a441cc95110631faa8fcd172a3b34141db8c96aa3732a42e08d2eaa3319342da863d0b7210bca2ac48b07e140de6448c0118de034c0a19454820f041c81b55178d3e10349635513a7b6537621a84f2a98710dc93b54af958a2acc2fd8abaa88b190c32586d0933f418c4cf53c381da217a42cc43510b149e693c88eaa64b19a49e153239dae3ff42d0900ca6333b5c80385a31ff947767bf8fd507663b5a884c2dd1efd418e0399109073e418c12a834ea28f1c942c187170a92434c98c499fa2120e7c83182550e760bfc8a3813702ea4e149258371133e4eb413c80c703cd41661bb8760a0ab0c0482a50258de61bdca8a4ff19bbe12847f54f3d9ffe3fc424c8de497d31a8422484c6973b1a6c02b8051089241624f0c7272049277e34894c293431a7439894a889531a6c32084a90d9d12f621584350979267e09b8597073e4c9498e8279288a458c991476f84ce19a41ca86930e9610fc45c88ed11ca22b480e86e519b11826133860887033cf4a6e951307021dbc5f448998e4e22623b7c9e113be207a1c0d51b0e9615fc2c2910b0ca652bc21d818b26024774281899f173a26845ac951717c21dbc97583810e6e0e245128ab50cd64782a8ac05300ae150aa89cf3d158253740c5857f2a2a4cc499790472a255456a6e839f0316546447b88e7031615fc2c2951b1342267c5f083732a29546e0c59046aa3316148839517a08e2baaa8ac18b0b0a48348238b86aa2716144cf54dd9e7a2d3c2c2854116513cf679e83a314cd42b60bb90228edf2f84856876f0ae53cf62bf85030e665372397c18b0e5e1c043868f3caa230ee41d98fae9097015c425550f911223f4829550d8f464642a85c38f241d1e562cc83a305a31ccc3ca42c985a218c416455078d1e541a27dc69309f552fe37590c6a47319f41c0827324721de285ac33103aa0cd2468d0f9216a23422b9c755297e15ca22ac455018a131aa60c0b50919438e3a7875d11da2394a6094e8916f16b433090e322751bb637586dd0dca1bb445b52778b6e16d430f44fb89f6542c3709276aa17207436d84faaa13196c3ae488b911223f4445835529dd541e1cb9135045244ac165550584ba086a98ec30504ee0dc28f0c26705ae3f3a355c76b23c21aaa81ec44326390b1e163903caa070264019550186ea0d5aa07c6a50f454e6e37786e70dbe0ddc1c792df281e4e6c3ae536f89c24dba41ec5ad1079461e224918680130024108486d809a21b2995c69907413cf679e8798899b16b446688bb09990d9e1b3932a899b1a1c266533b8d2e4cea466c74f119915be393856e91c3238445088db0a924254373917ca9ff080413d5111890a06cc24446058d1218140249110a9fb3da42e08ee8a9f72d540bf8b16919317ec46454f991f2223484a54f795d233b459154f586ee0e3c8d454f38b0a2c8a266c603099946b634d84bc95df2cb46768aeea1a73c248d64bb5906a434c5da52d7881212f28cec72525ae493c8ce54f1872615a2a6ac59729a953be1c79080a9db1eec40d54eb8cc2042a840c81b0f0218c484054e984da49f2a73d1c311d621dc4768f5909f20f748e9915d0b3a144241ec3dd0cc620f2513c77b0f3d20364068809144d20f6265883ca1c319641ee843f2042134c87043658e5a0d92a72c6851035538e27c9314a22309b41bb82dd2276444416751eb9eae45e2302c2dd0d121d2432c85ad06ee0e34136913b11da239447890a7113e22b483588410d46494c45183c306b60ef41e0824301a212543029267029247aaa70c4f929c141a62cd9068a9c3160498a54dda9ba1e62a6fc35d11ca483245fc8bf2369)))) (q (q (ReplayFast.packedGroup 6 0x16ec2dc803f2a0534d66948c1d274a334c2da9097057632e2694c4b90fce0424678940503a631ba677c0d101b630740e38c8889730bd4695880709720374a9a8cd32a7632e225cc2f51a56330c0848cf1028a00e46b3804d197212e404190c2897300e417a8d2b1986042467881451ace012460e804f1a5216dc2dc840f0a5212e4696859d1a61330e210841528ee34b217ac10919e2330c6448cef05ea31bc07b810919e2051408a87e7100e4e9465185b70b7634d4366934b05da54cc65c4cc3821233c42db85bb1d0a330c9a58cb89d0b3abc65182f518de03dc0848cf1028a04543f387d119a63a14600828308f53a16669810919e2069c7424eaf85ea31bc07b810919e2051408a87e70fa216d42dd93a5043e334c13e847b18020a84742c3b51a1111ee04580d501550bd617a923f19110bd60848cf1028a0bd406980cd1802307401f8051020e115c62a42f5821233c40a280390b6e16ec1db83bb1a6a342466986cd2a46066c9a58ca3180232e40fe82ed04fa4a54436410982120bd4644847b1a5e334c0cf95549a3755746844c33811202aa40bc2ad070d0bd691f847a821311ec61987e30212300401f8099031e32240a1811501e603d4850805318a904260848c330f9a205c68d8c1d01120bd40554d1b902e11ec61987e300a2027c68d8c8902863abc08a827d01e64494850481788f6034c0658c890382307217ac27d05e911ee61987cd18de11ec6008e85102e334a742c0d51d0a4e9a40bc8171912346e0ad909a902f31bc23d8c01021230cc3e693a904fa3a1466982f584be03c417a86cd1a6911ee63788171a36334c81b80f708f630ca81bc15b021203ac01f8c331006051c09d8d2d18aa10d429889c11972096c65181a71a120a049264d1b821200fc07b8c330fc6097c08a8147027634b462a84351381205e63780f718661f8c92b8c888213044c384870b0b7616e4a978cb90212334c9e18c890766346c15d8c1d00a2517c81b803f012e205c0195037a8be4f0ca978cb90212334c11f804d2a5a00e46008e85206d517e0848cd32a5e32e49e18c890766346c15d81d918394f0e0848cd31866200ca978cb92a6a1f349e18c01035234ba9e1ce85274e31bc91fc1931a5d3a162da85bb04fa0a0c91f8ca2821330cc401952f197254d43e68109183a4f0c60080891d0a3224055827d2a4254dc6514e85821230749e18c01011230cc401952f197254d4026952d1a561f3401c81431d0a328c00a823d0f861f6c26580c0a78716ec2da9247194654bc65c8c3310061f8c926827d28be026463780f7022a050c9e18c88a8bf193431e945f090a06740d48c6f19124e0607b9256821330cc3f18051269e4e0464481432a7e00fc04b8109214154fe01c952f197230cc401934f194608f4a96804d27023004a9f8d092aa609f481b955d833e34baaa9c0e310bd4e0661988032a5e32e46519381180254dea9b8d092a7f0a1c9265537835634ba9c0d533270154d669585b50b76037406880d701b6334c60e8c011912491c9c08ca32a6709f4926552f84aa430aa96c4112a5d30ce3f78c332a5a4d02a97c5b50b6e54ba619cc33068d54be9ea893c986732e461983212a5e346c37e86450f320e5415b442d885a10e429c552f8642346c16281e1183930ce18587ef186554b6192830b186730cc62a5527809a090c3df4cc399860c4c1878c550392346a661c33b0446549c6618c55025630f40d28d2e998707240e38d1b19863072a93c6fd0e1654fa632c05301fe071c63254778a5234a29cac4112aae24f29c0c64d0c7a549c148525782860452742d52104fa02aa68fd341116e33c4677c3bb19a533a60b990a0998716dc2dd82c5047232e265bccef272a33a2632c0412a6530de12b94c28ee317ec9c042b78ee20e4415b4bed98720eec61b49dd8b6a554a15bc2b70ee1276e68f8c848ee31dc452c48b78b6e16ec1298234820301042dd85b9013e0404019481783be04422acd47715890afe2db85bb04ae08d215bc5b70b761dc411c82b7074e0afc65b42b78ab21c2c32788b706de0dcc15b82d50b6e16d41c1918b13fe2aec5598ac704ce1a3c165952f102d22de2db85bb0ee208e492b88b7196632dc1b181c3196a0edc63e48b78ee216dc4ee822913b63a1215bc2b70ab316dc15fc22915750ade2db85bb0ee208e465b8cb12a5a0dcc1b185b70b761dc411c8c6517da495c65986fd0e121c2c2da86f5067a0eec16b8c7d039a074460a8cc30ae60adc15f8a4302322acc5638aa90ab222daa96d25719660ed465a54fba9f62ef2a92d5251a6d4e769ce8c8a908f211c21284231a85211e4238d56a6bb16d42dc935caa4b352c2ed8cbca73b31f42ed8c94a6f7116c1f84d419a8235b29a0c5b70b764d029b1cc01180a143c5f74d41998e176c6a052578ee20d1a66bcb3715f650545dd49dd92e608a44ee4bd3a6c630c251bcd6d1a6a17046574a2fa6f6325250ed52d19ad2386327870b2a691dc6a928bd30c7a1bd4aaf88e10ee61dc40d5955a91c3557ca9b8a1d11c226f621c84a700fe49da470d5372abe28745e986c72a4a26f42bd85b524ae2acc5628a9d11c229fa4ded525023216d42dd95050b7250249ce955f0c9a18f437a8779090a4dfc9a88191034632a466d8d451a5e31dc6a98c45048a037420d955d137a1f1250eccdf2a4a) (ReplayFast.packedGroup 6 0x34008890f26ba211c6388c57190e052c2da85b9020200e43df87cd07e20044487935d18e202942d1814b008a1bf4384845b0906300c61e8015184201440834101814a168c0068011121e4d744238c7118ae052c19d85b50b724e5c1f8810118b6300c22d80e781ce1efa62dc03b006e316a62bcc0119de315a643c0a50022243c9ae93929883004448785b50b724e5a4d7c0f7279d0036008890f001a02949ae85b50b720fc42419310820331040cc8c72801b02940808011121e4d7442385b5272626bc9c58c8719f200346168d38801b093c05280d3006e004402792af0f9e00dc3df87e30b6a16e41f8845b015a003408a4c87814a0044487935d2726034c01b86fd0202011438485a319ea093c61e8c711a6e4abc3e78d1f26c230840378107820e14fa638cc87002130f60528011121e4d740698d331a52022c01b85b50b724abc3e78ca2935f0294069803702020044487935d0b6a16e41f88c2d08b60664699808b015a1f3c4d792af1a72168c69b49af987a093c4d74c5b97ee4d3c5fd4c3d849e092467a934f19491f8602987e0921f0044a9c890e986b052c09e8c5a9803013c0268cba964b32e4008490fa6d20292080c14b01ff052467c40a5802203fc052810126c2243c0d0951894471b343d2490f808a4d845ca951891071db43d2410181fe004405281930352069408042118b6e30d451187710c062ad2080c051008a193c2dd85b9164a00cc0e381cf229e30f2052c0ff04220044022864d0c9e30940c981a926c2029403795290266428207fc211002216d42dc8c11281254e464a8c0118f6092401d8c8d0846220c9f88c8f01fe31fc06e8101256a243a080c10118c21f3c64885b50b724e5c1f88bf508b6022c9dd40ff991a16d42dc80ff01ae2fd49cb8c9081ff300463d953b18fa220c9f88c8f020232546468423049200ec02880450b7616e46388bf5012e00cc07980ff189e0504987830b062632040ab945098e331f40268c61192a32342118c7b049200ec2da85b9011631c43df87cd194705841f84c71a7e2323c0a0890fa13e313a441cc95191a108c6188ca317ea035c441890f028a051c64094ab191d243e6008c7b2a7631f40268c95049200ec02285b50b721efc3e6890f18c24dec9fb490faa7631f402885bb0b72027c0838033189e03cc987831503b23212441cc8d19462fd406b8c31192a108c6008c7b049200ec02880450c8a193c31e88830da6552c156890f18e2041c627813b0b6a16e49bd901e98e3243c5fa8c3118c24e9c3e787c3028e31c2651c0510b7216ec022809700661c243858133191717e40884c71a7e2323a600cc95269e32041279539191a108c2da85bb0b724fc4647814d0e7a3004923952117ea09f41f88c2d01ae116c645804f203d3006322863d11061b4c55e4b9b84c642325cac5bb0b72014404b80330e121c2c0e381c102212c9602887090e1617e40e38110944716dc9d08c3494431bf438481cf0f53071c2a143798c8a16d431e85b70c32555c36a421180220de43d4801126c210bc2db84912132084460085b90b6a01bc1f880bd0022330c02286fd0e121c2c38186f50bf2072c8b38111016a42823d4c5b70922426464584991a110de600885b519a60de46168c8a86f30044a9c83788bf305c46744379802216d42dc94091a5202f4322864d0c9e1c2c2da85b7190e130469f8ca31972116c0c780b9034e54ac6388d0b06de1ea42fc8b9b14ca0de451147a9972a28841bc8b248bf3108c06885f90f52136a651cca3197134a62da8c2d1a6d334e0088cd31a51330e0d081a5198534a621995390c9a0fd432280bd0982352c2da85b7150e2a142fd8a8a9a3f16d42dc83f11a8a116c2418015180533c62da85b719e1346e20b92969a1354e46464cf18d96432a677c3252681334e008841519a6324421984c901a216d42dc936107e2116c2418bf5011202b43ea887109b61a9403e888299a7004432683f50c8a02f426484c10b6a16e466983f1194702f466193f126c254a422d81cb1b72328a669c64d0c9e1c2c0c781a92a56069c1b78d11197246dc52e8a8d06f227ba661c64d0b6a18f42dc9454997316d42dc83f099473014601859d1811321e2da8c2c987b1bf438485b72132150a600cd49093234f22e1c7190cc2170a108c49b094234da084cc87015500460088c3d008208446008c89021203fc6978199035e07848af4c898dfa1c24637c05300ae14fa62ac0fb02453076036806f24ed30061088525021124f62ca879e821331546978011187a06640d28c6f02123222402c05123ed042609e80fb002230f40d881af1a12300408493a90f9e1fc4402812106160edc68f8cf119724d3c9268ca28fdb1b3495547e181fe428225cc1e10a7d0afe3638618842334bc15f8011187a0bd46988011187a34b42cf82108203014408042f582b2143215fcd2b1a62004461e85a104230694644410984fa0a1c1428ca32a42334a008c011021233c4125824719a64e94651401185ea34ac0848cf1028a004462a80f5022a1f9c108880701ba54d46698cb9250222da108c0f500960424678814500721f843f387ed1ace24f4090830b06260afc65c401185ea34ac0848cf1028a00e40298cc309721f9c6778d29183a01243df88031a6a328ca02811518de03cc00882111d0a30041438d1a9d0b)) (q (ReplayFast.packedGroup 6 0xdd448a834f0512339c60742898e2a010c6158edf0b821d02048c3950d260cc44a38725202623ec85386090b5a199481780910cde099c16b82cb11fe2104409827d224a010401f804518320f04145828903e603343e98f4708c224742bd81bc8fa7010c022807500ee24347b494fd08c23e14056880d0fa5243621d803f008a1db4246891d08c23102198c90b121a2534337833112fe241a198c907121624344a6866f2756192ca3582d5007e010ca37839b10ba1a4c0228937128e1c9480988fb214e494c05e83310d9a122448e947d087e10f449889210b12130a198c90d28d60b541cd8693121625344a38725202623ec85386a3044633b44888073007e426c33780410ee61bcc37c8335066242d40e481b4921b24344adc90b129924361c2890692172434831890a921b321c4d589650cb6256c4b38c7d1219259e64389650d0a011448a89290736484c3ad893092b7321c4d5913d1229242e48589650cb6259c645895a92cf321c4d58cb89217321c4d589650d4a328c4b38cb9121526ae388871b0e3231644d5496792ca0b641338c870cb61a1401f804519720e548da837b199e2ce487d88ed09921c8c4b3848f28fd32e64b2839d2389328e038803f008601d433f827305e60ab2645c37709f70e6c27d4c87923a259432d84d312521c6c8f54c7d99c2450262bc7250e8525fe9d58273122913ee13684fa92cb2594494496d8e26251a4b2cc570e3625fc1ca896d0e4a336447c88f7111a239c8e1896492ff418c1ca8c7d12fe1a4c136837729bd31f663e8377122931f6392839529a2336263ac67321a1315e62b871b220e23dc473919b0d260e743968b39120e2474022921298af315c48a893107261cb438d862705ee1a4c59c92cb120d315e38d8c5698e343643dd90ce98b713e43c24c598086011433b85d698af1cb41bb8cea906720cc40d4c41807e010c0228ee51b123d9c143876d1e8d30f62c1888b28b9175633685d492cb010c022896512d619b42ea85f7181e1d02615c03f008601147758d9305063ce2614c9370c062502613c04b2301307e81f904d13bd30661c9833d077927262ff89c897e32fc42464c158cb61d82609c947181f0cf44884c059d023b525f8c44909e52c960398041008a01dc7038f990a1e154c7d14b058e4e17fc84a4a218e3a45f242ec71f10b925a602a80530e1a1bfc19c43ed884e0fb2455d4011cfe5012064c57f010d00660fb80190192313c0d48c5c900b336c0678c2488af33b452f4433895a243a064c01903ee03240d081af1921032600c81f70192063c0ce8c90819322ac00c803f03ee016c064800d07aa1c2438585b50b76044440284571862304407a80d1019e323463f8435248e211c2198c7b145e31f408a8e7f2765115e00c805b0352115c62248ab8032288445581a9184a006451088ab035203444b48d44915707dc60880d11155288600c803f0e121c2c0288c8b100922ae4b48c8c900b00fc2dd85b91009006600c88ab12d31bf43848c050a7d22ae00c8bf10196035c0fb8c8d18421bf438481cf0a7900665f880d50196035c0fb86fd0e1622ac6468c2119aa0574a9d801904be073419c834c80332fc406b88ab0032035466a953b197a316467a831301ae07dc64680cb1842016c37e81cd0382049468e93f318e61fbc15b80fb01161fec1c78168803322ac5f880d701aa33540658c212a7607dc64680c90dfa1c2c00c8083087210aca928969039a0ce48a6496997e2035c06a8cd52a7632f462c800d07aa193431e84890b6a16dc67a928106262c1457083dd15e90066a9d8cbd00a2057462c800d0b6a16dc2dc840f00321e0c0428cf5250209641308313194a352ca9285c11609006600c80c691572fc406a80cb187a22ac60b8b250dfa1c240e7854291572fc406580c9187a25a45928847185210d402b85b70b72103c2908c27181e22ac9408c19116e30541898a210dfa1c2438587030dea17e48b381a51849288600685b50086315c4b248ab82ba032400686450b6a097c3c1804324ea304c2e088ab068a160c1d082b692d325a4510953b108e310460f4a2192d2211c94088b71442307e6148c1f0bb630524b4c847086a54ec6158a21250200342da85b7181e30a460a8c19062625a458289670b823d8c12c8c129857097c17986cd188230aa62bc5c11825310612f8bd523b530f621a8bf101aa032c0fb80c9182231fc61e84b309e61b3464b4c3d964a1bf43848542980b10a49ba4bf1980a2fc45f7805b08ad30160fb8bf5034a301a194c329119d10ce02a88b70f064a0202fc05b00be10ca592c4b1121f16dc2dc86d8908f10dc678443382461fcc42983f887e306bc0884101849a093c124810119910afe2da85b7057d07d62da85bb0476091410e8ca8813b034c04e922d27ed029620a8d66802310646b3400d80224fc400884330b6e16ec006823b014a355c1218233197d041e2da85bb271a491c64d40a5801a321c1218011121e4d7405281070b4632f2083c00d0476430a080d34f1939003600885b5185a003419d8c4118b6040460280a50022243c9ae8d4301b6211c62b8b2508b64d840838c7503ea4fda083c011121e4d74423810118823014006833b18b6315c592845b014a350c06d85b50b76020c0cc8c2f0f7e1f34058827d0436329c143819f273d040605281f7014a) (q (ReplayFast.packedGroup 6 0x3ce676e858323453c8676e85831f153bae2c18edd0f02206c44492229dcb10a425891de86b31bbc1ac4edd8b0623f49074eb7870615f2407c2690d0a0b84407942e9d5f0fb49df88610a7139fe1c6837721c52e662bf8e7f17321a742574b998afe39fc2c090f10aaa12bc9f186991732046c5c243c3871a0ddc1e142b58a920ad273fce7f1d5d094612894a09d5f160c55d4e7f9cfe160c742c581151d3a061bb835b06aa01d447886df0ebd04269f58089021139fe2bf84549c0b415c9f54ccb813602ea116c22d0c26332a0b9c275016605cc8a74dd584c2094c88e469f886e13d222ac7390d3e52a4a8b840d045e04dc22a8ceb0a850f0e376826d0e92196c34482dd0ec223b447288f1214e227c456906b1082172416588a307860d6c1e083bd01a2125412194949b831d349e64d9388960f4a2e3c03b007a19842e34d8f9e023bd42ed8edc9a931c6c6a491a5219d36261bb838f103a23dc82188e70ebe1b8480c4d3d8cc234f489d478587261e126abd091288d01de01e80390a9201da6a4c4f90a2d34f685f8d3c88e300dc01e866708e134f601d803d0b8f1c642e34d3786ee296a69ac0fb02d134c6189812a88f7035411f902708f517e692688070fce002a00ec01d0bf11f8600e87e090b3007442c4be5803a2f92470c01d11c12f7600e8bdc972b00745ca4d2f803a4eb2425c01d109534b600e90549a5700748e84367803a0d9a694c01d2975207e00e881e9a3f00749bb4d1d803a480a68dc01d265d2f8600e8be0860300741804d0b803a4baa4e0c01d1381342600e93d88f0700743c1417b803a05ea3d9c01d0f6533d600e933e99e300748364185803a0612098c01d026133be00e906099d700748b14ce9803a459a670c01d22bd335600e8f6291830074460440b803a102a285c01d0a15334e00e90fe999f007486b4cc3803a428265fc01d202914c600e8530997b007483c4033803a00ca042c01d010932ee6cd82831de11c1e3a991c8860b00743838307060a09cc9014cb982ea0e8ca064ca3a9da54220ffc1ff05360862645c13f024118161c68604990f1c74a734b7d8e3a2df2052c04f014931f60278d1a90db00ec4364c758b06532a62cc583243d31063949464987f1d34a744c2b8e36538a614c71b29c13066224936e92f71c544bd400b8276002a609c41327c9303e1bd932485131e6c144472f87461cba181c505268504d61818134974f19c49814b7d8f363e72518c6771461189e38d862681fb1d3407e4b39a6c241fa592c749290127563a6927c939319b47d049b38cbe4bd241fceb7107d26ae39292d892ff0e44864497b8e4a501a4b6c393283925ae01e93d6807f2df4006400f803a10e41308f62801703d408a400788ca002c3e780ad000e003c01f40a581b602924b3c4650a31259609d80f5122a30fa4adcead07623e3a4aac737295125361c184ee928f01ac02b805300de1bcc37b932c928318ec32084c09277052c0a48742915707f445549378b0205aa498c61320e524a6142847a9243007494f40e7806e039a48ac7dd10a6030400783f8922317042878a92921b0f1c20983e2921700dc06587b0920f0564866490181a6036c6d2485d8e7604dc29f47ed865e482c19947d38e261c6c5d345d58e2643ca2b0c4350fd9146606993f68a270af415d8f208a13372c6e082b91ba90cc61988ebb075e3a9a198c3bb27bd087620e83de812300ec91940778a321b7c289407590620d5444488f10ac201ce314876080e319f4022c065055e080410e4043803a014c85940418056113ca0c9357091900fe01e84650836466201ac19f1efd007600e80350122010c0228955129a250432d868905ba00fc87889110722251c4b68c130e52142496e92f9126e241c2fb949c807f00744a08035129a196c49084cf114622f447394d9125100764a38035129a1c4c01f891506ee24a43af8035129a1c4c00e88eb111a00fc48a838d06ee239483584810dd2422a01fc035129a1c4c00e809112aa1a6402088eb111a00fa020c035129a46d463a8906807f4f4c1d08910803b251c2fb803f126e02444aa85fb003a24ea01fc043008a175200ec7310d32007403a911d0742427201ac07100ea2434179866f06621f4c452912512161dcc37990c503ca01cc03b8553069e09f442e8041007e00d40228937128e24044948549164a3f947098da71bc20d041a183db01964e62486c90d05ae242c198803f008624767aa8d91050e3ba2486c331007e010c032890692170cc43e98071007e010c03a879b05e601944838947066201d43e9807710ba1e6c311807105e60b5c614803f00863b9c6c782871ea521a61d28ac8866301cc3e9801d00ea21a41198331069e0e9409b832e90d30cc4a1c87d2899b196426643318fa6217400e807500ee4274198873128f6188c2cc90c486630e0c03a83730fa6217403b861f066219bc3cd86990da20b5448a8c1312220e2c8819134901b09b4a834331870601d4039834f101a21a4609833090d325ec55e896b02fe26ca198c07710ba01d430f89471f5a0cc44e4480d80ea01cc1a780770eda154c6098e0512511f4e048895488c321a485b88348663180c2fd89d4851319bc34c86d0812302444a3907d12b6217449b40919282242c4a6885d126e251c392901311f22234198827d224a0b5c03980750122) (ReplayFast.packedGroup 6 0x468c43047478e8e311a729ce531cb21a9c72a4ff181de4f22667cd9107763662623cc4716ed082e24686530416333a79ec0ef29b9360e6c18ff11e79477e06880dd1b99476e06a80d71ee546968d28f26a3b3196c46b9508a3a3050c09e8de8a393050c0a48e06a25744ac92951c7886a121a861d0c30ca946d606680d31ae146961898e42a347121c33d91950916112c1f740b7816e3b548ccc67f052e19526e4cdc91f09460637a870b0e1233a28bece511c621a9c7234dc99e1a176c7b540cf9b92033a6efcf731e5a0aec6ef5177862a0c4c7ca4ff38afa3d7a7b7c3b71f5135466a88ff287d70fac7b74dad9b2236b43538da4a29f1c0408851339c0238643538e1085470a8c8d34f5f9ffa3dfc353900e9e0f53f47c245c985ba1722289d22d251d142628985091e0e3d7a83bd0771d35449635287a49e57114c224857c9bbb112433d848a841307a402880c51daa1c3c104865487d73cac15d8ddc817737fc1f58e2e8133026405d5103a7e23e4a83ac5670af917d67c981af1e15081e2fa93e7040e41d27c9c63d0c9a12127c8c3af1d193e1e31e864d0919060e1b4818322493c1e1628f069dab1c2c3848ed49e8309c465f4d3186ee297a1f5cf3f1a623c1a018d2b30d3a1cc49ff83eb0bea00c49e24f1fa96a20fc1d98f929dbf035c80f4d7f853e44ca125cd7f04963b7c1248f409c07380c765497f84da25fa75ecebd1902440c61845138a261422260c52109813c4622494129e1f18f432782b09c6718f432782ae9c5319048f24b738c7649ca3a3c6030bfe2dca151c29305451d1633f848a8db71d1436d8746899b38cc7c383151e1d0a9671484cc80bb0a9402e44cd94aa293c5238a45099a2922777c3a51ddd3a8609b8346918b23143574df99d42453c1dd83b31f210cae195820704712b465688df897a3533ca2d8bd0935f050c4d74ee784b60d3a71ed3a504b20a648d3870e9af319d4a11432d865a4a648bb4cdf9af2337a71ac4cf28e135fe1258ee69af303646bc4cdf9af2037406a8d7e993b0b747bd4bf9945e552c4fa4065801a01945fc8ccd19be41e464e4e299c523e4471e83131e3d38a67888e35061e38a2788c311062a3c42777c7350fd93b560888cc29d2f03ec02f4e039d2e1a9c76a4dc981b23722067c0cf1b912b461dd83b31c05033e06e80ce87cb107c2e083e515a1092e1268245049624147774ee7920a3b9a8bbc5bb0e1d241611d89051d0d3b9e123824f1dcd459e14089f4a2c705f4019507f8bb62942129c05504a602121f2c3e50f9d41b6836907e87cb21241f2515f81ae032c6ef514181b64502671cce519c61c3a8adcda51866377a6cbce5f1b22259c7b44d959b2e00446ca4ff39d363d541db8f429bfb37f480084191fd537f621184151fe5362e6e68db91b2135e66bc80d301b6362a6bccd7901ae3a4a6fccdfd1bf1453e79d83b11eb5451e89e87da9bfb0ec46fe4f7b9ef616847b740df80a2037c0425141819a377a6e4d26b24ca3722839cf431d360ec47b24bf197e213d26ddc1c90a85354616a915b07720ed475340cf819e36ea64cc2e113e92b4614180b091530a0c8394011809e004237dc0eb09e914de33888a8885b012c01c853686471d443a983230f3e3262191cad124de358c6a887050df65454323863f035207ec8a08085085a1b3c03e8322885b1c1437d842ca2830dcc328863f22820c8e1b986510c7e0abc191514184b20ac41914ad18ea61d443cf8ad11ac5354638286fb02a2057429e4c999aa232642d08d6a8253106c0944f158f1e1e7a785c63d0c9a12223efc4990fee1f7c6094f0381ae1ec43e187d70f9e4fac26580ac9d0f3a1c781824d047e3c52781ce871e06090c7a04e878482093c1258f0a921b3a1c1208ea48fd71fac486513d849e52ca892d1ef00653ce627c914696cb13e479c433f867e0c640a0874292cb12844b24b5996b22d9441a8b6ea20705149e750ff9ffa36a42328fe6a1f7373424c8f6a9b073cf424d84971bb532ee6d784991c1d001e20d8006923b24746c18cbaa1c71a842ca92d69a331d3c1368689259e228a316c62d1a31436633482670e92110c34a90d9115a221c47690c70dbe46d286cc6eb0dba4c5286bc42f09e943460288291012e333c1e98032a1970a2c6dc82cea1931d34269843f0d5e22f486e9493069121660288858a187080410c44c18c9a191426050bf851e0a7c25d40c180724e62000c04b0d7e030400087b0a16f03ac21793fca16b215c3ea50b381ea4de215ac7170569428649d85a69a3f168c73740c38186347a845c5a31c2140b67538fa30b463e7a197c05300aa0cba102c88f0b4d080e87b8205205900be017944b07d6080a83fd2b11ffd41e614390738b8227d21cec39d13d12c6690e84d3099e2c6273dce5f1cde1a9c73d506d8b42167c7fc43098e5a0c5a101c2030bad00be01780310611418e31486df0ab541863498d88a0b31c4ca6d4183860e060c1b542cd859a45ca3bac7750eee1be491a505787261cb41bb82f912db25b496f88e520b1415604091d8a09b2e648bb5037a4b62aba813c08b02d1406612f825b00c9405633786990f361b3a7d0c0cb274d3e7606b93f69f171c942c1877c983f161460f436f86de4b0c38583071a393d9e2bc91cc9277036c3a1873f1276471a316c62f0c5a4a8a7b1c0fb02d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c7c75243798c8a18f41bc86ce9b1b00341ea80b91f0d18b62c184f90c59362e0af909a9aaf04f407d851911e6048a69fce431ca2176c7154d09887210d43694cf7882a106c7ec4cdf8d36131a651c439086a1b5a64ec431238d3266006841f082634fa649c33d1491311ea7d8bea8c27184c9084c158e2e2a6a42ac67110a92fc60288057097d2f967d483b11fa92c1e34c8a0e95a350a40194a19826e0e9a174c2e705d20212485c88b1ee924164448f7491af1d84831875e8f0b1cb43c24073a7360e3c2c18eeb111623dc2ad88e700e5220e3388cf689030e342404855891e1b5241ec4f9218220d23fad0df0ebe2394784901d11b11f1642a84da8f7b434c447476b85ae28623b3c5a706c23b72397c66113e9122e348883c8897112c24546fb8c364f6c88a8552805700ac352922b00fa154a225c44b29111a36823857c8c77140c8b246219bc63fbc7fe84990c41187632d87bc8467196c46b8c14805f44442be402b805606ac01740b7a2a60ae415e8dc2805f00ac0cf86fb005606cc01740978b3246e2017c6a5012e10e4253815f0c3a4e8c05b9055005e134c11940b7812e129c0af84390c3a4e8c05b461da612025a2e8c3c708260ff2198ce6927ee368205bc45b005f0cc40178e9b1b02035431d402f816e00bc1dd8d990ba23982198c72f0a42337c119863b0662079416e861c86630cc4568868d1c611cbe66f82330c7616848aa468d9b221a3472f42339b4a391c7668f73046639ba355c84f07f918ee6f88d811cb618ec71142e38b02324a05bce310d56364204bc6fb016e1a94a898597086a00ac95393a327b613d423c845b0aa605540af813924220acc2648373033e15ec04b84b105c61c1ca4d8bd10cb61a9e7ab876085c73e147288edb1c32036417140b7805606ac0d986a50056220c6d680b7036244cc01c85250fea14a483b8cdf028641dc2d08f730d4e400205bc02b03661bec0158dad033e06ac05b46fb80561a9444146a7849a1a9c7f592af0f9e0b841d993a91f9a075473d45d184661742355ce5f0ba31a9407d93790fde1f3428c845b279213ac07284910ba108ce07d93790fde1f3417093a8816f41dc73d823322fa04f407d81230fde1f3405b93a8846745f409e80fb0466048a346c8cf0467134c119463b919e23cc9fb462381f64de22ebc1550a1917467638dcc8a130c0419943058e160c12003c0d7000d02d63428ca2808302d402044c1839a2f9225ac74d0d1912ae0a58c54890f012448540a181424212018c4c1006111de22890e2842708f4109437d8d36461a195c5930e5d0c0e2288302854b1a24a3f42098e3e1aaa0f7c0390f8905ee33c817a81cf034c07340e187224782067c6531a1102de1708f7280571e1c015402f877638da015c02b034e00bc58340978b2e188c0f4402fa24a00ac0d680bb012e1d9c3b587510056069c017940f0e66033c05b938f22061124a6693130d424664294851d0411033ea0780bb005e00ac0d3809706fa04b429484a705ba3dec06740bb8d4a2ce205bc3850521025e01581a7086a4c7c01581ad0d4a10d49448597005e07a404b86a5086a4a2425884b500a21bec23b93550ece1dac3a880b71daa12ac1c1827b040242142eb91f50176326472a8c0480570a94017905b03de0cac0708ff3005610b60ac84a6865744940f7c0e103de311c8ca82a5005605641958737094e43fc3a3900e865700ac1959447020a009c84f815927b6154c21585430b2e031a0f7c7670056056425380e10d4a07bc9c187511aad0cae884802b034600ac84f802f0d4a0df43d142a581c200ac0ac90cd090d038617a802b805e00ac07081b702ba129c7af423391e61462015c6a5005608cc9fa87a284672414070802b0b2e05740e69387097d0386482815d0a1900ae482815d094e1a945f8802f1e7a0cac0e781cd038e0384a07873325661e64063863b202200ac01494750ba21e943db855301061fb41198e3505490fae09d842c86572414352926f17e200bc1f58c9d00a6072c295851f0266338438787a325660cac2844c9d87d61a9401781f1167316643d143eb920a05743528f3d281e0e942a98083086246842438e35046e0faa593c0ef09e5241601781b68f1b079c29281ec8e0f1bcc59346238b2e04b429494b10aa500be01791088c4336a470a8de31c9a3814467461d9ee643ec6c543639eca38c41888f428527075404fc33120e500be017809f03b2503c39993f327b6031a017c191032e00ba0f7c7330f4500be3528bf1005d00c63268645098500be0f786a50f4a1dac3d1878d25ce0a4c0ea836303ba066c1c28905167210e4253861d00fe188c310802f00621c1c2eb851d11ea47d259ccc9d1c05241622d82dd1b19092e482824a83df0a4c83281ef167236562cb84be83df148c29581ee97e31d9c3d24b3985261a940cd87a30b321e648088e351bf10a4e21a86a51b2a165c2a993db0f461e9403f90550ece1dac5f484090a3a4a44149819b17e10a4e350875316724d8405787070526469a6cac6a52a2536366c68e2f1b9637fc00a88f3119d0b8e46780390fde1fcc3e682e305c20eec9048d949b6b02347b140cf9ca636d46f68e8b1d263a440248039028a12640674e5585c20eec4fa8f971f4e170477640cf819e36d47498e99228e499a3facfff0fea3e0a623d1950862) (ReplayFast.packedGroup 6 0x454a652cca70b46329267ac00d07aa1bf438487030b6a1bd412d832c915300342da8bfd194222a468a43e5833a16d403281f71a0e0f9432685bb0b7215f483a8cf521be01bc03484ec9a0f06742da806503ee341c1f2c45b07720f92683c5bb0b7215f489c8cf487cb00346878c3b17fa328468a850f07c9306e9a983b91a0d305e0fb8001182e0ee460d4ba997a628bc9ce8ba898e707dc63f80d517e9313683a819d1b25308e00683d50c9a18f46a547e9801a4e9c3f48c7280030124006803d0f621f5c0008c4c9843304461085a318454666789857c9f4f16ec7d340dd83ee323406e8c7e902f193c31e934f102d34e669c800ca30f490c18e514f9906052c6874d43995e21b46634cc9994221b465a4c4f999255041228c9e986b30d462740ffa29e03fc6474c2f801a106c20e8d4288d330bc2344bd3801a0f545e9517d9aba35142d08c909a971db40174c039806352c65290791a19454e63d8c8317ea41e464a514f829a052c6404cc9aa823322627cc8f0282313a628c04d0096314289cc06f00d213d204dc05d013543fe14d92fca0cb28dc86d89f498a7314c640813f189d314e09e814918a5347e24c90fe8d833f342d18fd08d6f1adc3604d1d8cda508a199d065066500a668f8e72804f00a400f802704ea3472841c47f0311095e12b94ac9a73104c20e8d389b8b1cec19a440fa106103a15cc2b91b8944de39292e90e8544b6a22926095f70e4457d4b11957a2c444578bb6961f1ca45874f01848e093c7804e0d807200f47064f19a17616048614e3983c6027a62dd4412176430c62d9102899b51042c185852176411c86143118622133471c83131e31427610892d09f2f46d47ec8d80979716142c18b8e94732f2c7b942cf8d260b3a502ca051426203451c40b7816e3d9478682c51b99389e7cb8da69bdb16142c194f697973dac6e68f690fbe397a11cc23921392e86321912c92632f2c2c08ba08e0b4c0481190471bda4bdca1f4239926208e2204c0510a7614f458587050e121022188c4cd06220c3c7135131a33e523c11c45398e4a1cb429c4dbf8e1a14fa587c727161d0ae615c8dbe9ba33c647a282bb1ba10a9e14b82a70ca912ee0198ceb226d102620480c5097609c489c45e38d2643e439585e2a207440c54c45398e562c3225cc4b90a71149e2939130a28f2e8c55245cf8b9e1c8289dc0f5184d44e66758cef229e00ca1b2ca99158a29a4552903706ca2952578caf1165d44ce4f589f113f605fc4f440c7818e09ec25d512387ce123a88ac9ff0b0627ca7dcc3930e5a3ee4882452d826e14b41184adf826e2b7a6dfc2bd1b7d38a608c8e28921f243c6c9511184e233aa884c23f1acd440e19e8a4a9c5309cc33e8b731c5219526e2d33d1b89430e6498a8a964f10bc59346778996296a022c67f00890886110825d0cee430a7d2c4292509277e4ef8f749a370d1c7d243678b22114c97f869b1a36437c38483670ca90cbe036806b069e0cba462c8c50b5108168698204a2032a54532817f14a12e8e5488a6102fe293257fcba302fe2bfa5bfc4cb16fd43fe20a8866a14342848b950e386be2aca2ffc1cb0bfd437e028805719bd430619c8333270a14c2412c2f10d9d17fe0e384c28bbf17fc19e83910bbe1b8441250a5872a336485290f49b8316bc3478dc0a177293419e8aa4a1570e44347913897af48ec918922514352f460c58be093bf222447e89de91d34b9435780a70876448a308cbd117ad1726136838d0b911016308840486b31c4c39f4075a7360e3c03a88e921560d6284dca5719da2b0a577caef173d2e2e3488d8895e32e845c5817f15e142163dd9230a0ef1c9466c5073905e12020f8c0bd023e07c2466d06b071a52e4466435986b2522a832d4430671418e2bf83891a37062c9988d1a8ebb44ec3ae866913e9101620292b8a0b71c4c9859230890b3fd4242500383da22cc0f44ffb92b63eba2bac575282d061638486fd0e1606142b94ff58c82192436744a98952525a7f9c03923ae50127ecd1b5019636f2785cd7f05d5364e00683d51e1504361c8810c8a130cbc19985090e1a364a7d3c25b043101e6040807909e53e4680c834e9ef73e447bd4d1f9a3e396a7cbcd810b4636927c8d06d1da53dee8368ed09ec70dd49d34f5f8c2e18540424f57885e51227a0c08b011a35c279ece5b0b3e39e278fc4df0d364fa49ad4eef8d9a48aa34fc0f10d961a7a776cb7325253b6e321864b0da53b4e76c859d1d99386670c8ea91f223a72767d5111eaa0eb47b24ecb81ee043c9c04db59b6a4c6c9334db78eaa114c7a08df899170c446454d7b81b603647b640039b6e032c6bd40018d7e00043d887db0006498a038c4ef00e13a66226845309d53a4e392854923613a46217842907a51cbe334872e8137195404d94fe9d171c4c90a4e7b8e4a4b343a04e698e2a1d0260fc549183d1dde3d1877692730edc1d689390e85396651683751669394672c8e510b3e16847fa4e599d9e3b4c2ce8eca9cab13a427380849ca709c40194e519ff6168c8014e359dae401c2cf900c9c5f0eb47ea4e199c320eac1d48e8a9c333a7c1da8e8e9c0b1d5485d4e0381d6332a6ffc0e524a137e633991009bdb190432486d49b7716646dd87989b9700341ea8caf198e28dc9d9469d874204dc34e8eee9b5b0a0c4f6483f907e)) (q (ReplayFast.packedGroup 6 0x2cc23482ef11c2211c2198c99033a186a177c001036206cc0cf953b0dfa1c2c3818347298a0ce40f29180801300240d481a503263312004c0010c220464a908379102e16dc2da863d0dea1dcc621800d07aa4e5400481af0332427c6539281116e326c6288c810032003401e8c530f7e1f3463587b10ff2079467087e9076e03cc1ba8c69204e2fea004c0010c220464a908379102e16dc2da863d0dea1dcc62185790af6238400683d5272a16ec640878f26960024018c01d0369002664d82b70e1616d464083890b6e067414893910df600242908525006237141b287252202316c679400981fe00248a9953105de30841db8ff301a2323240bc61100020464a3046fb992a34046568c4918f207dc63d82471fe5184637d837911c200042fa86111e2a32023cec00d07aa16d47879187196e4d9453a47839ada00341ea85b50b6e28dc55546fb80020de447085f50c223c5437e870b0da70d1ca62953b0671184632285b50c7a16dc2dd86cf1a2e35b4308935f06ee14849a58d4114c90de600086450c7a1b4c08c876d06f24d7c25386cf0df51b4e00085f52342191431e8d648beb16d42db956318864d7a1f2cbf517e62fbc0fb89ae85df34cc63042ab82320bbc3b940b381e210d43c14001800202cc0d781b1034a0f94894811905550f9600081b1034a0a069bf9128816700040d28001001a0f54322864d0c9e18f42dd80b3035e0664157828105ea4e8c2fa8083087234242be821921ca1e745e94281816644a400080b3035e2384140864f0c7a0abc155c5b5269e11ea140c64f0c7a06bc15781990b6a16eca828281186e0a0e8c38282850318f42da85b70c32191436a8f1503de321463f83ab19050376327863d055600341ea85b5145d02ce0d88001913a00040598787225102ce05980010eda1e1c9a640b3913a000406e85250502277471980b3229d0a0600088170c7a191414086d31a120f9406e88e10c9e16d41558d0f127a420a40bc7a507cb037489480dd11c200041f28fa71c6602cc0ce85251da90f9631e864f19990a0606e80010b6a16dc21c93d52251037600080dd0502037400083e50366067c8cf43e583662f4c140d1e91a0d03764de8001913a0002004c00d0b6a33e461c8d011222327a000c8172252002440b937f01ba10cc08c8fa70af616d41a3924b270a13b491084910002067423d40019a7211a400683d50b6a16dc2dd800128862ea40f7d35318363342000c30b06420c7c00c938d0002305c60840dd902e002408c8bed26fe15ec31e86450da63e9c2db85bb17f24db4148944313b6308416282bd1961002640b91290012205c327863d01ba067462682af1f4e0f9465340dd8012205c5f681b50c8a18f478a879f0f4a1b4c23f90b90af900262348bed102e00341ea82bf185e0374626937f26ce313c0f78009273e32948a98d33050203dc50e892b279d2fb6322863d20f236b444ec1930352331240bcebd234631b42198d39036606ac6398469033e1db4006803d0c9e1c2c2da8f1506e2459c2be845b102e467c84b8e871802019c3df88390f9a2ffc5f68c8f17ea22746184bed9a7200346338e9517da143c65a519f8c9e18f4156919e98db1db4322863d0da61e925ffcbff27ee31b28d1cebd0eda0afc8d0d1671845467e327870b1e2a551a8b3c6451e2a42e43cf5153a71630c275ec6450c7a3af483cc6d118953af60d58dad8b6e16d4aad86189a4f4d3c8944bf98c7a1914369864f055e00341ea85b500ca2fe41dc8d26989700341ea8c4b175a4b42459c25f0dfa1c2438587030dea22cc9228ce89acb1b3c84e4bad8b6a16dc4d68bac999333d45e9461b9d7a16d42dd92470b6e09f40598ed5298a54749a58cc886f302041bc861a9a4f364c00683d50b6a16dc9b28cb71a2a1d1c5ba4d139a260ada664cc8303ee33225d6c5b50b6e2eb2691c25f24d1344e1ca8d269157344466d8cfd198232a46228c77050222aa604cc091a2533361558ebc9943344467e83b519b52ff61ba8a60972f2e5c6c9800d07aa33346508bfd26ca36b2655c00d0b6a16ec92381a1195224446224c09801a16d46b28c0920f232aa67fcd930af9337666e8cff075e348a662c6fd0e063312686c64f0b6a18f4156954513e933160e781cb23011fa6006803d0032314c3df87cd0fd231ac1db8bfa996f003465085c11a2932ce36682ec9937326c12782431965326e6808241198931ae0068d0d17fa259c6354c81996e321464083a9190530ee47093a5001a00f400c8c5325023b5445b80b31936461c6b38c83187631ac3f39380a29f067476a50df91c2461a346c68d24a141969a781af195f3c3c605c00d0b6a345c6b68c0b20f232ba75ed1871a2d352e327863d055600341ea85b51a22336c6af8ca92a36459a687c065230e22a25fbc281050a2fda683c00d07aa1bf438487030b6a1bd41964cb5801a0f5407b89af1d7931ee0a1814918712f4e327863d055a00341ea85b520c92f3ea9d8c00801330bc006803d03ee4e2c6998ca501ee04543f387e3100e00241238bce801300243df41ef991e30c46308bd3125607ba61acd39186a00646a98ca91abe317404887f3280528be63d8a2f2aa227d223dc06511520ee465342ef84be1b341774283801a00f46878c6b229e2ff46508ccd196a1074141804d08f5329e787800d0b6a) (q (ReplayFast.packedGroup 6 0x46af800d07aa3e1c7c9845b1aa60374326863d0b6e16e462280310a1e051c29b840f1a760024366813103df2e54402418581ba000465540dd8002037464841198b82272a06ec0dd183a015c64c8053003201540238001001a00f462e8cc11a76357c09e8243078e176c35587b081ff000400683d52a36343206ec001192207dc06e800d27b647a4aa680ff010a212c21a8d3b1a8a45f402783c70a4a317409e8119020f013c00680011abe107c01e84cb08ca304c603884f0f620934124810719b607fc65441198002357c64881f71a0e003420f8001007a0f54a8d8ca907c209248cb40ff801a0004aa68d5f083e00f42db85bb027205640af8155188a33f462e80f5049e309c1858313046a3302079c00d0b6a03cc1ee8bdb23a62f02079c00d083e00f42da85b70e8e2e0c5bd8b7716e216fc2fe8c2b10cd037600683d50002046422d85b501fe4dac6b080dd0b7632446a981f70296167c6ae84331a76013c098850f188a36348978cc30fc203cc10f8c34826300040068bad12d61b341268cda8233000407f936b001a1bf43848c911aa6167c6ae8433030a07bc08c8131001a00049b58c911aa6167c6ae84331a760f1c027814b03ee358420f803d07aa2eb43668cdb049a019c41c83e32a363e9c9a841ef800216d46488d530b3e00340f7854907ba2f6c8e98bdd178107be006800101fe4dac6488d530b3e35742198d3b078e013c0a581f71ac2107c01e8bad0d9a336c126806710ae20e41f1887f0bf60ff20c2c00126d632446a9859f1aba10cc00686fd0e120194098c50f0a7e427c62240ff81ba00046af40dd8002037415f8d6081bb00049b540b38b6e16d43a38b750ee22de2032c5b50b6e2d8a018c5b70b6a1864000800d1aa6357c622850f175900266b08001800201ac0378553191200062da863d0b6e1bd40008009006206bc0d881a500ca04643b995211886329c1778119181200342da85a1180501960008009034a00c403282f5144607ba032c009035e02ca018c009034a002401881af01b900c60188009000218f437a842d03621dcc15f8d54806300240d28065001200c406ec1b11a4e193c31e82af0b6a11ea032c03101660afc03240b38e161bd438480010dfa00240cc857319fd0196018864f0c7a00240d882af0b7616d4a8285b70c3223840cc86450daa30dc17a8282806306bc004c0010dfa191438585b50c7a16dc37a80090062019408c9521035215e40d5819311c21dcc0598c4309821e6415b8c090b062a941188ba280cb00c400480ff00ca06ac47093a50672288c06e40b3918254ec88d84c117aa04c2032c0ff0062002400086fd0e121c2c37a88471b26064c2b9857c806300242da85b7006202cc08c81a9030a277403288a917ee27d42bd89fb13ee27b444c89f0830b002405981a90dea046400086fd0b6a16dc2dd86192a0a4dfc86281f9003a13040c284a719ba4454aa1852d099902ce018864f0b6a18f407f82af0166277403290df115102ce018864f0c7a03fc15785b50b76541405982bf21be2e5a059c0310e16193c31e80ff055e16ec2da95050012000437e87090dea064c2b980b281ff06a400440318356002607f8009006103766c9879c80131934000870922ca0024a91821101ba16dc2dd934b04960bbc611424b801a00f464b8d6d198e372c0fb8c7b083e200ca9342118422002407f86fd0e16067c45986d284230024a9180ff001a09f4108824b05020bbc84e94c1192e35b40fb8c7b083e350a140c1190c9a00043849165001a0f5431e802e8497211c2fa42118012000437e8709298a48ba0f7cd69192e167c6ac40ff8012000437e87090e1618f437a81b3033a15cc07f81ef04221b3423f87730af90846004800101fe03a46aa91e905d507be06e90bd042234545d88c9481ff1c2c37a870900021bf40ce8573001216d42dd92470366193c08c85e70af90376ab188471aa9002632785b50c7a0a0400480dd055e277423d40dd801244a400480010dfa1c24327870b0dea06742b980dd0556277206ec009050203741a3870900021bf4004922f064207ba004c0090eda1e7c07f80010c8a1bf4889838681ff0d940d9819f0c9a000438491650c7a0a04004876d0f4a00341ea86fd0c9e1c0c2da86f504fa0ab41969097049631cc00683d50afa47a422d888301fe243c64c8c01203e4d8c1f24365836618f4140800100121db43278cf5055a1e7c322838726520d1a155c11923310a061408009057e0004326870922ca308a004c0010c8a18f400482ab06ca1b443c189dd1c6603ac23f93c918950d9637a86fd0e121c2caac8ce31a2e0ed468242ab855606cc664934c85570004004864d0e12530c12e9165036602ce327863d055a191437e87911ad2436c88a40099ad2353c2d08c968003000400480b3035606a417793a51e1e211c60540b38166000400482ef055606c4a8f42ef8d9a288c08c857b222d0aae00093a50012211c1558caf0166000431e86f505561dcc0048847086632645e7819d187614949d2909d0d4a4dcc07f800d007a0f5464b8d051ada28dc0fb8f010c150aae37e864505561e4c68942ab833e06cc37e87090e161c0c37a81e503c633a2059c0010012211c17782ab1446419405942ab8c7a1bd415540b3800200241778847144602cc19cd3a5195d02ce00080091446) (ReplayFast.packedGroup 6 0x2142192c1c90649124e3f293bc864b071c6e6845f1c0205447b28325037e397c07b808d08fa3d541a981690ffa1f94a028f43058a4fbc78643259eca0c94247cf5508fb06ac7bf432587523d0c1928467858a3c3222fc1a51efd1086127801087e7034c0668d91052237321f4c01527d6022422f846720a202aa1f3c1ab1ea90a9e210841501bf3de42908f6a80bb11f4217944908fa10bc1f98ce501d611f421783e705de09c402e8ee909224b8c13e85bd16d6185caa48f0d042620043eb82a71162037c0298dcd1c6217e470081a1032a3a6c72f80cd24cd0a9e67280eb08fa10bc1f3806b1a5e339402e8ee9054e09f41f48e010bf238c40a98d5087d3339415381571aa10f9e157866d257900ce019837f02ea4b0a1b2d08b1c2505e68af901e827336ac6c0859f1b4d00ce01980cf860e05e48c5403381720dfc1399241019e124c2f38f1b04b219fc019846d23160e2437c82ff07ce1a6435e86bb07d234bc1a381b502724e8ca20902c806702e41bf82732482033c24985e71e36096433f803282fb156452c403382f205f41f380330d7a448a09cc37f019e02e413992410926179c78d82590f6619fc22d827d0eae4b2c84986f9060e0f9c15586bd0d2e0fa435d8365091e0ba484c8139068e14e46fe8c5b1f5a3e6c7cf8d991e2e090c0278ede87cf033c91582f3023a03b499a81b507ce458a355c72d2401195607490fe8c9f0d4c69a464d9ec6409a01fc089006e00fa322cdc3062636c2300c4ad0db10fde1fb8601249108b61c7864d0cf615ec11689f3268a02e41c29191153e191455186c90d8e50f2326c72520c22a9a116c7250ef650541c7867b0af627cc9a280b9239a0e148c886f3126a293454f8a910c8a2a8c4e68a830d223364136858511f616dc85385fb154208b485480711dde3952322ceff1dc6132495b4481871a44ac240463d86ee09b473f86dd0dc22754839461ba6260e8c38083832861082632f82e11026227c104401b8c1a447447a801a8c2307b450c81e88c17166c04345f5870617be3d1906e8b7f13e4102c583040916ee1bb826d223e0d5447890588b731caca6945b78e4a53e491445b58d2e18342f74595839239422c3c2dd0ed6132c16b8a24841326cc10682088ae709d4729456181a2126448a452d8e264c32293c12b1c2d135621c8ff5097913061248ef0895319b47af86ce88f70ddc52244738de22992234ccd325ae00ca06ec0dd259501261e180490b9111969698acc88674bcc0cf921a881f0ddc53343e585ba52921f1cae50f0a2d6a1e4ca4702fe29ea1bcc65d0cc62eaa1b7c71f0e7227221b3d4110505009e2d7826d114d0006000802686cb000435b42218002088219fc0010a4d031e00080c6854f00041534339800236da199c0011e150c860008e02860b000470242ef800237e204dc00101350afe0008d7e85470004151405d8002017215bc001217d0abe0008cca855b000469640a38002028a155c00122d10a0e000933285030004848425d8002371a126c0010ca9092e000870e8473161c4ef42358f765392118c8d31275087e389871b1775087600092168423190c32586ce83ff1c6453a41f5867a2af20f7c72524f10616849823882f7424c89841458d264292098c4a9097d01d61bb807482533c7c36b40098eaa0022084c75706cd041e0538fd88203032c08440ff86ee4102039c37700e5001e344800681e70dd440740dd8ce60c1206bc725161d02ce3898c1480cb11cc7ab403f80923c0a018c729067d007632e90c8803300e4094400d8eae0dba004c57702f5001e1c690b080030004037806b0aa63224000c0dd000200341ea864d0c7a001c5ee89bd1abe107c00c86a5001200740d1818d0342344463b848d180e03fc04585611a8a319423280d727f231743e587d501f61fe4438816902d6136c1a985811a4207446ae401d8012001c00080dd02ba003437e86450e124f6c8f4884b0a1a34ec6a2801d1b7631dc3cf87df2a56309466287a8803300044de8d5f01ba00341ea864d0c7a00640d0848d180e3fc405984651a8900660008d5f01ba057400683d50c8a19342da8c4527b647a42a98bad109610d469d8f931a8a02cc01f84d309aa132c0838bbf157a2e4c0a28f39097a165415b400781ba000400683d5000e3e4c7c381a1031e069c0ff8130800f00045ee8d5301ba003431e86f5000e357c01881a303421de4603800901fe288c6328d4500323174232859d00960504032854901e503fe00080ff269e3282018c00117ba001c6af800d1aa6107401e8c450062143c0a38065030a301c2328d4500121b3466d810101fe03549a7937d136e21fa0c2c0011aa631140a3800d0a1e357c20e80dd007a063c0d3818518ee352c07b81170fc64ec466081ef2a4d001e0008d5301ba003432785b50c7a16dc37a86190d4a001c0d1818d03421de46888c77180e022c0fa8d4508ca035c9fc87cf0faa358442488711886084466d82af0a920a1450d41f58002211caac8ca0800f00046a9800d0b6a16dc622850f028e08746038009057e310c6a28cdb03ea001a10ec0dd2a56069c00485b70b6a310c000879f1942037437e870b0b6a16dc2dd93d5223648141d281cb06650846006841d0b6a2d845b38b5f16d2087426d859d0e2a19841e4931483ff00044239559298630dc12e88aa8263)))) (q (q (ReplayFast.packedGroup 6 0x4142218695007e3a6c153829302b200642a942a790c61dfc86e8edd106a2a72150c03f031a4fec2fc8d5085273de442e85a32875098e84f818c845706340b180bd007e427c0f3418d831a38c470080f7007e3a6c11581e31f0616842cf8f731ef20fe498f422b807e00447b2809f058a054c95f8f0c831b380401f8e9b028606343f787e32779063601f86231d35037e01f8e9b01331fc4311407f91ea09f415093a91b21018e2cf8f78809b04f49364019886a10c42158a38802300fc13180111ef2006472f81c303ba3a6c01dc59f1f0500460088529009a38c400c8e5f00760cec0e1818d06c604ac700404d802214847c1807f1d36168406f4019a3d200ec19d8f79003238c41928e9b0b3e026200cc01908b600ec7bc804d1d36018c3e685191b220044115812388fe3dfa031c03b0032116c0268e9b0fde12aa026c0fb029a22d43e687fb0ab2364400a8dcd039a013200cc01100760cec11d807b010600fc74d81490246364400c8f8300c63a6c06980370a5e37342d08f7309da12449f587db0fb235443e18f7f0362497c7008f6901ee0f6200cc29300323dfa149c1231b2200fc74d801104763b940f08f731c620a9c2f44019807e3a6c0918d91006e00ec0a48011067614bc6e6801907fe38e471840199b9a14bc6a881b11c02006424884ad1b7213447b94019847601ec04184ed1ee600642118f691f0a0fb43079098824700ec01f8e9b05263dfa031cee5255101367b283251c62022c327848e807f0c947188f7f034a00b61378e00802300fc74d80110ab23642008cf7f00c6397c045803700763dac01f8e9b064a38c407d804d0fe61fbc3fd813f005a00440658dcd039a3d9432783e68023013c11d807b010600446b38f85082e104c20a8f791ed23dcc430861709e901361928e31027e048a01fc0631cbe00b47b5803b067608ec03f807b010607cc1f58d91007e373418a8f73082a17a40268e30862b020c036807b00fe08ec01d8f6b005a018c72f83eb1b223dfc01f8dcd01a6013c27a83151f0a3d7c1ef841708263de44308f6887bf034c01b814903e60cec6b38d510fce501429c4315807607cc19d823b0832354404f81b103be0c5201fc0d3006e052401f83df1ee500fe20a803e87bf013c276849124ce1f6c3e18c7d07bd0fae1f58f7e852707cc14943eb83e600ec149c33b03663542031c0631efd037e2868f7280c7037c7b5807f033a36441498e9b00c6105c1efc4131ef243347b442939b220f7c7c181dd05250f7e718829303b2373425093eb0fb61fc485981991c010a4e0f9826380760cec04f40df80760cec1928292813338e47c1404d83be027a016cf7f1ed6013c01d823b005a364401b804d1d360c94718813f01323dcc8ed84151ace1ec403187f30fae397c3fb80fb1b9a322c0e68f64813300ec0268e9b064a38c409f802d1b2200dc22d8f6b08f23da420983c700c6397c07d8099019637340e68f6519161fbc40583df23d20694a4240998826013c11d85e480c700ec1928e31027e0cec11d81c1038607146e683631f06032c24384a10d7d01360168d9108b63dac027803b047601fc041814901a601347b984791ed2104c4b580e71cbe06642a99484809b3dac027841501ce4aec72f87d7009a4fac2d086bb1b9901367b590fb092e1aea016cf6b007611fc2418f731ed200b40268e9a805b3dac1e3803b064a38c409f8063005a477c0e08e971cbd018e7b590fb092e073c7c1404d8292036c026802d809e106c01e823b0f62213c016403b80fe01ec0418f430a62096c1318f0d1f0a117c74d806301be02647b983eb1ed600ec22d8f7f09063da478383c707c2211442793cb009b12449c790fa80773dcc13180df04b63ba403d808300fe14c47868f7f0476067472f803b028606bc700403b81b600ec02687bf0f62200c3eb87f71b9a54cc14843eb9e86117c74d809904573dcc2d085a31f0614847bc409980c6020c04c90831efd02667a1806300ba020c22f8e9b01324a9c7bf4129832a397a04cc49104b6098c7b480df1dd200ec03d808300fe14c4786804d1f0a08ec8a2869b26b202641f982911cbe373493387db10861f0c9e5813d02963dac23e8e3080bb42dc9aa869b00b9037e7c28423083e10647b98f691ed642dc9aa83cd0251018e7a1845f1d36096c774803b00f6020c03f85311e1a01341318f851b2208ac03183eb1f06078c0ee81e51c62397c6e683ff084a106406f43ff81a608ec03d80830f6217a407387d71ee6116c9f5849109d90fae7a1845f1d36167c8f48f78862b38c41f58e0080c73a6c031813d0296050c7188f791c02078c0ea81df1f06397c2948dcd1ed6372435b84a1216a0ffa115c45f1d36364412d8ee9007601ec041807f0a623c340fe82631f0a08ec7b284671b9a0c5471881e103a63e0c72f859f1ef21b441158143213e3802368c4190a523daa115c4671b9a034c786804d0f62039c3e4845b0b420e441158f731dca372218ac07b010601fc298826304b63ba4786845f1d3636447b280d31f0a04f418a91e91ef24ed43f981248d77076c7c146b79b224ea448e85f983623dfa23ec5291ef1117e23e83251c62096c774807b010601fc2988f0d08be38042fc891d0ab306a47bf4539836238021fcce01082210d421784291ef23da4a428f6b028e0f1c25083f9246e) (ReplayFast.packedGroup 6 0x16343084009a30e19cc0c68373001229f42bb844d0172473c10a80a8801304a40c6918706e60ddcaa78d3714ba02e48e783950b0a1ee447b88e7042a00244df94eb1a61085635e8b72825304a40c6c95106ee2462094d1870eaa19cc00081770b220ce2054c1770a15009e0c68ac3025202a45528215004e0904557919520de15ec1c29016848302a45528215004e063456181290cca198c4fd8a7b0af6464210ac18d158604a40548aa5088610fc5458a7b0af645643799069158a160c2cb900c8153063482e8ac2804f0634561812901522a640978a69004e27ec8c883850af641bc3b98a7b155e1bcc2308a8b20d22b141c78f20804f2a6427c8241004e2b142c1904b0429009e0978a6904d20634561874f02524f8c8dc8a55156e1a3c1cb80271f9e17dc16a82d905122af2120ca9909f215fc2ad888909fa08560978a69071e3b720c6c12f14d20ddc10a8aa5025205dc120905f14f64894472901d20d606344618ac4831b04bc0c68a6884832af40978a69128a25241e1418d831a53ba022d1cf242610bc05c8225268e28c40224215842a2b140978a69025245d44618a8b157a196c31e4215825e01cc534418d8b0a411c5454129831a27ec05d8a6909e20e244a5803314f609040948215154909061228ac4831b02ec534818d157a09045838ac48483090453d80bb14d204a4552826315323c841c98fd284c7090453d8129154a098c3b78ac284c702ec1c18a68848309041228ac5017629a41c18a26848b06341228abc8483063455e8241158a091605d8b0714d1090612090a7031a2af405d8a6902522a945138a9909f205d4791857b23821a4c1ca90f52586295427786f304522adc99d8c2d0f0a14dc545424191da09141208ac4848b063455e879b11722b0a120c8fb02522a94115c3951dd5063635287a3031a02ec65c8a68831b1a9405d8a6907061e920b3c82f11f6420205dc18d158604a455280bb14f6059c55e879b158a0e3c10acf211531059e05d8a7b09a619740948aa5087e0b7413686891a32228c00e85af1176160455b88151516059687b8223000d02ee0c68ac301762a642bd8129154a0dd44fd8165158a1e8c1c785d31dba2414545416581760dd44fd818d15860dcc8e086f70af613bc55781650b5a04a4552879b157a19640b38a8b0886133c68c41678af60dcc2778aaf0cb202e42cd90f11bba346c26483b7076a1a244624165831a2b0c0948aa50b0616045628a8b0f3643c4a6a8abd14aa25fc55b40bb831a2b0c0948aa5017615fc2c18581158a2a2c3cd90f10d42112455e8a5505f20b743448481101a02f43588ab681770634561857b02522a943a680bb13f609a40b2879b157a197c17081671516110c34384cf0d5e22f486e94bf0691059e4fd8abd05c2166c81a4165831a2b0c05d89fb04d215ec0948aa5128a252456287a311160e3c77588fb11ee2284409904323960d5c0b281670dde1b8417d855b218e18a421d844715161ebc4e6869b09be2024053828d0516091416a8ba7042902ee0c68ac30af60e147e08a9902522a9405d8abd0f36174c562890b151506361bb818d04562a2c8788a55226a0d54478920d153108ae0c687590f4a1a640948aa50b020e8452a913510620d5444488f111ad06363ac879e82534174561879f0656280c2c98a6914f648141bb8a550d6a4892091c6850cbe0b8413493c106ea03cc45d88e882430b84083c2ed0021041639d8c6f055903963608eba81bf221c47d88d8807700ec6e7806b00da0d3a03fca3d002101763f58116807701540298db10c8a00ec0958dae807701746b8803700ae376c035807f1b7a041c01d8419082e379c2538de0807701540298dc31b6204fc01d80fb076e36cc0cb8dd280ff06946f1405d834206b402e8dbc80c70ed4008405d876e374a01fc2f3002100ee1208313184d00d635e8332805b4de43f787cd0ff6034c3264019a592499a008c03f1d3600646e680111ef200b401d8e5e805b00646e680631ee6039401f8e9b00ba36440698037006a1f340088f79005a38c409e804b01f6146422d8ee51ed6105ca0187f30b3e359c7c181e509663b3c97b8f850122090c774807f1e19018e0088f79007e168c74d405d80223de401f8e9b00c600646e6810501be1fcc429805d1dca3da47b58c1309224e3a082c0111ef200fc74d85a302463dca01dc1db0075037e0168e31007e037c74d4035805a38c401f8e9b0fde00d406fc8cf0c4604a470040638b463dca01ac03f1d3636443f780111ef200b471880191b9a167c7c181db03ca397c7b280df0099004601f8e9b005a38c409e80191b9a00447b985a11f06076c0f28e5f1eca03ec03187ef024200d46c880df81160e2c69a80df0ff9018e7bf8063035e018c3e680191b9a00fc74d80111ee616847c181db120e365a031c7e30032373401f8e9b00223dcc2d08f8303b6397c9c08e00806b00fc74d80191b9a00447b985a11f0607947bf81b31d9d004600c8dcd002221640ac8e01005a09bc718402d807e3a6c00c8dcd03c23e0c03180191b9a00fc74d81e11f0600440aa88592551006600c8e5f006a07547188f7f033200b201ac0191cbe00fc74d80351d9d026604c87fc8033058c05e803f04c607a42bf8e3101f63a6c09e822b0712063404685990c463b1c2c787ef0ff605a41a883a70542)) (q (ReplayFast.packedGroup 6 0x2840628387230e057406381cd0bfe0c420aec33d004d031e7c68f890b423a72062c0c301c2166c8a580c50ea61a8460c837d0ce245d48ea80c710be220c9fa910d02dd038605482a1157a004c06190f10d42283c19e815d05da15ec1a38f3e8187030c0b280a9002645d43cd8abd0a82046c07080c322ea1e6c2a080a9157a046c3508a0f166103867608a288187004c8ea80e1018649741bb82028187004c070838b23aa05948788207018644d41aa906b11e220ec1de833d11722812061c2a127ea45d42cd8541080e184c20692110d8e36540618291039a077c0ec929b0afa5132103d175054203848ea81650026081c2a092110d9215f41534207840e3b044068be2840f203451d40e1840e03843898013067a47540b293f50712082c45f8a0684171c4c19e820b06f6085c8bc420b877a1a0481440e18a82081c3a482a123aa059400985dd14262c7c59f8669087e45d49fa838917ae03844768a65214e43dc206921104461b1c16480bd1b29081e2a091d516422854150866b00262d448ab8b41087e03845328fb724222d242fb95611669059616b8165040e4754009820b1426281c814821791d62234a4c8a0a841705941038013226a0d544788bd682cb0b5c0b291d500262854520817f1459081e0b291d524ba4754103837b06ee082c503420782ca081a105c0130e520ed41bd837723ce23ac44690331415081e00991d505ae2854101c17f1cb105960b282018f3645d20b2c2a10152004c30d815d957a0b5c508817f145104ae398820681773dc47bb859d1f0102a63998013004e1ca4350859b22264f1c1c480bb067a51b405488db2066297a05dc59b0d42444c87891328027166c8788013054204ac55e80bb22ea046c57b412b80260a8430d859b00260a8405d860b21e2017c095815d09a619741008ad30526228c2d788bb02ca2c32100c65d09a6046c5658293114616bc45d8af502cb20540b2415d95ca046c56d412b9606046c57940bb8af215c202fc6a100260a8433d875308920934878820300261a8450790f100be02e405d405f80260a843508a0f0892166c878805f098e19ec2bd848d185a4f4405dca5514a6440452589e90e2e1524341405fa1e21a8400982a10cf61d4c224824d1bb2166c152873327ea03140ef805f09ba12c42a1870725361c3467585070a0a47d410080af0af6082a02fc013054219ec224911880271ccc2cd801321e2431452b40138eb2004c8788a4a80270a8410b91750cc24754878810b11d621dc00986c709be484402f8315209202ec2b78a6515fe321c57040bb95ca321c5814013842e45d49fa87330542166c8ea90f10d421d4c23b801300bf152405d8ad28027198408588ed1142171c4758877071216f4390871b0026095c18d844900be0bcc125405f89ee14441ee8a468027198408588ef06c223ac43b85bd0e3616ac095944f0026176490894d729aa10342fb84a71e5613dc28f8cf70b86057428a83d71c420ca476240138b7a513c8f4914d27b6198408588ef06c216ac5f883890e421c6c248823706363cac18e84bf19ee07340ec81df1d4a243475f8e211d8a395c09f83d701f6017c009431d8b7a100c28e84b70c3e34a41968c04863746b419f82f385ee11ec4148a448257198408588eb10ee1c6c18d82f3098607340ef8e1f0a7a13dc095851485e716f422483cf1e560bcc7f0431ba9ae103479585950a75095e2de86a5092207cc7288f2b235a130c12b8c2d03b2077c2d080db1c9239c47f1804d07b60f743e287f284af16f48d684c3185a07640ef8fdd1cd639141ed83dd0096013409e87ef0fe61f3428c8da304ae19c4339829084af093404d8ef70b823fdc36482571af63db48848f28862b1c6c2be94c709ee1444179c3dd15ca15bc5704217a3aa43c452290f123aa085c1bb920d11ca41ac1ad8163208e451a10bc26d0e360e341bb8e810ebe058c472906b06ae0bdc374871b0ebe23ac44688ed0542166c8ea90f109221d4c1798a51062a293c38d875f11d6223443b84f90cda29542a4905b056a144428a85f70dee40941ea811322660c0ca4e8001042e2b4218ac68f214e19a4a4186091b8236e2179d2111f6e17dc84a8b0885b31ad43af42a18b361a84150428d88920a32120c59b04810b4e7a88f4d0b3e3a32161c67f04e20932156c0b91e210a9e1c3831d1e9d0a96028805717e22fa489c42a18f4a42ba149c4d3087e3462146c67f04990a2e33f824d04ea4442054c2670cbe0b7485382a5015107c617c839704da178441382d303e20c6a131c1010b9102a68558a64801301140548abf0012164c1204009815205dc0048e99204502a60228a9b008a098c0bb90230c9202a41d08ac302fe295a144c6730eaa000419c40098a8201145639187239e2a342c2800901521e842c68ffe80130114265800916fd098e0228a6a84831e94043404586ee0904aa780450a82297410a871b1a6101161bb82411232461c1b9800914b60114122c591140109062818a031a6e199c1bb8177159e297c522810b11d62234a4c8a68842b199c34887490b0a45e447688e510ca407425287b90efa0b0c37290e68253553c56340a9801204a410a8a6b151a2b1c1c686910b0a132c0544215801204a41bb954f14ba0e5433385851d16009a054c81b11f623f44328361094a02f40bb85a903e6) (q (ReplayFast.packedGroup 6 0x2692011c16f12b1002e082800b007e250a005c105017e04c4005907b00a2015c6ca8395134d002e08280bf20f600943a48131017e041402b805500a2002c4d38b9d292e266421d866713ca1c4c8bc803b1a4a3c9416388ec801702fc0828fcd00ae3f2c20a80510076034402a8f2500a638fc01281310d4a011c011806d27ba382c01c813b0016136c68f886b047e08f43e680111de6005410c829b1b39002e02b8fcb00a638fc20a8051007603444b28fd700161f6c9338e6518b23f542b389348017014c71f87e50015009609880bf0d4a0414035805700aa011c010802500a2014c037803b029a19bc088813f023a45241f78df302f238fc7e68f251f96382c7798fc901a2105407a813b03fa08f41e393cf00ce1efc68f87ab10ae11741ee8463011e0fec80289d282f30534088839502f105360a6817b065e25c20bdc0551e4a014c71f806b00da0c2c1a6917682f30e441c6897319ce26120a6c391072a080c4f3413180ae041405f805100760464162817882333f3424c8fca822319bc09f806d00de268430f9014817f02fc2bf810a817f0414036806f017e04440a6817b134204644d2866f202a04fc30f4119817e04440a6817b020a04644f18a17026225c2101ca1712e105ee4f38119134d05e6028803b00ae015479384991e59053602b810500a202fc0888179134e360c01d805303a2077476491410b1a271c101814d0932391c737808d0c4603ec3f787cd0ff605a41bb90d91f7606cc8ad414d80d6015c037814d1fd505e608288c2829b168c0a6413180a200ec035805700da0c2c1a6833d02f104462cb8bf0817f041405f8389173a014402b81310bee525c229817b0222278c4dc89c323a6264a088d2290e4a044447c88f7111a437439f82070a92262c41589a8840f265c4e29021137505ee02880570262250402a806d00de04fc87b861e817f02fc4928119820a19bc09f914900de00941f7802100d60474028803b00ae015402380530232034424c8cbb1c863c9c7ed8ef5027603d420d823d279e143c0a6c5531fd904660bd8118827f008c012906f232a1c7c1c2857b28950466012806f07de45247ef8ef900ae3fac028803b00aa01b4037861f2002085c08c40bf820a014401d838900aa014c036806f124a1ee447d88f70ed202fc0a68027027e274410384991c8e3cb4189897101c2187c10589d8840f015c02a8053234a23244b880e113b104fe4738105071201b4037813f040e05ec30f42078d221d2c028803b00ae01542f689cb0b5a19841098feb1e5a127c103421380a200ec02b805509321254793820785820d2209fc7130ed21d2c08280510076015c02a804700a601b403785d907ee460c30f8d3f027e082c4818207042e3fac0688495227a1f043e787db1012084c10d875c84270414028803b00ae3fac06880551e4e1b5c2d7802304fa084c6c7924707d2368210dc05700aa008c036872f043627d4a46827f1b1d085e24c85db1e59081e1039248841717ec4648207893240020a6c3890f7223dc47388f9111a1a44028803b00d6015c0368179029a278c10389d701c20d32103c9cf0e321984035806d00de1764395861f0dae5144a7a839f130105361c4806b00ae0154392814d0e2639ec2fb86d70bda0b54a28883306ee081c8c6839f12f1081e8e189ca829b015c02a89d11cd246342fb85ed13b102fe4a8810525de24fc348810500a200ec02b872b017e05340bc806b00da0d341cf8d8913010536082805100ae360c0e88ec90e561a441c4806900da0edc1dd801105d6053487991a8829b0eec39583890c56199c80d89930452473c4b789c3073e01cc4c040bf87120414028803b00d201b405f814d05d617dc00882bb11a10536034806d05d61b5a05fc3890f7223e444688fb020a014401d806b00ae01b405f834f029a05e67cf84991f35053602b80550bee1cf441b8f2e817f04141fb87130e5616bc3b4869100a200ec3a0924906b223448c1814d093209f408280510076015402380bf0582377c4368b251df205e414d8da48407014401d805700a63fbc7268ffd1cee3b5c24c8ec6820b04143ac816f0f3d077e07f90e9030e25da0b7c59902150416085816f020a16643cf41058216077c082879b00d601bc2a982030ea215fc4a3801f15ae0592101c3832862080602b80530e0236fa082c10b03be1e6c2bf806b00aa014c0368389020a0d3c0b282ff1b89059649682010e4a1e0447c888d02ca40ca100c8af12e504160ef806b00de154c3cd805700aa014c036834f074e371439d8dbe803f007c0128969020905be0b781df9672042a0b7c9e302de275c0bdc69712a905be3cd89e50e5605bc4d189b9176a41744e1416f8f362794345872b00ae01445ce94971326114c4e18fbd1371059619e891282231c4c38b89ba8217015c029806b00de154c29d40e180ae015434b92c6807f1a94034806d05ba00fa063c6671196042a062c581218d030e0dd85f1037902be1768a3f0021000610080a10172166c8a5837d0dc60f3421393f503b2077c0e68753014219cc00086a108920b0c5ce828d0ae643c426f817b04ba004c61680c322ea1e241458cef004e44042a2890723d202cc75981b502220a8c46d86f9015e1da42fb913e81871834a3d40a18026166c350875301861124070914b09be0aac8ba879b23aa) (ReplayFast.packedGroup 6 0x2982028c05f20ba01c4530806b070a19f42788f7d031a00341c490bb25960bdc380870d01762dc45818b8f0d26414c3968fb9099623ec08f805110ca1514903930481771c94914924f206501c602f905d00d60e1433e84f900e213c47be818d001a0e2479083e30472324c79c407180be41740358071072a3c8476e8b1f1112025c7ba8b2a80e313e439285490e2e08e479c90d30b7e008c43988d3076201dc7908917127501ae548806b00e202ec5388f7d14bd02ee2c180c310ca037c05d870d2596297a06fc5830dde543c89340c391f6414a05dc43f0e4a160c1ca869320a63b7447c888910462234a2e86df09fe140405d8ce714bd02ee1c2867d22061d0c3a085450bee030c56584f1259600343808ae7017614fc0f1908e8187153462083172806088c11487f328c6214c53283fd001a4c145c2407180d62a442c183850cfa2ccc2788f7d031a4b2c006838914e22be488182f70e021c345c486931dba10fc63a903f1f721dfc2a2811f017614fa035ca910b060e3c76e888906c21dfc0358a71087e517427b86df0dce1bbc013856b282a292c39d81370d2649ec03885450a7a14fc2cb80bb150101c649c85a680d72a441c78edd0efe160c2b583850af602e48e080970de61bdc013941514962a0409b8693088602ec29f91e9193a030c0358070801b05d4139800c81770fd498284a314e213242bd80b927a2524204bc57b0ba5024e7b3857902ee164c37b856c80bf2a5c0498abd2992417402f8b3d02fe2c0408d886880bf024c2cc905d0e660e1455e8a970a9253243a684f900be046c83480970f2e4f8c1c480bb15c6213457540bb8e2e05fc19e903908e5017e2a4857b0152017c46f82ac81270e14a86857b040e02ec1018a71176e037c76e888928ba1bac04985ef06f1037e1c4838f09e22cc2049c43f176e26d44d8874d28ba157c27b86e709fe1404109854501262e1c983820b1569024ea2e850109fe10fc2af874d0d22024c06f4213976e084c5c384cb0d220142109c21329aa2eba109cbb7136a26c4105d0e90d1623ec049c8ad012609b413587ac840702ec103950d0af6080c27c820b0e3a086c41a90210ab62d644c8898f1702084c31b843b0c5e165c76e8eeb06c221ec47d90a7042e144428a85a50b4e0f6c0a184c901b647f44338ab505b6089c165421b841602ec103950d0af6222410d8b8104263b7210dcb1b042f152455e420b870a082a109c389071e13c458e420b8f4641bc55640bb84060e1405d85ef177d02ee1018bc704260e14a86857b16de2a44103867d0176085c1058b8c842f1d2c245421387120e3c2788b3c8417080c2bd8b6f15220e142cb87a3243241bc3798bbf1d5e45ba103c2070b06080c2c28b8d070a54342bd8b6f174a2af43d1921920de1bdc5df94d511322ad2103cabd070a54342bd8b81176e080c5e387a320de2c445ec88991731080e2bc950c817709943188637103645b447d40a981524a949e880b90af619f403e844a815302e42bd83851e2601c411292b6810729c416e83a501521cd42bd86a50cf60bb4041878724964e142799259017607e407f93270396096c35690c108961be40d391c081070e9405487350d3a4b142cc8137010647a458540bb8af649641d286a5095e4acc80881a709de26b430c80ba84030a0408e41078d4a0b7408341df94e21a943bd87a30cf615ec53181df0246297a0efc6a50ef61e8c538857b232227c20c6c39f09e1061e16b90ca830721e446d82b482431a94090400b80160a22019c00b006505ee005857282f3002c234416f801612a206ec00b01b9059600584ba829b002c5e8413f80163d7a09dc00b271104c600582e88223002c0c1400d80160032007c00b001d042e0058920820b002c5cd40ff801634ba07ac00b1a550386005881e817f002c5f0408f80160c02042c00b1a1501d60058cf080df002c677406d801633aa035c00b19a901a6005840a80cf002c65f40578016423202ac00b0109014e60787130939011e7258e230b46391a012c2bf070d008e3de85a480431c6c749400b808e0094011800b0af615e4010805319da26e40118047004a002c2bd85790042014c1cc8ced14f63c844e140538046011c012800b0af615e4010877b0726014c4d4858302ca26e2029c023008e0094005857b0af200841c9805312ea3c844bb405380460094005857b00d601bc2a980470af200841c9877b00ae014c09781650afe14ea010c96112be258c00fc3951e41002e0338023008e1dec0058351074d002e033802100d6009408e801f0046002c48c9239070624240dc877503a201546598bb31269019e00f80250f6e2464033802319da009a033c04712250156034806f0aea52dc2764051a0ce1df2023c06b00da0d3c41b805504023ec201fc583247900964a88025004600ee013872520c10096012832f0712008c1cf898120ee23dc473818d24610096011839500da01ac1a780230ef61e7c02b8055004e244c392871302ba471422c8f171f361d044a185f70bb617b449f401f82ea05dc085857f02c6008c00f802512ee03fc4e240258afe00944c1861d030e077c4be94f114ca03844ae4025871e3b7444485970049007e08581dd038a002c035850d0ea2002c035806900ae014c036806f2536251c27984ed003e45642bd83450d9a20fa012d03d00ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3f140308ead023605540308ead009e3f142d0850d1f75025e1e2947480cb16842cf8fbb05ea3efa030c0611f7e01947dd804f0b3a3f12032c0611f7e013c07781bf1cc63f0c0e381a51c1201940a380f7022e1f94054804f1f8a071c04b8dd280cb2cec032842f08f2435c27693ff19bd025e04687db0ffa24dc9f5406180c210d44e081370a5614a40a881c703923ebc6e980ef086a025c15e8010812f3ed412f800f04a617cc7c78fc71e3a0c3c83f4061837e398c2948fb5009e3f147dd8415038e374c06887f70fbe025c3ec8fb3078a1f347e181a91b360184a3a40a98352366a027c1cb009d01d61dd801080bb09f4090404f823a054c84f8e090a4a3efc2998fb5082e013c756814b0256075c0f18e631f5e03dc1d991611eaa02a403a8fb316763f1c02e89af0c0e1542095c0cd03c2374a08ec1e31ff503c620e8425082e03c42cf8fb31f8e3ed47e2847907da12b4300869f16d613aa08dc59f1f7d03fe0d28fc281e3105c20e8fb5079a3eca076c6a10441037e3529054819f192c14b82ae815f3ae414140a984be10bc0788042812f128400c4095903a418c3be40178cca1c541ba838f04d21a2c2fd90f9200a4f0492488f70796226c82191930b8a472c1ab8c13041e025417e80168127152441e4025812602a404b85bd00da009203ec4df0d3619c4412914480db1d5c155827704f205d426f869b0ce2165c036837d02f230b4183813320620fc437140258b7a024c54e80a9012e02bc09484df0d361124338879f228a1b3c13080cf00fa0092067d1bf26e100967df8d5b004902be2bd8537185a165c1be4097953a13e42d68097018619940678a8f14da02bc13489d5110d033e673817c818700344ff4097953a025c27c88e51e1202be0628a8e80f71e8c03d40a9815229b40498ac1006602ba054c0a9010502be4ff87a3024102a60548ac106ee34f430240a9801a2b1a04bd1c3158d024e54e809314fe118454784f90b7a28842fb9211295d024e54e807d8a92009a03dc00d015d01de03b8a9719ce0e0c006807b1522440c0978a9d13e2292c2c1941b0d2605141118229152a01f4388806b23824c5a03ed49f1cf501ee03b8383152e0e8c4524077801a0e0c16e86a505da01f403b810715261c7c4a691c114e2134c03d8433068e440c79d80a109d501ee33a871f05da1e3c3c58369286a35e4a2591bb079a08740958347220647ec79d807b21ad01f603b86a50bea2a4a03bc0770d4a01f4041c7a3015d01f654889f105c21a24133807d0106496c0978a4b0c0650b203ec6590b5a1d3421f92cf290d01de54886850ef61a9403b87a31f16180c47d889f25b6298c53840778cb216b451581df087e267c1ca941b205d01ae38b87151525017e3cd811a803b1c5c396874b0c5a0c3479c400d803a532400686a52a1a017c00e800d0d4a06743d1922680bf0074067800d0d4a0e143a88e292456047403e82730cfa0ac412c805501da05d40da401d801a1a941c2801d00be01ac2bc8a9100ee025c8374077803a01ac2bc8a91001a009c2bc8a9f0af615e44408a7280d701ac02f8027232200343528093023501ae02f801d01262a4202fc01d00be0034352950d0af22aa200ec01d00be0034352806b2a1a15ec53f406b801a01ac53885550d4a009c08d83d122ea29ba035c00d0d4a02a42cd800d0d4a0e143a8857b01724f448e080a90de61a8415693c7051a30b494681d9039a06ea00ec05f001a10fc32e801d09a601dc59b88a3117a216c23583dd00d62d2a03bc00d003a1554352838500ee297c04bc11b004d01de83780870afe297c269902121c23c245c88b46803b003432e827d09a61a2416e826d1146007445e88bb0b02216c40a8263294501c68258edc80df51cc45d405f804e017c2bc800d0ef61a94a86405f801a41f402f877b00d62a4a02fc00d0ef60e14035805f20fa2a7a035c00d0d4a0e142f7405f8e4a1a143bd86a50f4615247de858322e241bc8ce8a7480a3055c7c8400d80be15ac82e800d02fa15ac54e8051012e15ac673802700ee01ac1b78a6d071a15ac6738a6d012e29fc27c871f02e61a6c1c2867d0ea22aec393868f06be20644428f372042058c2bf806f0e7604dc0388787270a492c9d7805701fe1024801406b953a29fc0358ab280a315ac54e802700a201de2b58aa880a315242b58051151e213453f406b8a9222645cc8b1a80a31c5c2a4857b01722a3c1718ea31079003682e805f001a01dc01385970d360144037845502e601ac1c2867d0ea2152438b80c280a3025c06f838f00d615ac02880bb21763c841e440518b2e0e3c0288f2114f501de013800d00be417406f950b11fa0d8447b90dd11f221dc1c7806b04fa1c942a485b701760d0c1a0813508b608b47ba91730b7e01dc49181f723e104d609a8f211eea29ba09aca83183e29ca06fc5830b0a2a0c2c1835100d60e1433e8751004e451c38b854902e61a6c2bf845500de030e392838f0d26404c89b88fb0676429c038406f826e1cec0b9865304e205940378171026a12f49d1407185de11440478fb104460944a5e86a280a32c0c39683510d26404c19b83a711fe058c0f88223045243dc5e1400da0ba017c1c2867d00a2160c2c28071167e00345c74071872a01ac1c2867d0a921c5c03880c3001a2a0a061cacd067a1a4c89b407199ce) (ReplayFast.packedGroup 6 0x15ec011401f802e00344f5801b003a038400f8383002e00344f6867b0af625343bb83951dba222441a806d13dd007600b800d20ba27ca00dc0c3002f005c00d8a9d20ba005c03b8a5f0ad601ec54b8a81124e24ac00e401b802e4174548858300360dd41c78167214e092c1348a4b004e1c9491488f72086540417b8041152a1a2c16b82cb11c6088c19d8fb08083005c128905d1522160c00d837504d20e3c013922911ee410ca8086ef187a092c525873b152e059c85388130c6a00342da8a930cca061a00dd05d00ee297a00bc027002e15ec020867b001a008c02f87230e4e024c012801b1575024e00680a1002e010433d857b0046017c39387290ad6024c1e88a4928722a1a049ca5328722ad202fc7170af613e433d805f11b6235446e8813113e437443a8361106a08fc1ea8093013603242ad86a922e50326006857f01422a1499094671511026e2bd871f129a13bc8bf8a09230a0dcc106809b14ba1d94544409b801a1d4422480ec812715ec0128a8f232a14dc3d1405f8af619ec3a89033212a17dc049805f01921c7c4a691950d5a036c54787a30892273434d809a81b7461406d8b99160a16ca06dc00d01b5032600680250192036e05090c2819315fc39a8b99218a2f12049d0950bee40cc38b85490af613e41e8883501260b8c44283d509920a04a29901503ea0e84529405fa0661c5c2bd867b08b6017c22480c910e6223c11f947922e5032638b854909f23c242ad86370c5e01ec012895312ae0a0438f84ef232a060c44983730412428203dc00d0141017e19d87170af613e43a68a8f1926017c784855b0c6620b43e3405f8e2e21cc447823f22e60f5426494530741008e38b854909f23ce411c87250b0603fc10290d30046052443988d30992036c11f85170a2a42541ea841b01f2045412790310fce248c6b34041802e19ec82e857b00be009c2a48717155201ec54f804101922984349822104e90326332905d0a9219ec1a88123228e2a8c064869320ba2a8434b838f06ea09a41a88725001a1d449e0927f11a610ec84a824d0bee5164117827a8193046c34593c111a501ee00b857b00be009c82e8aa90e4a1c5c2a4867b001a25348ca914714c21e8c134838f04822a8434590f9278244dc47b88d30676410c84a8b4d0bee1ab447a8fb080bf4174499892f001a02842cc8a83264208f45518a61003b0e341324017803a41740138a73002e2aa402f879510d2451a00bc0270e2e152482e8933125e1c9460f8a830b2e01ec5fe914714c211541c78aa121f249ec00b88f90dde0d7c54f407ba0ba267c52686930441007603d8ce7003901ee073801f0192039c335843f14da09a4079802525aa01ea079c4f90e9a009c55d85af0e4e0a04347863881930074013905d01e5007606480e7004e160c7908549003a2c6c0dd8a4e81930324073905d02fa009c2a4805f109a05c42a4884d0e6645d49768b7d149215fc542817f059a099c82e86571d6e4652064c0e702fa009c269905d059a017c06440e7850e4174013891b123e296c2a483c901ce29fc079c05f10d1039e27c8583071e1c940ef8f39004616fc5b280f306820d0c26b80e6850f009c48d891f050e29fc12881de850f0e0c65c4025804a2aca140c02521c62a7213fc08b1d9509d66738a4c83e321bc1d981f0830f1a4c61f818684370ecc00842179c32085c10d83b107763d120a1c143028e3ad2138c2ed0b0e0042135ca6d14ba296c60f8a5e84cf19dc52e426584d20dd43a78687099e0b843da865f117a231c821881122d621048e58357285e10f4220844507820bf417d87a70a31098e7e88fd70b3e3aea12ec3471f521334806425787123b5c8ee83b128a23ea2128c77b0d4a1e8c02e424b87324fb4822856884831cdc2da423f8a9251a200dc71f232a006c3d1423d87460e0c0ba92f106d6192c3809112846f0bac04f423185da0f9400840e181c201da116c6a505d908967088fdf0a1e3fe2110c393067a44da051c0a303d1087615c8dd084370cec1b983b71c31085e70c8e9f075a0ecc79a40af89be02ba109c0fb1915083e5a18581165d082e5e5893083bf1c942c184f9176a152479c871721a616fc01183b103bd081e3d1804e8407149c72741f187563aaa0efcf21046107661a38fa883771c9427c85b128b905e647588f9235d01e6352807882e345d4544416582ba291a0a8c671086210e424241458ce2122209ac3b7009d046608c8dd6826304c4971412f87320be4396896c82571c4c47c88f7111a239c8f3893a80ff0bb403f4121870e461c02740678ac6019a047d08904ea023c19a411d89be4a1a067c643019d046e38a89e0808b1d6402240d981b2004208bc6a5048101ae035903681ff1d3431640f197be00945e640ef9c4a0a1c6ba40d195aa311a054c58329e501963cf87332075018620a8560809f013c71d806104de3822030c0ff1d5a01840328e631f86013c71d8fbf027a012c0d78d9b006e034c045916101e2188c94587ef0fe615543e68d670a324ea422d827d05be15f47aa906f0d3e3f1c87784c080cb06647e140619f863ab40278e3b0332398c07d80610a423ed42a2857f027a188c3f787f3035e1f343fd88531b36022c28c93a9251605a422d866b0aaa09a42be906f10c23ecc60985d112ce12d444a40619d5a01947e2404f809e)) (q (ReplayFast.packedGroup 6 0x79a017c14b09e205d498e802f03e606ac0fd836d02220dac12e86430c96194c10886f90e1a1324748805f013e0f3468e80c900d601f402185a91122239c078872f2145027e06a83d280d33eac2d08ea6805f052c04f802f27b6054a017c17509e24c7404280c9013e06142bf8671068e1d5c03e821123f20db43868069005e093434b909903a61e3481680e5040a42ec86190d90469074e25c91e9046d06160f681eb1ef64f6c8f481550a5250dc28f82eb219a434442a409f82ea4c7404280c90ce2061422d83470eae13a423f84df08ea074c0f680af013d074e1a381750afe074c0f882052176430c00187f483e33e547308ea71e2e366428c87cf0fe2188c1628e3703c2373a0e9c34702961d5c55481f72882027c7ca83671baa08e457d80d72311054e1a3902d01ca0e54a20414b8e660e8c89040f1868e081407883951f29050e26984cf0185043634d84e309aa3dea02cc99f003501461c6839501f101362c187668087000c0fa80f0800b085c1a38217009a0c2c02183b3075a054c9f08f5325823c146c380d3006e00141a7825b1cfa07f4028944703e2052c2cf93b91ec214cc7a440518086085c02692c100a2074c0da4051875a0872026c043075a0ecc6c38e2d027a034c01b83ad009e0ecc10b804d1e9a0c9c2f58347001a3d4c12d82550616148473e8f05294e3d22026c3ad009e0ecc2a285a305a63d2c7a780511cba01647a9842500990166363818680a30ecc1d681991bf604342878f4708f20852026c13d0096034c01b83b3075a022c02687d1276a359c02c8ee1048609f447a8f04809b1fcc3ff804d071634d2021c04300a20ee40278217030e0d1c99581ba80a300440c38043042e00440288f5b0d720d1c1d081ba81ab11e406440519e8a00442648051030e3bb476d94330441014619385a31eb9010e7548e8f1afa0a1400180db042e0d1c185924b270a01446f78e8f1afa035401b8401203217ac02181431c3a0b6c89d4051842e01441108f23068d07de4cf80ff000606ec027837f148603fc10f8b15288222fa0c0c6670006233483841798006013a07ec1831ffd02ee472901d0455028600183be806300c4020804586560002018c0312656028450f8a33099e1a1c00183e5046500c651a89e900621a642dd8a0f141900c60c3823080070dcc1bd8045030202ec13b800313da06ec0138a7314fe1c4c39285832366225c0bc82670dde058c4118a792586462c23682ff0712291c0ff928302ca0c241148a76800709dc0dd80270e2645e4472901d04f6009c389917911ca40740c0800321aa2aa2001c0270e2645e447288ed1eb211c421f901d11d62234411804506e61d240ba8f2309e2462c1a3838905ee3bac4ab944114b23ea46818e610e524f4c7598319062e00c43e385f70a8a515c07e826f0486155c8278e070bca07440f281af03ee000a13dc18104ee01141bd837313e627fc7758f23073909de0228373197102ee022803306f6060401383731e4627a419e83911972009c4ff9115017627c211ac39113d107fe62c81ff14ea291c33086aa830301141b980f5030202fc2b2910a841f08d4a6c40a98152083a136cf6f1dad0116022954f04ee103c32d837704da093c52e4045872a0ddc13b840f0d0a09ec022427786ee011413b8129072a1a4c13dc75b1a6109de34c827587420002136c377008a30a469841b9836a11fc0dc426b84da0e6c349835c84d3061c3ca421197420bc41084045808a2982133c58318e1099638d8a7084bb06ec02742579c9a094609b8251039606fc0e482d104b9094609b812d1c6a078c12b8fd480cb03dc43e93bc801b003403240f1801a03c2094c00d0251093e00682a0822f003408b4009801a0022125c00d15dd0906006868c847b00342e74239801a5092117c00d188d0886006918681670034059402f801a00ba10ac00d20e9083600692048413003481d4205801a2f9a0fac00d22a1077e006894e837700343cf4187801a1e920c1c00d0f4105fe0068b2c82fb00345464171801a2e7a0b3c00d179105260068b408247003455f4121801a2ef208ac00d162d04260068b1281ff00345f540f9801a2d52079c00d070d03b60068a5681cf003456340e1801a2a9a06dc00d13f903460068ab8819300342be40c3801a2d7204dc00d14f9024e006899480ff0034558407b801a2ee203bc00d153501b606a902a80cf4e3c0da405f801a1d541268009031603d413c810904ee019c93884ec808300342c9920480030034013805f00821664399806d0a9240ec1c4800102fe295c0098a4906ee09b434a90590dda23b44728b251e12291c41a905f228d0006006806d004e017c02080b314d6291475988d521ba239c8cd920d29b2296c0048a6714c2000441a8a5c80db00340138a4b153616ec52f405f804e017c22b8a4a80bf003402f8a6b004e1c943bd91ab228e140c82f94c704d5017e006802721361c94059805f2356451a02fc00d2136009c676850320be05dc92a83c9042a2922020ca6d28162962011d0cf11da227c432865b0b02133c98a87630dd6275200fc00d2249007600680d0803700340904017801a1e8403f400d803615ac00e8017001a27e200ec00d002e27c482e89f30036009c1e880a113dd006e00b801b001a27c200dc01d0036007c1c78017001a3c8401389ed0cf6) (q (ReplayFast.packedGroup 6 0x433c47690a714e2024c0244021804223dc4738115013500860108693072a441483b899f15c904562ea809b00061d7a010ca5b071e026c08a8a71041e247c48d802702421c949148021237a1524248812a8243026c52d802714de1c945c541158afe04542c1858514e204840b3845514dd059e5ab854116d9048604d8a5b0d1616e208aca5b0136415c5234109868e010c7d4405f8b32017a006c3a715ae003207fcad7074e098a07ac1b3029a002412e40c38376027a043ca030002045c00084d3099e030c0868200803f166400f8086800303c42c590b9041a0e8c00040ed836a406402b40b381da38fa006c1eb0166003471f81a501db09bc70540b3816603760dd8fd48167003456440959e663f5c1628de48127024c6a4898c80f75324019c0ff01da03d4019809501da059c03d84f9031a04243c280dd02e100ce01980ff01da03d40c692cb05ee08440708693068e010c39280b3103a23dc03b942b005e33ea019c0ff016600cc8bc88e5203a084483b403381da03d4019811514e103d61bf91f301ea0bfc0174115806603fc108872525960bdc3138a7281ff025407f818d022a22bc09040ed82f2009c05980ec82f30dfc00f817881db09cca1380ed021a039c01984f10712010c965897b0bbe085403f80d10bee19e437c870105fe43b210ac9ab04230e242784209837638d2103d40f020d0816591899b133a0f0a100ca5b130e26241e141ff803e041a04ac00306fe0972022c201036d010e04a8045012a00041d191d509e23c640214095804e0004102800328821c940ff9103040e430c34894d10129081e2a081ffa176510410280bb8baa000c05d875e821b1a94134406b8d4a01aa00bc6a5002d00ee086803a805f00bc01d40af815e00ea0fec6a5046105160a2803a8107020c01d41f78d4a081a098c1310075002e005803a82df05bc01d40dd81ba00ea0f8c705007507b63528fa483a744b401d41c1880a00ea0c7c2950075062e7fa803a827f04fc01d4035806a00ea0c3c6a51d310616182803a83074b8c01d4181994600ea0b6c37d00750596a22803a82c343ac01d415d8dc600ea0adc2830075054e352922a82a3450c01d414ba29600ea091d1450075047630a803a82231b2c01d40fd8d3600ea078c699007503a6339803a81cb19c401d40e38cda00ea06dc4e900750356272803a819f138c01d40bf89be00ea056c2e700750286273803a813f1b3c01d40998dae00ea042c2dd0109022638b823e810b000c8ec4083886a054203ec1571dcd01b632880ce809f1a1487c88fb113e429c165862b059202f435985e280830e4c050403b952e013c091804100da01f401d8bc680fb01b4027812300e62b02036c06d030e21a2036c24f0082048c001920d11ca3c240368089160101b60918003009e1c6c16c40418246013c0368041049e1c6c501807d0b762af203ec12315d60604571406d809e2b0401d8122809f048c001807d009e01b4091871b0ebe23b44328f590656093c59486950b260e042aa81230e9205b450187ff14b613ac58c87d10cce129421e846f1a8e41447d0407d809e048c38d875f11ca3c241278aa3106a2a22027c1230e36060c3af804f11ca407403e80850306020c1bf822b0461022627c80c515d5021659e8b4f0b06021203ec1230e361d7c472901d00da058c1c080850306013c0c1858d22164c048238e9906fe09c407e406d82461c6c036838100fa060c3af88e5203a02140c58e791cee1594811408386fe020a042d053169d01f6036832b0b26093c1c0817720be13ac58c8e6c80db048c38d806d09f201f427c81230e361d7c4728f090aba03142c18085133e2c42042c24f151101f63af88e51e12157406285831652093c5a7406d967a01b40648033046209a40c1406d82461c6c3af88e5203a01b48298bc70b3201b40ba8e7480db048c38d875f11ca40740368bc7220e267c580406d8afe017a035c67f0e8a2c9c246406380c6013a034c0892a7a02aa031c06302c6002400180e100ee2d94564812880c7000c1b9836900c63e541db8ebb031e01a499b820480d300dc00188212842036a031c373006e0da4001825f00c6086406d942101d2217a031c33b06e64cdca0f4037802201a46ce828500c60dcc7678ebb0f0e3f440ad81fb006e3f5c03581c7038238fc7328141125223cc62a406b9bae040424d84a1016e3f347e584290a6100de6ce80370f0e3f440ad8011038a073c0e58e650a5e3d0471f814105b602dc03684110a6101a61b98ecf1d7606a47ea406380c63e5202fc73307460822017c02f160e06ea021c2052176430c86c815d13d100be0ba8351029600bc1c48043035607440e681a9039202fc1a3805f1cc2373c6cc8e371e82032c07d81690ffe1f440b080c8808700bc1c4814b00be0d1c75381751cc200bc1a8804300d63eaa021c3471d4e05d43ab857f00d2167c7cf8fa305ea10d402181b308fe06246a880dd0d361b14190406b83ca078c6e78e37011a03ec04c816880bf51043499103040a51040ba875b217615dc02f88f711ce466c0b2405fa882133440d4043868e0d447308ea71b32381c04580d301ee05a43ff87d1015a116c06480430b1a3eac2cf8fa327b60902021cf9f0b1a01a2017c175005e1c041b581ab06e209e427880850192010c08e821101c62e82021c1ed0a6a) (ReplayFast.packedGroup 6 0xae00f81bb03c606bc0d980371c15006600c8045003e06ec0f080331b7a078c0158137025a0ecc1d8801128a2373a022c58d003e06ec00c8db103ca38fc0198e230092011401b4049803e06ec00c8db103ca38fc08980331c46013c70d81b71aea0ec471b87870192392c024804680a7022c07b87cd0ff64ea40b4827d06a2006a027c1d703b636c200cc01f006606ec00c81dd03ae388c71f8e4d033e00de1d6825c8033007c05e8033037600dc12e801903ce013c0d9825100a314940f3404f817a00cc3c6801f022600cc0db81bb017a079c003804f00a23aea027c01f022600cc0db80bd03ce06ec0278e650766004409b812d28a20ec4730404f803e06ec003804f1b3a014609b802f15ad013e2c6801f017a06ec00381370a6600bc064845b0a3236e43e78ad7023221247e88fcb08f213147e44019803e00dc12e8113006606ec00381e31c46386c02281b71aea00647258047009201362c680c88093116c23c809d0a1e390200cc0cd03c616342908e430032391c21a80488033126420a87df1b720064720845b012d012662f80c923d2463c9ed8475006a01d471b40458366393201bc01f022600cc0dd8373036a00dc0f18e231c36474404683b71c6e0ee400893bd00ca1f9c1a88375100e19541d38e25063e49347154037803e00cc05e81bb03ce00dc72d83ad1cc900de00f80330376011475d83b71f2a531401b4045803e03dc04680bd006606ec1a981690ffa1f94a028045075a3a9a022c01f03764b04a6280b68067007c0dd81fb03a2073c0e281cb006606ac0d281a904ba011471f8db11bd2386c6ba808d06a603dc06582bd204e00443fe87ff0fca1f44a0280ab00d238dc12d80ee808b007c01981ab04ba06a40d281c5039e07440fd81bb04de36bc7058deb1ae60d4c07d80cb057a409c00887fd0ffe1fc43e88213058a01a470382551bed00ce00f81cf03a206ec0198de31faa007c0dd81cb1c9a007c0dd81c51cee023407d804d04ba069c022900728061fbc3e687fb02d20d446d480cb002602aa022c1cb039e07e4290850d0c4100ce00f81bb039e072c0e281d10346068412e8033008a01240278e730f0e0ea4730404f803e068c12e81bb1c9a0136046864f01f61ff43f88391024d01266d98db11bc23d0432787870ffa373c3f88212808b007c12e81bb008a36cc6d88f41007d011600f825d037639dc2a2808d04ae00fe32781410ffa1fc462a4033803e037200ec003003900c600f84a724a2030a005c1770b22002a015c01f0376375a011c6670a59007e02f801e8043287c0298ae8803f001c0788274802f18fc323809e802709f400d400d88a6162431d4007800e003400f80e6801b008c0098007071e00c400681f529ca23dc86e817d106a0382006c01f000e005c010867f01721124006802b09110036019800c8057165c011801f008a00340d281f3004202e413e8031281e004c003847923fe0e3c34280e103be03442c1804d007e0b740278dab1c2e151c2a584d9044e0302006c01f281e0034024859700563dea024c021017219fc224800d091200c4011838f003e503c00980070b2e3dec2188049274606d2006c03100460e3c0098007001a01260b18b6501c10036022802108f2137427080b900460d4400f940f009203b40dc8d5102a64ab412982590bce165c181817b0266040c6e2800c809305cc0118351003e503c2cb861100564a7497d80fe808b008422480b9055a46dc019801f281e165c71a802b120e06f2019c4c90062008c1c78685000e07cc01f80e0804300c400f940f000203242698ffd01be1434010403182ee411c0ff80070046007ca0780450002050c154865d1a9a42b421d8d188047007c00380170066007ca0782dd0d1201740038017002603e402880230062052402290ad0002114ca43806f02fd00c627c858300e1008e21d90ad0292110c0bf8637087e160c000920f017223ec85382cf0202165c6d5401380ee001e00f8049002600c4003802315510126018800700065424472901d072a2d12018c0070006196c36f92e10e36004c5484007802600c43e9806b003e000c0fb940f002600c4554865b2a1223b447290a7203a0e540fe80b521fa0dfc2bf804921ee1154111800708c901ae009801f00622aa400187d32a12239480e92d315d2267c102404989f62992018c01f0006196ca0781f700621d8447688eb113e21dc0428689020e0b744518011290e132414f829d000202ec5978b370d860f540448b52806301cc00f80030cb61d8447690a712a60122009c031008a0004269800300d607dca078031008a09f40bb855500f20b9400981b30362026c7378f311b49026e0c390ac810f3cf4739401382ee45ec009407980061a24119406b8006196c04386a680631554001806b003603cca0781171406021c018822d05520b847a5406b821a081a022d1cf017211342bb875502ee49c412286f70dfe01ac03c8044812707cc0dc906c810b0434a078179020d008600084d304ae3ff408f82a92536165c0f68e348003026c000802114fd004e1548ffc800329c4001871b010a00043af88eb111a004ca4c88e51e122dc427c80c516b6475416c8a5a802702140018a710e3600043af88e51e1203c400983a115b220d456e4085821a045c10086870126021c538871b0109024e0868a5b04ca)))) (q (q (ReplayFast.packedGroup 6 0x478c000801923da00bc1178af119ae000c063825d07aa06ac0d88ec3010e034c2cf8e1300263a2200cc177204619243208a010eaa4f6c0f8803103f200a2007c01f000a06ec003801927b600843aa8a0102ee478c81181f104821904324818b0062003c014c12d0145008600f80190a8a160c10581f51522000c010920d133e239413580a8804307d42c285831bda01ec0104019803e00a42c2800304ba160c0048005037600cc00c859f0a92010454891ed15cd00ce00f80290b0a000c003820b23c647b40178aed025e2caa014c585000e07d48f191ed005e092a00cd007035606c40cf8ed1010e09fc709400980120064014801f006d00a600f8029003206ec6d4801f03760684016c0471c9900a600f8019000a06ec80680290032007c0df81bb026e13340ec4029803e006400281bb2646175c71a4019803e00240dd8015035206740d781b30032388c00f8005037606a40ce8ea11d4e2b7c0214019800a047c03381e8802b007c0dd8d810356064c0d2825d1aee35cc00a826f1ae9005607b81c9038e36746b88f4106a605a43fe87e518c6366496082c51b09002600f8005037607cc00c8029002a00246d58d75027216840aa850d1b49002600f8005037600cc2d0800908fe00b47234009803e06cc12e8005019205340044033803e00140dd8e4f005a007c07a80c8805b007c0d9819d0376001c04980b902aa154c95081808057010c7d54029803e00140f981bb1c6a4c8c21a931f1c99006600f81bb003200a40cc81951b5100a600f81bb003200a40ba802b033a0142015c01f03e600140dd93231c6a06f421a81890172006a014c19f033636a200cc01f023e07cc00281bb000e07a400c825d005200ac0d98dab027230342d08da527b6494423a80af0f0e333a015c00515f900a60d881ad1b51006600f81f3000a06ec1b9801900ce00549918dff1c6900661b981f3000a019c00f81f30376001c00a8e3501064e8a00ac1f3035e36ac09c85a105ea3692002c01f0376001c0198005003200540cc81af036200ac12e80291b0230346d38e271aee0134050847508f2036c07d8d9f007a107401691b5015e0362016c13d0096179411d83b700ae3662014c01f003200540d8825d000e06ec0d7802b000a00cc0d78199000e00b400b8029009a028406d83b70772398409d8010805b3b4472d8141009a022c62a845b007e1fbc75d87cd03ca3e5c9fb401781f600b200ac01f002e00640028033037600542c680c908b600e412e819f036601146b98d571bd5011684388cf0fde012423c80450a1e39cc0298da68093389c0298028808b399c0298d9e807300e42d1804508fe120c1b28225210d01161b981b503ba0dcc1d68062807309bc7094015803e005c00c8005006606ec6f8858d210e233c0648ec30fde116c23c84830f9a389c76680151f3a36f40ed8e5a802f007c00280330376005c1378df0802f007c00c858d0a36148c2908005023e00cc0dd800723a203248f480450072012402c890100ba017c1d8804f047a026400b8e3d036a0774059405981720164021405f823e4744480804f00ba3ac42e693b680bb014409a819f04de383c7088deb1bea105412385e880a309bc6b9404f800e039422d811f0912113c021830b133e1424092801b03ca07743f787f304fa1f348ad80b1066201846b84049803e06ec00c858d0a46146c8f480450072032422d80050a4200cc23f847508f20f4c7068049269201d2024c11f23a2001c0c780430616267c092801b0fde1fcc04787cd07761fb400881e503ba056c7cb8331084235ba022c32702be011201cc01f00321634064845b000a047c0dd91d10a4200cc7038f9b119e1fbc3e68039010201247cf90831b32014c00a8e6103b6373a024c8cf0fe61fbc0308dcf03b607947308f9500a60eb44ad81b31b3100e646787f310a61fbc4058039219a154c253850d1f3210447d68f9f078e174405285fd07c1006600f8019000a06ec023c26f1c2900de0dd8ed68033007c01981bb1dae007c00c8037035a09740dd8f6e80330064216801f02b206ec022c50d000e362c04c4019803e00dc0d6825d0032001401981bb263242dc075826d02ae01f40858045019a4e3c6f14045827a012c0228e731fca3bec80580fb007a092420f85e4808b04f40258e771fce3bf48078623083a02443f94037803e06ec02280371bc607945f24045800e172c1a38d23008a0594a134045800e172c03e8d2303a6006a01bc01f0032001408f8033037602f40f38037073e042201bc01f0376001400c8da90066047c05e81e7003e033409e81bb003609f461987cf074e1fc418581248033007c0dd81dd032e38bc12e4005803e06ec00c800503ae37a40cc8e4c800b007c00c81bb000a37a401b81af1c9900de00f8019037600146f480331c46001c72681b104ba00ac023804d0142036c1dc8135002204ec71b402b85ea241c216858d019200760c58144800b007c01981bb03c2078c0288251003e007401581bb03c600140d88e0b0766004409b812d28a20ec47034005803e06ec019825d036a053c0f18137075a001409a94511f29007600f8007037600cc0f18ebb1be200dc0d8825d026e00bc00e4037803e06ec09b81088057007c0dd803303c2078c028802b1be206bc01b402b806607840f18051005600de00f81bb04a1) (ReplayFast.packedGroup 5 0x6ac0194011800a003c001923111d6223401483470212010c079819f036206cc7538d991c0e398400c827d2392144c9d4400d801e000c00284910052004c2c1800d0346069c0c881ab1c2a36a473b808b01ee05ac3fe87ff0fe21f7446793eb1c9a071c6f1400d800e003c389800500220584000917911da3d6433380130afe00a4392800d1dae4c8c6b185a101aa00546d4846f00da10ec317815b043646a200ac007001e1c4c002801102c200048bc88eb111a004c0068ed70b3e315c2bf8e3500764e8c76b80a7036e0ec401681d51fa900360038029000a00440b0800d0191004600380130b0615fc0148725000a003c2fb802b0002008c2a2859f0b3a15242a78035002238d4018819f036600546f88e5b01164a3c07b810e8023001c0078029002615fc002802b00021c942fb80230b3e167401a8111002200f42c1849103560ebc02240359d063b4a015c007024602fc0a5816d04c20c8c15b910e80271c9400780130c4a42143be40138696003e0028597000e001400985450082003c01b80c9017e3dea007c013007e00142488545001e00ac80685830089004e020800f007e001401a80130616267c09b84550036011c0038151001e1a4c07e9009103623e444680d1004e080c08d815900fe00e409f8130802700d4020800f0026011e2c180e0808b3f540e181c9039a39dc7268de30b1e016c6da40418a82001201fc395001d00f638981ef205100e600380e301fa033c08e801e803340cc2a4801926721b6a01bc0c9000e00dc05f8004806f00d40d4800703f607e400b800501fa05b40ae816f185900d62cb80048067005c08440319c6a06c406a8437020a04446a8401f803e030a015c01f041100a600f825c804b007c5544021803e009200ec01f0251006600f80d6802f007c0dd400f803e039a004c01f1539001600f81bb000a003c806801f001200140dd80070192006400780050012032400f81bb23da004a004c00f001200140148017003e06ec22d80a7000e008400e81f9025a057c0ac8ed91c9e3eac70b88cf026a1fbc0cf80531cf1007625390cd0039008600f81bb1ffe40247bd81a50326385c73c81471f3a124c3e74017803e00a40078009000a06ec00380db014211d423c802b002e07e40d280311c9e07240e38020802f007c0dd8ed908f2001c00b8e4f026e00bc07f4017803e06ec01881b10332097400b8e788063385c7f490868057007c0dd8d6b000e47a4159918f1db23eac8aa8035026900a600f80050376003c80640219fae379415e809504a60042009c3470055003e00f800f00263a145544013803e003c00480050376001c2aa8a0102ee)) (q (ReplayFast.packedGroup 2 0x3a400180fd015a004402a8039019e070400f9371197a4bea008c007001a00740078005003600a41478185004a48c44768f590532004426480bf022200048ae83d5293a0082008c007001a0074002801b00520a3c0c280e901fa007c0fc8597264600ac0644003800e000c01781088007003c00180290022) (q (ReplayFast.packedGroup 1 0x9c001899f000e003c389800501fa006c00881830bee048c000917911d62234001800d0016009400990950011004e393904c8023001c002801b02a2) (ReplayFast.packedGroup 0 0x2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34371 : (runProg 6 (evenMask 217) (s34371,get4 s34371 0) p34371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h26 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7842 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5094,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u43 43),Z5998,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2674,(R Z7117 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z172 68),Z3733,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1087,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1087,Z1087⟩,⟨Z1966,Z6306,Z1966,Z1966⟩,⟨Z2806,(R Z7407 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3911 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5484,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6526,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),(R Z7566 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4412 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1535,Z5704,Z1535,Z1535⟩,⟨(R u48 Z2403 48),(R Z6792 u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3234 u64 64),Z7685,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z916 u90 90),Z5142,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1836 4),Z6078,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2717 u124 124),(R Z7198 u46 46),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1119,(R (R Z5392 u26 26) u90 90),Z1119,Z1119⟩,⟨Z1995,Z6362,Z1995,Z1995⟩,⟨(R u117 Z2846 117),Z7438,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4270 u26 26) u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1373,Z5530,Z1373,Z1373⟩,⟨(R u107 Z2220 107),(R Z6586 u46 46),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R Z7601 u46 46),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4540,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1592,(R Z5751 u124 124),Z1592,Z1592⟩,⟨(R u48 Z2463 48),(R Z6868 u64 64),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7723 u46 46),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z5190 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1883 53),Z6146,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2740 117),(R Z7271 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3829,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u23 Z1141 23),(R (R Z5414 u26 26) u90 90),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2026,(R Z6434 u46 46),Z2026,Z2026⟩,⟨Z2898,Z7466,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4298 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1412 32),Z5564,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u107 Z2240 107),(R Z6650 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3074 u64 64),Z7641,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4628,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5825 u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2576,(R Z6967 u46 46),Z2576,Z2576⟩,⟨Z3352,(R Z7763 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3677,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R (R Z5332 u26 26) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,Z6234,Z1931,Z1931⟩,⟨(R u53 Z2758 53),(R Z7352 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),Z5449,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2060,Z6487,Z2060,Z2060⟩,⟨(R u57 Z2918 57),Z7502,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z595,(R Z4332 u106 106),Z595,Z595⟩,⟨Z1475,(R Z5666 u106 106),Z1475,Z1475⟩,⟨(R Z2320 u46 46),(R (R Z6698 u46 46) u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7657,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4720,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1735,Z5864,Z1735,Z1735⟩,⟨Z2636,(R Z7030 u64 64),Z2636,Z2636⟩,⟨Z3412,(R Z7808 u46 46),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7847 u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),Z5104,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1802 107),Z6018,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2691,(R Z7136 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z176 1),Z3739,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1098,(R (R Z5369 u26 26) u90 90),Z1098,Z1098⟩,⟨Z1973,Z6318,Z1973,Z1973⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7422 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4128 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u90 90),(R Z5496 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2126 121),Z6538,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),Z7575,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4471,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1553,(R (R Z5714 u106 106) u124 124),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6821,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3244,Z7691,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z935 23),(R Z5153 u106 106),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u68 Z1851 68),Z6094,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z7221,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z238,Z3787,Z238,Z238⟩,⟨Z1123,(R (R Z5396 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2005,(R Z6386 u46 46),Z2005,Z2005⟩,⟨(R Z2880 u64 64),Z7444,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z520 79),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1377,Z5538,Z1377,Z1377⟩,⟨(R u107 Z2224 107),Z6602,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3003 57),Z7618,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4560 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1607 32),(R Z5774 u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R Z6880 u46 46) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3318,(R (R Z7729 u46 46) u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z5316 u26 26) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z6162,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z7284,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,⟨(R u23 Z1150 23),Z5419,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2030,Z6450,Z2030,Z2030⟩,⟨Z2903,(R Z7473 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4303 u26 26) u90 90) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5575,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2254 48),Z6662,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7645,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4674,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1668 1),(R Z5835 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2600,Z6976,Z2600,Z2600⟩,⟨Z3359,(R Z7775 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3689,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5337 u26 26) u90 90) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1943,Z6250,Z1943,Z1943⟩,⟨(R u53 Z2762 53),(R Z7382 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,Z5456,Z1224,Z1224⟩,⟨Z2072,Z6494,Z2072,Z2072⟩,⟨(R u57 Z2922 57),(R Z7511 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4352,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1495,(R Z5670 u106 106),Z1495,Z1495⟩,⟨Z2330,(R Z6706 u64 64),Z2330,Z2330⟩,⟨Z3198,(R Z7666 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5073 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1750,Z5871,Z1750,Z1750⟩,⟨Z2649,(R Z7052 u64 64),Z2649,Z2649⟩,⟨Z3418,(R Z7816 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3528,(R Z7852 u64 64),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),Z5111,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1818,Z6042,Z1818,Z1818⟩,⟨Z2698,(R Z7162 u64 64),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z188 1),Z3759,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1105,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1105,Z1105⟩,⟨Z1977,(R Z6334 u46 46),Z1977,Z1977⟩,⟨(R u53 Z2820 53),Z7427,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R (R Z4254 u26 26) u90 90),Z436,Z436⟩,⟨Z1347,Z5505,Z1347,Z1347⟩,⟨(R Z2157 u46 46),(R Z6554 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,Z7582,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z681 78),Z4499,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5730,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u79 Z2442 79),(R Z6828 u64 64),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3258,Z7699,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u87 87),Z5166,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1859 68),Z6110,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R Z7237 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3803,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1127,(R (R Z5406 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2010,Z6402,Z2010,Z2010⟩,⟨(R Z2884 u64 64),Z7454,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4282 u26 26) u90 90),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1389,(R Z5547 u106 106),Z1389,Z1389⟩,⟨(R u107 Z2232 107),Z6618,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3036 121),(R (R Z7629 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4573 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1612 32),(R (R Z5780 u106 106) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3327,(R Z7744 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5322 u26 26) u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6182,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),(R Z7292 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u23 Z1154 23),Z5427,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u48 Z2041 48),Z6458,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2907,(R Z7482 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4308 u26 26) u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R Z5584 u124 124),Z1447,Z1447⟩,⟨(R Z2266 u43 43),(R Z6672 u64 64),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7649,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4688,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6992,Z2607,Z2607⟩,⟨Z3376,(R Z7790 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u46 46),Z6266,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2782 117),Z7389,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3879,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5463,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z2080 u112 112),Z6502,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2929 57),(R Z7530 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4364,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1499,(R Z5684 u124 124),Z1499,Z1499⟩,⟨Z2346,(R Z6730 u64 64),Z2346,Z2346⟩,⟨Z3205,Z7676,Z3205,Z3205⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5078 u26 26) u90 90) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1763 u106 106),Z5962,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R Z7081 u64 64),Z2662,Z2662⟩,⟨Z3425,(R Z7831 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z911 u90 90),Z5134,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1828 4),Z6058,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2713 u124 124),(R Z7172 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,(R (R (R (R Z5379 u26 26) u90 90) u106 106) u124 124),Z1113,Z1113⟩,⟨Z1984,(R Z6348 u64 64),Z1984,Z1984⟩,⟨(R u117 Z2834 117),Z7432,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z4260 u26 26) u90 90),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1364,Z5521,Z1364,Z1364⟩,⟨(R Z2162 u46 46),(R Z6568 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),Z7588,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4512,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,(R Z5744 u124 124),Z1566,Z1566⟩,⟨(R u107 (R u79 Z2446 79) 107),(R Z6838 u64 64),(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨Z3263,(R Z7711 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u87 87),(R Z5184 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1864 68),Z6126,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z7248,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3823,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u23 Z1134 23),(R (R Z5410 u26 26) u90 90),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2021,Z6418,Z2021,Z2021⟩,⟨Z2893,Z7459,Z2893,Z2893⟩⟩,⟨⟨Z546,(R (R Z4291 u26 26) u90 90),Z546,Z546⟩,⟨Z1393,Z5560,Z1393,Z1393⟩,⟨(R u107 Z2236 107),Z6634,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 Z3040 121),Z7635,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4580 u106 106) u124 124),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1620 32),(R (R Z5786 u106 106) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6937,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,(R Z7755 u46 46),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3671,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1008 68),(R (R Z5326 u26 26) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6210,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z7305,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u23 Z1186 23),Z5443,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u48 Z2050 48),(R Z6477 u46 46),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2911,(R Z7487 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4312 u26 26) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5659,Z1470,Z1470⟩,⟨Z2310,(R Z6686 u64 64),Z2310,Z2310⟩,⟨Z3158,Z7653,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z745 79),Z4704,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1723,Z5859,Z1723,Z1723⟩,⟨Z2613,(R Z7015 u64 64),Z2613,Z2613⟩,⟨Z3384,(R Z7799 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3712,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),(R (R Z5359 u26 26) u90 90),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,Z6286,Z1961,Z1961⟩,⟨(R u117 Z2786 117),(R Z7396 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3883,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z5470 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2089 57),Z6514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z7556 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4400,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1509,Z5698,Z1509,Z1509⟩,⟨(R u78 Z2384 78),Z6781,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3209,(R Z7681 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5084 u26 26) u90 90),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1787 u43 43),Z5982,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2667,Z7107,Z2667,Z2667⟩,⟨Z3441,(R Z7836 u64 64),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7843 u46 46),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5098,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1796 107),Z6006,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2677,Z7119,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z173 68),Z3735,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1088,(R (R Z5365 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨(R u53 Z2807 53),(R Z7410 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3950,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5485 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6529 u64 64),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2939 121),Z7567,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4416,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u78 Z1536 78),(R Z5705 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2404 48),(R Z6805 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3235 u64 64),(R Z7686 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5143,Z917,Z917⟩,⟨(R u4 Z1837 4),Z6082,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2718 u124 124),(R Z7201 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1120,(R (R Z5393 u26 26) u90 90),Z1120,Z1120⟩,⟨Z1998,Z6370,Z1998,Z1998⟩,⟨(R Z2857 u87 87),Z7439,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R (R Z4271 u26 26) u90 90),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1374,Z5534,Z1374,Z1374⟩,⟨(R u107 Z2221 107),Z6590,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z2999,Z7602,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z690 78),(R Z4544 u124 124),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u79 Z1595 79),(R Z5763 u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u48 Z2472 48),Z6869,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7726 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R Z5191 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6150,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),(R Z7277 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z316 79),Z3830,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u23 Z1143 23),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2027,Z6438,Z2027,Z2027⟩,⟨Z2900,(R Z7467 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4300 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1413 32),Z5565,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u107 Z2241 107),Z6654,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3075 u64 64),(R Z7642 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4640 u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5829 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2581,(R Z6970 u64 64),Z2581,Z2581⟩,⟨Z3353,(R (R Z7765 u46 46) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3682,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),(R (R Z5334 u26 26) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1936,Z6238,Z1936,Z1936⟩,⟨(R u53 Z2759 53),(R Z7361 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),Z5450,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2062,(R Z6490 u64 64),Z2062,Z2062⟩,⟨(R u57 Z2919 57),Z7503,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z599,Z4340,Z599,Z599⟩,⟨Z1476,(R Z5667 u106 106),Z1476,Z1476⟩,⟨Z2322,(R (R Z6700 u46 46) u64 64),Z2322,Z2322⟩,⟨(R Z3183 u46 46),Z7658,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4724 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1736,(R Z5866 u124 124),Z1736,Z1736⟩,⟨Z2639,(R (R Z7033 u46 46) u64 64),Z2639,Z2639⟩,⟨Z3413,Z7809,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7848 u64 64),(R u1 Z11 1)⟩,⟨Z859,(R Z5105 u106 106),Z859,Z859⟩,⟨(R u107 Z1805 107),(R Z6026 u64 64),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2692,(R Z7144 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z180 1),Z3741,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1100,(R (R (R Z5370 u26 26) u90 90) u124 124),Z1100,Z1100⟩,⟨Z1974,Z6322,Z1974,Z1974⟩,⟨(R u53 Z2817 53),Z7423,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4130,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨(R u121 Z2128 121),Z6542,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),Z7576,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4476 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1554 32),(R Z5716 u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u107 Z2439 107),Z6823,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3245,Z7692,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z941,(R (R Z5154 u106 106) u124 124),Z941,Z941⟩,⟨(R u68 Z1853 68),(R Z6098 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z7226 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3789,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1124,(R (R Z5403 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2007,Z6390,Z2007,Z2007⟩,⟨(R Z2881 u64 64),Z7448,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1381,(R Z5539 u124 124),Z1381,Z1381⟩,⟨(R u107 Z2225 107),Z6606,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z3010 57),(R Z7619 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4566 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1608 32),(R Z5775 u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z6882 u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3319,(R Z7731 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3637,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5317 u26 26) u90 90) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R Z6166 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),(R Z7286 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3835,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1151 23),(R Z5421 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u48 Z2032 48),Z6453,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2904,(R Z7475 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4304 u26 26) u90 90) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1444 u90 90) u124 124),Z5576,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u48 Z2255 48),Z6666,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7646,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4676,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1672 1),(R Z5836 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2601,(R Z6978 u46 46),Z2601,Z2601⟩,⟨Z3372,(R Z7781 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3690,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R Z5338 u26 26) u90 90),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R Z1945 u46 46),Z6254,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2763 53),Z7383,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5460,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2077 u112 112),Z6495,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2926 57),Z7514,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4354,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1496,Z5681,Z1496,Z1496⟩,⟨Z2342,(R Z6708 u64 64),Z2342,Z2342⟩,⟨Z3199,(R Z7672 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5074 u26 26) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1760 u106 106),(R Z5872 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R Z7067 u64 64),Z2658,Z2658⟩,⟨Z3420,(R Z7822 u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z5112 u124 124),Z887,Z887⟩,⟨(R u4 Z1822 4),Z6046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,(R Z7166 u64 64),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z192 1),Z3760,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1107,(R (R (R Z5376 u26 26) u90 90) u106 106),Z1107,Z1107⟩,⟨Z1978,Z6338,Z1978,Z1978⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7428,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z440,(R (R Z4256 u26 26) u90 90),Z440,Z440⟩,⟨Z1349,(R Z5506 u124 124),Z1349,Z1349⟩,⟨(R Z2158 u46 46),Z6558,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2947 57),Z7585,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4504 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1560 32),Z5739,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u79 Z2443 79),Z6831,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3259,(R Z7701 u46 46),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u87 87),Z5168,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),Z6114,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),Z7238,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3805,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1128,(R (R Z5407 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2012,Z6406,Z2012,Z2012⟩,⟨(R Z2885 u64 64),Z7455,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R (R Z4283 u26 26) u90 90),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨Z1390,(R (R Z5548 u106 106) u124 124),Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6622,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7631 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4574 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1614 32),(R Z5782 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6931 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5323 u26 26) u90 90),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z6190,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7295,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u23 Z1155 23),(R Z5428 u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u48 Z2044 48),Z6462,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2908,(R Z7483 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4309 u26 26) u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,(R Z5585 u124 124),Z1450,Z1450⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6674 u46 46),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7650,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1706,Z5856,Z1706,Z1706⟩,⟨Z2608,(R Z7000 u64 64),Z2608,Z2608⟩,⟨Z3378,(R Z7791 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3707,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),(R (R Z5355 u26 26) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6270,Z1951,Z1951⟩,⟨(R u117 Z2783 117),(R Z7391 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5465 u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2081 u112 112),Z6506,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2930 121),(R Z7538 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4368,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1500,Z5693,Z1500,Z1500⟩,⟨Z2347,(R Z6747 u64 64),Z2347,Z2347⟩,⟨Z3206,(R Z7677 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z758,(R (R Z5080 u26 26) u90 90),Z758,Z758⟩,⟨(R Z1764 u106 106),Z5966,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z7087,Z2663,Z2663⟩,⟨Z3427,(R Z7832 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,(R Z5135 u124 124),Z913,Z913⟩,⟨(R u4 Z1831 4),Z6062,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2714 u124 124),(R Z7187 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1114,Z1114⟩,⟨Z1986,Z6350,Z1986,Z1986⟩,⟨(R u117 Z2835 117),(R Z7433 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4265 u26 26) u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1367,Z5524,Z1367,Z1367⟩,⟨(R u107 Z2216 107),Z6570,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2952 57),Z7594,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4521,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u23 Z1568 23),Z5745,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u79 Z2447 79),(R Z6847 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3292,(R Z7717 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3614,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z5185,Z970,Z970⟩,⟨Z1871,Z6130,Z1871,Z1871⟩,⟨(R u117 Z2737 117),(R Z7256 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3826,Z277,Z277⟩,⟨(R u23 Z1135 23),(R (R Z5411 u26 26) u90 90),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2022,Z6422,Z2022,Z2022⟩,⟨Z2894,(R Z7460 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4294 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z5561,Z1394,Z1394⟩,⟨(R u107 Z2237 107),(R Z6638 u46 46),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 (R u107 Z3041 107) 121),Z7637,(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4584 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1623 32),(R (R Z5787 u106 106) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6940,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3672,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z5328 u26 26) u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,Z6214,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R Z7306 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5444 u106 106),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2053,(R Z6478 u46 46),Z2053,Z2053⟩,⟨(R u57 Z2914 57),(R Z7488 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4314,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,(R Z5660 u124 124),Z1471,Z1471⟩,⟨(R Z2316 u46 46),(R Z6688 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7654,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4706,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1726,(R Z5860 u124 124),Z1726,Z1726⟩,⟨Z2623,(R Z7021 u64 64),Z2623,Z2623⟩,⟨Z3385,(R Z7802 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z5360 u26 26) u90 90) u124 124),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1962,Z6294,Z1962,Z1962⟩,⟨(R u117 Z2787 117),(R Z7397 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5472 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2091 57),(R Z6517 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2935 121),(R Z7560 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4406,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1515 32),(R Z5699 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u78 Z2394 78),Z6782,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3211,(R Z7682 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R (R Z5085 u26 26) u90 90) u124 124),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1788,Z5986,Z1788,Z1788⟩,⟨Z2668,Z7108,Z2668,Z2668⟩,⟨Z3443,(R Z7837 u46 46),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7844 u46 46),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5099 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z6010,Z1797,Z1797⟩,⟨Z2678,(R Z7124 u46 46),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z174 68),Z3737,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1090,(R (R Z5367 u26 26) u90 90),Z1090,Z1090⟩,⟨Z1971,Z6314,Z1971,Z1971⟩,⟨(R u53 Z2808 53),Z7414,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3963 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5494,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6530 u64 64),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2940 121),Z7568,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z638 79),Z4420,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u78 Z1546 78),(R Z5712 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2409 48),(R Z6817 u64 64),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3237,(R Z7687 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3577,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z922 23),Z5144,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u4 Z1838 4),(R Z6086 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R Z7214 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3784,Z225,Z225⟩,⟨Z1121,(R (R (R Z5394 u26 26) u90 90) u124 124),Z1121,Z1121⟩,⟨Z2001,Z6378,Z2001,Z2001⟩,⟨Z2859,(R Z7440 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R (R Z4272 u26 26) u90 90),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1375,Z5536,Z1375,Z1375⟩,⟨(R u107 Z2222 107),(R Z6597 u64 64),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3000 57),(R Z7604 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4548,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u79 Z1598 79),(R Z5764 u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6873 u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7727 u46 46),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5313 u26 26) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),(R Z6154 u46 46),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2742 117),Z7278,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u79 Z322 79),Z3831,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u23 Z1146 23),(R (R (R Z5416 u26 26) u90 90) u124 124),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2028,Z6442,Z2028,Z2028⟩,⟨Z2901,(R Z7470 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4301 u26 26) u90 90) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5573,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2242,(R Z6658 u46 46),Z2242,Z2242⟩,⟨(R Z3077 u64 64),Z7643,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z4644,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1659,Z5833,Z1659,Z1659⟩,⟨Z2582,Z6972,Z2582,Z2582⟩,⟨Z3355,(R Z7767 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3684,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1023,(R (R Z5335 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1937,Z6242,Z1937,Z1937⟩,⟨(R u53 Z2760 53),(R Z7369 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),(R Z5451 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2066,(R Z6492 u64 64),Z2066,Z2066⟩,⟨(R u57 Z2920 57),Z7504,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z618,Z4346,Z618,Z618⟩,⟨Z1484,(R Z5668 u106 106),Z1484,Z1484⟩,⟨Z2323,Z6702,Z2323,Z2323⟩,⟨Z3196,(R Z7659 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),(R Z4728 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1738,(R Z5867 u124 124),Z1738,Z1738⟩,⟨Z2645,(R Z7035 u64 64),Z2645,Z2645⟩,⟨Z3415,(R Z7811 u64 64),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R (R Z7850 u46 46) u64 64),(R u1 Z12 1)⟩,⟨Z864,Z5107,Z864,Z864⟩,⟨(R u107 Z1808 107),(R Z6028 u64 64),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2693,(R Z7151 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z186 1),Z3756,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1101,(R (R Z5371 u26 26) u90 90),Z1101,Z1101⟩,⟨Z1975,Z6326,Z1975,Z1975⟩,⟨(R u53 Z2818 53),Z7424,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4134,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1342,(R Z5500 u124 124),Z1342,Z1342⟩,⟨Z2145,Z6546,Z2145,Z2145⟩,⟨(R u121 Z2944 121),(R Z7577 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4481,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5728,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z6825 u46 46),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3246,Z7694,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,(R Z5155 u106 106),Z952,Z952⟩,⟨(R u68 Z1854 68),(R Z6100 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z7228,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3799,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1125,(R (R Z5404 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2008,Z6394,Z2008,Z2008⟩,⟨Z2882,(R Z7452 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),(R (R (R Z4276 u26 26) u90 90) u106 106),(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨Z1387,Z5540,Z1387,Z1387⟩,⟨(R u107 Z2226 107),Z6610,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3012 57),(R Z7622 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4568 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1609 32),(R (R Z5776 u106 106) u124 124),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7732 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5319 u26 26) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z6170,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),(R (R Z7289 u46 46) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3837,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u23 Z1152 23),Z5423,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2033,Z6454,Z2033,Z2033⟩,⟨Z2905,(R Z7478 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4306 u26 26) u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5577,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2259 48),(R Z6669 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7647,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4679,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u65 Z1689 65),Z5837,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z6981 u64 64),Z2602,Z2602⟩,⟨Z3373,(R Z7786 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5339 u26 26) u90 90),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1947,Z6258,Z1947,Z1947⟩,⟨(R u117 Z2780 117),Z7385,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5461 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R Z2078 u112 112),Z6497,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2927 57),(R Z7518 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4358 u124 124),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1497,Z5682,Z1497,Z1497⟩,⟨Z2344,(R Z6710 u64 64),Z2344,Z2344⟩,⟨Z3200,Z7673,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5076 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1761,Z5903,Z1761,Z1761⟩,⟨Z2660,Z7070,Z2660,Z2660⟩,⟨Z3422,(R Z7826 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3536,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z888 u26 26),Z5113,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u4 Z1825 4),Z6050,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,(R (R Z7169 u46 46) u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u1 Z193 1),Z3761,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1108,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1108,Z1108⟩,⟨Z1981,Z6342,Z1981,Z1981⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7429,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R Z4258 u26 26) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1358,(R Z5507 u124 124),Z1358,Z1358⟩,⟨(R Z2159 u46 46),Z6562,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),Z7586,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4505,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5741,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u107 Z2444 107),Z6832,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3260,(R Z7704 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3601,Z35,Z35⟩,⟨Z967,(R Z5169 u124 124),Z967,Z967⟩,⟨(R u68 Z1862 68),Z6118,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2732 53),Z7242,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3806,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u23 Z1131 23),(R (R Z5408 u26 26) u90 90),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2013,Z6410,Z2013,Z2013⟩,⟨Z2891,Z7456,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4284 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1391,(R Z5549 u106 106),Z1391,Z1391⟩,⟨(R u107 Z2234 107),(R Z6626 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z3038 121),Z7633,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4575 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1617 32),(R (R Z5783 u106 106) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6934,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3333,(R Z7753 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5324 u26 26) u90 90) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z6202,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),Z7301,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨(R u48 Z2045 48),Z6470,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2909,(R Z7484 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4310 u26 26) u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨Z2295,Z6678,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4694,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1712,(R Z5857 u124 124),Z1712,Z1712⟩,⟨Z2609,(R Z7005 u46 46),Z2609,Z2609⟩,⟨Z3380,(R (R Z7793 u46 46) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3708,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R (R Z5357 u26 26) u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1952,Z6274,Z1952,Z1952⟩,⟨(R u117 Z2784 117),(R Z7392 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),(R Z5468 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2082 u112 112),Z6510,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2932 121),(R Z7551 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4376,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1502 32),Z5694,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2382,(R Z6763 u64 64),Z2382,Z2382⟩,⟨Z3207,(R Z7678 u46 46),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5082 u26 26) u90 90),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1765,Z5970,Z1765,Z1765⟩,⟨Z2665,(R Z7094 u64 64),Z2665,Z2665⟩,⟨Z3428,(R Z7833 u46 46),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u90 90),Z5137,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1833 4),Z6070,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2715,Z7193,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,(R (R (R Z5381 u26 26) u90 90) u106 106),Z1116,Z1116⟩,⟨Z1988,Z6354,Z1988,Z1988⟩,⟨(R u117 Z2843 117),Z7434,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4266 u26 26) u90 90),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1368,Z5528,Z1368,Z1368⟩,⟨(R u107 Z2217 107),Z6578,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2954 57),(R Z7596 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4523,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u23 Z1571 23),Z5748,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u48 Z2459 48),(R Z6855 u64 64),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7719 u46 46),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3615,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z5188,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z6138,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z7259,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,Z3827,Z281,Z281⟩,⟨(R u23 Z1137 23),(R (R (R Z5412 u26 26) u90 90) u124 124),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2024,Z6426,Z2024,Z2024⟩,⟨Z2895,Z7461,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4295 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1401 32),Z5562,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u107 Z2238 107),Z6642,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3072,Z7638,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z704 78),(R Z4587 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5788 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2560,(R Z6945 u64 64),Z2560,Z2560⟩,⟨Z3341,(R Z7759 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3674,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R (R Z5329 u26 26) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1925,(R Z6218 u46 46),Z1925,Z1925⟩,⟨(R u53 Z2756 53),Z7333,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5446,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨Z2057,Z6482,Z2057,Z2057⟩,⟨(R u57 Z2916 57),(R Z7500 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4316,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z5661,Z1472,Z1472⟩,⟨(R Z2318 u46 46),(R Z6690 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3180 u64 64),Z7655,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4708,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1729,(R Z5861 u124 124),Z1729,Z1729⟩,⟨Z2634,(R Z7023 u46 46),Z2634,Z2634⟩,⟨Z3386,Z7803,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1076,(R (R Z5361 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z7401,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3885,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1254 57),Z5482,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2093 57),(R Z6518 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2936 121),(R (R Z7563 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4408,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1525 u14 14) u26 26),(R Z5702 u124 124),(R (R Z1525 u14 14) u26 26),(R (R Z1525 u14 14) u26 26)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6784,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3232 u64 64),(R Z7683 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5086 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),Z5990,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2670,Z7109,Z2670,Z2670⟩,⟨Z3445,(R (R Z7839 u46 46) u64 64),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R (R Z7845 u46 46) u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z851 65),Z5103,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),(R Z6014 u46 46),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2681,(R Z7127 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z175,Z3738,Z175,Z175⟩,⟨Z1093,(R (R Z5368 u26 26) u90 90),Z1093,Z1093⟩,⟨Z1972,Z6316,Z1972,Z1972⟩,⟨(R u53 Z2809 53),(R Z7419 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4126 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5495,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6534,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2941 121),(R Z7574 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4469,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5713 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2415,Z6819,Z2415,Z2415⟩,⟨Z3242,Z7688,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z924 23),(R Z5152 u106 106),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u68 Z1848 68),Z6090,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),Z7217,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3786,Z228,Z228⟩,⟨Z1122,(R (R Z5395 u26 26) u90 90),Z1122,Z1122⟩,⟨Z2004,Z6382,Z2004,Z2004⟩,⟨Z2878,(R Z7443 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R (R Z4273 u26 26) u90 90) u106 106),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1376,Z5537,Z1376,Z1376⟩,⟨(R u107 Z2223 107),(R Z6598 u64 64),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3001 57),(R Z7617 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4552,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5765 u106 106) u124 124),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6877 u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3317,(R Z7728 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R u4 Z984 4),(R (R Z5315 u26 26) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),Z6158,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2743 117),(R Z7282 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3832,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1148 23),(R (R Z5417 u26 26) u90 90),(R u23 Z1148 23),(R u23 Z1148 23)⟩,⟨Z2029,(R Z6446 u64 64),Z2029,Z2029⟩,⟨Z2902,Z7472,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4302 u26 26) u90 90) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5574 u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2253 48),Z6661,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3078 u64 64),Z7644,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),Z4648,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),Z5834,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6973,Z2585,Z2585⟩,⟨Z3357,(R Z7768 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3686,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5336 u26 26) u90 90),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1940,Z6246,Z1940,Z1940⟩,⟨(R u53 Z2761 53),(R Z7376 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1221,(R Z5454 u106 106),Z1221,Z1221⟩,⟨Z2068,Z6493,Z2068,Z2068⟩,⟨(R u57 Z2921 57),Z7510,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z619,Z4350,Z619,Z619⟩,⟨Z1487,(R (R Z5669 u106 106) u124 124),Z1487,Z1487⟩,⟨Z2325,(R Z6705 u64 64),Z2325,Z2325⟩,⟨Z3197,(R Z7663 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),Z4732,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1744,(R Z5869 u124 124),Z1744,Z1744⟩,⟨Z2646,(R Z7036 u64 64),Z2646,Z2646⟩,⟨Z3417,(R (R Z7814 u46 46) u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3527,(R (R Z7851 u46 46) u64 64),(R u1 Z14 1)⟩,⟨Z871,Z5109,Z871,Z871⟩,⟨Z1814,Z6034,Z1814,Z1814⟩,⟨Z2696,(R Z7157 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u1 Z187 1),Z3758,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1104,(R (R Z5372 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1976,Z6330,Z1976,Z1976⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7425,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4175,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1346,Z5502,Z1346,Z1346⟩,⟨Z2151,Z6550,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z7578,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4497,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1557 32),(R Z5729 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2441,Z6827,Z2441,Z2441⟩,⟨Z3247,(R Z7696 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5156 u106 106),Z958,Z958⟩,⟨(R u68 Z1857 68),Z6102,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2728 53),(R Z7234 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3801,Z251,Z251⟩,⟨Z1126,(R (R (R Z5405 u26 26) u90 90) u124 124),Z1126,Z1126⟩,⟨Z2009,(R Z6398 u64 64),Z2009,Z2009⟩,⟨(R Z2883 u64 64),Z7453,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4281 u26 26) u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1388,Z5541,Z1388,Z1388⟩,⟨(R u107 Z2230 107),(R Z6614 u46 46),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3014 57),(R Z7626 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4572 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1611 32),(R Z5779 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6900 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,(R Z7740 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5321 u26 26) u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z6174,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7291 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u23 Z1153 23),Z5425,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u48 Z2038 48),Z6456,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2906,(R Z7479 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4307 u26 26) u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5583,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2261 48),(R Z6670 u64 64),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7648 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4684 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1692 65),(R Z5854 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2606,(R Z6991 u64 64),Z2606,Z2606⟩,⟨Z3375,(R Z7787 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3692,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1043 53),(R (R Z5352 u26 26) u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),Z6262,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2781 117),(R Z7387 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3878,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1231 u87 87),Z5462,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2079,Z6498,Z2079,Z2079⟩,⟨(R u57 Z2928 57),Z7520,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4360 u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1498,Z5683,Z1498,Z1498⟩,⟨Z2345,(R Z6712 u64 64),Z2345,Z2345⟩,⟨Z3203,(R Z7674 u46 46),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z5077 u26 26) u90 90),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1762 u106 106),Z5958,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z7073,Z2661,Z2661⟩,⟨Z3424,(R (R Z7829 u46 46) u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5130,Z897,Z897⟩,⟨(R u4 Z1827 4),Z6054,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,(R Z7171 u64 64),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z202 65),Z3762,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1110,Z1110⟩,⟨Z1982,(R Z6346 u64 64),Z1982,Z1982⟩,⟨(R u117 Z2833 117),(R Z7430 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4259 u26 26) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,Z5508,Z1363,Z1363⟩,⟨(R Z2161 u46 46),(R Z6566 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2949 57),(R Z7587 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4508,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u23 Z1564 23),Z5743,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6837,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨Z3261,(R Z7708 u46 46),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3603,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u87 87),Z5182,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1863 68),Z6122,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R Z7247 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z3808,Z264,Z264⟩,⟨(R u23 Z1132 23),(R (R (R Z5409 u26 26) u90 90) u124 124),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2016,Z6414,Z2016,Z2016⟩,⟨Z2892,(R Z7457 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R u107 (R u79 Z538 79) 107),(R (R Z4290 u26 26) u90 90),(R u107 (R u79 Z538 79) 107),(R u107 (R u79 Z538 79) 107)⟩,⟨Z1392,(R Z5550 u106 106),Z1392,Z1392⟩,⟨(R u107 Z2235 107),Z6630,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7634,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4579 u106 106) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1618 32),(R Z5785 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6935,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3335,Z7754,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3651,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z5325 u26 26) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6206,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z7303 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3860,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5430,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u48 Z2047 48),Z6474,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2910,(R (R Z7485 u46 46) u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4311 u26 26) u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,Z5658,Z1469,Z1469⟩,⟨Z2308,Z6682,Z2308,Z2308⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7652,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4700 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1720,Z5858,Z1720,Z1720⟩,⟨Z2611,(R Z7008 u64 64),Z2611,Z2611⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3710,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),(R (R Z5358 u26 26) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,(R Z6278 u46 46),Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5469 u106 106),Z1235,Z1235⟩,⟨Z2083,Z6513,Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z7552,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4392,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1504 32),(R Z5695 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u78 Z2383 78),(R Z6778 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3208,Z7680,Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z5083 u26 26) u90 90),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1771,Z5974,Z1771,Z1771⟩,⟨Z2666,(R Z7106 u64 64),Z2666,Z2666⟩,⟨Z3430,Z7835,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z915 u90 90),Z5140,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1834 4),Z6074,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),Z7197,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R (R Z5391 u26 26) u90 90),Z1117,Z1117⟩,⟨Z1990,Z6358,Z1990,Z1990⟩,⟨(R u117 Z2844 117),Z7435,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R Z4267 u26 26) u90 90),Z493,Z493⟩,⟨Z1372,(R Z5529 u124 124),Z1372,Z1372⟩,⟨(R u107 Z2219 107),Z6582,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2977 121),Z7599,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z688 78),Z4538,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u79 Z1591 79),(R Z5750 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u48 Z2461 48),(R Z6862 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7722 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3616,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z5189,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),Z6142,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2739 117),(R Z7264 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u23 Z291 23),Z3828,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R u23 Z1139 23),(R (R Z5413 u26 26) u90 90),(R u23 Z1139 23),(R u23 Z1139 23)⟩,⟨Z2025,Z6430,Z2025,Z2025⟩,⟨Z2897,(R Z7464 u46 46),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4296 u26 26) u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1404,(R Z5563 u124 124),Z1404,Z1404⟩,⟨(R u107 Z2239 107),Z6646,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3073 u64 64),(R Z7639 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4626,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5824,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2572,Z6961,Z2572,Z2572⟩,⟨Z3351,(R Z7762 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3675,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,(R Z6232 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2757 53),(R Z7342 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1193 32),Z5448,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2059,Z6486,Z2059,Z2059⟩,⟨(R u57 Z2917 57),Z7501,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4324,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R Z5664 u106 106),Z1473,Z1473⟩,⟨(R Z2319 u46 46),(R Z6694 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7656 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4718,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1734,Z5862,Z1734,Z1734⟩,⟨Z2635,(R Z7026 u64 64),Z2635,Z2635⟩,⟨Z3390,(R Z7807 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3729,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1081,(R (R Z5362 u26 26) u90 90),Z1081,Z1081⟩,⟨Z1965,Z6302,Z1965,Z1965⟩,⟨(R u117 Z2789 117),Z7402,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5483,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6522,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),(R Z7565 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4410 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1534 78),Z5703,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨(R Z3233 u64 64),(R (R Z7684 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5087 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u43 43),Z5994,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2671,(R Z7114 u46 46),Z2671,Z2671⟩,⟨Z3446,(R Z7841 u64 64),Z3446,Z3446⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34371 ok34371)
