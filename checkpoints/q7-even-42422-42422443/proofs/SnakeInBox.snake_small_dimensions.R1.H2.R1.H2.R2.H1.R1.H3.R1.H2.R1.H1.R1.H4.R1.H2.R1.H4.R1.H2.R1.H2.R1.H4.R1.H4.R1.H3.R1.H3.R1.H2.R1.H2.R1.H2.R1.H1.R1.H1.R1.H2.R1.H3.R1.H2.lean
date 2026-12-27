import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s14350 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1044916484390223892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1597507) (lf 7986798679) (lf 1144016568389681204)) (node (node (lf 2214731791) (lf 972865486616985632) (lf 2214731791) (lf 2214731791)) (lf 62127843434573) (lf 3506491) (lf 8043699252721969889338)) (node (node (lf 10738630796) (lf 12751437884) (lf 10738630796) (lf 10738630796)) (lf 12765696388745191374874) (lf 3473785) (lf 1144026463994839116)) (node (lf 1450033) (lf 132506789404841) (lf 9060679780) (lf 999913475881435148))) (node (node (node (lf 1155205) (lf 999900282412793878) (lf 1155205) (lf 1155205)) (lf 963880284776317062) (lf 17114718431) (lf 139646433083444)) (node (node (lf 10134659219) (lf 7969930279830390702118) (lf 10134659219) (lf 10134659219)) (lf 1080978823225868432) (lf 3244369) (lf 8855401027962940342330)) (node (node (lf 11476967587) (lf 118760007237720) (lf 11476967587) (lf 11476967587)) (lf 123160269373654) (lf 8926117934) (lf 9371954913417183887446)) (node (lf 33538930286629) (lf 1958091) (lf 139646432870446) (lf 999887087736193038))) (node (node (node (lf 1646727) (lf 6789194540624220913696) (lf 1646727) (lf 1646727)) (lf 14027399365) (lf 3260681) (lf 131948912345140)) (node (node (lf 2214797335) (lf 7969876242132420296752) (lf 2214797335) (lf 2214797335)) (lf 5973254165) (lf 3408225) (lf 8855473085556978401338)) (node (node (lf 3825541159) (lf 972891874896052304) (lf 3825541159) (lf 3825541159)) (lf 15101321425) (lf 131950455947316) (lf 1144034160576233562)) (node (lf 104465886920854) (lf 7449731119) (lf 1008923970718318638) (lf 8560262105793049591822))) (node (node (node (lf 11476885643) (lf 104464342548512) (lf 11476885643) (lf 11476885643)) (lf 14698504387) (lf 3457327) (lf 100063611830326)) (node (node (lf 14564139161) (lf 972881985465417784) (lf 14564139161) (lf 14564139161)) (lf 122060220711062) (lf 3285391) (lf 963882478497087564)) (node (lf 1400875) (lf 128108608413863) (lf 126452897726542) (lf 101161714024504)) (node (lf 12752216234) (lf 132506789224625) (lf 126451891093550) (lf 7231862348601457147924)))) (node (node (node (node (lf 1335431) (lf 936830092528189460) (lf 1335431) (lf 1335431)) (lf 111063963566275) (lf 1693419988264484952) (lf 1008918473160097844)) (node (node (lf 3288604689) (lf 1044923081460252704) (lf 3288604689) (lf 3288604689)) (lf 62127843418129) (lf 3408193) (lf 8855355991966666555450)) (node (node (lf 1812127759) (lf 122059078811708) (lf 1812127759) (lf 1812127759)) (lf 14899962058) (lf 3219847) (lf 1080983764853276750)) (node (lf 7583703057) (lf 1080992019110232232) (lf 1144040758250029158) (lf 122055186677772))) (node (node (node (lf 122887) (lf 882787996511272982) (lf 122887) (lf 122887)) (lf 5436416071) (lf 2089201) (lf 1008926169741606964)) (node (node (lf 3556974613) (lf 855785096081768496) (lf 3556974613) (lf 3556974613)) (lf 712787) (lf 3424599) (lf 8855419042361449857082)) (node (node (lf 10773132748219717271556) (lf 8560181070686570725444) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 139652943790294) (lf 102263507337268) (lf 1080981566367072342)) (node (lf 11363464596172608782372) (lf 7584194661) (lf 1008908577555300398) (lf 999895883829346318))) (node (node (node (lf 1253521) (lf 7969786161343779700768) (lf 1253521) (lf 1253521)) (lf 15638077641) (lf 3244301) (lf 1144046255204073524)) (node (node (lf 5972893717) (lf 936845485690978352) (lf 5972893717) (lf 5972893717)) (lf 1531274456344330260) (lf 3514795) (lf 9372026955618059157562)) (node (node (lf 7046832169) (lf 1044949469739319376) (lf 7046832169) (lf 7046832169)) (lf 15101206689) (lf 139646903238708) (lf 1144037459110953056)) (node (lf 8120639543) (lf 139654084813030) (lf 1080983764853276718) (lf 6493929535256949604372))) (node (node (node (lf 1207006482650996740) (lf 122056528592928) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 100344827939109294114947140) (lf 3391797) (lf 8855419040162426601526)) (node (node (lf 12550627475) (lf 882806688208945208) (lf 12550627475) (lf 12550627475)) (lf 66526963769431) (lf 3457393) (lf 981896877006602316)) (node (lf 1400971) (lf 127558852591782) (lf 139647037456462) (lf 7969633027961332547596)) (node (lf 140200551866551) (lf 974931) (lf 918834384642424884) (lf 6789194534027151147028)))) (node (node (node (node (lf 1335443) (lf 1044916484390486036) (lf 1335443) (lf 1335443)) (lf 109964384813188) (lf 1040507) (lf 112158239719476)) (node (node (lf 11879456911) (lf 936838887815741476) (lf 11879456911) (lf 11879456911)) (lf 132505178579145) (lf 3162439) (lf 102261292908602)) (node (node (lf 270361) (lf 118753430536252) (lf 270361) (lf 270361)) (lf 6510321755) (lf 3408255) (lf 1144037459110920270)) (node (lf 131953274978448) (lf 892971) (lf 139647037456504) (lf 6124994650483552600078))) (node (node (node (lf 1171591) (lf 999913476552523798) (lf 1171591) (lf 1171591)) (lf 7047028805) (lf 17047617760) (lf 119854821228596)) (node (node (lf 5838921751) (lf 8560118009296671146032) (lf 5838921751) (lf 5838921751)) (lf 6107619411) (lf 3391835) (lf 8486511182484352008250)) (node (node (lf 1368103) (lf 8560262135479863541828) (lf 1368103) (lf 1368103)) (lf 53332555735073) (lf 9060335668) (lf 8855446081551400173658)) (node (lf 11437512781245968695318) (lf 8523751535) (lf 963882476215304238) (lf 936853185627815950))) (node (node (node (lf 1646745) (lf 828750296393383968) (lf 1646745) (lf 1646745)) (lf 5302231115) (lf 3408159) (lf 8855274924974350483510)) (node (node (lf 10268893333) (lf 8560262124484747264048) (lf 10268893333) (lf 10268893333)) (lf 12618104419557713788950) (lf 3457381) (lf 1080976068271784012)) (node (lf 12416524455) (lf 57731139018789) (lf 102263507845178) (lf 1144037459111116896)) (node (lf 12416630936) (lf 62129454063665) (lf 1080987063388209198) (lf 6789122476433113088020))) (node (node (node (lf 1679501) (lf 104464342810656) (lf 1679501) (lf 1679501)) (lf 114362968260748) (lf 3359031) (lf 8855446061760190873654)) (node (node (lf 14698373275) (lf 999913478834225208) (lf 14698373275) (lf 14698373275)) (lf 103972048137830297584074776) (lf 3391859) (lf 1008918474770874444)) (node (lf 11812552868) (lf 66527500755045) (lf 1080981567373705302) (lf 7674593209172499939340)) (node (lf 17047216310) (lf 13651140118577370775602) (lf 1080963973643681844) (lf 855785094202720276)))) (node (node (node (node (lf 106501) (lf 999887088273063958) (lf 106501) (lf 106501)) (lf 56630687948871) (lf 1720444884832141422) (lf 123151745400884)) (node (node (lf 11879587985) (lf 1044925280483508260) (lf 11879587985) (lf 11879587985)) (lf 132506252353737) (lf 3490125) (lf 1144016568389845050)) (node (node (lf 123156108083344) (lf 122058945577028) (lf 123156108083344) (lf 123156108083344)) (lf 1567305453124927564) (lf 3539327) (lf 131949449314382)) (node (lf 3959840803) (lf 811051) (lf 123151745187886) (lf 6493974567954688507918))) (node (node (node (lf 79791760605869320014184452) (lf 6789140497428692369440) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 13490512069) (lf 3547567) (lf 1080987063388209204)) (node (node (lf 819738705199775878) (lf 122057602334768) (lf 819738705199775878) (lf 819738705199775878)) (lf 6241804357) (lf 3539291) (lf 1035930175722520634)) (node (node (lf 88859811120682653817520134) (lf 8560226107782356140102) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1585320401323032608) (lf 123151745187847) (lf 119854821310554)) (node (lf 104465954168998) (lf 7449927759) (lf 112158239719470) (lf 882783598464761870))) (node (node (node (lf 9597722763) (lf 7969822190140798730272) (lf 9597722763) (lf 9597722763)) (lf 6107553867) (lf 3195173) (lf 8265060179407863906358)) (node (node (lf 12416393365) (lf 972878680487854136) (lf 12416393365) (lf 12416393365)) (lf 122060287959238) (lf 3457383) (lf 8265105227498765598796)) (node (lf 15637749925) (lf 1892455) (lf 1144026464598868044) (lf 9372026979807314968678)) (node (lf 11585104750433446281258) (lf 16175194321) (lf 131948912345134) (lf 7969714097152671875092))) (node (node (node (lf 79174434898054) (lf 891800693324169248) (lf 79174434898054) (lf 79174434898054)) (lf 12322920481182758551622) (lf 3359035) (lf 9372026953419035902006)) (node (node (lf 10403094669) (lf 1044936275599786040) (lf 10403094669) (lf 10403094669)) (lf 1008925627905540248) (lf 3375481) (lf 1144026463994675276)) (node (lf 26941189316623) (lf 62129454227529) (lf 1144034161180262490) (lf 7674737324360576057356)) (node (lf 3825606689) (lf 8121147447) (lf 102261292744756) (lf 828743701471100948))))) (node (node (node (node (node (lf 1204357) (lf 122058542579732) (lf 1204357) (lf 1204357)) (lf 13356277955) (lf 7986667575) (lf 112155421147188)) (node (node (lf 3288473615) (lf 999917875270189088) (lf 3288473615) (lf 3288473615)) (lf 53331750412361) (lf 3522875) (lf 8265060181606887161914)) (node (node (lf 2214813719) (lf 127556100358204) (lf 2214813719) (lf 2214813719)) (lf 104576584816600607743361050) (lf 3506553) (lf 1008923970718318670)) (node (lf 3288719401) (lf 131957033582792) (lf 139647037456484) (lf 8560226075896518934540))) (node (node (node (lf 1220741) (lf 122055857504278) (lf 1220741) (lf 1220741)) (lf 1035937878814244998) (lf 17114718399) (lf 1008923970718318644)) (node (node (lf 10403094675) (lf 999913477626265638) (lf 10403094675) (lf 10403094675)) (lf 1080987069898653840) (lf 3342673) (lf 8265123232001670463546)) (node (node (lf 93469629776035) (lf 122060287754328) (lf 93469629776035) (lf 93469629776035)) (lf 1144037465621479638) (lf 8926461998) (lf 1035945568885309526)) (node (lf 33538930286613) (lf 1958059) (lf 981884780365135918) (lf 7305658328797149446158))) (node (node (node (lf 1187973) (lf 792721499374354464) (lf 1187973) (lf 1187973)) (lf 14564270277) (lf 3293449) (lf 8053882932)) (node (node (lf 3825410071) (lf 882802290162434096) (lf 3825410071) (lf 3825410071)) (lf 6241689621) (lf 3440993) (lf 1035930176930496570)) (node (node (lf 7046766631) (lf 999917878491414608) (lf 7046766631) (lf 7046766631)) (lf 123710025113761) (lf 8926462004) (lf 1035951066443448416)) (node (lf 1515577) (lf 16175194343) (lf 117655797940270) (lf 122055320895502))) (node (node (node (lf 13624369291) (lf 936836688792485920) (lf 13624369291) (lf 13624369291)) (lf 981896882577490058) (lf 3522863) (lf 8855401025763917086774)) (node (node (lf 1269787) (lf 104465953423416) (lf 1269787) (lf 1269787)) (lf 1777753) (lf 3375473) (lf 9371909871923351961676)) (node (lf 3959808043) (lf 130857454854342) (lf 131950321729614) (lf 104465953480760)) (node (lf 12752216218) (lf 16174948529) (lf 131949449314350) (lf 7305649324896429572116)))) (node (node (node (node (lf 1597575) (lf 999913476418306068) (lf 1597575) (lf 1597575)) (lf 1613893) (lf 1693419988264484920) (lf 112156897542196)) (node (node (lf 5436088337) (lf 1044957170078908448) (lf 5436088337) (lf 5436088337)) (lf 101553310987325458780586000) (lf 3440961) (lf 918836586618650682)) (node (node (lf 157232310468630) (lf 972891874627551292) (lf 157232310468630) (lf 157232310468630)) (lf 14899962010) (lf 3416479) (lf 119854821228622)) (node (lf 11216124826914795094032) (lf 131957033337000) (lf 1144046255673950320) (lf 1044912086343974924))) (node (node (node (lf 188423) (lf 891795195766030358) (lf 188423) (lf 188423)) (lf 7047028807) (lf 2089185) (lf 119853479051316)) (node (node (lf 83572884127876) (lf 7674674293757002055728) (lf 83572884127876) (lf 83572884127876)) (lf 745555) (lf 3227993) (lf 981886981401952314)) (node (node (lf 10773348921001831055364) (lf 7969930296323065118788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1843297) (lf 112159112134708) (lf 9372026971011221946454)) (node (lf 11363464596172608782356) (lf 7584194637) (lf 1080966172666970158) (lf 8560081961807954444302))) (node (node (node (lf 1384593) (lf 792721501521838112) (lf 1384593) (lf 1384593)) (lf 15638143177) (lf 3260685) (lf 139646433427508)) (node (node (lf 3825475609) (lf 999913478297354288) (lf 3825475609) (lf 3825475609)) (lf 1761367) (lf 3375461) (lf 1144016568390189114)) (node (node (lf 7046897705) (lf 1044957173300133968) (lf 7046897705) (lf 7046897705)) (lf 1013431976446263456) (lf 139647037456436) (lf 8855473106447699329120)) (node (lf 8120639541) (lf 1974385) (lf 119854821228590) (lf 6789077440436839301140))) (node (node (node (lf 1155211) (lf 1044923081459990560) (lf 1155211) (lf 1155211)) (lf 100344827939107644646129676) (lf 3424565) (lf 981884782378696758)) (node (node (lf 14698111123) (lf 999907981276004408) (lf 14698111123) (lf 14698111123)) (lf 8120967257) (lf 3482023) (lf 9371927886321861476428)) (node (lf 12550758563) (lf 130857387475110) (lf 117656804687958) (lf 999877191997177868)) (node (lf 139650796044470) (lf 974899) (lf 981884780365135924) (lf 792714902304587796)))) (node (node (node (node (lf 1597587) (lf 999883789738131478) (lf 1597587) (lf 1597587)) (lf 112163408068740) (lf 1007707) (lf 1144026463994478644)) (node (node (lf 14026940559) (lf 122056797028388) (lf 14026940559) (lf 14026940559)) (lf 132506252353741) (lf 3375437) (lf 1035930175722340410)) (node (node (lf 794657) (lf 122060286918716) (lf 794657) (lf 794657)) (lf 53332555817037) (lf 3441023) (lf 8053882958)) (node (lf 3691421747) (lf 909411) (lf 100059182432302) (lf 675618015605342222))) (node (node (node (lf 1237127) (lf 122055857766422) (lf 1237127) (lf 1237127)) (lf 5973352521) (lf 3162371) (lf 1144034160575987764)) (node (node (lf 84023517546404981246148614) (lf 882802288551755824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6241853523) (lf 3440987) (lf 8855446063959214129210)) (node (node (lf 30239724199971) (lf 1044942872669552708) (lf 30239724199971) (lf 30239724199971)) (lf 53332287299617) (lf 117656804573236) (lf 1008926171352268890)) (node (lf 11437512780695877238806) (lf 7584211023) (lf 981896874993221678) (lf 972881982646845454))) (node (node (node (lf 1646761) (lf 855785095008026656) (lf 1646761) (lf 1646761)) (lf 5167996995) (lf 3490079) (lf 9371783759039157452854)) (node (node (lf 10805780631) (lf 1044931877553274928) (lf 10805780631) (lf 10805780631)) (lf 122610110881943) (lf 3506533) (lf 112158239735884)) (node (lf 15637749927) (lf 13134568226422340206660) (lf 1144016568860000314) (lf 126451891093604)) (node (lf 12416516248) (lf 13577312605488510992464) (lf 123153356161070) (lf 720657308266528788))) (node (node (node (lf 3154255887) (lf 122058542678048) (lf 3154255887) (lf 3154255887)) (lf 112713499443340) (lf 3408183) (lf 1008906380142968886)) (node (node (lf 981886983751221386) (lf 972878680756518968) (lf 981886983751221386) (lf 981886983751221386)) (lf 123159866687688) (lf 3424627) (lf 9371954907919625748556)) (node (lf 11812552844) (lf 66528037642343) (lf 117656804851798) (lf 7969822179145682452492)) (node (lf 4094107697) (lf 8523817079) (lf 1144014369366392884) (lf 7231952420594004721684)))) (node (node (node (node (lf 172037) (lf 7969786155846221561878) (lf 172037) (lf 172037)) (lf 98530627489893313900199942) (lf 1720444884832141422) (lf 6711525428)) (node (node (lf 14027071633) (lf 1044957170347343908) (lf 14027071633) (lf 14027071633)) (lf 132506252353681) (lf 3457359) (lf 8265105217603160948794)) (node (node (lf 1335331) (lf 972891881472720976) (lf 1335331) (lf 1335331)) (lf 123710025195735) (lf 8925904942) (lf 139646433427534)) (node (lf 3959840787) (lf 1007659) (lf 6711312430) (lf 6789122473134578204686))) (node (node (node (lf 1187975) (lf 738678303845810208) (lf 1187975) (lf 1187975)) (lf 14027399367) (lf 3178761) (lf 123153356161076)) (node (node (lf 963853893275631750) (lf 1044931877553012784) (lf 963853893275631750) (lf 963853893275631750)) (lf 6241804309) (lf 3277149) (lf 1080966172667314234)) (node (node (lf 127005875314855) (lf 999917877820325958) (lf 127005875314855) (lf 127005875314855)) (lf 1585320401054597152) (lf 8926298164) (lf 1144034160576069722)) (node (lf 104465954168982) (lf 7449927727) (lf 1144026463994478638) (lf 936826793993306126))) (node (node (node (lf 10403045515) (lf 828750298540867616) (lf 10403045515) (lf 10403045515)) (lf 13758980291) (lf 3162407) (lf 8855355989767643299894)) (node (node (lf 14563877013) (lf 101161244262456) (lf 14563877013) (lf 14563877013)) (lf 122060287959190) (lf 3391851) (lf 963882477154910284)) (node (lf 12416589993) (lf 57731273252903) (lf 119855827861582) (lf 1144046255204139120)) (node (lf 11585104750433446281242) (lf 16175194289) (lf 8053882926) (lf 720657310414012436))) (node (node (node (lf 9664848006) (lf 999907979665391648) (lf 9664848006) (lf 9664848006)) (lf 12322920481182758551566) (lf 3391803) (lf 1144014369366933558)) (node (node (lf 10738679956) (lf 1044957171689521208) (lf 10738679956) (lf 10738679956)) (lf 123159866572952) (lf 3408249) (lf 1035940072535146572)) (node (lf 25841409253391) (lf 66527500738633) (lf 1144037459715145824) (lf 7969885229540465754124)) (node (lf 175925887434800) (lf 8523800679) (lf 1035930175722176564) (lf 8560117993903508357140))))) (node (node (node (node (node (lf 1138823) (lf 7674728321559367811092) (lf 1138823) (lf 1138823)) (lf 13624713411) (lf 66528440295513) (lf 963882476215304244)) (node (node (lf 5435957263) (lf 8560262115688654241824) (lf 5435957263) (lf 5435957263)) (lf 62128917192783) (lf 3350935) (lf 918836585276473402)) (node (node (lf 2214813711) (lf 936856480001851452) (lf 2214813711) (lf 2214813711)) (lf 12765696388194831515674) (lf 3539321) (lf 117655797940302)) (node (lf 3288719377) (lf 131957033582760) (lf 1080990363466727526) (lf 999917873928011788))) (node (node (node (lf 1351813) (lf 936853186164686870) (lf 1351813) (lf 1351813)) (lf 1646665) (lf 17114587327) (lf 1080981565829988404)) (node (node (lf 10403111059) (lf 999917875672842278) (lf 10403111059) (lf 10403111059)) (lf 1080987069898621072) (lf 3424597) (lf 981886980059775034)) (node (node (lf 1351717) (lf 14899724380) (lf 1351717) (lf 1351717)) (lf 139653010940122) (lf 139646903238702) (lf 1080981565830103126)) (node (lf 31339638464533) (lf 1663147) (lf 1008906378532012078) (lf 7674638246268285353998))) (node (node (node (lf 1253509) (lf 855780696961450016) (lf 1253509) (lf 1253509)) (lf 15638012101) (lf 3326217) (lf 139646433263668)) (node (node (lf 2214797333) (lf 999907980739133488) (lf 2214797333) (lf 2214797333)) (lf 1531274456747098180) (lf 3473761) (lf 9371981919621785370682)) (node (node (lf 3825541157) (lf 8560262142076933308496) (lf 3825541157) (lf 3825541157)) (lf 15101321377) (lf 9060679732) (lf 1080987063388242016)) (node (lf 3825655861) (lf 17114734831) (lf 1008926169741606958) (lf 1044957168870948878))) (node (node (node (lf 1155085) (lf 972865486348320800) (lf 1155085) (lf 1155085)) (lf 1679437) (lf 3309873) (lf 8265123229802647207990)) (node (node (lf 3959644171) (lf 122058542874680) (lf 3959644171) (lf 3959644171)) (lf 6510288983) (lf 3408241) (lf 8265123241897275113548)) (node (lf 1400995) (lf 130857454854310) (lf 131950455947342) (lf 972878681226281016)) (node (lf 12550750362) (lf 1085498367650955440) (lf 1144046255204073518) (lf 7674584206371291693076)))) (node (node (node (node (lf 1335435) (lf 8560226080294565445652) (lf 1335435) (lf 1335435)) (lf 6778626117) (lf 1693419988264353848) (lf 1035940071326974004)) (node (node (lf 5436219409) (lf 7674674287159932289060) (lf 5436219409) (lf 5436219409)) (lf 101553901350691461164236816) (lf 3522881) (lf 9371864826031473524794)) (node (node (lf 157232310468622) (lf 114355383959612) (lf 157232310468622) (lf 157232310468622)) (lf 122060489179290) (lf 3359103) (lf 123152013983822)) (node (lf 16174686377) (lf 909421) (lf 1144046255808168048) (lf 6493920524759159963662))) (node (node (node (lf 319495) (lf 999907978994302998) (lf 319495) (lf 319495)) (lf 5436416069) (lf 17114734817) (lf 1035947767908483124)) (node (node (lf 1237015) (lf 828759094633889840) (lf 1237015) (lf 1237015)) (lf 680003) (lf 3277145) (lf 9371927876426256826426)) (node (node (lf 11342749859) (lf 936856480807256132) (lf 11342749859) (lf 11342749859)) (lf 53332555800657) (lf 112159246352436) (lf 1008926170010091610)) (node (lf 1499191) (lf 7315693645) (lf 102262634922030) (lf 828740402936217614))) (node (node (node (lf 1646737) (lf 999895885037305888) (lf 1646737) (lf 1646737)) (lf 8560262142083443769540) (lf 3162391) (lf 8264979114614571089974)) (node (node (lf 5972959257) (lf 972874282710007856) (lf 5972959257) (lf 5972959257)) (lf 48934106488855) (lf 3391845) (lf 1008918473160114252)) (node (node (lf 11342766245) (lf 122060286951512) (lf 11342766245) (lf 11342766245)) (lf 827491) (lf 102263507681338) (lf 1080987063925211232)) (node (lf 8120639529) (lf 62129856913489) (lf 1144034160575987758) (lf 6051252713483388846100))) (node (node (node (lf 13758472331) (lf 936853186835775520) (lf 13758472331) (lf 13758472331)) (lf 114362968260804) (lf 3473717) (lf 9371927874227233570870)) (node (node (lf 12550627467) (lf 7969930289725995352120) (lf 12550627467) (lf 12550627467)) (lf 8120901705) (lf 3506545) (lf 1008918473428697164)) (node (lf 11879669901) (lf 1908841) (lf 1080981565829988357) (lf 999880490532110348)) (node (lf 139650796044470) (lf 811059) (lf 1008906378532012084) (lf 792714904452071444)))) (node (node (node (node (lf 1597603) (lf 6789122477532624715798) (lf 1597603) (lf 1597603)) (lf 112163609419908) (lf 1007675) (lf 117653516173364)) (node (node (lf 10805715085) (lf 7305793448880598712356) (lf 10805715085) (lf 10805715085)) (lf 123709085556881) (lf 3391821) (lf 1080966172667134010)) (node (node (lf 15100813465) (lf 14898921532) (lf 15100813465) (lf 15100813465)) (lf 6241869901) (lf 3473791) (lf 139646433263694)) (node (lf 3959857203) (lf 909387) (lf 102258474123310) (lf 999881590177972238))) (node (node (node (lf 1368199) (lf 1044957169407819798) (lf 1368199) (lf 1368199)) (lf 7047094345) (lf 3416479) (lf 123152013983796)) (node (node (lf 118209782161559) (lf 936845484885508144) (lf 118209782161559) (lf 118209782161559)) (lf 5973368901) (lf 3473755) (lf 1008908579166224442)) (node (node (lf 56628540203047) (lf 7969930297422576746566) (lf 56628540203047) (lf 56628540203047)) (lf 1585320401323098192) (lf 119855827861556) (lf 9371954915616207143002)) (node (lf 105015777091735) (lf 7584210991) (lf 1008918473160097838) (lf 104463134851086))) (node (node (node (lf 7379454317793767374980) (lf 7305739403486046912544) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 6107537483) (lf 3522847) (lf 7896125297933001785398)) (node (node (lf 12416393367) (lf 104465953161272) (lf 12416393367) (lf 12416393367)) (lf 119311441649815) (lf 3359079) (lf 1144026463994495052)) (node (lf 11879653541) (lf 13134568226422340206628) (lf 112159246368844) (lf 1144046255204073572)) (node (lf 1531963) (lf 13577312605488510992432) (lf 1144037459110920238) (lf 7231844334202947633172))) (node (node (node (lf 5301985295) (lf 882793494069411872) (lf 5301985295) (lf 5301985295)) (lf 114362968211596) (lf 3424567) (lf 1080963973644058678)) (node (node (lf 10805797013) (lf 999917876880801848) (lf 10805797013) (lf 10805797013)) (lf 123159866687640) (lf 3539315) (lf 1035940071327170636)) (node (lf 11409850508) (lf 62129454243913) (lf 1144031962157006934) (lf 828739303424589836)) (node (lf 4094107681) (lf 8121147495) (lf 918836583665713204) (lf 7674674278363839266836)))) (node (node (node (node (lf 303109) (lf 999895884366217238) (lf 303109) (lf 303109)) (lf 127008023060679) (lf 210015244730486) (lf 131948912164916)) (node (node (lf 14027202705) (lf 7969786164642314584102) (lf 14027202705) (lf 14027202705)) (lf 1080987069898653896) (lf 3490127) (lf 963872581550260282)) (node (node (lf 2617548835) (lf 114361960726608) (lf 2617548835) (lf 2617548835)) (lf 140202833862875) (lf 112155286683655) (lf 8265123247394833252438)) (node (lf 31339638579237) (lf 614443) (lf 131948911951918) (lf 7674566188674247294990))) (node (node (node (lf 1253511) (lf 7231862355198526914592) (lf 1253511) (lf 1253511)) (lf 14564270279) (lf 3211529) (lf 1144037459110920244)) (node (node (lf 1253401) (lf 972881984928546864) (lf 1253401) (lf 1253401)) (lf 6241853509) (lf 3318163) (lf 102262635266106)) (node (node (lf 1035920284480454790) (lf 122059078991942) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12986944727638820388896) (lf 126452897726516) (lf 1080983765390327898)) (node (lf 101167352037526) (lf 8523735119) (lf 8053702702) (lf 999913476015652878))) (node (node (node (lf 11476787339) (lf 999900283083882528) (lf 11476787339) (lf 11476787339)) (lf 14698520779) (lf 3309863) (lf 918834387595395126)) (node (node (lf 12416458905) (lf 122058139205688) (lf 12416458905) (lf 12416458905)) (lf 118761685827734) (lf 3457387) (lf 8486466156383682871372)) (node (lf 15637815465) (lf 108203214782563847118798918) (lf 123154362794062) (lf 96763667775536)) (node (lf 11585104750433446215706) (lf 16175145169) (lf 139646433263662) (lf 999887088138846228))) (node (node (node (lf 9597698182) (lf 936836689597956128) (lf 9597698182) (lf 9597698182)) (lf 1712209) (lf 3440955) (lf 918836583800078394)) (node (node (lf 10738679948) (lf 107764890763324) (lf 10738679948) (lf 10738679948)) (lf 1794139) (lf 3424633) (lf 1080976068808933452)) (node (lf 11142328842871013457958) (lf 66528037642313) (lf 126452897726564) (lf 7969930265536739541004)) (node (lf 175925887434784) (lf 8523800663) (lf 1080966172666970164) (lf 936830091722719252))))) (node (node (node (node (node (lf 1204359) (lf 999907978860085268) (lf 1204359) (lf 1204359)) (lf 13624729795) (lf 66527500640313) (lf 981896874993221684)) (node (node (lf 5435957261) (lf 122056528855072) (lf 5435957261) (lf 5435957261)) (lf 62128917192781) (lf 3375425) (lf 8486421110491804434490)) (node (node (lf 2214780943) (lf 107758314094652) (lf 2214780943) (lf 2214780943)) (lf 122610245001371) (lf 3187075) (lf 1008926169741606990)) (node (lf 7583703087) (lf 128108541313192) (lf 126452897874022) (lf 8560262104693537964044))) (node (node (node (lf 1613957) (lf 104463671722006) (lf 1613957) (lf 1613957)) (lf 4899528773) (lf 140203706269886) (lf 117655797940276)) (node (node (lf 1220629) (lf 122056931508262) (lf 1220629) (lf 1220629)) (lf 8855446076609772716176) (lf 3490133) (lf 8486484160886587736122)) (node (node (lf 55528894308389) (lf 7674737355146901635140) (lf 55528894308389) (lf 55528894308389)) (lf 139653010940118) (lf 139647037456430) (lf 117655798054998)) (node (lf 33538661720085) (lf 15973564586) (lf 981886979388424238) (lf 792711605917188110))) (node (node (node (lf 1384581) (lf 7674638256163890004000) (lf 1384581) (lf 1384581)) (lf 14564335817) (lf 3195149) (lf 131949449314356)) (node (node (lf 3825410069) (lf 7969930285327948841008) (lf 3825410069) (lf 3825410069)) (lf 1531274456747098132) (lf 3490145) (lf 1080966173204283450)) (node (node (lf 7046766629) (lf 122059750080592) (lf 7046766629) (lf 7046766629)) (lf 15101272273) (lf 139646432870405) (lf 123153356193888)) (node (lf 66524279136309) (lf 17114718439) (lf 119853479051310) (lf 5903633724897170210836))) (node (node (node (lf 9887797105876965343236) (lf 87967104729120) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 51132727140421) (lf 3375413) (lf 981884781036519478)) (node (node (lf 6107389979) (lf 7969876246530466807864) (lf 6107389979) (lf 6107389979)) (lf 8120901719) (lf 3441009) (lf 8855419052257054507084)) (node (lf 1532075) (lf 1071984270166769830) (lf 9060679758) (lf 118753900298300)) (node (lf 4094124085) (lf 974947) (lf 139646433427502) (lf 7674593213570546450452)))) (node (node (node (node (lf 1597579) (lf 122055723548692) (lf 1597579) (lf 1597579)) (lf 918844288368394372) (lf 1693419987324829752) (lf 1080976068271767604)) (node (node (lf 9731956877) (lf 828752497564123172) (lf 9731956877) (lf 9731956877)) (lf 123709085556937) (lf 3547567) (lf 1008908577555464250)) (node (node (lf 1318945) (lf 122059749982268) (lf 1318945) (lf 1318945)) (lf 14698496154) (lf 3383707) (lf 123153356161102)) (node (lf 16174686353) (lf 893027) (lf 139646903238776) (lf 999880490666328078))) (node (node (node (lf 581639) (lf 936831192039817238) (lf 581639) (lf 581639)) (lf 5973286981) (lf 1974497) (lf 1080983764853276724)) (node (node (lf 3691192343) (lf 999900284157624368) (lf 3691192343) (lf 3691192343)) (lf 679955) (lf 3359067) (lf 1008908577824047162)) (node (node (lf 92370051022980) (lf 8560226106682844512324) (lf 92370051022980) (lf 92370051022980)) (lf 53332555800609) (lf 8926117940) (lf 8486511200076538052698)) (node (lf 11437512781245968695334) (lf 7584211047) (lf 1144016568389681198) (lf 999900281875922958))) (node (node (node (lf 1384601) (lf 8560081971703559094304) (lf 1384601) (lf 1384601)) (lf 1663051) (lf 3359007) (lf 837769592960401462)) (node (node (lf 5973155865) (lf 999917876343930928) (lf 5973155865) (lf 5973155865)) (lf 12618104419557713788998) (lf 3424613) (lf 112156897558604)) (node (node (lf 11879653543) (lf 1044953867785830488) (lf 11879653543) (lf 11879653543)) (lf 843875) (lf 1080966174076698682) (lf 9372026976508780085344)) (node (lf 12416630952) (lf 62129722499121) (lf 123152013983790) (lf 6493974571253223391252))) (node (node (node (lf 1187981) (lf 972881983854805024) (lf 1187981) (lf 1187981)) (lf 936861435992506508) (lf 3522869) (lf 1008906378800791606)) (node (node (lf 14698111115) (lf 936849883737489464) (lf 14698111115) (lf 14698111115)) (lf 8120901657) (lf 3359091) (lf 8855446073854818779212)) (node (lf 11879620749) (lf 62129454243941) (lf 1080981565829988359) (lf 999881590043754508)) (node (lf 17047216314) (lf 679987) (lf 100062269456436) (lf 828743699323617300)))) (node (node (node (node (lf 7158066364012550996100) (lf 720658409925640214) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1630279) (lf 2089087) (lf 119852807864372)) (node (node (lf 11879456909) (lf 891802892347424804) (lf 11879456909) (lf 11879456909)) (lf 132505178579089) (lf 3457357) (lf 102262635085882)) (node (node (lf 15100813457) (lf 127550328897596) (lf 15100813457) (lf 15100813457)) (lf 6510321741) (lf 3506559) (lf 126451891093582)) (node (lf 3959873587) (lf 909355) (lf 119852807651374) (lf 999883789201260558))) (node (node (node (lf 1630343) (lf 999887088541499418) (lf 1630343) (lf 1630343)) (lf 7047159881) (lf 3514795) (lf 1035951066443415604)) (node (node (lf 118209782145171) (lf 96763197751344) (lf 118209782145171) (lf 118209782145171)) (lf 5973368853) (lf 3490139) (lf 9371954898024021098554)) (node (node (lf 88859811084653856798556166) (lf 999913479773749318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1585320401323098144) (lf 123151745187845) (lf 1080983764853358682)) (node (lf 105015642742935) (lf 8523735143) (lf 1080976068271767598) (lf 122058542530574))) (node (node (node (lf 1006739467) (lf 7674674284960909033504) (lf 1006739467) (lf 1006739467)) (lf 5167996939) (lf 3178789) (lf 8043699250522946633782)) (node (node (lf 14563877015) (lf 936849882932019256) (lf 14563877015) (lf 14563877015)) (lf 122609976533143) (lf 3424615) (lf 8043744298613848326220)) (node (lf 12416524453) (lf 13134568224772871192612) (lf 112159246712908) (lf 139646433427556)) (node (lf 32439015923739) (lf 13577312605488510795824) (lf 126450683117614) (lf 7674566191972782178324))) (node (node (node (lf 79174434898054) (lf 8560172043696106668064) (lf 79174434898054) (lf 79174434898054)) (lf 44535523106831) (lf 3473719) (lf 1080963974181027894)) (node (node (lf 10805797005) (lf 122058139467832) (lf 10805797005) (lf 10805797005)) (lf 119311374549144) (lf 3252619) (lf 112158239916108)) (node (lf 11812503692) (lf 66528037642341) (lf 1008926172358901850) (lf 972881982512627724)) (node (lf 4094042145) (lf 8121147479) (lf 1008908577555300404) (lf 7969822183543728963604)))) (node (node (node (node (lf 565253) (lf 8560081966206000955414) (lf 565253) (lf 565253)) (lf 127008023044291) (lf 210015244730478) (lf 8053702708)) (node (node (lf 1543675923) (lf 792724800056721446) (lf 1543675923) (lf 1543675923)) (lf 1008921229187940496) (lf 3211601) (lf 8486466146488078221370)) (node (node (lf 11208532131) (lf 122059750883408) (lf 11208532131) (lf 11208532131)) (lf 140202699612375) (lf 112159246352430) (lf 8855446079352376918102)) (node (lf 33538661834789) (lf 109412288176133264657432618) (lf 8053489710) (lf 720654011879129102))) (node (node (node (lf 1384583) (lf 738678305993293856) (lf 1384583) (lf 1384583)) (lf 15638012103) (lf 3227913) (lf 126450683117620)) (node (node (lf 1677910037) (lf 104465416552496) (lf 1677910037) (lf 1677910037)) (lf 6241853461) (lf 3375457) (lf 1144016568390025274)) (node (node (lf 1384489) (lf 1044957172629045318) (lf 1384489) (lf 1384489)) (lf 15101321433) (lf 131950321729588) (lf 9372026973210245202010)) (node (lf 855785096552431766) (lf 8523735087) (lf 139646433083438) (lf 999917874062229518))) (node (node (node (lf 13624270987) (lf 8560118000500578123808) (lf 13624270987) (lf 13624270987)) (lf 13758980235) (lf 3408175) (lf 1080963973643878454)) (node (node (lf 14563942553) (lf 1044936275599523896) (lf 14563942553) (lf 14563942553)) (lf 999917878962077846) (lf 3539307) (lf 8855401037858544992332)) (node (lf 15637881001) (lf 108203214782563847118798886) (lf 9060515918) (lf 96765278388272)) (node (lf 11585104749883086422042) (lf 16175145137) (lf 1080990361923141678) (lf 8560009907512451268628))) (node (node (node (lf 1140973581) (lf 999913477223612448) (lf 1140973581) (lf 1140973581)) (lf 53331750412365) (lf 3473723) (lf 7896125300132025040954)) (node (node (lf 10335977612) (lf 114361960628284) (lf 10335977612) (lf 10335977612)) (lf 12765696388745191374922) (lf 3449251) (lf 9372026965513663807564)) (node (lf 11142328842871013457934) (lf 132506789404873) (lf 131950455947364) (lf 936825694481678348)) (node (lf 175925618933792) (lf 8523800631) (lf 102262634922036) (lf 122055723286548))))))
set_option maxRecDepth 524288 in
private def p14350 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27660ca81e703b5275e024819093ab0fcc20e49d3810e0a3424f806693a3029405d49cf882e0c921f5c4b9096e264c28b83ea866f0bac19b49cd824a0d524e5c24b071527260c984f2938f039c18043eb883e10741cb83eb03bd27161df841e86030aac18049c3841a0d5a4e0c60f04fe18724dfc155032110e60e4840c873f10e41cf40b1816226f617382d0878312f4206417f80ea0f040bf49bb80a6013c17d48d9874a05ca32fc19703b5196e23783f083c7196c215867703c617c40e781cb03e2239232dc67103c6197c32d8113062e19dc175894d110e19e606f82fb0cc7013408c465f8ce2078c32f89b10cd1197e18886770be2073c0e588f6863b012415341e391b2078c33b831b0cc60c7433c865f0446144c25e83fd05ce10340e585f0931b03c44c649b984ba26ba46cc4310ce2078c18f86630cee0ba42f881cf05e6072c47988d9062e079c32d8651136f03c44b049b587fa0b9433ac41d12ba0cda190c16703c1078e3348413064210ac33b85f10cea19e4155834d07e61074289851109e6260c0ca86510cbe096418280e303e2078a4d9c07104e9017602e807c935b26b403449b184ba0c224d7c07104e126b625b851708390e361c6841885ff0e1417f8395083126ae1b6821706c526a625b8300934f0e1420f495785ea143a190c671064a0c844ab8676934b1024247c48f09f1141e1068506933b038417d499186e2102a4c0c16703c9120e24183ee89d30eb42744507862a141c034444d930601a2059c0b3089a10ea4abc113063e19a417583111302255a02dc05b12d925f602d807886270c4c4be4981886a0cda049c2c5094e134a03dc09300f525f612a82fe92af0c7c32f850b0cd1143e08983368a170aac12c82fe8a0f0b1425284b289ff029405c44fd85d6102227ac31b061113be0b181de89d7024403d44e9841a0d4a270c00108751336173840880d309542664019803201a226fc4151339017e018805e86bb10041ae44d5882a255a1ffc41107fd1336209897c83bb10540ee4353869a0d4a095c01d025504a600e812880cf006403340b3805602ca09bc02d026d04e60168138843700bc10d441d882210721afc34f06bd132628584cc888b143c222448f8a1e1352238c50f08e1113e287844e88971384225446f891e11ba22ac48f08a9129e26484a68933132424c44538992114a26ec4eb09b9133e27584e8897b13fc27e446b89fe11aa252c4ff0949128e27f84ce890b12142514465897a119222ec4bd08b90006283800088b7141c22d43f189ea0fc2222c4ef07e10e7e26f839e8073111401c4443888600e221dc43b007112c610683ad04d601940ba812506ad120e241848f0a3210621f7c0e703b60fbc20881dd073a0fac1cb84190a22142c2588304898f104426341d9882a07620efc41503bd076e20a81da860b104c18242ff88260bfa180c41306010c0e209830286ab0d341aa4357869a0d5a4bac03312e925b601889908143008c050483f806e25b2219c16702e1088e1de8980827b00d409e4221806e088a10ac037044101f6018807c817700cc05d407b806201ea03cc03100f102ae01180aa817300cc05c412f804a04ba107c027041d084e01382128423009c1084077804e0852000c4330001017e03b805d00be0e9a1a8c87506a220fa4d1c16701ee05ca265c385099526860b3817492af058c4ab499f826206040be449b89d6126a284c11303f913de0ca81a8887b064c0e281ae80d300e421e806889e30f0c1b244af88f2121a19ac4af0a1e12fc19a44d189d6134221fc4f7087e00e2226c5070899111e28584f107e110f6223843c85370a6c02a447589fe11d2279c4ff09e60fc2234c50b08d112ae27b84aa893f127c223c509088d116601c812b08b210f24cec1dd13320c124cdc09b02320144152495f8826065c073895f06022666241848f0971265e20a83fe886b10d4257499581320462254c4ff09511276264849c9327123c24144d989d6136220dc41108360fac0ec4977882a25da24ac4950a1613021aec21906b926460488078931f056c0e9498d931a0792220c441007126361d2830e86c30d841c344dd89ba0e7a4c5c28107ad26260fa88f6930f059c4c2c07102e51ede28784ae883f104420f44c7877a107a21bc0750f6d0ffe1ff841c85eb10dc26342f385e6014417a43b788220fec1db841a896f10dc25b49838a1612c2151c2a30961135e26b851293030ff420c449789d6125a4bfc38509c525f6155831505fd118e1d88418887310e423144d789fe135a0e8c1d1073d025e04b819092f70e7c25a84eb09b925e6038817492ef065c0ec497581ae02e24b9c2a9059d1066208841892e303840e9496f82c6061c0be446189d61182050c0a101551106270844092db080c111496b804a053408f812e92d308ec15049678046036402a496582ce0e9a0a8c03502a20152183c307074d116628484588923037408c447b8a0e1242147c28f00a9114623d850b08a1043603a810c88f3143c23c44358a1e12fa151c4350a210a7614e804d0545258e13f833892c30974187448d887212324afc0e703bd25761c284be92b714444acc50b08f5255e0ca81d892ab0834483495384fe0cd226dc39f0a22074628584da839f074402781ce92a30ba41fb850d839610321c2c50f0a190e0e1c180530709) (q (ReplayFast.packedGroup 6 0x26bc1a487ac91d30ed40c388e7841a1212461c48507aa0af427384bd081d22de1fc89c891670354521415d885e0572454c0750f5d117e4bd830282ff05fc3d3898308bd0576215815c913f29bc15f82c311cd2086410885c8fe71fcc15e87f6909704c421e482194aa20823d6c07102011e9e15582590609123e1d9898a826b072409a848e8f33029c08781008df30834542830385561be20aec15d02ce1d540f283030dfe1d7c4c3430381c6059c4c6873f05560c5412a8303096a1d5e268849709611c561d489fe8df30954181429b91aa22a40fb885282f70fe43cc8a6682bb059c0f2817b0302198c4c780f101d202ac02d875f0e2a0a6c029815502ba1d5c03b817501ee1be45418701041a23a40fa88748df30ddc37c88f903ea222237cc3770df2139c25183b9041a0b0c53e87fa8537025c14d475780a6057403b875706ee2a0c4aa87008eaf237c48b8a7d062a29ea38ac7570c8a17740e587148ebf17344bc471595021eb403a87148b9b05540b781911472027413a448587520ddc3af83b882f7059c0f280e3086605cc092896b130e268c4c6806f01f225f40bd8485030e179c2dd85cd0e770c5453f44858752121439d820d0e0216ec1bb83b514011d7e26483d48e770ea41ab84a309ce1be442588c303ea01dc51588ac8df30ea4541837707aa0ed42dd83150b99121645b87eb15060b0c1bb88b3140a22ea0bdc5dd0df22a0439d8187076a0eac3af889f0f4e05ec2424a85940e0d5a102c205042529fe1d483770556083412a8a7f06a52a0e3a083150e012a0639d83150df129fe503830294e30ed41ea475d88d206aa242c2ab062a09543ae8a70807300e4242828a94fb1c040e5861294f718cc0e5874094f30fdc173840c94db29b432581c50cf529de06d80aa94eb00dc10f801694e7198c4c74a7192f60c0a537c8f30ff20b044744a6d839607242f9448f87ea0ebc1b9835f091e102a535c4130556111a3f6c8cd0fda0b0446149d786ee0ea422d8a19030214544eb817088ef06bc0be846108ed267e1e183e5133e13c2534c18708b5299e1bb8a5284c309841844a6584ba298e038827294a70fe4529428f852a0a3a530c45b07e607cc52f439f84b20e7c0bf4a5f86ee27964f28a1894bb28ac52dc15f0715116e1d883a914320ddc22d439581ce107c20e8397072a0fa426f4a5186ee27ba51fc98d03dd27ae0ba89eb02e50a6e33181910156045c080429985320a6a4f7c1c707f2102a201c143147d036606c80aa87830fcc1e0439b83ce29420ebc39b03ad0e4e1c989ee8163100c0584a5981b2074a4c8c3f5132127f60ac812e87730ea44fe435d87720d72040c0850101022e046808a85ab08e416a483f847220fa52bc1e7030e294252ac1070f5d07860f481e094a707242054a51895e13521f0c24b05f5092612483e1149f05741c54a4d888e11cc0d7446783ce119a525c3a302e101860318061074d119e0ca84d508ce06aa048c09100bd2926128826888cb0ea42324a47863e0c22256c7bf128609dc49d4441888212b4178406780ae019a522c04f00960462033c07f00cd0d0e11e805484370d0c08c42018026080405d82cb0435080e1018239041d290e0af81d293e700bc4f940038006001c02a4a418092013417d438782be0e1a122c2450421274606b89d089ab079c26a42d381ae0b4c05d4a3f805a08ac1ad844308ba04e251ec04f00a6084400980aa94770054008821100a202aa51cc04d0096084451bc015025d25d60528974946b0e1420e4a33885207ba37dc36f0df528c6012802102e928be50583d4945b038411e82fa9457014402981d283170ea40c54a29839217b2233c47908cd289e2128430944b072c3054a2384820842510c51112b2076a50fc157025d28760a7813c9437027415240ef81de03ac00b4a1987620d861f9841882a708fc0a9836085ab080c10840d181ae0b5411e82f6814303440504a17829e05741b4416b82d607821e0c3ff03920f042894a1589f210321aec34f06b900760a3801c884f0c7c2134a1386ee1022508c513097a1022507c31b0615283620c839703b10ade23584bd09e606ac15b840c941712f427344f7839613da0ebc39903ae111a504c9df0831196e4f481930cb5281e26884b4940b091403b4a0383261112257c4af03f5062e1d883f306ee062c20c445b88b61452500c3d506aa132626484e493cb279428949ff86ee0d544fd840a93fb0ddc1a949fb899213ea4ebc4d1139925fe04d811888cb0dbc1a9445b899e0f5222cc97f0831062e4bf83d2826f05ac0f2412b874a09c208ec44308ca062a00ec02d003a047422c813708b6115c21d837902550a9e04e82a68cc7013c4eb40df81be046217cc0df0cc6037c17c49f988f227de24381fc88b300741ba836f08b127d6029804b054927ce115843e93e30274152808f80a6064203cc3a502e1016602c808f00f1106e20a89ef09ba11fc28a841a93df0f9c1f689ed8832256c0ec49eb82aa04ba4f4c193038a06a24f3c0990921279625e840a871b0fcc205850109f213441c2838d06a51e6622284f88103020c04088468117022c04287988fc3006c00f801d0fc1278e025804903a5278642588cd066623224efc4bd0a252776108826c88a3058c086845103b9276e1df841881630aa405849c3875a270a19bc113066d) (ReplayFast.packedGroup 6 0x74155872d0c520ddc0f38404891302440e785ed0cde079c0ca8377080b11b446d401d82f6007431a40a981520bac20284890cce168c2f583770752072c2078a0b094d12260e484390a021414267848d058a12242e381870a0d12260e483f909121c542d38125086b059c4bc42c58c56165c1bb82c4880b073c21a831105d613140e588f3080a11dc32744c586220bac2f7859306ee0ea42624435862210d2202c377071f23e41f0824b099102a6054872d0c52199424485c48153104c15580a9080a0e3c3268477930e059c3af438f94a6140427c84cf0b660e3c32f440581220db41bb8373080a19bc2e786350e86064c0c383b5078e0d940988a4d073211da2d2c65f09f102a604880a9081e140427c84cf0b660e3c32f866f058a169232fc3f914050e3e1a6838f094e173a2d9c5990c6a0b161d484a681530db41bb83730cde18d43a183f908720f1c27c836508e2212a032c00300ca02a416286ef0cb61b9a162c065058a196c30381cb14ae16ca32dc2eb09811966188850a8c930f1c1b144c18622143c2608983138d1316253895709d9129e0c38a70858b1b9437685b507520ddc1a6841502c6061c1da83d509ca074412c86cc8153000c05482c48627090c03b42c580ca0b1418985c9022618bc19ec1e7039627e426a4335862e0cd2162c0650e62039c1628638815302a417583170626024c14384a7098a0cf2253c3ab099e171c1f4c1870c91024e18b82eb0bba0ddc04984d107d2140420440a9800602a439684a70e0d02a600180a900c90f9e0e58a568153039c39d83e70b9d00760f380a90039195e0738302886b0bac1fc81c908690cd613f833500d119261da83d68a0f044c0ff4435881a255c2814313862e0bac1894093841a024c2ee43cd8a0a123428443138a1e10d40344091839628a2032c06501220c4c34186890d021a1417582ab06ee0ea428784c50986134425284bd06aa0b1c20781a50be90c4e32482eb0a0e1924048828705d60c4c19ec11306790c4e26283cd055613044c183128c931acc35788e90b51141e35d85070d5110e61fc84388a0f0aac283460194562672048c091062e0c5435140918d060c44340406582ce078419081cf084a108c0f283a701d20814300864900ca02442f4406583c6073c032809183960242032c5ef00ca17aa300c6010c92196418886568c930e9c10281cf03920242244c187076a1222048c64902e605d43318155012202e40c880991041192603780f701f2017c3f989751041180618b83150e5a19944e487308bcb0aa44bd45cd84ba09c22ddc4bd14f116be0f8832081ab03544c74441846e11021f6c341135d07661cc83ed03b10ad620482b50771163601a803706d5162e0e581c90be113a60e58a78893f1a2c14086968517127c1454499823e06f209ec11f02790f3635284d10bb90b260f4832084db006c00f82c8800710bc001415d81ce1e9a001c42b04da1d6c001815d085609b43658701079a179c32583ab076a135423f84cf07ae0a0438d43cd885609b40c385e6858b0c0c4cc89d8852b0a045244269841a0d3412a83150756134424b84dd09d20f34134426d858a10bc0ae842b04da0a5424c81cb0c02162a0eec16303b90b160ae842b04da0a54162842f0932072c2c5c39b0bc910f60f381cb087a07ea1a9c4a505910b160ae842b04da0a5424c842f0dfe06043aa85e5075a08341a6858b0b1a079c0ca81cb082a1354233847f08fa11e405384d1094a12f415b848706a60d5c53c899107d210140fe836d024a1cac3ac82c5021e05c45258363062a03ec0b2821f01de1cfa24cc42f0c910a5621786c884db09b41e5800380e212642e686630ebe27fc095895504e6090414a80ab147a000a136c5bb04da10ac32d81cb14ae16ba32dc5a10c260ed447386448b7716ec300c181093111b623681ab057e0b0c4de840e893301c44c28177074a05941398955147a04ba237c3b3093111b6236846f09a214141dc82bd081d177610683b88b7710ac2dd45bf81c6283a2ddc1870b5f16ec2ee84a70b7d139e108827489a707cc0fc886a899b0fdc26644c9809e0e2a257c3a906ee0f4a24cc28107a509b6215815d09321ab435f86990766129c346825d13620d04136820b0b5e061c24244a787660ddc1d4820d05020ee4251c4c907a512660ae842b0c02072c32d86bf07520ddc032868d00e212bc34c83b3090a0f54135c20b09ce09cc25189cd13fd01961d482ab04aa083439d83b901c6134c24c84a704d60b2403280a701fd196e35f83a906ee1a641d988c3095f061c2d7401d88fa00744bb448987520ddc5178a5088bf058c0c384af03b10d3e1a783f514d50f9e15583b502c610541d5830308be0f9c1f6848888e70f1c1b241d782c21372054c1e7087a07ec0c48a57032a02a200ec1e7087a07ec0c4865f07f2295c0ca84150732075c1f8865b08e613ec237801c8cbf295c0f38195087a197c0fd847d031202a62358475097a13dc00ec1ab01520072244c415096612e427989930732077a21ec3f903ce06540e584150916122415b8959073225da00ec3f914a6007421e4303862a0c0a26fc0e709bd1fce44f87f314dd117e18a825508bd27fe1d2817493f7009401081769393083453389bd93f60ee20bdc34d082a065c0bd498b82620d924bdc3f71379004e00980f292ab))) (q (q (ReplayFast.packedGroup 6 0x5ee473863481db075c1f9817b135a03b20bdc17b01c607940eb83f301220b420bdc98102f50b46372843d083907960eb83f302f602440b381e501c603b418a841d0a22260c3d386cc81db05ec0b381d7082e079421880910dca18a439681cb041a0e341b6837101da1cbc1e18363074e081c13141d783ae05ec1cf87350c7a072c18a82ab01220d3c3a4820d075a260407183030df212cc0d3835283af02441cf86f28333125c268834d075a075c258417b83321a8c168817b01221a0c1f9824f8832066e22685108333093c16841299432132c2ee400183360664000845702510b461cf86b70e6a0244379863d03ce0b421a7c6f311b61d24515820d00ee241a18cc6090dde0f9c2da42d181ce0c0c4cc81dc858b12dc03442bd945601da048c2bd136e02420bdc3bf0b51029e0f688e28123029c04881cf063205ec20883f3058a0f0420e851303da1d8c47182b309e6065c1c742bd857a029c18c85ae857b0c6405382d107260b141dc82b703261a8c1a786b10d5e0af421843b98632029c1688393058a17dc3148469032e0d3c31c86370c6a0af61a682bc872718f40f385af0d6d0b460538091039e0c640f888d4858b029c2f682b70c990af615581c907e610445358a4d09f604c41628a52857710441c94249832a079c20a81cb03fb0fdc17382a914f213ec3b38446837f28d427c40a7814e07f40df89b704920b9c15483f3083a144c25484bd05a229e405681c3037a25ac21a424987e61c7420e85111302260c07187a70e0506fe05381fd05760b9c154831907e6107428a851308c212a425e82d104d629e405682b7038607bc2cc81bf02c60efc1f841fd814e0bcc18c87210c7a0b9c0e581fd136e0c8c2ea88f513c626044be82490e2107f618c81fc8577188c15b869a83fb1c8435b82bb0c7906ae1bb83b9057a1022053c31908aa0c6422580a712c203c40d586b3056e18e20d5c44b04ba0c645328071135e28fc12083e3042205dc00a812f12d6055c0dc40a792c2038c07886b70c7a072c0f3819513b211f423581ab014e11e424381fd021e1eb2225c44b063210c40b3898700e225e41ed83df07c627ac4b5836504ea005441f8211064a090c16c444b863211542254469863211561e58430889705ec12786b302f60fcc2fb81cb0b520efc20c8513097a103418c81ef0896278c22a86b10786017c19284370d1d11564c886ae8897238c15f87f1014206ea127c3f3056e18a42cc83bf083214444c1824e87e304c40be818100e225ac0bb417b86321adc31e85d500e205ea15bc3f308220ada1ccc47d07310e4e1c983f109e6264c1ccc51314190d3e1db834f0a210ade0e5819503ce112c15b839387320e4a225c51313a910f6151830087d7039c1f5815c880b090c17d4319887a101412e8a4705e6112c17383188897263434d443d880a097421e8a4708aa0b9c179831986321094184431984ba0bf41328921063212ec2258071135e1ddc03d80670f65115631183e70b8110f62148639039610f438f845509f629e222ac429080a11544c686b288ab10a421e871f07ee0aa40ec8638887b1014047c25d148d0136026808e880b105c1cfc42900390e3e2fb88b70c990b161b684f083bb07744ec85988577072c15483f714f213ec0ecc959082a079c0ca81d9088d0ae60c081fa84d71a6c27485f6849301d43df405d80ea01743d941d18f6a209c083887082ff039c3d381d102fe12e40fb84550219074612c84de8153029c07180fa80cb0cc4463401d8006019400e81d105d602a403882c90492072c13581e702f60ae418885c88573244430088da84d70bac35d86a906220e3c1b6837104d61b02124c62f098217f20e8c0a90c7201c416486b30ba205ee0e584670f320cf2054c1cf0b1605ec17581d108ee092420a81e7032a0bac46d8761062219a421c80a909f60aec3ae42498d761944354834d08260aac05441d185d618bc2f8843909f6260c32c861c82f7162c39886390e8a19c420982ab069a0fe40c9865f09f2294c4c8836d0e960f1c1b28131149902a62d28438803b0074054817b03a2196c31581cb14ae171a0e8c01d015205ec17583770cb607440e581e7032a11b41c741d187520d3420a82c503a2165a0bdc2eb02f6092415c831105921a9215cc1cb071e0dcc1c7836d00e20b2435c826b878e19241b282d512d627fc1394249859217e20bdc2eb06ee0ea40bd81cb081e0e3c2808311099e129c16485a682f701c40bd82c90b2905ee1d48377030e0ed4253826b090902a600e80a90e5a18a41bb81cb02f6079c0ca82b88153007405482490c6a072c52b85ce8493007405483770492079c0ca81cb057311b415c438f871e28ac3008a5b129d0ae646d8a5d122d09262098248849f057430c424987520ddc1a685990b6607460b18187076a139424281d10416093c53140a9815205ec16486ae82f70ddc0e582b90a02103c0bd8377030e0ed424282bd073e23e4456875f04920e944d7439f9456296c53988d285730ea426784a702f70b242d440a9882617dc31a81e1069a0ea42cc8161030e0ed41cf8618803b073c054801d05d6196c0bd86670bd60ddc0f38195039611b41c7417b887213ec234817b0c56079c21e89e900e20604092817682f710e428084d103920ddc0bd83b905720e3e1c788f2803b073c0488489032e) (ReplayFast.packedGroup 6 0x9fc14e894283cb082c071817f03ca1cf2105c1d70e32178c089845103ce191a0bfc1d702fe077e195843082ff075c188817f0d8e0b241908677084a191c0d681cf038a23da0ebc6470416016c0ef873d03ae098436381e7069d098602d81df0e7a14444c1898101c61e9c38c420b8006016a0bfc5e30e320aac0bf41df837e1d6c0ef831b0e522634363864703c306540f3828283bf0c2c07181bf0eb603c436381d70a2225644ec864683af131c38c416b88d60e6202dc63b02d61bc402d86b5032a078439981d714ca26e403889610e8e082c12080e3042200544f5816103be11fc4c984d10a320d5c15181250ea205dc21489f083af0e440b586f100b61ad40ca81e10e6625843a380e30752077c3a6899308521464151875082d705ac1d6874682d7016c35a81e703c21ccc3a3820d04ca1c3c0b5875108521d3414e828111fe24142128261042505ae02d86b502d6075a141c2a907fa0aea0f0c70f03c212dc02d815d0d6903b61a680ec83c3120402d86b50c7613542e9416b82c6174a02dc74702ce016c378898d0e66095418a8757096a142c387405b8c76059c4c3807113d626040b582830ea2078433981cf0ba6016c0e2842511521c3a141c07102ce27ac4c68733130e18ec20b843107c609d41928a3b05050a8e263870e85071d1c14186f100e203fc071870f0f4e0a8c2634283862a0a0c40781a7122908fe11f836a82ff058c0bf43f189da0bd411e43ef83de06ea17fc7b705fd0ee60a981bc873f0fcc50c89df14250e5625e8394866f131c19b433b8a2a271219bc9c50b790abe1b7835c813b013404e82a0847f08fc0ac838a8357145428984d1097a06aa124c3f313c906fe20b8002833b06fc358842f033906ae1f981aa833b1b0412486c50d8628642fd819d0d7106fe36182490d8a0fcc17585fb037e1432156c1130ce90926124869f0d860fdc21586b1022610a436082e50bf6143428182f506760a14349428380d2281c4e1424988561ac412486a7063e023c2148687053a1b0418b8287128d092634982490cb21edc25f83110a1d092617586c28443044c4b141b3830e09220d8c1cb0815065e1d8841e830b0e144ed41838006060c00083950a060bd418b83368307060c0018000830702bc1ca84fb1306060c346898d0dd6196436a4183872a140c17a82eb015e06b42878311030626e4089827d0675060e2d786ac821b0eb408640e580a20392099c37306e21902086c20d02190126024829e821b09fc52440e580920a82057c221085207240cb83f9073e00041ca84f908e206bc0d881b30a0a123428182f5089e0ee40f382eb014e10543228547069a111415782ad0c42044c28380af0b420cec0868185030604cc14180e509c109261d5848e847b044c19d4221873e00040e4839509f60bac1fc8197082a06b411082cb05520bcc22381cf0ec908861cf80010772029c0e4839507de079c218819707f213e423881af026206c405682eb035a0884212831f05e6073c470422185d626c414e822105e6073c3128615050a23b2110c26104920b6c1708423047a088417d84c906c90fbe00e8430879b0ecc14284ae877307241e68394873f000c053c0a7132d075618d82da8353079c0d440a78a26065c1fc81c9097a10e40d681cf082e10540ea80a703da1d8c15984f2814f0754053439585d610e21c9c3b107a506ce016802b03650e3e1a683ad071b10541df816309b90dfe25e839886cf0a1414386ce86c70a1c301434f87de256c1ca431985d60002051c0a314ed0c0e1e18366843b0dfc1e1821d06c50b3e0958172857b01b412f8270816302c4254838e856b0f1c4c5426b85f60b7212bc25107a626ac13c417b878605ea129c3bf02c627b20cec37707520fcc28a851304a6134425e8355033a102a129c377069a0fcc20885150a26134425e82b509e509261c6842683fb0e8c0b941dd870a11e4506419985b628b4170417b87ee0b9c15484a9097a0b3c4d584cc81db0ea426e409186061822000c001131a03b2000c19900021a6c04886b704d613e41c282230d1d02461a78001812206641798001056e092439040018632105429b85390c7a188c1f982a90b32058c1df84190a2a144c26884bd14f2073431a834d075a270c27984dd04ae094c0004091882a0664179817b0122079c0ca842903ba07f42e041dd89aa0f9c23e85bb0e3d05ee0e58091885218e42cc83b5012205ec304419983ba17dc0e580910d0616a41c986b708220fcc1df84190a2a144c28884d1097a103415e86af0d1e0d344e18251033e06641598446857b024434185f703961abc0f7820d11aa0af447e439383ba0d3e2d480910d0610a435983b5030e239c35741dd882a077418c834f03ce18f41f986350c320d341d683bd04a2166420c816309b50d3e0ee831907260adc2ea84d508fa11ac27b812501da072c233839b0302065422f874f01220d3c5258353147e0b0c47e43938b3218f40b1861903ae0eb431a431981221bcc15b860883bb02440ee81e7085218242cc8639076a05ee0c3817a83bb03b418f809108520c64523830b01c6077423f847d08f213442358487072618d42ee86388727072c27b81fb024a060403c438f8a260ffa1c6c3a1148d0d4e502807704820f92181c63905021862168c02700461fca0f2c31f0615075e1de82510835)) (q (ReplayFast.packedGroup 6 0xe04445436f8e260dbc38b40c1909a030440e439b848e09d2041c84f103e041c3d540818102020a1c0c3810f8906960d2886a86fb06fc17941a1834225221bcc08700310dd61fc81f903ee1fba1aec41506b90d9e0b683a684570d9c386836705021bb20d3c41311be07dc45841a590860f4443140c386ee0dcc37a408b8116030a099c3cb02660ddc31f4105820a016a0d0c2310456249a017c39b0f9a1f440d087d2805b00bc01687fd034a2242017c02d034606843f2402d911a1fd40d388d6805300bc01680290f45089e0ab81d281e700340794147828e05cc49c8227125d0d8e08387b081870ffc3e380c30fa1004e1e58091050a0d8a007c00f002505ce1148172828f0de41be83750ea505160a3814502962262079c01101e5102e00d801f100900ae015840a882b105446b81f711550d76423835d10ad02060448080811b10843eb408381060202045c0c50115020e046808280c3018400b44218f9e0f443ef441b90820f4442f441583ea07e445a441389a607d445d440b805a00a43c84147911e051c47c439b8736068c0d2883a88130a1c1428554880b0ccc4674399819e0e621ffc0c7018a02fc40a43f98fd207d43f543f78efa02143b440c1820e1ea2045c0cb01821f2a040c08101161e92032c3f700ca23321fbc333065e23221c7c115022e0152041c0830f390e261c4826b00a908e601b823900a90e06083883486bb07cc431433790ba213418ec1f310d109a61558268852b0aac14a410580ba0a1c14286d282070c2c08281030f290c2e41b81050f4104260a5801b018e27ca067c0c9019a033c3e84105820a042217cc95b032d0bd640981070f2d0b461f981b0858b1ffc0d28892857b0d0c2518464856b014418e415b82b6055c0bb429593520a5214cc2c5052b145c4ea8336829b080c18982d8827b053409e413b82760e0427840e581ca0d2a137c26f06b909b6155826c8043008414c417f804205fa147c02114e9098e010828e81df008407741518042054200bc021002d0156010805480c7018c131426f89ae088a03dc07b086d09a619582f8803b105c00e425781ba095a0d4c195035109862098268847b0fcc52f420f87560a52021c043056a0af42ac420b862e0834496404384de26e4000820f047a0ad41308043006e00c4019820b1055098615a8001041e08f41308043866200f401d8037006200fc08c81d30a5a155c0e5804284c300f401d803104c20464089879e847b0af4107823d056a01d428f423d8062000410787bd064e131c28b82f5006e00cc16e82e304790ad6000820f04fe0c5c01880330569083e000800b00820af42aa820f062e00f401d830b02320b42185c20d0abd0b46018803310ea1ee40838828857b09bc005804104ba277215ac82f0f76098601e803b006e0464130425f807a00ec12f82bd02320ad2137c03100660c9413782d10aee157418582b5098e14444c1838f0f2a040c3d3438f806e00cc083835f905a09dc418430b807a00ec08c42bd806200cc15e42d1807a00ec08c830b05a2156a185c1130622221a168c0310066097c15a82bd86621ef40838830856b00dc018887f0f4209dc43d42a3865a21fa137c3250af615e42b4831104bf00dc01882a284af278c08c4253836a073a0e3c49d09d906be06d8404830b0c9416c4173845a08d449441218766133c24d828104ad011e25e847507f2071c4f781af06da0ad2022c17702e60484097404390ae1e6c13b8854804b28740de4023801e097c15e8a2304e500860118043004200940238429032205da013c2d111be069c3fd4023804614940218021004a011c4fd89ff030206441ed89650aa6163c18585488047061402280230086011c0138191004a10ca022c1850086011c0138191008a0094534825308661532129c045030a29a41f3853a830b009c02e81970086011c0138191004a06142198550830b0114288895909aa150a011c3f3004e011401180210a9e14fc0ca89db0a22256427780e301fd05f60ca8252804f01141df802713f628c40c0816102ce15442a6818507e60db41b889db033a1454230817d026213c2013c04513f6008401289ff004e0d7c29d854307e6276c28a83e304de14ac1c782510a5d0d7e02283bf09aa264c28c841e830b01142a8852907e6072c0c2840a85a306841af4045808e01140e985230a360fcc0e58521098e144c25e850d05c60b421eac3b107a902ce01580b287eb254c4ae82828213042440c439b9072069c428435186a222221ccc0cb0fed0e460e587f286c324bc4a282c11019086610c89728517019c13b828a86bf0694400415f82be259a1abc0d302310d1e212832486870dc41b7805c8307060c325430d868e0bea185c1cb07350bfe1fa8371134a0d7a14cc24705320bea000c00100b506160c284f885f30fcc188831905fe285215dc31908190a8e4a387c304ee24f2141c3bd06c109ae1e3858c84c3041c43c827710f9082e13b879283cb00cc01b82e083af15942b1801682ff00dc1a140b9817209aa02ec05d0d8e05fc4c6873c80bb01740ef81d6821b0c5c086405d84c2079439481d70656082c071817f0e7a097417982e5061a10942108719074e01742f1426183ca1ca40eb832b0dfa09842128719053a044c13f886d05f20b9448d42618dfa079439481d706560bcc17287190656) (ReplayFast.packedGroup 6 0x187c02d80950c22187c263851708a6105c4d8832712c2038c038825d0b9a09cc16a809b020206bc05082dc8137043c04d810b01be02b416e4095892604343214087938a167a042c34501f901fe43683631049019e07d80ff012a046202bc35f0f29006619988f4801b08644c3800d0032019c038805680cf261c038810107c6266a02bc10104b601444ca4019930e01c407480ab1476014413a83e31435003610c80e9130e01c400687ad015628ec13a82930cc500360b38979043204dc006898712da047c08d801502aa01c408b811501ea0e3c1318275048a006421681908033045c08a816712f2261c0aa807104ea08e41458225065609940748229079628ac2d78345035a05ec01480190596021c02b807f010a0fdc15f877e80af015c033828d094202fc3b9878702121dea05fc01b01920afc21f878b02961dd2033c01b0f061df43bc87710192100a02bc05700ce274c22484ab017e23b449a8109128902fe06482bf05e223bc2038948810f00a43df87af0ed61f143de80c902960de200cc029017607840a180bf0282006420a80870ed508a608b816712f226fc4c3401980321e1400c82bf0f11050e45382bf1149021e04387bc828305040a188fa81d303a44c0421980e2059c4f54183830617ca0f4c1e90a22256430884d50b7107a626386d283c31e543b7882d045220c20bdc8070eda202c114878e827704ec03882b70c5605ec31783df07ba0b3a09dc3f3015e01c415b85350bd618ac0bd862f085e185c2cb8001077a276c0b18515073611841b8862d0276267c02282bd052d05ee4eb818b04fa04aa0a8c247061904d618a825504c205843ab40dd84f6126c19d40a98d1226343734047808e0ff405484630a22260c28984bd01ba26340b3898101c604d437b80a514f104d61e589d70dd216e43d38187089502a606e8047026a0ff42178001131a0b9420e8513097a02a430389510dd102a61fe841d0a2612941588311136a0a54163810f015104d61fe841d0a2612f402e84e90c1d037606e8047026a0544307861107fa118c28984bd099a0ddc3054151826a0544217860882a304d4023861113aa144c25482e902f6183410c8602826b078402340dd808e0ff434589d50a2612f42fa868b08021432023c605008e1b8421786df01ba1b8c0e5823d0db5037621580478c0a037437180470b61037637081cb0db2037433f898d04d21b5a06ec6e107320182023c4290dbe061c36c86e102a203740f48655039204d428386dd0c0a011c24541518dc21b7c33f83e70c09037606e811308561b6206ec6e10c0a072c06e886110a6079c0e782c90cfd037630280dd03ce0c8433f40dd8dc218140e588d51456278c12b80dd14860544216890308e61b7c1b986dc87370fcc4ea89df09f9032e0e580ca86870e6c1a185df06ee17821cdc5db087217620b4c1690735104e49189190582200a200c68b05ce19fa1dac43d121107fe1e881fe85eb0bd43a043758392017214dc1e7080101860f38060846b0ed44b741a7821e069a119c0d312fd017e179805e8093012414d4231878a0c92065c3f314121032063c0c70196104a063c85b018e1f6a0f5c96503d508be21a8912845b250440482c112590696408894f058224ca0d1c1a50836068c04640cf880e1102059c0cf045e2514118892a813f027c05940cf846608b2062c0c5019e08d200fc01b003e0dd43ea444b8da21b3c22d86d2846b216406380cb0fb108b61168235126108de0a18149113908be1178237125d048e0b78122888b059c2198123829e048a21cc37306ee175a048c43901210e9e0b381fd11b20e9a21ec913059a208a21cc32b0026270213fc65d04fe1982111c2230a1510061f981cb032a07744fb42198802086221ac90f066621a2213c6490339108e0e081bb145605421fcc3f90bd6072431843f9839618c40e2866a844712dc28b8282840f0ff411183f90a21064e1038062808f064c0234121875604821fcc2a903b10cde510841e858b0b1446e41f7866e07dc46e81f911710e661728398875f22fc48081f311c50e6617586e0865b0bac17286268647026c248431d91c221bc0fc88bc83ef07dc0fa88ae857b0f8c331429b87460f92017c16f005d09c614d8860842701dc1098053146d019603289e1108e0cb44244253875e0af206cc1790f8101b6120823b0411017e000843108460fe41918113110e0a8c44183d907c62134138831d04a6278c02f806d01d2036415f87dc85470a8c1cc43f9931a108a1bfc37f07f10fd618b82eb07e9108e19381ef04e10fe64888867066624321ccc399110d0a5e14b829100a90126028804886ff0dfc197833112150e6e0b280168733251c199894c85370a6c0f9884485470e64151888287330cbc198894286ff2194196886286170cc449242f58cda02bc35640a5944a1bda030c3f3032a0dfc286400f81e6003c05280608343092c12383e482e705cc0d0428b84860e6a138c11310e5063e0c6818f00a9096e138825b09cd040e4438833020e1f0a036c10305ea0c2a011c06d004508a6114828a829f053c0c840c5818a0e6214ac3110529040e071810285f3034c4ca428b810e0a2a0edc2f903b50c7618e885c8187030c1fc441b8836215a210c90f11e207d443f4415810a01fc3c04413818a1fe21ffc45907ad0fe637d86f68703)))) (q (q (ReplayFast.packedGroup 6 0x28ac4f18035001e0c94151400f865603ec151805f070e03ac18382dd043e00ea004c8b300860f7c1ee8429001600244c689b906a607bc0dc896b02a601e40b88209061e0594019400981420cac027800f0012034c033400980860f7c1ee842906560c94117800900fe01940fc801880ff07cc4264065866607cc465400980122172027c04307be0f744c08005074e03dc502837f00ca07cc3f9400b80fe105c021832b03e2002c0388089137229944b089b105220f8c16a80eb064e011402780b88113073c1958325124a239418883f8801701fc20b81f1064201fc20b81f10086073c0058089062e0ebc47183e301ba09fc48e408983d21a2a005c32b07e60c6400583c1055a072c18b85e880ff010c195807f085226340f681cf14da060c089885311aa19e40f388e106321b2a03fc043085216bc19582f5062201fc18c850f0982130c1ca865280ff0aac33d86cb12be058c2f340618c66188419a861280af015c18882990a16180a02bc61707ea181a005c3f300162752020c071008201344f8825a8087015c02e800500860cac047862f0d52044c19e85c880af010c0ef832b053a017408980570c1e19040488319062e082c4a38313017d015e089805d00ae02a419e85b680af01740e5811300ad016e47f8a27121d015e1958319062e015c42d86011101015e33c825711e501560b08397073a107c3ab85148087017419582fd003a10c2020c071130a01144fa812a807f0f2c20b8430807b038c008c07113d603f407f8011022a02aa006c3f303ce06540e5829b00c205f40ee800d019a121c27c812703f606c4044837b023900360ca81e702d606a2002c005001900ee0028168801f00140074037800a063a01ac00502bd00860028020806700140774017800a005a018c00500a9006620288c680130064478400787620ffa002c033001200f4002897f007a001c05580fa8017144c25e82ba801300cc018800b082e001401e8009007e010409782fb086200040e9813507c60f64022807903d603dc18e832f04e100ce2178005069200f4020800500760a8400380ab0f5900c601a8005007a00ec10d800b082e00c4019803701e207bc0e84037806a00dc1a08004806f273c0054035806200cc0818005007a00ec1a481188017000c0058005008616242188037006a0f74181404380161644002803d006210c41f183dd02a20c6429383bb0b060dc417f80d911a1002e0018429000a00ec02082a4800b016c002800b0852010a005c00500ae03d4087800b084a0004204807e821f001421840f5808201c412d400b807a001c005803f00820bec0e98541015608441c8405b81ea015c0028431084a016c02e807f050a159a03fc03d007600c4019811900fd03d62148043000b03d4002842f00b9001607a800500060edc28984bd085e15040e589910afd03d602b800500060edc28984bd0a2a13641fd833f01ea0dcc087826f036214c2087c037006606c416e853281eb159c2c0803700660abc16e8572800b10bc07a856104d615a42b38007000a002400581d707e600dc01a8a190a2612f429881b106da0da207ac0f5037e161c2c4810f085e16141bb857c821f0a0c28984bd07e606c429e40f5806e00d42178369007e01041c5405780ae00c401a8117021e10a42c88569026e0f7c07a81410286228c3de81790a4d050e2c8803d006200fc13b854b03a6072c3d74141806e164401e803f0a96074c0e588ea826f00dc2b480350606162409b83710b0504de01b8031127e1f1413b894a821f043c2b485670aca09ac2b08373007a00ec01f8041071214c40e981cb11f5045e02b8417021e10c42ae803d006e00d402082fb0ace0fcc17588a51276045c2b083b706b62842087c25f0001015e01e8041085e10ac02b81e505ed03d601b803101ea231202bc34b021e00dc01982df00ae15c42ba857307e627542898519097a123409b818b0ad504de29981cb03fe06c202bc057006200dc00380050012002c0eb805d05ce12b202bc0570ad2159c01b8033076a29842af4057807600dc0188033007e01042568057059a24dc1c5893f07a206444624135807a00d4019803f03a606f208bc037006a0f0c1b540a381fa028c080410d87e6284450c40f58f5209dc46540df864206dc1b4824b1396293c0ac843281bb07240e2808681930eac0d88a0b08dd02fe21280f480eb01d40d981c707660944140827a812b0ef403a80dc80fb01f421b408f93722994120807113ea286c02240878a8a02542ff800d0c2202fc04786310336021a05fc0950bfe023c31885450c9610ac214805b00ba00343088069019212d204ac08f0c62025405f83150c2102fe04a808f0c620c4405f805a812b023c318809500b6037c05f861081bf025402d842f00ba023c318864301be042609a84b481bf023c32b863081930a1c1d584cf07d2167a04ac0950c96044c214805d011e18c407383010f6e12fc19c82850c3d0256047863101ce0a52047c08f085e10a4325861f098e0e1404a408f931a17fc02e808f00b610ac32580c90c220eac321861f069a09442638515071a167a047c05d065610c406f8611011e0df408989b1144e187c142832d01eb21bc4cd891a81bf190c30f820d062e088424a820e819302fc04d8630817f187c2a2800d0bfe10ac1f5864a813709741f689b0812b) (q (ReplayFast.packedGroup 6 0x55401880990201003e1d583a9014a1fca006c1a7110a0234160887680170f240318964800f001c215800100120034005800f0632072c008809306ee103c2808505099e12341e6867d03ce1422008c3cb053a08ac00883170d0a044c0f388630cf2242a008c8ef0c022502007c3cb053a04140088317001e24340f386bc8023041414e868b03ce016a007c3a907960c5c106820b121a094c1018a0503ce109a005c0070856002a006c0070856002c21580870632000400483cb003a0a74009800d0c16180c1f883cc801b021c18c831712820bcc3008679063e1082003c0070007000c22a8008801700241e58040800f001c006800b0d561af4004800f0d160424034400f800e003400586ab001e000435e82ab0d2e096426380090762104428a851101da260c0b0803d0609003e00484170796077a006c00d007e0022006c007010e002c20b800903ce0d3c006807100221c2c09581ef0b960d0403d400d869e1ba4385834f04a20a0404a85ca8017001c00483b1082e0f2c04384310136002c35e871303ce065410383370b7e1c9a005c00b0d16127c34b8251012a16b2005c0870016283c0718087032a079c0ed400b808e06541a6800b0e0a01d42e1400b88220ff415484f30a26118a003c00d0016105c00483cb0862026c0038685056e182a003c00b001a00241e584170862003c1f983b107560a040108251068a0d0418d8a19000e145428981810936133c25e82790726085c1b6837300320d7452581c312d629e41b4872280430024005800d001e0c241d0801987e600642fc80c913aa0dcc28a81210339006614083ab07e60ec415b84190a2a133c09081330725003e30d82b70d2100360058009025200241e584170862026c02384f5074a275a005c0090016003c15b8009007e003415583f307621064065851105c60b9c4c1869d0d22096412783050d0a038c03880ff010a028416d400f801200fc00682ab07e60ec42fc84190a2a144423084cf1306003c1b681330b3608d409883650c360e8c12c81b3060a00f4305400f87620fcc2fc84190a2e114c05385ef082e09240e183ef0906039c05681f50215003619583f3076229a41bb8419073e062c124812908b6275c28981ab05de0bb413e81cd03120e94252822304da00e44d7851c8017002c53485a7056e04a409d860680171a9415b862a8013003c004800b00ba000c4ea8513095210ac00c898d0042026c00681c307de02b405085e500460c6c0a681ef124a246416188028047072c312400d93aa144c25e83f3081a29e417180230d4215bc2b68625001a1c92011c31b03aa053405087f3036a104a010c05d03c6073c0f680af06ea02c4350831b11c90046038801101e627aa00cc00f0856000c004800b00ba00640388023000a07bc4ea85111306256401085ab056e1672010c02109aa18bc0ae861c80431aa434a807d0f4e038c04240198012002c007805d0006275428a85130a22146426884bd091a00640108983001e000c004800b00ba0fcc4d682ab0c1e0764344898101c61e9c368402187e6104431787370dce14340e582b7069a270c15986a9024a111c219819f0571006600780030012002c02e89d50a2a104400c87370dce17241a68055075a0efc26e82510e11006600780030012002c02e89d50a22260c1f98301135a038c07389810d11003e0048000801710bc00040098086002c00483db07860f141958a4b027a003c00c83c5037a07040cc81ef131a08c200cc05f04ae06f2007c1fd00de0f14195800f06ae017a007c32b03fa01bc05a81190786292c09e83c5044e0cac0dc81ef131a0c940fb40098016010c1958009001e006405b80b5004208cc21483e302a20284080807100de00940b28171025a047c0e98031037208ec0f7898d0309009614f8053025e05dc0b8807900de00ec0368030804302d405b832b08520f944ca803700420b4c16b824d01420404038820506cd008619580b5132a028406a8021131a07bc48f830b10e5008615180a300e205bc15182e30842008401782c506622622010c08700c22754288898300ad0066007800900860cac00c83e505f210a4195805e8033003c021832b085208cc02f400f8012002c021832b0042003c029804b031a0a7c1f2400f8086002c004800f065600640378021085200cc51981bb0846009452c805f01f60b6c192830702da0122019c429131a0c844c080f700be0d1c16d40198086002c214832b003100964f3832307c9006600c81bb037a07bc4b589a08033095c00c4021885201c400281ef0376095c0ad801994b20402007c32b1376003c17d8021048626cc19586010656003c17d81a1137613ac12182f3043a29040bf80210cf210a40d681bb03de26340748167037a009408f81750156022c00c400f8656003a00cc2cb003205cc08981450fc200bc40b83510f3e1f6c04f80730b350066089802f06220c5c303400f81b603840288679148210a40808071053e0bcc03883e506ce0fbc4c68981032600ca004c00b00860cac21483df001226ec1f080d701c2006400780448033059424c8170801f01ac0388019001d00ce19282e0803306f44fe815306a601e4104400f8376005c07481ee8013010c1ef842900160cac004800f0066006402f8a4501ee0112019c98107dd00661dc82dc801f0f74214832b04ae) (ReplayFast.packedGroup 4 0xf2c037898d0026002c00a812f00a60a8450f821301f205bc1c1800c80370f240c989648027001c0028009079603a40b3801100de01ac19089810b5e004c219821312d604944be898d01f203dc2188003003a006c0de80190042003c012802b07620da41b681970a2a144c26884cf097a0d541e98023014a11bc38982d10c35008600483cb00410096109896b0796003c012836d06d200ae4b482d7069500961d883d5134e138a00dc21312d604941ac81ad0796070c515815703a606d44b88a1f14b60a8405e802b002a046c1b480b30102085416581970a2a1344012802f0036020c15f8236805f1f3c3e481070f19006e00d809f057e206a012c0b30046102c1b081490886117409c87e7057e2282011c3cf07a209241aa86f7062a1ce200ec007000a00241e580e902ce0044037806b130216bc0098433042603e400e8a2b02ae25c452d82a1034a08b41e887ec803b001c0028009079603a40b3801100de01ac4c085af002610cc109896b024a263407c80f701c610c400181bd00320074010c0d101bd00761e5800f003a0d2c4b482d8803b0b5c0cb83690a2a14441b684d1099e260c1aa83d50602061c2e3401981760ca44e880e48027198c0918097029e263c50b81bd051e02ea008c00701d200241e583a70cc602ac026816702ea))) (q (q (ReplayFast.packedGroup 3 0x3400a8027021a021a00ac3b101860064065802d05020dba006c3cb0706051c44d800d0032030c00a802c803304cc04340158fc20a24140820108f610ec08880c704ce20f2006c7e3112a0b0c44b400b800e2604008806f12fa25ac00483cb131a03a400284310b5e004c109801b005205bc07c80f70656002c00a812f143e014c09f81bd0542006404082cb001a030c00e801f06ba008406287f30fda033c13388c080430cfc0fb400d80120f2c0098383000e2634002801100de26040058015025e014c15080f702de287c07c8003001a0b8c0868087034e068a00ec3cb030e0d0a006c00700120014008898101ee) (ReplayFast.packedGroup 2 0x198c153899505f60a8a001c00900060ec4003800501d226341e5801100de01ac2188981065603dc07c897d0b5e004c0058433088a06040268663012e053c4c7801700ee04fc0de87e101760b2c1e4809d12ca064c014800d018a003c0cb8515099e0f541eb80c3002a0a2406787f2801b0f2c1c182e3067e)) (q (ReplayFast.packedGroup 1 0x25ac11f8472801b000c2158001000e0b24002800907960c844c0842500160e9c4d18059001a13fc4ba82b5054500361e58383018200741c0400b809a) (ReplayFast.packedGroup 0 0x120f2c0038005000610ac000800d078e0c84513800b0866)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14350 : (runProg 6 (evenMask 217) (s14350,get4 s14350 0) p14350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h62 h64 h78 h86 h87 h96 h103 h106 h110 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u126 (R u86 (R u78 Z1546 78) 86) 126)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u126 (R u117 (R u86 Z2788 86) 117) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have u128 := (R u126 (R (R (R (R Z3208 u94 94) u110 110) u118 118) u125 125) 126)
  have u122 := (R u126 (R (R (R (R Z3209 u94 94) u110 110) u118 118) u125 125) 126)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have good : Claims4 f s14350 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7135 u94 94),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1659,(R u57 Z3013 57),(R Z5339 u90 90)⟩,⟨⟨(R u4 Z339 4),(R Z7479 u110 110),(R u4 Z339 4),(R u4 Z339 4)⟩,Z2033,Z3595,Z5524⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R Z7737 u31 31) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,(R Z2318 u47 47),Z3862,(R Z5706 u124 124)⟩,⟨Z1182,Z2699,(R (R Z4684 u114 114) u124 124),(R Z6871 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7245 u47 47),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1813 u103 103),(R u128 Z3245 128),(R (R Z5372 u90 90) u103 103)⟩,⟨⟨(R u65 Z415 65),Z7618,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z2079 u103 103),Z3691,Z5555⟩,⟨⟨(R u65 Z843 65),(R (R Z7787 u31 31) u110 110),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2449 u79 79) u103 103),(R (R Z4210 u87 87) u103 103),Z5801⟩,⟨Z1299,(R u117 Z2744 117),(R (R Z5207 u87 87) u90 90),(R Z6943 u47 47)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z7423,(R u68 Z163 68),(R u68 Z163 68)⟩,(R u68 Z1857 68),Z3355,(R (R Z5404 u90 90) u114 114)⟩,⟨⟨(R u4 Z551 4),Z7662,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u42 Z2151 42),Z3759,Z5577⟩,⟨⟨(R u4 Z978 4),(R Z7833 u110 110),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u128 Z2488 128),(R Z4300 u90 90),(R Z5836 u124 124)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u53 Z2822 53),(R Z5278 u87 87),Z7029⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7444 u31 31) u94 94),(R u65 Z218 65),(R u65 Z218 65)⟩,(R u117 Z1914 117),Z3540,(R (R Z5461 u103 103) u124 124)⟩,⟨⟨(R u68 Z592 68),(R Z7700 u31 31),(R u68 Z592 68),(R u68 Z592 68)⟩,(R (R Z2241 u105 105) u123 123),Z3823,(R Z5677 u124 124)⟩,⟨Z1023,Z2649,(R Z4536 u103 103),(R Z6493 u94 94)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2904,(R (R Z5304 u87 87) u124 124),Z7087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7159 u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1706 u105 105) u113 113),(R (R Z3073 u58 58) u64 64),(R Z5356 u90 90)⟩,⟨⟨(R u4 Z351 4),(R Z7484 u110 110),(R u4 Z351 4),(R u4 Z351 4)⟩,Z2046,Z3615,Z5528⟩,⟨⟨(R u15 Z716 15),(R (R Z7751 u47 47) u94 94),(R u15 Z716 15),(R u15 Z716 15)⟩,(R (R (R Z2342 u105 105) u110 110) u125 125),Z3868,(R Z5728 u103 103)⟩,⟨(R u32 Z1202 32),(R Z2717 u124 124),Z4708,(R (R Z6878 u47 47) u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7268 u110 110),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u4 Z1825 4),(R u128 (R u126 Z3292 126) 128),(R Z5390 u90 90)⟩,⟨⟨(R u42 Z456 42),(R Z7634 u31 31),(R u42 Z456 42),(R u42 Z456 42)⟩,(R u57 (R u42 Z2086 42) 57),Z3719,Z5562⟩,⟨⟨(R Z885 u22 22),Z7801,(R Z885 u22 22),(R Z885 u22 22)⟩,(R (R Z2453 u79 79) u103 103),(R Z4258 u90 90),(R Z5811 u124 124)⟩,⟨(R Z1310 u58 58),(R u53 Z2754 53),(R Z5228 u87 87),(R Z6979 u47 47)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7429,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u68 Z1863 68),Z3375,(R Z5414 u90 90)⟩,⟨⟨(R u4 Z561 4),(R Z7674 u110 110),(R u4 Z561 4),(R u4 Z561 4)⟩,(R (R u42 Z2161 42) u58 58),Z3763,Z5583⟩,⟨⟨(R u4 Z989 4),(R Z7838 u110 110),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u128 Z2500 128),(R Z4310 u90 90),(R Z5842 u114 114)⟩,⟨(R u32 Z1401 32),(R (R Z2857 u87 87) u103 103),(R Z5288 u87 87),Z7041⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z7450 u47 47) u94 94),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,Z1945,Z3564,Z5484⟩,⟨⟨(R u78 Z631 78),(R Z7708 u110 110),(R u78 Z631 78),(R u78 Z631 78)⟩,Z2248,Z3829,(R Z5684 u124 124)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z2663 u113 113) u123 123),(R Z4552 u103 103),Z6726⟩,⟨Z1592,(R u57 Z2921 57),(R Z5315 u90 90),Z7107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7168 u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1762 u106 106) u114 114),(R u57 (R u53 Z3116 53) 57),(R (R Z5360 u90 90) u124 124)⟩,⟨⟨(R u68 Z366 68),(R Z7525 u94 94),(R u68 Z366 68),(R u68 Z366 68)⟩,Z2068,Z3642,(R (R Z5536 u103 103) u114 114)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z7759 u94 94) u110 110),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,(R u42 Z2349 42),Z3882,(R Z5737 u103 103)⟩,⟨(R (R Z1233 u87 87) u96 96),(R u53 Z2725 53),(R Z4728 u124 124),Z6904⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7280 u47 47),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u4 Z1834 4),(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z5394 u90 90) u124 124)⟩,⟨⟨(R u15 Z512 15),Z7641,(R u15 Z512 15),(R u15 Z512 15)⟩,(R u57 Z2095 57),Z3735,Z5567⟩,⟨⟨Z917,Z7810,Z917,Z917⟩,Z2469,(R (R Z4272 u90 90) u103 103),Z5819⟩,⟨(R Z1364 u31 31),(R u53 Z2808 53),(R Z5249 u87 87),(R Z7003 u31 31)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z7434 u94 94),(R u68 Z172 68),(R u68 Z172 68)⟩,(R u53 Z1874 53),Z3462,Z5427⟩,⟨⟨(R u68 Z574 68),Z7680,(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z2212 u47 47),Z3780,(R Z5659 u103 103)⟩,⟨(R u68 Z1004 68),Z2576,(R Z4410 u124 124),(R Z5851 u124 124)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z2878,(R Z5294 u87 87),Z7071⟩⟩,⟨⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z7457 u31 31) u110 110),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,(R (R Z1974 u110 110) u118 118),Z3572,Z5490⟩,⟨⟨(R u78 Z635 78),(R Z7720 u47 47),(R u78 Z635 78),(R u78 Z635 78)⟩,Z2267,Z3835,(R Z5690 u124 124)⟩,⟨(R (R (R u86 Z1124 86) u94 94) u118 118),Z2668,Z4608,Z6812⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R u57 Z2929 57) u58 58),(R Z5323 u90 90),(R Z7119 u31 31)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7199 u47 47),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1782,(R (R Z3232 u47 47) u64 64),(R (R Z5366 u90 90) u103 103)⟩,⟨⟨(R u68 Z377 68),(R Z7562 u110 110),(R u68 Z377 68),(R u68 Z377 68)⟩,Z2073,Z3677,(R Z5541 u103 103)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z7773 u31 31) u47 47),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,(R (R Z2372 u14 14) u62 62),Z3886,(R (R Z5747 u103 103) u124 124)⟩,⟨(R u57 Z1253 57),(R u53 Z2732 53),(R (R Z5201 u87 87) u90 90),Z6934⟩⟩,⟨⟨⟨(R u4 Z158 4),Z7400,(R u4 Z158 4),(R u4 Z158 4)⟩,(R u68 Z1848 68),Z3339,(R Z5399 u90 90)⟩,⟨⟨(R Z540 u79 79),(R (R Z7649 u47 47) u94 94),(R Z540 u79 79),(R Z540 u79 79)⟩,(R u42 Z2141 42),Z3741,(R Z5572 u114 114)⟩,⟨⟨Z941,Z7821,Z941,Z941⟩,(R (R Z2478 u47 47) u64 64),(R Z4287 u90 90),(R (R Z5825 u114 114) u124 124)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u53 Z2818 53),(R (R Z5255 u87 87) u124 124),(R Z7012 u110 110)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7439,(R u65 Z202 65),(R u65 Z202 65)⟩,(R u53 Z1885 53),Z3489,Z5447⟩,⟨⟨(R u68 Z586 68),(R Z7692 u94 94),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R Z2236 u105 105) u123 123),Z3789,Z5673⟩,⟨(R u68 Z1012 68),Z2613,Z4512,Z5865⟩,⟨(R Z1469 u31 31),(R u128 Z2893 128),(R (R Z5299 u87 87) u114 114),Z7077⟩⟩,⟨⟨⟨(R (R Z329 u79 79) u103 103),(R Z7470 u110 110),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,(R Z1998 u47 47),Z3589,Z5505⟩,⟨⟨(R u78 Z683 78),(R Z7728 u110 110),(R u78 Z683 78),(R u78 Z683 78)⟩,(R Z2293 u124 124),Z3858,(R Z5697 u114 114)⟩,⟨Z1135,Z2678,Z4648,Z6863⟩,⟨(R u32 Z1623 32),(R u57 Z3003 57),(R (R Z5334 u90 90) u114 114),(R Z7124 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7142 u31 31) u47 47),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z1689 65),(R u57 Z3015 57),(R (R Z5352 u90 90) u103 103)⟩,⟨⟨(R u4 Z340 4),(R Z7480 u47 47),(R u4 Z340 4),(R u4 Z340 4)⟩,Z2035,Z3596,Z5525⟩,⟨⟨(R u15 Z706 15),(R (R Z7739 u31 31) u94 94),(R u15 Z706 15),(R u15 Z706 15)⟩,Z2320,Z3863,(R Z5718 u103 103)⟩,⟨(R u32 Z1187 32),(R (R Z2713 u114 114) u124 124),(R Z4692 u114 114),Z6872⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7254 u47 47) u94 94),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1814 u103 103),(R u128 Z3246 128),(R Z5383 u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z7620 u47 47),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z2080 u103 103),Z3696,Z5559⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7788 u31 31) u47 47),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R Z2450 u79 79),(R (R Z4242 u87 87) u124 124),(R Z5802 u114 114)⟩,⟨Z1300,(R u117 Z2745 117),(R Z5214 u87 87),Z6964⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7424 u94 94),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u68 Z1859 68),Z3357,(R (R (R Z5405 u90 90) u114 114) u124 124)⟩,⟨⟨(R u4 Z554 4),(R Z7663 u110 110),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u42 Z2154 42),Z3760,(R Z5578 u124 124)⟩,⟨⟨(R u4 Z980 4),(R Z7834 u47 47),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2489,(R (R Z4302 u90 90) u124 124),(R Z5838 u114 114)⟩,⟨Z1394,(R u117 Z2833 117),(R (R Z5282 u87 87) u124 124),(R (R Z7031 u47 47) u110 110)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z7447 u94 94),(R u65 Z219 65),(R u65 Z219 65)⟩,(R Z1919 u103 103),Z3543,Z5477⟩,⟨⟨Z599,(R (R Z7701 u31 31) u110 110),Z599,Z599⟩,Z2242,Z3826,Z5679⟩,⟨(R u53 Z1038 53),(R (R Z2660 u113 113) u123 123),(R Z4538 u103 103),(R Z6497 u31 31)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u128 Z2905 128),(R (R Z5307 u87 87) u124 124),Z7088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7160 u47 47),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1712,(R (R Z3074 u58 58) u64 64),(R (R Z5357 u90 90) u114 114)⟩,⟨⟨(R u4 Z352 4),(R Z7486 u47 47),(R u4 Z352 4),(R u4 Z352 4)⟩,Z2052,Z3616,(R Z5529 u124 124)⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z7754 u94 94),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,(R (R (R Z2344 u105 105) u110 110) u125 125),Z3875,(R (R Z5729 u103 103) u124 124)⟩,⟨(R Z1205 u22 22),(R (R Z2718 u114 114) u124 124),Z4718,(R Z6879 u110 110)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z7274 u110 110),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u4 Z1828 4),(R u128 (R u126 Z3293 126) 128),(R (R Z5391 u90 90) u114 114)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z7637,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R u57 (R u42 Z2089 42) 57),Z3727,(R Z5563 u124 124)⟩,⟨⟨(R Z887 u22 22),Z7803,(R Z887 u22 22),(R Z887 u22 22)⟩,Z2454,(R Z4266 u90 90),Z5813⟩,⟨(R Z1311 u58 58),(R u53 Z2756 53),(R Z5231 u87 87),Z6980⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7430 u110 110),(R u68 Z169 68),(R u68 Z169 68)⟩,(R u68 Z1864 68),Z3376,(R (R Z5416 u90 90) u124 124)⟩,⟨⟨(R u4 Z563 4),(R Z7675 u47 47),(R u4 Z563 4),(R u4 Z563 4)⟩,Z2189,Z3775,(R Z5585 u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z7840 u47 47),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2502 u110 110),(R Z4312 u90 90),Z5843⟩,⟨(R u32 Z1407 32),Z2859,(R (R Z5289 u87 87) u124 124),Z7042⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),(R Z7451 u94 94),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,Z1949,Z3566,(R Z5485 u124 124)⟩,⟨⟨(R u78 Z632 78),(R Z7715 u47 47),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u42 Z2254 42),Z3830,Z5686⟩,⟨(R u117 Z1067 117),(R (R Z2665 u113 113) u123 123),(R Z4600 u114 114),(R Z6728 u47 47)⟩,⟨(R (R Z1601 u87 87) u96 96),(R u57 Z2922 57),(R Z5319 u90 90),(R Z7108 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7185 u47 47),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1763 u106 106) u114 114),(R u57 (R u53 Z3122 53) 57),(R Z5362 u90 90)⟩,⟨⟨(R u68 Z367 68),(R (R Z7528 u47 47) u94 94),(R u68 Z367 68),(R u68 Z367 68)⟩,Z2070,Z3671,(R Z5537 u103 103)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z7760 u47 47) u94 94),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,Z2350,Z3883,(R (R (R Z5740 u103 103) u114 114) u124 124)⟩,⟨(R u57 Z1239 57),(R u53 Z2726 53),(R (R Z5193 u87 87) u90 90),(R Z6913 u110 110)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7287 u47 47) u110 110),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u4 Z1836 4),Z3317,(R Z5396 u90 90)⟩,⟨⟨Z517,(R Z7644 u94 94),Z517,Z517⟩,(R u42 Z2137 42),Z3737,Z5568⟩,⟨⟨Z928,(R Z7813 u110 110),Z928,Z928⟩,Z2472,(R Z4280 u90 90),(R Z5820 u124 124)⟩,⟨(R Z1367 u31 31),(R u53 Z2809 53),(R Z5250 u87 87),(R Z7004 u31 31)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7435 u31 31),(R u68 Z173 68),(R u68 Z173 68)⟩,(R u53 Z1877 53),Z3465,Z5430⟩,⟨⟨(R u68 Z577 68),(R Z7683 u110 110),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2222,Z3782,(R (R Z5660 u103 103) u124 124)⟩,⟨(R u68 Z1006 68),(R Z2581 u58 58),Z4418,(R (R Z5854 u114 114) u124 124)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z2880 u64 64),(R (R Z5295 u87 87) u124 124),(R Z7072 u94 94)⟩⟩,⟨⟨⟨(R u15 Z289 15),(R (R Z7458 u31 31) u47 47),(R u15 Z289 15),(R u15 Z289 15)⟩,(R (R Z1975 u110 110) u118 118),Z3574,(R Z5491 u124 124)⟩,⟨⟨(R Z651 u79 79),(R Z7723 u110 110),(R Z651 u79 79),(R Z651 u79 79)⟩,(R (R Z2289 u106 106) u124 124),Z3837,Z5692⟩,⟨(R (R (R u86 Z1126 86) u94 94) u118 118),Z2671,(R Z4612 u124 124),Z6834⟩,⟨(R u32 Z1617 32),(R u57 Z3000 57),(R Z5326 u90 90),Z7120⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7233,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1787,(R (R Z3233 u31 31) u64 64),(R (R (R Z5367 u90 90) u103 103) u114 114)⟩,⟨⟨(R u68 Z378 68),(R Z7564 u47 47),(R u68 Z378 68),(R u68 Z378 68)⟩,Z2076,Z3684,Z5552⟩,⟨⟨Z811,(R Z7782 u31 31),Z811,Z811⟩,Z2428,(R (R Z4190 u87 87) u90 90),(R (R Z5751 u103 103) u124 124)⟩,⟨(R u57 Z1254 57),(R u53 Z2734 53),(R (R (R Z5202 u87 87) u90 90) u114 114),Z6935⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z7401 u94 94),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u68 Z1851 68),Z3351,(R (R Z5400 u90 90) u124 124)⟩,⟨⟨(R Z541 u79 79),(R Z7650 u94 94),(R Z541 u79 79),(R Z541 u79 79)⟩,(R u42 Z2143 42),Z3746,(R Z5573 u114 114)⟩,⟨⟨Z952,(R Z7824 u47 47),Z952,Z952⟩,(R (R Z2479 u47 47) u64 64),(R (R Z4290 u90 90) u114 114),(R Z5827 u114 114)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u53 Z2819 53),(R Z5257 u87 87),(R Z7023 u110 110)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7440 u110 110),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u117 Z1903 117),Z3498,Z5450⟩,⟨⟨(R u68 Z587 68),(R (R Z7693 u94 94) u110 110),(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z2238 u105 105) u123 123),Z3803,(R Z5674 u114 114)⟩,⟨(R u68 Z1013 68),Z2623,(R Z4524 u103 103),(R Z5870 u124 124)⟩,⟨(R Z1470 u31 31),(R u128 Z2894 128),(R (R (R Z5300 u87 87) u114 114) u124 124),(R Z7078 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z7471 u47 47),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,(R Z2001 u47 47),Z3591,(R Z5507 u124 124)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R Z7730 u47 47),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,(R (R Z2294 u106 106) u124 124),Z3859,(R Z5699 u124 124)⟩,⟨Z1141,Z2680,Z4672,Z6864⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u57 Z3010 57),(R Z5335 u90 90),Z7126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z7146,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u65 Z1692 65),Z3060,(R Z5354 u90 90)⟩,⟨⟨(R u4 Z341 4),Z7481,(R u4 Z341 4),(R u4 Z341 4)⟩,Z2038,Z3613,(R Z5526 u114 114)⟩,⟨⟨(R u15 Z707 15),(R Z7742 u94 94),(R u15 Z707 15),(R u15 Z707 15)⟩,(R Z2321 u47 47),Z3864,(R (R Z5722 u103 103) u124 124)⟩,⟨(R u32 Z1190 32),(R (R Z2714 u114 114) u124 124),Z4696,(R Z6875 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7259 u31 31),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1818,(R u128 Z3247 128),(R Z5386 u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z7624 u47 47),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z2081 u103 103),Z3710,(R Z5560 u114 114)⟩,⟨⟨Z864,(R (R (R Z7791 u31 31) u47 47) u110 110),Z864,Z864⟩,(R (R Z2451 u79 79) u103 103),(R Z4250 u87 87),(R Z5803 u114 114)⟩,⟨Z1302,(R u117 Z2751 117),(R Z5215 u87 87),Z6976⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z7425 u31 31),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u68 Z1860 68),Z3359,(R (R Z5407 u90 90) u114 114)⟩,⟨⟨(R u4 Z557 4),(R Z7670 u47 47),(R u4 Z557 4),(R u4 Z557 4)⟩,(R (R u42 Z2157 42) u58 58),Z3761,Z5580⟩,⟨⟨(R u4 Z984 4),Z7835,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u128 Z2490 128),(R (R Z4304 u90 90) u124 124),(R Z5839 u114 114)⟩,⟨(R u32 Z1395 32),(R u117 Z2834 117),(R Z5285 u87 87),(R Z7034 u47 47)⟩⟩,⟨⟨⟨Z228,(R Z7448 u94 94),Z228,Z228⟩,Z1924,Z3550,Z5481⟩,⟨⟨(R u15 Z613 15),(R (R Z7702 u31 31) u47 47),(R u15 Z613 15),(R u15 Z613 15)⟩,(R u42 Z2243 42),Z3827,Z5680⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z2661 u113 113) u123 123),(R Z4540 u103 103),Z6513⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2908 u118 118),(R Z5309 u87 87),Z7089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7161,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u42 Z1729 42),(R (R Z3075 u58 58) u64 64),(R Z5358 u90 90)⟩,⟨⟨(R u4 Z353 4),Z7516,(R u4 Z353 4),(R u4 Z353 4)⟩,Z2056,Z3619,Z5531⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z7755 u94 94) u110 110),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,(R (R Z2345 u110 110) u125 125),Z3880,(R (R Z5732 u103 103) u114 114)⟩,⟨(R u86 Z1221 86),(R u53 Z2721 53),Z4720,Z6889⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z7275 u47 47),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u4 Z1831 4),(R u128 Z3298 128),(R Z5392 u90 90)⟩,⟨⟨Z493,(R Z7639 u110 110),Z493,Z493⟩,(R u57 (R u42 Z2091 42) 57),Z3729,Z5565⟩,⟨⟨(R u86 Z891 86),(R Z7804 u110 110),(R u86 Z891 86),(R u86 Z891 86)⟩,Z2465,(R Z4268 u90 90),(R Z5817 u114 114)⟩,⟨Z1341,(R u53 Z2759 53),(R (R Z5232 u87 87) u124 124),(R Z6988 u110 110)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7431 u47 47),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1865,Z3422,Z5424⟩,⟨⟨(R u4 Z564 4),(R Z7678 u110 110),(R u4 Z564 4),(R u4 Z564 4)⟩,Z2198,Z3776,(R Z5656 u103 103)⟩,⟨⟨(R u68 Z999 68),(R (R Z7843 u47 47) u110 110),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u57 (R u53 Z2512 53) 57),(R Z4398 u114 114),(R Z5847 u124 124)⟩,⟨(R u32 Z1412 32),Z2865,(R Z5291 u87 87),Z7068⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z7455 u31 31),(R u78 Z263 78),(R u78 Z263 78)⟩,(R (R Z1971 u110 110) u118 118),Z3568,Z5487⟩,⟨⟨(R u78 Z633 78),Z7718,(R u78 Z633 78),(R u78 Z633 78)⟩,(R u42 Z2256 42),Z3831,(R Z5687 u114 114)⟩,⟨(R u86 Z1105 86),Z2666,Z4605,(R Z6745 u47 47)⟩,⟨(R (R Z1602 u79 79) u96 96),(R u57 Z2927 57),(R Z5320 u90 90),(R Z7114 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7191,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1764 u106 106) u114 114),(R u57 (R u53 Z3123 53) 57),(R (R Z5364 u90 90) u103 103)⟩,⟨⟨(R u68 Z371 68),Z7539,(R u68 Z371 68),(R u68 Z371 68)⟩,Z2071,Z3672,(R Z5538 u103 103)⟩,⟨⟨(R u78 Z797 78),(R (R (R Z7763 u47 47) u94 94) u110 110),(R u78 Z797 78),(R u78 Z797 78)⟩,(R u42 Z2353 42),Z3884,(R (R Z5742 u103 103) u114 114)⟩,⟨(R u57 Z1242 57),(R u53 Z2728 53),(R (R Z5194 u87 87) u90 90),(R Z6914 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7290 u47 47),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u4 Z1837 4),Z3331,(R (R Z5397 u90 90) u114 114)⟩,⟨⟨Z529,(R Z7646 u94 94),Z529,Z529⟩,(R u42 Z2138 42),Z3738,(R Z5569 u124 124)⟩,⟨⟨Z935,Z7818,Z935,Z935⟩,(R (R Z2475 u47 47) u64 64),(R Z4284 u90 90),Z5822⟩,⟨Z1373,(R u53 Z2810 53),(R Z5251 u87 87),(R (R Z7005 u31 31) u110 110)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z7437,(R u68 Z174 68),(R u68 Z174 68)⟩,(R u53 Z1879 53),Z3467,Z5445⟩,⟨⟨(R u68 Z580 68),(R (R Z7688 u31 31) u94 94),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2224,Z3784,(R Z5662 u103 103)⟩,⟨(R u68 Z1008 68),(R Z2582 u58 58),(R Z4472 u103 103),(R Z5859 u114 114)⟩,⟨Z1447,(R Z2881 u64 64),(R Z5297 u87 87),Z7074⟩⟩,⟨⟨⟨(R u15 Z301 15),(R Z7464 u110 110),(R u15 Z301 15),(R u15 Z301 15)⟩,(R (R Z1976 u110 110) u118 118),Z3575,(R Z5495 u114 114)⟩,⟨⟨(R u78 Z679 78),(R Z7724 u47 47),(R u78 Z679 78),(R u78 Z679 78)⟩,(R (R Z2291 u106 106) u124 124),Z3841,(R Z5693 u114 114)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z2672,Z4620,(R Z6835 u110 110)⟩,⟨(R u32 Z1618 32),(R u57 Z3001 57),(R Z5328 u90 90),Z7122⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z7235 u47 47),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1799,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z5369 u90 90) u103 103)⟩,⟨⟨(R u68 Z379 68),Z7573,(R u68 Z379 68),(R u68 Z379 68)⟩,(R Z2077 u103 103),Z3686,(R Z5553 u114 114)⟩,⟨⟨(R u1 Z814 1),(R (R Z7783 u31 31) u110 110),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2430,(R Z4207 u87 87),Z5789⟩,⟨Z1290,(R u53 Z2735 53),(R (R Z5204 u87 87) u90 90),Z6940⟩⟩,⟨⟨⟨(R u68 Z161 68),Z7403,(R u68 Z161 68),(R u68 Z161 68)⟩,(R u68 Z1853 68),Z3352,(R Z5402 u90 90)⟩,⟨⟨Z546,(R Z7655 u31 31),Z546,Z546⟩,(R u42 Z2147 42),Z3756,(R (R Z5574 u114 114) u124 124)⟩,⟨⟨(R Z966 u87 87),(R (R Z7827 u47 47) u110 110),(R Z966 u87 87),(R Z966 u87 87)⟩,(R Z2480 u64 64),(R Z4296 u90 90),(R Z5832 u124 124)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u53 Z2820 53),(R (R (R Z5265 u87 87) u103 103) u124 124),(R Z7024 u47 47)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z7441 u47 47),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u117 Z1905 117),Z3505,(R Z5451 u124 124)⟩,⟨⟨(R u68 Z589 68),(R (R Z7694 u47 47) u94 94),(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z2239 u105 105) u123 123),Z3806,Z5675⟩,⟨(R u68 Z1015 68),Z2634,(R Z4528 u103 103),(R Z6477 u110 110)⟩,⟨(R Z1471 u31 31),(R u128 Z2902 128),(R (R Z5302 u87 87) u114 114),(R Z7079 u47 47)⟩⟩,⟨⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z7475 u110 110),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,Z2030,Z3593,(R Z5521 u103 103)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R Z7733 u31 31) u94 94),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,Z2295,Z3860,(R Z5702 u124 124)⟩,⟨(R Z1151 u31 31),Z2683,(R Z4676 u114 114),Z6869⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u57 Z3011 57),(R Z5336 u90 90),(R Z7131 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z7155 u47 47),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z1698 65),Z3072,(R Z5355 u90 90)⟩,⟨⟨(R u4 Z347 4),(R (R Z7483 u47 47) u110 110),(R u4 Z347 4),(R u4 Z347 4)⟩,Z2044,Z3614,Z5527⟩,⟨⟨(R u15 Z710 15),(R (R Z7744 u94 94) u110 110),(R u15 Z710 15),(R u15 Z710 15)⟩,Z2336,Z3866,(R Z5725 u103 103)⟩,⟨(R u32 Z1191 32),(R (R Z2716 u114 114) u124 124),(R Z4700 u124 124),Z6876⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7261 u31 31) u110 110),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u4 Z1822 4),(R (R Z3263 u123 123) u125 125),(R (R Z5387 u90 90) u124 124)⟩,⟨⟨Z440,(R (R Z7627 u47 47) u110 110),Z440,Z440⟩,Z2082,Z3713,Z5561⟩,⟨⟨Z879,Z7797,Z879,Z879⟩,(R (R Z2452 u79 79) u103 103),(R Z4252 u87 87),(R (R Z5804 u114 114) u124 124)⟩,⟨Z1305,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),(R Z5227 u87 87),(R Z6978 u110 110)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z7428,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u68 Z1862 68),Z3373,(R (R Z5412 u90 90) u124 124)⟩,⟨⟨(R u4 Z560 4),Z7673,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R u42 Z2159 42) u58 58),Z3762,(R Z5581 u124 124)⟩,⟨⟨(R u4 Z986 4),(R (R Z7837 u47 47) u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u128 Z2497 128),(R Z4309 u90 90),(R (R Z5840 u114 114) u124 124)⟩,⟨Z1398,(R u117 Z2843 117),(R (R Z5286 u87 87) u114 114),Z7038⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z7449 u94 94) u110 110),(R Z250 u14 14),(R Z250 u14 14)⟩,Z1935,Z3563,(R Z5482 u114 114)⟩,⟨⟨(R u15 Z615 15),Z7707,(R u15 Z615 15),(R u15 Z615 15)⟩,(R u42 Z2245 42),Z3828,Z5683⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z2662 u113 113),(R (R Z4544 u103 103) u124 124),(R Z6549 u94 94)⟩,⟨(R u32 Z1501 32),(R u57 Z2920 57),(R (R Z5311 u87 87) u124 124),Z7101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7167 u47 47) u110 110),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1760 u106 106),(R (R Z3078 u58 58) u64 64),(R Z5359 u90 90)⟩,⟨⟨(R u68 Z361 68),(R Z7518 u110 110),(R u68 Z361 68),(R u68 Z361 68)⟩,Z2067,Z3620,(R Z5535 u103 103)⟩,⟨⟨Z758,(R (R Z7756 u47 47) u94 94),Z758,Z758⟩,(R (R (R Z2346 u105 105) u110 110) u125 125),Z3881,(R (R Z5735 u103 103) u124 124)⟩,⟨(R u86 Z1224 86),(R u53 Z2722 53),(R Z4726 u124 124),(R Z6898 u47 47)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z7279 u110 110),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u4 Z1833 4),(R u128 (R u126 Z3304 126) 128),(R Z5393 u90 90)⟩,⟨⟨(R u15 Z499 15),(R Z7640 u47 47),(R u15 Z499 15),(R u15 Z499 15)⟩,(R u57 (R u42 Z2093 42) 57),Z3733,(R Z5566 u114 114)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7806,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2467,(R (R Z4270 u90 90) u103 103),Z5818⟩,⟨(R Z1363 u31 31),(R u53 Z2807 53),(R Z5234 u87 87),(R Z6989 u47 47)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7432,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1871,Z3460,(R Z5425 u114 114)⟩,⟨⟨(R u4 Z566 4),(R Z7679 u47 47),(R u4 Z566 4),(R u4 Z566 4)⟩,(R Z2210 u47 47),Z3778,(R (R Z5657 u103 103) u114 114)⟩,⟨⟨(R u68 Z1002 68),(R Z7844 u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u57 (R u53 Z2518 53) 57),Z4406,Z5849⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z2875,(R (R Z5292 u87 87) u114 114),Z7070⟩⟩,⟨⟨⟨(R u86 (R u78 Z268 78) 86),(R Z7456 u31 31),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,(R Z1973 u118 118),Z3570,(R Z5488 u114 114)⟩,⟨⟨(R u78 Z634 78),(R Z7719 u110 110),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u42 Z2258 42),Z3833,Z5689⟩,⟨(R u86 Z1114 86),Z2667,Z4607,(R Z6761 u47 47)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R u57 Z2928 57),(R (R Z5321 u90 90) u114 114),(R Z7118 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7198 u110 110),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1765,Z3211,(R (R Z5365 u90 90) u103 103)⟩,⟨⟨(R u68 Z372 68),(R Z7548 u110 110),(R u68 Z372 68),(R u68 Z372 68)⟩,Z2072,Z3675,(R (R Z5539 u103 103) u124 124)⟩,⟨⟨(R u78 Z799 78),(R (R Z7764 u94 94) u110 110),(R u78 Z799 78),(R u78 Z799 78)⟩,(R u42 Z2359 42),Z3885,(R (R Z5744 u103 103) u124 124)⟩,⟨(R u57 Z1248 57),(R u53 Z2729 53),(R (R Z5200 u87 87) u90 90),(R Z6929 u47 47)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7304 u47 47),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u4 Z1838 4),Z3337,(R Z5398 u90 90)⟩,⟨⟨Z535,(R (R Z7648 u94 94) u110 110),Z535,Z535⟩,(R u42 Z2140 42),Z3739,Z5571⟩,⟨⟨Z940,(R Z7820 u47 47),Z940,Z940⟩,(R (R Z2477 u47 47) u64 64),(R Z4285 u90 90),(R Z5824 u114 114)⟩,⟨Z1384,(R u53 Z2817 53),(R Z5254 u87 87),(R (R Z7006 u31 31) u47 47)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7438,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u53 Z1881 53),Z3488,Z5446⟩,⟨⟨(R u68 Z581 68),(R Z7691 u94 94),(R u68 Z581 68),(R u68 Z581 68)⟩,Z2233,Z3787,Z5672⟩,⟨(R u68 Z1010 68),(R Z2585 u58 58),(R Z4504 u124 124),(R (R Z5861 u114 114) u124 124)⟩,⟨Z1464,(R Z2883 u64 64),(R (R Z5298 u87 87) u114 114),Z7076⟩⟩,⟨⟨⟨(R (R Z328 u79 79) u87 87),Z7466,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,Z1984,Z3577,(R Z5503 u124 124)⟩,⟨⟨(R u78 Z680 78),(R (R Z7727 u47 47) u110 110),(R u78 Z680 78),(R u78 Z680 78)⟩,(R (R Z2292 u106 106) u124 124),Z3854,(R (R Z5695 u114 114) u124 124)⟩,⟨(R (R (R u86 Z1128 86) u94 94) u118 118),Z2677,Z4624,(R Z6851 u31 31)⟩,⟨(R u32 Z1620 32),(R u57 Z3002 57),(R Z5333 u90 90),Z7123⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7236,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1805,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z5370 u90 90) u103 103) u124 124)⟩,⟨⟨(R u1 Z389 1),(R Z7574 u110 110),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2078 u103 103),Z3690,Z5554⟩,⟨⟨(R u65 Z840 65),(R (R Z7784 u31 31) u47 47),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2439,(R Z4208 u87 87),Z5798⟩,⟨Z1293,(R u53 Z2736 53),(R (R (R Z5205 u87 87) u90 90) u124 124),(R Z6942 u110 110)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z7407 u110 110),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u68 Z1854 68),Z3353,(R (R Z5403 u90 90) u114 114)⟩,⟨⟨(R u4 Z548 4),(R (R Z7656 u31 31) u110 110),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u42 Z2149 42),Z3758,(R Z5576 u114 114)⟩,⟨⟨Z970,(R Z7830 u47 47),Z970,Z970⟩,(R u128 Z2486 128),(R Z4298 u90 90),Z5834⟩,⟨(R Z1392 u123 123),(R u53 Z2821 53),(R (R Z5267 u87 87) u103 103),(R Z7028 u47 47)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z7442,(R u65 Z214 65),(R u65 Z214 65)⟩,(R u117 Z1907 117),Z3538,(R Z5460 u103 103)⟩,⟨⟨(R u68 Z590 68),(R Z7695 u94 94),(R u68 Z590 68),(R u68 Z590 68)⟩,(R Z2240 u123 123),Z3809,Z5676⟩,⟨(R u68 Z1016 68),Z2635,(R (R Z4532 u103 103) u114 114),(R Z6479 u110 110)⟩,⟨(R Z1473 u31 31),(R u128 Z2903 128),(R Z5303 u87 87),Z7080⟩⟩,⟨⟨⟨(R u4 Z335 4),(R Z7476 u47 47),(R u4 Z335 4),(R u4 Z335 4)⟩,Z2032,Z3594,Z5523⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z7735 u31 31) u94 94),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,(R Z2316 u47 47),Z3861,Z5704⟩,⟨(R Z1153 u31 31),Z2698,(R Z4680 u114 114),(R Z6870 u110 110)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u57 Z3012 57),(R (R Z5337 u90 90) u124 124),(R (R Z7134 u47 47) u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14350 ok14350)
